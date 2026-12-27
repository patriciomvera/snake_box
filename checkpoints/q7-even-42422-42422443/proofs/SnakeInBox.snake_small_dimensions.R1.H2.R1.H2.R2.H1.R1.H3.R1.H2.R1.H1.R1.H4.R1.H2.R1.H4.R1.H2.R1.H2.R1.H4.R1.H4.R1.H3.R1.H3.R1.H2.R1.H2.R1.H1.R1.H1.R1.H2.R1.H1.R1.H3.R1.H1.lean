import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 7674701301061115166742) (lf 90117)) (node (lf 10805829777) (lf 8926298198) (lf 10805829777) (lf 10805829777)) (node (lf 139650796044470) (lf 1144013269855027252) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608413863) (lf 1022439171539320858) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3473749) (lf 1153043561135718432) (lf 1138699)) (node (lf 3154468875) (lf 981883685417205812) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 102262635135034) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 1022424879901212728) (lf 16980484301) (lf 16980484301))) (node (node (lf 5570207763) (lf 3473791) (lf 1153029268558086192) (lf 5570207763)) (node (lf 1080961228892078224) (lf 8855247897879028072492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609439662223) (lf 126450683002964) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056419) (lf 7674521151578461880332) (lf 2056419) (lf 2056419))) (node (node (lf 12550627467) (lf 981883683739484212) (lf 8560289163674697580624) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 981897974504865838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844702937114) (lf 1022424876948422668) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902398014) (lf 1153022669206519822) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335431) (lf 3457327) (lf 8191291202118238208026) (lf 1335431)) (node (lf 99517413531813) (lf 126452897726564) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 7600896327959819272246) (lf 14161584323) (lf 14161584323)) (node (lf 108807751456828358694338600) (lf 124809335013408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217707533) (lf 3391845) (lf 7674701308757696561188) (lf 42334217707533)) (node (lf 103915460059301) (lf 112160789921868) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1144016568390025274) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 15235514556) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836929063844724740) (lf 10604290148) (lf 936852088934760504) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 927836089292013612) (lf 12550824099) (lf 12550824099)) (node (lf 7583965201) (lf 126451891093588) (lf 7583965201) (lf 7583965201)) (node (lf 7852433461) (lf 846777894411108364) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684845197) (lf 1144014369970962486) (lf 12684845197) (lf 12684845197)) (node (lf 101717040857240) (lf 131948912230446) (lf 101717040857240) (lf 101717040857240)) (node (lf 138553297944780) (lf 1022425976594284558) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304291885296) (lf 5903633724897170210836) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1613957) (lf 3391803) (lf 8191147090228696973344) (lf 1613957)) (node (lf 819747502366670982) (lf 1144040757645852677) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 100063611879478) (lf 1630279) (lf 1630279)) (node (lf 1007727) (lf 140752723410980) (lf 1007727) (lf 1007727))) (node (node (lf 113810124955787) (lf 3391851) (lf 8191183122324250886182) (lf 113810124955787)) (node (lf 34637904994347) (lf 138549069316180) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724033677) (lf 1035940071327170636) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347177) (lf 1022431477776384068) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819738705199775878) (lf 94566926450732) (lf 1153043562746331192) (lf 819738705199775878)) (node (lf 134702591025317) (lf 981879284820557868) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 138546787582038) (lf 5839167571) (lf 5839167571)) (node (lf 8121147497) (lf 1153049057351761932) (lf 8121147497) (lf 8121147497))) (node (node (lf 990895282853200012) (lf 112159112200268) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150620029098) (lf 1144046255204073518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943790286) (lf 936830092997951508) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260681) (lf 990893083023835156) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 7674701306558673305632) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 94568603877420) (lf 11342766245) (lf 11342766245)) (node (lf 598087) (lf 9372026953419035902006) (lf 598087) (lf 598087)) (node (lf 2056395) (lf 124807187660848) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3408249) (lf 7674674293757002055728) (lf 5436219409)) (node (lf 3288719377) (lf 138549069316196) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330887) (lf 1135020364117213262) (lf 61029271330887) (lf 61029271330887)) (node (lf 958547) (lf 17181728988) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 126452763508782) (lf 8191291221909447508030) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 837769590141796398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 1135033558257041510) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915598884972) (lf 1153011674090078222) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 105014032031887) (lf 8926183508) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 918833286741590068) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1022425977131155478) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 7305631311597431685142) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 140752253534230) (lf 548871)) (node (lf 11476967587) (lf 8926462038) (lf 11476967587) (lf 11476967587)) (node (lf 4228325409) (lf 1035926877187637300) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5033287691) (lf 3359067) (lf 8560036937906308562980) (lf 5033287691)) (node (lf 11611234443) (lf 1144013272002838580) (lf 11611234443) (lf 11611234443)) (node (lf 5302214667) (lf 102261292974138) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 1022439173552586808) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 8926183431) (lf 990906279042613296) (lf 5570256915)) (node (lf 3557187619) (lf 819749695953223724) (lf 3557187619) (lf 3557187619)) (node (lf 8781587041621250719886) (lf 139646433149012) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776331) (lf 1080962875541815348) (lf 140752388325470) (lf 102815008776331)) (node (lf 1515577) (lf 113257751363630) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 1022439170599796748) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953151) (lf 990896381156114446) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1153043560733065242) (lf 1335443)) (node (lf 810742502000967812) (lf 9060679780) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 9371783759039157452854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957033582792) (lf 1022408385884373028) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9887797121270128132100) (lf 3539301) (lf 1153043561404153892) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 981897979068366926) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1144016568390189114) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 127558584074344) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 94566925844524) (lf 7674701319752812838968) (lf 12147925139)) (node (lf 64324987297813) (lf 1035922479140995116) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 1144046255204073556) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147495) (lf 8191183108030599725068) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894357) (lf 102263507550266) (lf 12684894357) (lf 12684894357)) (node (lf 1531963) (lf 119853479051310) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 1044959917650018318) (lf 8523604059) (lf 8523604059)) (node (lf 17249042672) (lf 8191048004439824875540) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 581639) (lf 3522875) (lf 7231952427191074488352) (lf 581639)) (node (lf 1035927981061849222) (lf 131950456012912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1035927976699150390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 124807187578918) (lf 811051) (lf 811051))) (node (node (lf 927828394321764486) (lf 3408241) (lf 120958896881702) (lf 927828394321764486)) (node (lf 61026184060967) (lf 126454441230422) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 8855473095452583051340) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419314385) (lf 140752723673156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 100064484048942) (lf 120959433932868) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 1035922480349102124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 1035947769116541018) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164280) (lf 1153003977508569102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357615247) (lf 1080976069681348684) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227823600260169882) (lf 7600878312461798129716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778321) (lf 1044959918052671508) (lf 778321) (lf 778321)) (node (lf 3195149) (lf 1153025968144105492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3342663) (lf 8560172043696106668064) (lf 1646727)) (node (lf 11879653541) (lf 100066161770542) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 918836584202731578) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 936845486160740400) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 3219847) (lf 855787295105073200) (lf 14026940559)) (node (lf 7583703085) (lf 810742494416715820) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 1135020364117229646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 5903597691702104670220) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 8053440519) (lf 1153043563148984382) (lf 1269787)) (node (lf 101717107957927) (lf 1080963973643681838) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 1144046255204139120) (lf 991319) (lf 991319)) (node (lf 141304224653533) (lf 846773496498749454) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218043535) (lf 8926298196) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 927840485996347444) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280644) (lf 1044959918186889238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 7674593214670058078230) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 1153009475872096282) (lf 286739)) (node (lf 8338730055520019054755) (lf 139646903238742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021652512) (lf 8855473082258443518004) (lf 175926021652512) (lf 175926021652512)) (node (lf 66527500755045) (lf 1022418281220735008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624254603) (lf 3490139) (lf 7674638258362913259556) (lf 13624254603)) (node (lf 1417261) (lf 100066162032694) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1135009369000951866) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 124807321976894) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 102265185673274) (lf 999920075367235632) (lf 14161191059)) (node (lf 3959840787) (lf 837764094462738476) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 1135026961187029076) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 7674566187574735667212) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 1144013270325116980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639543) (lf 6711574574) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 1022399588314824718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204310257855) (lf 990900779202691086) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1089541) (lf 3408183) (lf 6494001599448057430048) (lf 1089541)) (node (lf 30239724199971) (lf 139647037456484) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 927841584434233398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110232232) (lf 124807187562532) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11611021453) (lf 3457383) (lf 7674638259462424887334) (lf 11611021453)) (node (lf 103915460010125) (lf 1135020366399242318) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 1035940071327039564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510795824) (lf 17181925564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256632912558071889926) (lf 94563637493765) (lf 990899682509619256) (lf 10256632912558071889926)) (node (lf 93091568007182266614972436) (lf 981879282807259180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178579089) (lf 1144034160575987798) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 140750105968652) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607393) (lf 102263507681338) (lf 14832607393) (lf 14832607393)) (node (lf 11585104751532957909018) (lf 126450683117614) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909938767) (lf 1022405086275698708) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 8191075026037589147668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3473729) (lf 8560118000500578123808) (lf 1630343)) (node (lf 3825541159) (lf 138547525812344) (lf 3825541159) (lf 3825541159)) (node (lf 927851487757353094) (lf 981884782378696758) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941731) (lf 936839988602601510) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3539313) (lf 1153025969352065062) (lf 2214731791)) (node (lf 34637770711055) (lf 119857371447386) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1080976068808933452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014928) (lf 1044959921408114758) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214797333) (lf 5637521413) (lf 120960239239248) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 1135001672419835948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933397) (lf 1135026961187274842) (lf 5704933397) (lf 5704933397)) (node (lf 1007675) (lf 6493974567954688507918) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282391) (lf 113258623959118) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685107373) (lf 819754096281436212) (lf 12685107373) (lf 12685107373)) (node (lf 193520355377184) (lf 1022405086409916438) (lf 193520355377184) (lf 193520355377184)) (node (lf 3326221) (lf 140752253517844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646725) (lf 3457357) (lf 8560181050895361425440) (lf 1646725)) (node (lf 15637815465) (lf 10603905070) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 9298077849736501100602) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 1044959919931719728) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3441021) (lf 999902483181191216) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 981879282806931500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609573945543) (lf 113257751543886) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 846754804666581004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064576834265106) (lf 139647037456430) (lf 1153049061109858372) (lf 1270064576834265106)) (node (lf 135802505339063) (lf 102260353220654) (lf 135802505339063) (lf 135802505339063)) (node (lf 696345) (lf 124807724097604) (lf 696345) (lf 696345)) (node (lf 9445872513900345131228) (lf 8191147080333092323342) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191075032088930599054) (lf 126452897726548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 981883680853753908) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1022408385213284378) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 1153018271696814102) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 8191183115727181119514) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 119855693889626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 9372026952319524274228) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1022421579755667488) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 3473761) (lf 1153022670682914852) (lf 11476885643)) (node (lf 11068532859376786292748) (lf 1135007172259708982) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698537163) (lf 981886981401952314) (lf 14698537163) (lf 14698537163)) (node (lf 8523735087) (lf 124807858847814) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 10603888647) (lf 1153049059767681072) (lf 12013756563)) (node (lf 12148170899) (lf 918828887755554860) (lf 12148170899) (lf 12148170899)) (node (lf 5436465169) (lf 8053882964) (lf 5436465169) (lf 5436465169)) (node (lf 8389566549) (lf 7674593209172499939340) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832378011) (lf 1080963975053443126) (lf 14832378011) (lf 14832378011)) (node (lf 101717107974313) (lf 139646433132590) (lf 101717107974313) (lf 101717107974313)) (node (lf 139103053766861) (lf 103363623280654) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099197104318) (lf 999920073085534222) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 565253) (lf 3178809) (lf 846773497706709024) (lf 565253)) (node (lf 88859811084653856798556166) (lf 126452763656294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 981884780365381686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007725) (lf 1022431475628900388) (lf 1007725) (lf 1007725))) (node (node (lf 9961448974183116652550) (lf 3228009) (lf 846777896155938854) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 10604019796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 112156897624140) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 1022439173955239998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985504407) (lf 1035922479140667397) (lf 8191291218610912624696) (lf 100615985504407)) (node (lf 99517816152213) (lf 94566053756972) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118928) (lf 139646433263702) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986667575) (lf 1153029266142167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832607373) (lf 102262634921991) (lf 14832607373) (lf 14832607373)) (node (lf 105016045559963) (lf 1080990361923141678) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612367) (lf 103364025933844) (lf 140202699612367) (lf 140202699612367)) (node (lf 3383707) (lf 7674638249566820237332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3195205) (lf 120958896832544) (lf 598033)) (node (lf 7046766629) (lf 139647037456504) (lf 7046766629) (lf 7046766629)) (node (lf 1035941177349128326) (lf 1035927977907241014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958091) (lf 1044959919260631078) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3506547) (lf 140752253665318) (lf 3288473613)) (node (lf 26941189365801) (lf 1144034162723766362) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523139599) (lf 113256409235534) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464106941382832) (lf 1044959922079203408) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 270361) (lf 8926183470) (lf 122060556173406) (lf 270361)) (node (lf 34638441930775) (lf 98961684070446) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839151127) (lf 1144046255204073572) (lf 5839151127) (lf 5839151127)) (node (lf 2056379) (lf 8191075022739054264334) (lf 2056379) (lf 2056379))) (node (node (lf 122608365609119) (lf 113257751363589) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 837768492509249588) (lf 139100905971885) (lf 139100905971885)) (node (lf 811075) (lf 1022418280549646358) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 1153006177068728342) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384601) (lf 3490127) (lf 8560226086891635212320) (lf 1384601)) (node (lf 3154485291) (lf 139648580960302) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 102260353433658) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 103366441852984) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3359103) (lf 990896383437815856) (lf 1204243)) (node (lf 131953275011240) (lf 7527082324569524437036) (lf 131953275011240) (lf 131953275011240)) (node (lf 122609573945487) (lf 1135020364117508174) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007219) (lf 6789068428839538032652) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 918833288956182580) (lf 999920076843630662) (lf 12550660251)) (node (lf 105015642742935) (lf 112158239719470) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1022407284762116108) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 7305739393590442262542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 9060679764) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 1144013269855010868) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563297027211302) (lf 124807187480602) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277083) (lf 8191183113528157863958) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1153025968278323222) (lf 155653)) (node (lf 88521290481808) (lf 9060515926) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044446) (lf 981883681524891700) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3539285) (lf 1153049058693939232) (lf 1006739467)) (node (lf 3959775243) (lf 1080962877219536948) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 1135009369000935482) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 936849884207251512) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812127763) (lf 3506559) (lf 7674737344151785357360) (lf 1812127763)) (node (lf 1466419) (lf 810742498980167724) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 131948912230484) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056371) (lf 1153003977374351372) (lf 2056371) (lf 2056371))) (node (node (lf 14698111115) (lf 98964972798004) (lf 1153043564356943952) (lf 14698111115)) (node (lf 9076626847213796245654) (lf 113256409186350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388194831515674) (lf 1022425976460066828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544365527102) (lf 120958896685070) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3260721) (lf 1153035864151556122) (lf 1204363)) (node (lf 6641602578041397330052) (lf 131950321729636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 837769591886659638) (lf 13624729795) (lf 13624729795)) (node (lf 108807751488355205487591464) (lf 1022439171941974048) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887652990688889487364) (lf 3424613) (lf 7674728330355460833316) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 112160789938252) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1035930176930496570) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 122058407960670) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 131951999623280) (lf 999902483718062136) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 94563772039212) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1144040757645852756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549813) (lf 7231952416195958210572) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832328845) (lf 918836587491065914) (lf 14832328845) (lf 14832328845)) (node (lf 833265998702641304) (lf 8053768238) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826911) (lf 936826794463068174) (lf 1826911) (lf 1826911)) (node (lf 17249059068) (lf 7674521155976508391444) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 122887) (lf 3440955) (lf 8560081971703559094304) (lf 122887)) (node (lf 1035920284480454790) (lf 1144040758115811430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834058006599) (lf 1144014369366638646) (lf 47834058006599) (lf 47834058006599)) (node (lf 909387) (lf 1022413883576811558) (lf 909387) (lf 909387))) (node (node (lf 711647915559436422) (lf 3457387) (lf 8560118003799113007142) (lf 711647915559436422)) (node (lf 26941189349391) (lf 139648580960340) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960662733) (lf 1080976068271964236) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057856721) (lf 124809335308356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 819742003801809030) (lf 1135001673023848492) (lf 1153049060304551992) (lf 819742003801809030)) (node (lf 134702591025301) (lf 9371927868729675431980) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107603027) (lf 139646433427542) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295481) (lf 7674512145478718750734) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990895282450497676) (lf 112159112216652) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150620029082) (lf 138546787581998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610177917086) (lf 1022431474555158548) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293449) (lf 8191183112428646236180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187975) (lf 3162439) (lf 990896382364074016) (lf 1187975)) (node (lf 11879653543) (lf 94568603893804) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 1135007169977974838) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022421580829409328) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3424633) (lf 990893084902883376) (lf 9731956877)) (node (lf 7583703087) (lf 139648580960356) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 981897974504931406) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 1044959923018727518) (lf 958515) (lf 958515))) (node (node (lf 10805780629) (lf 126450682675207) (lf 1153035866567475262) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 927841584031383598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712789) (lf 1144040757646000230) (lf 712789) (lf 712789)) (node (lf 1711436586065756268) (lf 7674593210272011567118) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122606218076303) (lf 5772050439) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 9371864822732938641460) (lf 4228341815) (lf 4228341815)) (node (lf 64328477483077) (lf 1022431474689376278) (lf 64328477483077) (lf 64328477483077)) (node (lf 3293461) (lf 1153009475603660822) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 1153043560464629782) (lf 155659)) (node (lf 12013838499) (lf 8053768199) (lf 12013838499) (lf 12013838499)) (node (lf 4228259873) (lf 1080962874132430900) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 1022408385615937568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3391835) (lf 6789194542823244169252) (lf 9597722763)) (node (lf 12550758563) (lf 837769596852715574) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 1035930175722405946) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1044959920468590648) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 126452897726469) (lf 8191291214212866113584) (lf 10134659219)) (node (lf 3557187603) (lf 819749698234925100) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125297806) (lf 119853479051348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056518695862450) (lf 6493974566855176880140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 98964972961844) (lf 1153049062854688862) (lf 120409073901723)) (node (lf 3825655861) (lf 1144027563506122798) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 1044959917515800588) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304358887647) (lf 1153025967741452302) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3424565) (lf 6789140497428692369440) (lf 1597587)) (node (lf 810742502202318980) (lf 138547391594596) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 918834385179476022) (lf 1613893) (lf 1613893)) (node (lf 131957033582760) (lf 1022413883442593828) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 1153049058962374692) (lf 9887797121270329483268)) (node (lf 103915728511117) (lf 113260301680718) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 927853681478058060) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 17181409379) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 810742499852582956) (lf 990896383974686776) (lf 12147957909)) (node (lf 11363446580124630417428) (lf 1080958476085788716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 132505178595529) (lf 138546787582036) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147479) (lf 8560117989505461846028) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832378005) (lf 102260219002887) (lf 14832378005) (lf 14832378005)) (node (lf 34638576115739) (lf 1080983764853276718) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376054863) (lf 140752723230734) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 1153006176934510612) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3350935) (lf 7674674284960909033504) (lf 1171591)) (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1080963973643943990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 927828394254614662) (lf 3441009) (lf 140750106181670) (lf 927828394254614662)) (node (lf 34637904994319) (lf 10604183638) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 1035940072535146572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419314353) (lf 1022431477910601798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797335) (lf 102263507337262) (lf 1044942878306795588) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 9298194935630231552044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 9298194960918998990938) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 1153006176531857422) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282395) (lf 1144026464464650316) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 819754093865517108) (lf 103916399665325) (lf 103916399665325)) (node (lf 778273) (lf 140752723279892) (lf 778273) (lf 778273)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3375437) (lf 1153029267484344352) (lf 1187973)) (node (lf 12416524453) (lf 102265185058862) (lf 12416524453) (lf 12416524453)) (node (lf 663625) (lf 918836584336949306) (lf 663625) (lf 663625)) (node (lf 7584194637) (lf 1022431476434206768) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3375485) (lf 882808892869345328) (lf 10805715085)) (node (lf 62125695672337) (lf 927836086473179180) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858300615) (lf 1144027563506188366) (lf 114912858300615) (lf 114912858300615)) (node (lf 811091) (lf 6051171644292049518604) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 9060679726) (lf 8560226106682844512324) (lf 50031738707979)) (node (lf 101717107957911) (lf 100063611633710) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 1144052852273938552) (lf 712729) (lf 712729)) (node (lf 141304224653501) (lf 7305703364793423233038) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592727) (lf 6711574535) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341879) (lf 8486430114392524308532) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 140752723296278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 1153012774138593302) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 1153018271965249562) (lf 548899)) (node (lf 1351717) (lf 119855693725786) (lf 1351717) (lf 1351717)) (node (lf 175926021586976) (lf 1035926878395613236) (lf 175926021586976) (lf 175926021586976)) (node (lf 66528037642343) (lf 828750300621242400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403045515) (lf 3539291) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 26941055131661) (lf 981884784928833590) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 1144016568389910586) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 107764756799556) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 112160790323276) (lf 140752253747248) (lf 10403111059)) (node (lf 12282405043) (lf 8855274919476792344620) (lf 12282405043) (lf 12282405043)) (node (lf 5436465229) (lf 1144034160575987796) (lf 5436465229) (lf 5436465229)) (node (lf 8121131093) (lf 8191075021639542636556) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805797013) (lf 837769595174993974) (lf 10805797013) (lf 10805797013)) (node (lf 8120639541) (lf 131948912214062) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029609626) (lf 1022405085873045518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106334) (lf 1153030365788028942) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 106501) (lf 3424567) (lf 6789149504627947126816) (lf 106501)) (node (lf 56628540137507) (lf 1080990361923141637) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926681079912863791333380) (lf 927841584568451126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033337000) (lf 1022424878559035428) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 13758734477) (lf 3539303) (lf 990888686185218086) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 1144027565653999694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531337228) (lf 112158239785036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488242360368) (lf 1022424880303865918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256777027746147745798) (lf 94566926155820) (lf 8560172056890246201400) (lf 10256777027746147745798)) (node (lf 11363716796102272647188) (lf 94564711579692) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1080978823360118984) (lf 126450683117654) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523800631) (lf 7674701295563557027852) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684796045) (lf 1080966174076698682) (lf 12684796045) (lf 12684796045)) (node (lf 11585104751532957843482) (lf 131948912345134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 1022407285298987028) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 1153009475469443092) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335877) (lf 3522881) (lf 1153022670414479392) (lf 335877)) (node (lf 7046766631) (lf 139646433427461) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1080963973644058678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 1022431475763118118) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3359091) (lf 8560226090190170095654) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 1035947771666677850) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1135019264605880396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014896) (lf 140752723689542) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410069) (lf 8926167086) (lf 999913479102775376) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 1144008871808794668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 126451891093604) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072827) (lf 6789122473134578204686) (lf 2072827) (lf 2072827))) (node (node (lf 122606352326807) (lf 1035941173053407310) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 9297978767246163886132) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 1022407285433204758) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3490125) (lf 1153030366995988512) (lf 1253521)) (node (lf 15637881001) (lf 126454441230382) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 927843783457488954) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 140749300326448) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3473789) (lf 1044938479454978096) (lf 14027071633)) (node (lf 132503030833321) (lf 94566053429292) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405666967751) (lf 1144027563506303054) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023669) (lf 7674485122781442850828) (lf 2023669) (lf 2023669))) (node (node (lf 1270064576834265098) (lf 819754097153851444) (lf 990906280519008326) (lf 1270064576834265098)) (node (lf 101717107859607) (lf 1080966172666970158) (lf 101717107859607) (lf 101717107859607)) (node (lf 991305) (lf 1022398488668962828) (lf 991305) (lf 991305)) (node (lf 9445872513900345131196) (lf 1153018271159943182) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843104918) (lf 131950321729620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705583) (lf 98962758074420) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 1022413882771505178) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 846777895082197014) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1153022670011826202) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144034161046044762) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1135006070466347060) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1022424878290599968) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 3490145) (lf 120958896865316) (lf 13624369291)) (node (lf 97318390292645) (lf 1144014371514466358) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 9298140900131284402234) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 114361826566224) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 10603905029) (lf 855787295641944120) (lf 14161240211)) (node (lf 12550856883) (lf 918828890037256236) (lf 12550856883) (lf 12550856883)) (node (lf 5436448841) (lf 138546787418196) (lf 5436448841) (lf 5436448841)) (node (lf 8389566517) (lf 846773496364531724) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094669) (lf 100064484589622) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974297) (lf 119852807929902) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 124807187382286) (lf 14832853197) (lf 14832853197)) (node (lf 9408965512754617893054) (lf 140752253468686) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3277113) (lf 7305703374689027883040) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 126451891093511) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 109964384813188) (lf 100062269702198) (lf 109964384813188) (lf 109964384813188)) (node (lf 893003) (lf 936838890701586468) (lf 893003) (lf 893003))) (node (node (lf 9961593089371192508422) (lf 3309929) (lf 7231952430489609371686) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 126454441230420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 112158239801420) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303419363537) (lf 1044959920871243838) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615985488019) (lf 1035922481221517356) (lf 1153035866164822072) (lf 100615985488019)) (node (lf 103916265447589) (lf 1135001672419557420) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360086160) (lf 126451891093590) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114783975) (lf 1153035863212032012) (lf 17114783975) (lf 17114783975))) (node (node (lf 846764701211852940) (lf 1135009369605242938) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911276715) (lf 126451891093550) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245034143) (lf 124807187431444) (lf 122610245034143) (lf 122610245034143)) (node (lf 3178761) (lf 1153018271562596372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3227973) (lf 999902482107449376) (lf 335897)) (node (lf 3825606697) (lf 1144052852743716988) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 9371981917422762115126) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 140752723427366) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3539315) (lf 1153043561538371622) (lf 5435957261)) (node (lf 3288719405) (lf 126454441230436) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784583) (lf 1035941170838667342) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818463007429755056) (lf 140752723771472) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 466969) (lf 5771739143) (lf 17181671612) (lf 466969)) (node (lf 31339772698647) (lf 98961818288174) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054855) (lf 138546787582052) (lf 6376054855) (lf 6376054855)) (node (lf 1711436586065756268) (lf 1153009475066789902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 87421577519247) (lf 113257751363591) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091061) (lf 8855274923874838855732) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 103364160151574) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 6493974572352735019030) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646745) (lf 3342673) (lf 1153035864554209312) (lf 1646745)) (node (lf 3959791659) (lf 819754098831573044) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 981886979388637242) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 124807187726392) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 3383707) (lf 1153025970023153712) (lf 1543675923)) (node (lf 1080961228892078224) (lf 810742496564248620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405666967695) (lf 1144027563506466894) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023651) (lf 7674512144379207122956) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 98964972666932) (lf 1153043563685855302) (lf 14698143899)) (node (lf 135801968320663) (lf 1144026463994478638) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 1022418279878557708) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 7674674275065304383502) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 139646903238740) (lf 270361) (lf 270361)) (node (lf 140200551866527) (lf 981883680853770292) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 1022424877887946778) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 1153022669743390742) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 7674737329858134196246) (lf 90119)) (node (lf 2617548835) (lf 126452897726550) (lf 2617548835) (lf 2617548835)) (node (lf 139650796011678) (lf 981883682867068980) (lf 139650796011678) (lf 139650796011678)) (node (lf 135805189808295) (lf 140752723329050) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812045835) (lf 3211609) (lf 6789149506826970382372) (lf 1812045835)) (node (lf 11611234467) (lf 98966650683444) (lf 11611234467) (lf 11611234467)) (node (lf 5302214723) (lf 1144016568389894202) (lf 5302214723) (lf 5302214723)) (node (lf 15906480301) (lf 1022431476971077688) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 3539327) (lf 8191246178216592326704) (lf 3422740499)) (node (lf 3691421747) (lf 9371756731943835041836) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297862) (lf 8053768276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 8191048000041778364428) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 98965107015732) (lf 1153049061915164752) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 1035941170838618158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350227) (lf 1022431474018287628) (lf 122610379350227) (lf 122610379350227)) (node (lf 115457101795695841518534718) (lf 140750105985038) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3309873) (lf 140752253567002) (lf 1335435)) (node (lf 774711505958748292) (lf 8926462052) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 837769592020877366) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205353373736) (lf 1044959918857977888) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887797105876965343236) (lf 3457381) (lf 8560226089090658467876) (lf 9887797105876965343236)) (node (lf 103915728511141) (lf 112160790216780) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 1080966173204283450) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 124809469460574) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 10604290168) (lf 1044938479991849016) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 981879282807242796) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 131949449314388) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 7674674273965792755724) (lf 2023543) (lf 2023543))) (node (node (lf 14832607387) (lf 927843786745823290) (lf 14832607387) (lf 14832607387)) (node (lf 101717040758936) (lf 138546787303470) (lf 101717040758936) (lf 101717040758936)) (node (lf 6376087639) (lf 1022431474152505358) (lf 6376087639) (lf 6376087639)) (node (lf 141304291885296) (lf 1153003977911222292) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 188423) (lf 3473723) (lf 1153018272367902752) (lf 188423)) (node (lf 8486322021408760414342) (lf 1144040758250029158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 981884780365398070) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1022418281623388198) (lf 909355) (lf 909355))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 1153022670817132582) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 119857371365462) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 112158239916108) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347153) (lf 1022439174357893188) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 819742003734659206) (lf 1144008872278605868) (lf 936853188714823742) (lf 819742003734659206)) (node (lf 103915996881045) (lf 94566053871660) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 1144052852273938518) (lf 6107619411) (lf 6107619411)) (node (lf 8121131113) (lf 1153002877996924942) (lf 8121131113) (lf 8121131113))) (node (node (lf 990895282853150860) (lf 1035940071326973957) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227824150619963546) (lf 139646433427502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943790238) (lf 124809334915092) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326217) (lf 8560117993903508357140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3260743) (lf 1153025968949411872) (lf 1253511)) (node (lf 12416524455) (lf 1080958479173025836) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1144014369366933558) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1022424879364341808) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3449251) (lf 8560118009296671146032) (lf 10805715087)) (node (lf 3288703017) (lf 126454441377894) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 1035941170838683726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 140752723886174) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 131950321729582) (lf 999920076306759742) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 100061195714606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120885333) (lf 9372081023002843512934) (lf 8120885333) (lf 8120885333)) (node (lf 208915598835820) (lf 990883187016384526) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 122608365592731) (lf 9060401236) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 927840484922605620) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 124809334931478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 7674584207470803320854) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 6789122479731647971354) (lf 286731)) (node (lf 11476983971) (lf 9060679766) (lf 11476983971) (lf 11476983971)) (node (lf 3825606689) (lf 98964100382772) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3440987) (lf 846773497975144484) (lf 10403029131)) (node (lf 12550758539) (lf 927841589400289334) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 1080966172667199546) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 140752723574840) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 10604290094) (lf 8560226095687728234544) (lf 10403094675)) (node (lf 3959873587) (lf 9371765739143089799212) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 1080983764853276756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 6789122472035066576908) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 1135006071070359604) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 5772050478) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 140752723214348) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358887615) (lf 7674728318260832927758) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3473717) (lf 846766900636844064) (lf 1597603)) (node (lf 1368103) (lf 139646903238756) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 918834386253217846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110232232) (lf 1022418281489170468) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11610988683) (lf 3408231) (lf 6789194543922755797030) (lf 11610988683)) (node (lf 130304812916909) (lf 1035941174596911182) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386436) (lf 112155958083660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 17181728956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 819749699107340332) (lf 1153025970560024632) (lf 810731505810817156)) (node (lf 11363716797751741530148) (lf 94566053740588) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132505178595473) (lf 139646433427540) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 1153022669072302092) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894349) (lf 102263507566650) (lf 12684894349) (lf 12684894349)) (node (lf 34638576050203) (lf 119854821228590) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604055) (lf 140754333843470) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 6789122476433113088020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3375425) (lf 990893083829141536) (lf 1237127)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 100063611895862) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3457393) (lf 7674701309857208188966) (lf 1187857)) (node (lf 61026184060943) (lf 138549069316182) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 9298194953222417596492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 124809335324742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 112159112134702) (lf 140750643232836) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 9371981911925203976236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 9371981937213971415130) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 6051252710184853962766) (lf 1040507) (lf 1040507))) (node (node (lf 122606352326811) (lf 113258623828046) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107381) (lf 819754093999734836) (lf 12685107381) (lf 12685107381)) (node (lf 6376005665) (lf 140754333892628) (lf 6376005665) (lf 6376005665)) (node (lf 3260685) (lf 8191291198819703324692) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253509) (lf 3391821) (lf 7674737335355692335136) (lf 1253509)) (node (lf 15637749925) (lf 113260301500462) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 8855355991966666555450) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 936845487771353136) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3391869) (lf 936852088397889584) (lf 11879456909)) (node (lf 7583703081) (lf 94563637510188) (lf 7583703081) (lf 7583703081)) (node (lf 122609573945547) (lf 981897976518230094) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 1270046982567772170) (lf 138547391594542) (lf 1153035866970128452) (lf 1270046982567772170)) (node (lf 105015777091751) (lf 1144014369366392878) (lf 105015777091751) (lf 105015777091751)) (node (lf 696393) (lf 124805710831654) (lf 696393) (lf 696393)) (node (lf 141304224522429) (lf 7674638246268285353998) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122608365592719) (lf 9060515924) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 927840487338524724) (lf 8523341871) (lf 8523341871)) (node (lf 107598678058756990325784612) (lf 1022405086678351898) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277079) (lf 846773497035620374) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 846777895350632474) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1035947767908483077) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969377509408) (lf 9371981916323250487348) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243913) (lf 103364831240224) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476787339) (lf 3318163) (lf 1153018272636338212) (lf 11476787339)) (node (lf 26941055082509) (lf 1080963976731164726) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 981886980059775034) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 124807724630084) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 113260301951054) (lf 8560289146082511536176) (lf 12013723795)) (node (lf 12550840499) (lf 837764096744439852) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 126450683117652) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 1153009474932572172) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797005) (lf 100064484425782) (lf 10805797005) (lf 10805797005)) (node (lf 8120639513) (lf 8053751854) (lf 8120639513) (lf 8120639513)) (node (lf 9224362949183415074970) (lf 1022408384407977998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 990906276760911886) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 172037) (lf 3473719) (lf 1153012774809681952) (lf 172037)) (node (lf 56628540203047) (lf 1080990363332509798) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 927841586850152502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 1022425978070679588) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3178857) (lf 8560081975002093977638) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 10603905108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1135019264605585484) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312604388730732592) (lf 936853182742134846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546404981246148614) (lf 94566926172204) (lf 1153029269094957112) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 1035922479141011500) (lf 101716973740197) (lf 101716973740197)) (node (lf 941365585509941392) (lf 8053882966) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798679) (lf 1153025967607234572) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832279693) (lf 102262634921989) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124557991190806554) (lf 8053882926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 1022413882368851988) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 6789140490831622602772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3547567) (lf 855787294031331360) (lf 204817)) (node (lf 3288670245) (lf 139646903238776) (lf 3288670245) (lf 3288670245)) (node (lf 1035937878814244998) (lf 100063612010550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 124809335062566) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3391859) (lf 1153035864956862502) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 119857371611226) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1144026463994839116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8892402629997261095088) (lf 124809335406672) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 204821) (lf 5637521415) (lf 1044949475376562256) (lf 204821)) (node (lf 1499191) (lf 819754091852234798) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1144040757645852772) (lf 5704818709) (lf 5704818709)) (node (lf 2089211) (lf 7305631307199385174030) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282383) (lf 1080977169192976462) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091067) (lf 9371765743541136310324) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 7674539171474529533974) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3408207) (lf 990906277968871456) (lf 1384593)) (node (lf 8560118009301034123428) (lf 131951999451182) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 927843783591706682) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 140752723509296) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3506557) (lf 140750106263600) (lf 14027202705)) (node (lf 132503030833297) (lf 1135001672419229740) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858267791) (lf 1035941172046774350) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007267) (lf 1152999579327774732) (lf 2007267) (lf 2007267))) (node (node (lf 10671579283) (lf 819754097288069172) (lf 8560226107782356140102) (lf 10671579283)) (node (lf 135802102669463) (lf 102262634922030) (lf 135802102669463) (lf 135802102669463)) (node (lf 991257) (lf 1022401787203895308) (lf 991257) (lf 991257)) (node (lf 9445872513900345000124) (lf 846777894545326094) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104910) (lf 8926462036) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672815) (lf 1080962874132299828) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 1022418280818081818) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195163) (lf 7674674279463350894614) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 140750106083354) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 126450683117573) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 1144013269855305780) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 1022425977802244128) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 999902482375884836) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 102265185271866) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 9371927876426256826426) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 124808529936464) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 10604290134) (lf 882808893406216248) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 9371864818334892130348) (lf 12282388643) (lf 12282388643)) (node (lf 7583965261) (lf 139646433263700) (lf 7583965261) (lf 7583965261)) (node (lf 7852564565) (lf 7674638245168773726220) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684845205) (lf 1135007170581987382) (lf 12684845205) (lf 12684845205)) (node (lf 833265998702641304) (lf 6711590958) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 1022421578547707918) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002353) (lf 1153043559927758862) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1220741) (lf 3326265) (lf 7674638256163890004000) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 1135033558256893957) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 1035927976699134006) (lf 112163408068740) (lf 112163408068740)) (node (lf 892971) (lf 124809335046180) (lf 892971) (lf 892971))) (node (node (lf 9961593105863934074886) (lf 3342697) (lf 7674674288259443916838) (lf 9961593105863934074886)) (node (lf 8707709976289488437388) (lf 131951999451220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 981896877006602316) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419363505) (lf 140752723623998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6715326495144419672198) (lf 1080958477495304236) (lf 999920075904106552) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 1144008871808516140) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823225868432) (lf 1135033558256894038) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783927) (lf 140752253452300) (lf 17114783927) (lf 17114783927))) (node (node (lf 990879889287708812) (lf 1144016568860000314) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015911276699) (lf 1144040757645852718) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612319) (lf 1022424877485293588) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211529) (lf 846777894947979284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3260741) (lf 1044938478381236256) (lf 598041)) (node (lf 7046832169) (lf 1144052852877934716) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1080963974181027894) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3252619) (lf 846777896827027504) (lf 3288604689)) (node (lf 62125695688749) (lf 131951999451236) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 1080977167783460942) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 124809469722718) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 119855693643822) (lf 140752388063326) (lf 10268893333)) (node (lf 34638307581975) (lf 1080962874132037678) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054807) (lf 139646433427556) (lf 6376054807) (lf 6376054807)) (node (lf 1711436586065756268) (lf 6789140487533087719438) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014032031895) (lf 1135020364721520718) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091053) (lf 918833285667848244) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 124807187447830) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646761) (lf 3375445) (lf 999920074293493792) (lf 1646761)) (node (lf 3154468899) (lf 927840489888661556) (lf 3154468899) (lf 3154468899)) (node (lf 1044949476249747652) (lf 102261292957754) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177933) (lf 855785090914435128) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 3408255) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 131953275011216) (lf 810742496698466348) (lf 131953275011216) (lf 131953275011216)) (node (lf 122609439695047) (lf 119852807929940) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023635) (lf 990873291277369356) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 98961684070407) (lf 999920077514719312) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 113255335444526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002698) (lf 103363489062924) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529118) (lf 990893082621181966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 270353) (lf 139646433132551) (lf 270353) (lf 270353)) (node (lf 140200551833759) (lf 98964100268084) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407277777063) (lf 1022431474957811738) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 855787293360242710) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 1153035863883120662) (lf 155655)) (node (lf 11208532131) (lf 8053768197) (lf 11208532131) (lf 11208532131)) (node (lf 4228325425) (lf 9371927873127721943092) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 140754333941786) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812062219) (lf 3277145) (lf 7674593222366639472676) (lf 1812062219)) (node (lf 12550774955) (lf 1135006072748081204) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 981886979388653626) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 124809335210040) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 94566925828103) (lf 1153030368069730352) (lf 5570224147)) (node (lf 3959857203) (lf 819749695819005996) (lf 3959857203) (lf 3959857203)) (node (lf 8191291231262545068174) (lf 138546787303508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859763) (lf 1153006176397639692) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 1035926877187244037) (lf 1044957174105440350) (lf 102815008776339)) (node (lf 9076653868811560468630) (lf 1080977167783411758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 124809334849548) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358953183) (lf 7674701296663068655630) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597579) (lf 3375413) (lf 8560289133987883630618) (lf 1597579)) (node (lf 810740302977712260) (lf 8053882887) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161633475) (lf 837769594302578742) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 140752723378208) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 999920074561929252) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 113260301549646) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1135009369001230394) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 127555966140515) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981059645284720644) (lf 138549069389948) (lf 140750106329144) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 94564711563308) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595533) (lf 1135039055815114836) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523817079) (lf 990893082486964236) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747853) (lf 102260219002885) (lf 10805747853) (lf 10805747853)) (node (lf 101716906541208) (lf 139646433148974) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376087631) (lf 124809334865934) (lf 6376087631) (lf 6376087631)) (node (lf 17249059056) (lf 5903651739295679725588) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 319495) (lf 3506491) (lf 846777895753285664) (lf 319495)) (node (lf 1035927981128999046) (lf 131950321795184) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 98530627489893313900199942) (lf 100062269718582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 103365233893414) (lf 811083) (lf 811083))) (node (node (lf 927820697673220230) (lf 3375473) (lf 855787294433984550) (lf 927820697673220230)) (node (lf 26941189316623) (lf 10604019798) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1144026463994675276) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 1044959921273897028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 98964972404782) (lf 140750240579646) (lf 1253401)) (node (lf 134702322458773) (lf 1144008871808630828) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586627) (lf 119854821310554) (lf 6107586627) (lf 6107586627)) (node (lf 8121032761) (lf 5903633721598635327502) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521357615255) (lf 1035940073541779532) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224218816401005428890) (lf 1144052852273938478) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144036915530023070) (lf 1022439171136667668) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178765) (lf 140750106034196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384583) (lf 3293511) (lf 7305793446681575456800) (lf 1384583)) (node (lf 15637749927) (lf 1144008873956327468) (lf 15637749927) (lf 15637749927)) (node (lf 598085) (lf 9372080996614564446262) (lf 598085) (lf 598085)) (node (lf 7584194661) (lf 1022425978875985968) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3187075) (lf 1153022671488221232) (lf 11879456911)) (node (lf 3288702993) (lf 138549069316216) (lf 3288702993) (lf 3288702993)) (node (lf 100949364581849158054887438) (lf 113257751429198) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974931) (lf 140753059471464) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 8926461998) (lf 140752253861950) (lf 12416458905)) (node (lf 105015777091763) (lf 100061329932334) (lf 105015777091763) (lf 105015777091763)) (node (lf 712777) (lf 1135039055815180400) (lf 712777) (lf 712777)) (node (lf 141304224719069) (lf 1153012773601722382) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014031999119) (lf 6711574533) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341883) (lf 927840485056823348) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 1022439171270885398) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162391) (lf 846767999477399574) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 7231844337501482516506) (lf 548875)) (node (lf 12013887651) (lf 138547391594582) (lf 12013887651) (lf 12013887651)) (node (lf 175926021652528) (lf 1144013269855141940) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243941) (lf 828750299010629664) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3473755) (lf 7010555471708161441828) (lf 11476770955)) (node (lf 837764100167843978) (lf 100066162016310) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 102262635151418) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 104466221916222) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 98966650789940) (lf 1153035865627951152) (lf 12013707411)) (node (lf 3959840803) (lf 837764094328520748) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092016033906830) (lf 119854821228628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 846764700271378444) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868939) (lf 1144013269854748677) (lf 120409073868939) (lf 120409073868939)) (node (lf 3825655849) (lf 119852807913518) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 140754333827084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358756543) (lf 1153029266276384782) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 1153011675298037792) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 139646433263623) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042086981) (lf 918834387595395126) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541313192) (lf 103365099675684) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13758472331) (lf 3424615) (lf 846773498109362214) (lf 13758472331)) (node (lf 130304007577741) (lf 113260301844558) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386380) (lf 112156897607756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992432) (lf 17181409403) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 837764097616855084) (lf 7674728341350577111096) (lf 1237015)) (node (lf 11363716797751741530132) (lf 1144008871808499756) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 132505178579145) (lf 119854821228630) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800679) (lf 999902480765272076) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832377997) (lf 981886982274367546) (lf 14832377997) (lf 14832377997)) (node (lf 11585104751532957909034) (lf 1144034160575987758) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604047) (lf 1022399588717477908) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3408193) (lf 8191183119025716002848) (lf 1368199)) (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1135007169977696310) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3482023) (lf 990896382766727206) (lf 1140973581)) (node (lf 34637770743823) (lf 139648580960342) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 9371981929517390020684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419117745) (lf 1022439174492110918) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 204823) (lf 113258623778862) (lf 140750777450566) (lf 204823)) (node (lf 9002839869819446395028) (lf 9372026947921477763116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119860928987282) (lf 1080983765390327898) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007707) (lf 6125039686479826386958) (lf 1007707) (lf 1007707))) (node (node (lf 88521357582479) (lf 113258623844430) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 8043600170231632674868) (lf 139100906021045) (lf 139100906021045)) (node (lf 663585) (lf 1022401787874983958) (lf 663585) (lf 663585)) (node (lf 3293453) (lf 1153035863748902932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384581) (lf 3440973) (lf 8191246169420499304480) (lf 1384581)) (node (lf 12416589993) (lf 10603888686) (lf 12416589993) (lf 12416589993)) (node (lf 860233) (lf 918836586618650682) (lf 860233) (lf 860233)) (node (lf 8389501029) (lf 124809335144496) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3416479) (lf 120958896963632) (lf 14026940557)) (node (lf 7583703057) (lf 94563771727916) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 9371927887421373104206) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 6789041407241773760524) (lf 679987) (lf 679987))) (node (node (lf 1270064574753816586) (lf 139646903238702) (lf 140752253911108) (lf 1270064574753816586)) (node (lf 105015777091735) (lf 102260219002926) (lf 105015777091735) (lf 105015777091735)) (node (lf 991317) (lf 16845865059) (lf 991317) (lf 991317)) (node (lf 139104127525053) (lf 990888684574605326) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7010483411371519295630) (lf 126450682986501) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576148527) (lf 98961818550324) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 1022407285701640218) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 7674638250666331865110) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 990893083426488346) (lf 1138821)) (node (lf 55528894341157) (lf 1080983766262743130) (lf 55528894341157) (lf 55528894341157)) (node (lf 175925618933792) (lf 1080962874669400116) (lf 175925618933792) (lf 175925618933792)) (node (lf 66528037642341) (lf 124807187529760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3408225) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 11068532859376786292772) (lf 100066162311222) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198019) (lf 8855419042361449857082) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 108864268427334) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 10603888645) (lf 1153043562209460272) (lf 14161207443)) (node (lf 12148170915) (lf 918828887621337132) (lf 12148170915) (lf 12148170915)) (node (lf 7583965263) (lf 131948912345172) (lf 7583965263) (lf 7583965263)) (node (lf 8389566565) (lf 7674584201973245181964) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894363) (lf 1035927978779656246) (lf 12684894363) (lf 12684894363)) (node (lf 94300641405253634983526424) (lf 138546787287086) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 1022418280012775438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 1153035863346249742) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 303109) (lf 3522871) (lf 6789194540624220913696) (lf 303109)) (node (lf 88858040197222780681601030) (lf 126451891093509) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904068) (lf 100061330178102) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893027) (lf 936838889090973732) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3211625) (lf 1153018272770555942) (lf 1171471)) (node (lf 8707655931444491223180) (lf 119857371365460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301387) (lf 1144026463994544204) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419363561) (lf 1022431477373730878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256777044238889312262) (lf 94566926286892) (lf 990906279579484216) (lf 10256777044238889312262)) (node (lf 101716973740181) (lf 1080958476085805100) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855378520966094717072) (lf 138546787418198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986798647) (lf 990899679556829196) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832607381) (lf 102263507845178) (lf 14832607381) (lf 14832607381)) (node (lf 105016045559979) (lf 139646433263662) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418639) (lf 1022418280415428628) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 1153012774004375572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3178821) (lf 936852087324147744) (lf 335889)) (node (lf 3825541157) (lf 139646433427463) (lf 3825541157) (lf 3825541157)) (node (lf 1035941177416278150) (lf 1144014369366769718) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958115) (lf 1022439172344627238) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3424627) (lf 999920074696146982) (lf 2214731789)) (node (lf 1450033) (lf 1135026963469008986) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 113255469711438) (lf 1695823) (lf 1695823)) (node (lf 9445818464107209818288) (lf 1022439175163199568) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825475609) (lf 5771739141) (lf 140751448539216) (lf 3825475609)) (node (lf 34638441930791) (lf 927840484519739438) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308434414017740820) (lf 131949449314404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 7674566188674247294990) (lf 2056411) (lf 2056411))) (node (node (lf 122606352326799) (lf 1080977169327194190) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685058221) (lf 837768492375031860) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 1022413882503069718) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646737) (lf 3457359) (lf 8191291205416773091360) (lf 1646737)) (node (lf 1400875) (lf 10604183598) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 927843785873408058) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 140749300523056) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 7674701315354766327856) (lf 7674638256168252850316)) (node (lf 97318323159184) (lf 1144008871808188460) (lf 97318323159184) (lf 97318323159184)) (node (lf 131406606508239) (lf 1080977168320561230) (lf 131406606508239) (lf 131406606508239)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 10671579275) (lf 837768495663366196) (lf 1153035867104346182) (lf 10671579275)) (node (lf 100617327796375) (lf 1144016568389681198) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900401952093700120) (lf 1022405085738827788) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 9445872513899808129212) (lf 7231952417295469838350) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140077751713934) (lf 8053751815) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 98964100251700) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798886) (lf 103364428587034) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244315) (lf 990893083158052886) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 1153025968546758682) (lf 1138823)) (node (lf 99517413499043) (lf 126452763508836) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 9372080995515052818484) (lf 13624713411) (lf 13624713411)) (node (lf 108807456308923179341512744) (lf 1022431475360464928) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3375461) (lf 140750106165284) (lf 1155085)) (node (lf 97318390292621) (lf 102265185566778) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 102262635266106) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 14765490275) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 119857371717722) (lf 891816092660973624) (lf 1220629)) (node (lf 12282388627) (lf 927836087010312236) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 1080990361923141716) (lf 5436448785) (lf 5436448785)) (node (lf 7852564533) (lf 1153018271025725452) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328853) (lf 1144014369836744758) (lf 14832328853) (lf 14832328853)) (node (lf 101717040857256) (lf 126450683002926) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980353229) (lf 1022424877082640398) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885296) (lf 1153049057485979662) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1351813) (lf 3359035) (lf 990888685782564896) (lf 1351813)) (node (lf 127005875314855) (lf 1135033558861054054) (lf 127005875314855) (lf 127005875314855)) (node (lf 112163609419908) (lf 1080963973643927606) (lf 112163609419908) (lf 112163609419908)) (node (lf 909411) (lf 1044959919126413348) (lf 909411) (lf 909411))) (node (node (lf 113810124972175) (lf 3359083) (lf 990893084231794726) (lf 113810124972175)) (node (lf 26941189349415) (lf 10604183636) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 9371927886321861476428) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191877809) (lf 1022425980218163268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 711652314142883974) (lf 1080958476085460999) (lf 140752253812792) (lf 711652314142883974)) (node (lf 101716973625493) (lf 8855419034664868462636) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 131949449314390) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1153043559793541132) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282853200020) (lf 927853682350473292) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911211163) (lf 131949449314350) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699514015) (lf 1022425976996937748) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227913) (lf 7231952420594004721684) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3293509) (lf 140750106132512) (lf 598057)) (node (lf 7046897705) (lf 94568603566124) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 9298239977124063477814) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 103365904982064) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3375481) (lf 7010591507102250238000) (lf 5436088337)) (node (lf 3288719401) (lf 10604183652) (lf 3288719401) (lf 3288719401)) (node (lf 52232238784527) (lf 113257751412814) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 127558584336488) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 8926298158) (lf 140753059151976) (lf 10805780631)) (node (lf 65424633159703) (lf 1144013269854748718) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 9372026979807314968678) (lf 5839052823) (lf 5839052823)) (node (lf 208915598884980) (lf 7674584203072756809742) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 122606218076311) (lf 1144027563976278094) (lf 122606218076311) (lf 122606218076311)) (node (lf 1135011022429913260) (lf 918833285802065972) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022424877619511318) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 846764700942467094) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7379454317793767374980) (lf 3424597) (lf 140752253616160) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 98966650388532) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1080966172667183162) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1022421581366280248) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 3441023) (lf 990899681972748336) (lf 3422724115)) (node (lf 131953274978448) (lf 8043591158634331406380) (lf 131953274978448) (lf 131953274978448)) (node (lf 113813078204559) (lf 6711590996) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 1153002877862707212) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 98964972683316) (lf 140752254009424) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 113255469662254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 124807187365900) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529086) (lf 8560117990604973473806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829785) (lf 119855693643862) (lf 10805829785) (lf 10805829785)) (node (lf 105015844192414) (lf 1135006070466068532) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805324288167) (lf 124809334964250) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227941) (lf 140750106050582) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p34321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac3ae92f99146239447852f782c201fa3f3c8e70fcd4b9e0b392e691ab23bc46a86f0a5eb15543e0c7c100c11f7647487dca5e7018405192f18f921ef2977c0fb026533ae2d285a70b5233aa677cce31a6216ac6774ce38b5a16bc67152ed88aa143a419c8e510654bae38f92e991ca235e46b86f0905323bc41447d391ce1f4a3e4c8e90f914b9e078807ea5cb03cc03f52e380c2086c970c7fd0f791f063e08123118a1f8296fc2f500fd4b7613782f68fff23743ff52db945a28c403f52d98eaa4b5e3ac8402a33f467c20752d584f60eca3add1a30e3218ec3ad52d3884a114295ec7570b26164432c92bca5a34abc2ca86650a9a152c1448285005d4b3e079820300f614ea966c179235f0f448d752cb86460c8492952c99092215444952c78eaa1cec3518794a4731d441f8889a917f03c4101464d8c9a1ab491c88be90f3227443c52c590aa2122961c8351163233c45852238ea20fc491152c185b60b5247cc8f9107e1dfe3a6877f0dd20eba95fd1cb11d54af637e879aa5771d441f19222a57315142d2857ca56f03d429e807d06014ad69238664a56723bc44b52298bae48a2958c72f0d221df2957c65d0e0a16522fac4450be94ab630786aea31b4634955c26f074d4aa616d8412a54f123c26552a588f201fa951c759232e0f1c8cc83210646495a950c67b0f4d1fce47387f2a417482c03051978eb2198c145828d232d4a7e300862e8f731ee4408529d8cfa1b4294dc68b0ef9230e461864ca5331a7c3c952558eb21c24190832324aa165a94bc7590b221c241e447b38f6623b294ac5150d614a4e0bc9280a51f1a149475291850e0f44947c0b30571222647d88888f071d343c1528d8eb20a340c783c6a5171a5c3c151c38eb2470a944c69f0f314a1e47688ef109d226e39987808f6b1ed444d52858226051293fd27f17f94a0e2cf84d0a5031d6418d83f70785499633b92650ef949fe2b18bf6a4fb1d641fd879aa4f702fc17b42fd84e20bda17cc2fd00ea0be293cc0b70a1549de44487b9118e1ac293ac6990e9a1ccc1fa877ea4e71a8433252718936125c017526fa45e49b63a6872f0d221dfa2fcc5d70bf149ae2479236a4d31c645fb52678cea1d9638c8764a4cb48bc3b052638f3a1e52435c4af243621ac37592618f7222fc32648c18c9a0b4c46088ef1039497e32688eb11f622fa92ec67f20d2090a92dc5dd0bc2090a448c7b5112149662da84870d2e1d3436e86e10efa14e42be488b91de222a92bc49f24ab12740175253892a124401745398a72222a928c70b249f026c213811b005d49361e986830569492e17486aea493183c2fb52478bbe178401745b78e6216dc3be524591e621c64678870a487061c0c4802ea4831abc91fc8ed11de23223d6c7ad0fa602ea91ed19d118d48ee40d923991f6231a91bc68523e148d634592338e9a1dfa918c2e90d6148be90788f8903f207c457c8e5115d48b613f82d2a45709e416e82d287430e843265229888a17e2913c0ed05fd489605982baa4470c341d752218c7a192c35882c309d1487e334921d8e961d6a3bec74d0ef9486e2be84af242f485c444521991f2485e47d886aa42b145c358521384fe0b8c16952119112483e47d88ea9043233c410520d821604b2120c04f0481482e46287c0a4130c7c38581170701481e20e84528bfb013c2fe8242a40b00fc1308207044d0d4e01c81550aaa049a1a4c3490df20d4a901c04f04c609020b9c371074905c60b9800b02e1043e088810f0e15014e02b8053010a028a900c315078147fe8ff903704be410a8ffc25b04ba41428fec46108d641b28fdc03d02ca01fa8f4c60108ea47a2301c5dd0c0619928fcc207044947de0278285048541c68f886650eae0642834c26304c20ad2833d06720e21174834506788c611a483344fd89fa108c22851f5841a0a3a8f9c47108e6132a8f8c759050e19928f7c00f0002155421851e9809e47a28f6c04f04ca01fa8f5c4930cc947a6122802d08a9479e23984f10a754796028847500fd478e2ee87550e761c2a8f0c1a7035a0d428efc6cb074a01ec31851dd88f61b2431847fd91d21ff28ecc26123b1476e0b38202a3b3013c1038244a3af013c131824690c7239c43147638f7223ac3b151d5850e0aec0d183c6a3a711ec03f51d1a39a1d8c8e7c8eb0f7220fc46983af0c921bc28e6c6370c7a1bc41d788d711ca210a8e5c8fb107d47263a6830d0e660ed48db877e8a731ecc47e45338a6601dc29c51c78a2612042575195a32a165a8d9c5d50e3e19cc8d951c5862a0d428e1c3c3078a1be432a8778a3831fac46e87d6a37f0b5c14b51bd8e9a1a5c243877d0dce15f2429c7530d02124c3bc86f70b291ede3db8852a3771d8431e83aea3731c6c33b875ca36f23f4420c8ef108146d618383aea367085c2f751b18e9a222444587b90f6623ac47e875b0c6a1df28d7c287078946b618d8404a3571d343c088fd0f66222c241867923521bac2be51a98e9a1a6413c877f234f193447e83a191de23021cfc3a100f20e7a8d2c70f0cea1d728d1c74f0a8615f28d0c2db0d320fb4207877f233f21348cec8fb11f1466e33b8760a333165438483c6a32f16548cac54b0a9a00ba8c9c42308b1464639e879aa31f16ac240844509c946360398079060118ae13f827b15e518a6314807d0c55) (ReplayFast.packedGroup 6 0x1d5c96851d58d3648828e6c74f243547263a59264a37b1d648ea51bb8e9647428dac74b237546860259358a337007c976475b8e961d6a8ccc04f24b946563ab91948c7318e48e6518f8e9a46822fac7350be923ee13791de91f31d648cc48ef8b6a46f2474c3f12391239e349918e91cb1d5447c48e38ea246d246ec04525dd236e13792e691b31d4496a48d38e9e4ae2467c74b23352336347922a918b1a1491248b98eaa498a44dc74d113522ae23391ee87671d441d945e98baa17a2090c0350241086e01b821a843b00dc10e4219806e0862219c039086510c601c8430886b00e421a40a78066029a054c0330151028e01980a2814b00cc05240ab806602aa09ac045026904ce0228132826f011409b4131808a04c2092c035024902e602180b88177010c05d40bd808602f211cc047047108ee023823a846f011c11b423d808e08f2093c035024d10de01c8436824700d4091444980921122225c0490895111e0248446889b012422647818e9a1e022fbc5d70bed204e477881290db23bc43648a191de22823e1c8fb0f85227647d88aa802b231400a485d918a2172405c8c51015200646288008f9b23143e64823918a208a3ecc8c50fb12196462886490b7237445c485591ba216a404c8dd10111fae46e87ea8fbf23743ef482f90aa20ba40cc855103121ce44e88729187233c46148bd919e2332451c8e511c520ae472882a90ff239443f486191ca228a425c84b10c122ee42588bc90f7212c43d4869909621a244ac8951175209644a8824901b22544064803912a200a3d7c8e90f5d216647488588feb23a43fa47ab91ce1eaa402c8e710091bc646d86f08f8b236437847c391a61bc2030c7c500c11ef63e180608f771ef403047b18f76018200ac7b100291ebe3d78014a6bf24143c252498d12175c924528b8e9a4a2a1d7c751075d0ed63a883b487631d441d847618e961d828d2c74b23491e163a687848b031d3c2c0457d8e9e15f22bfc74f0afd160e3a785828bd717542f545ed8baa17b22f7c5d50bdd4cfe028933ea1771d5485d50498bba4122998c52726614c6633e9318a5231a1494852d380a24b4a8d7c759235d4b363ac92cca5131d5494452998eaa4a622fec2630bf94d761308240a41b00f4906520780a2481a926c28724994a1602692848b6f1a5c2db52018eb2480227ec05109f947e613091f8a3d3099c8f451dd84e64772121c04f0485091602782448493013c124445580a2115222cc05108b1114e028845288a30144228445780a2115a8c9c05123251e5e3aa87968f2b1d543ca47998eaa1e623c9c7550f251e6e3aa879aa3231d548c84247809e091a112c03f0449164e3ab85928b231d5c2c843c98eb20f222cbc7570b2d163e3ab858e8b2b1d5c2ca48538b32214a3bac7530ee908462f082108853177c21440c78096031a065c04b0195182e2ee860a827f013409f4141809a05020a2c04d0289050e02681428193012c06440c38096030a062c04b018902d601d80b4825b00f4096413d809a04f2304c5dd0c11181e2ee8606844700fc111422b807e08aa113c03f044d08a601f82288873010421c443d808210f221dc041087510fe020843e87831d641e043c38eb20f0a1e2c75907890f1e3ac83c6a3731d2c8dc47798ea61de23bbc7530eed1dce3a987728ee31d4c3b84021807e0082957c757255d496e027925a8f571eac00a535b81ba038482553598186025404b8664a6af018409087dd0f794d56309839122854d4e88c874721cd4d465e182e31acd4d3e22a85df084a1c2a9a6c70b023a02729a5d05f0b9e455a04ec65f0cba0274923534986fe07ac1c15347a0be449c20690f4a68b00ac01184a0a687109c25080230a9d4d060e281bf011a02d299fc4eb0846114a99ec673042e0a5a99dc4810a2613a299cd141081a420299bcf8b058e434299ac5af0b5a33a2976c02709364bb2999c49b01820272998c6a1091e142a010c0670042089a997c04d009e0e1a98cc6a10a4e1b5a424c84910aa4c623b1c74b0ec54cae2eb86950e6e4caa996c717256709fc41fc3f3107d23b695988eca65708d42fb483f8d321d763a5875c8f731ee441f53298e2e19bc90e4817919e205a993d09f1f8e0c9c8935085906623c2459c487234520de1f483050716175434a8737046a42141b0860d106e17dc42a88b2a64b09fc95d475f8e961d7a8dac27f2369483e14e866491f30fe485d475d8eba483c47c4877919e21da991c3ed07ce252a990c5b30ef91d8e3b1883ea63f23dc3db840ea4df1d2c937875ca627085c989531d860e0cb298dc1b109a54c66482926ca6234b0c9884f4d807600fc7a65317807a00fc18a83cd06a1229619688a5119e20b298ac27b25754c4e38f85d50ce60b6c13c85eb052e205645188e510294c46182838b06c14c3e32d86d6a61b208442248d791ca14fc46b481b91f6206a985c2171c614c261268e58a5e34bc4030530780c24bc40554f4d850e4bfa784c06b00de0bda775cf09007600fc77580d71e993c2601d803f1e1142ee34f87949e1303440678f08a10b00fc02090852186179485d50498d3a1822815c03f008240ac82885e520914c168e5884ca607485c256530186360dfa97fc3d105754bf646788a48f5b010c3d647bf91ba1efc03052e180c24b8410c52fb8e2e19bc2ea834f0426)) (q (ReplayFast.packedGroup 6 0x311e102823b0be218ba3b3c04125490eee04580b482e74b5c3508527091e05cc33e850524061b541398475077618ba227c8a30e910eee3508527091e05cc285867d23e6199404a850524061b5423a82730c1a0144a15844f25da038c8f291fb018610ec265859b0776025407180c304ee1d9c62385691a6f158c68c4c47871234d464494331a721e741fe8d37188e1c3c39692bb27661d22a19c3e107121deca1984010e261c541cd8bee8ecf1d9c3bd944aa8671c9c3a488df233a1e049198699286316a45cd4b338e3a1c7c3888bf68ecf027c13b83e107122ccc05985690ac62e54a198b2c87770fdc8f883fb076e0a2c1dd839f0ece50f2599c09f04ee0f841c494311a861e746a080b3166550c604f827707c20e24a25879d016650c4588943316e150c6a18943b8ade341aa1ac635246550ce339943296672e8c59c8b3328670b6c14c941da83a103aa18c70f0ad22ccc90e88f111d6228c8e5874925b31ba41d752038d42149c24781730a1614148f9867d0d9609bc073942d25ae1994a1a8285099e4b64a1d92030f121824a2052d98d42149c24785052862489296bc7530eaa1e8a0b9d1f30cfa149c35092d70daa05cc0f692d882e7149c350848f0a12149c350867d25ae1b54137878f23e6123c0b9943128660e92a18c37106da41220b9c26f0f1e123c3d187530cca05cc03b847105ee0a7c2674173891e1e3c3d1826f286205cca19c07328754b5e24785270d4209cc96b850908ea18bc293848f0d424b5c28484750f1e19f4227944b2865515e0818130a8a3059419e83a6a85f021c05d53e58fd604c296bc78f0d4214040f692d727ca182c39f8404a7cb0db420252d783da1e3c8f9867d091e1a8496b51f3891e19f429386a10bba47cc139862f08ea142428281ed28a147ce2ee85270cfa123c35086d504de4f948f9942d03da1414912942ea8a71a6413f875ca3e71a84293867d0bba123c284850b28521e3ca2591f2a89f11ac76c53e5a7ca1bd42ee848f28a6142c3c787a30e0e513c02886fb0e024d3aa27c48f289e47caa2ac16506a1514e2ee848f01ce030c912808b099d4f96137848f0a121414073942d0f1e100c9c093e4a8a31e3c139862f08f2132c3d1944f8b32171296bd2d704e607b43328095018601dc31752d981ce4b648d0544d86de050a312c7bd112a1892a25c59f0f451d9e3b387a2a86b09bca1a544986de05841d25447a07e173c884543186e250c20b9c3a502e650c61b39430a88b4894267544384fe0b52a20c26f091e1d543c7850b285a4894267829f01161994061942907fa50fe03d83a4a44b11c4912543d844a0d42a1dc40123e20bdaa1cc2050431373e05d80871b9d50de1538224a86b0a7ca1654338876132aa18c75300a24d3c9128767099550be05984cea85b039c17b4b338cde19dc599542b808200ec26754298bbe1152a13c6f9078d50960af8142a847039406454218242507e3ee87e8a83b204c427541b84b2482aa0cc70f0ebd505e38c9370a7d719c49f554158f9a1f82a09c3070761504603982fea81f10942a7540d890612c2443d20b110d502e3938780910f221c2bb5409a80e340c2b78d3ea80f15a42b18d24a80b1a0c1e98772a80719d43b05401822604fa9ffc6e70c8615f29fec30506c54fee14383d107814fe639e83f90f294fde32d83c8a7eb085c38f85eaa7e71ba43c253f18e321d7a9f7c7230ee54fb618e82428aff150c2bf53eb885e17ba9f4c3cd24014f9e1e693d4a7cb0f44143868523e21c1c1e353e3a4e219929f0d21d245e1e029efc6470af94f76306932aa7b7022c01753d982ba04f29ebc737046a4cac961d2c306c14f5618a83c2a4bb1a6c92e43c5851a0f129e9c60d0c1105160a29285022a0f0a9e8c7bf0fad4f3e33182b8a79b20bc37852b5891e170a0c7c265048d06360c7818d077e4ad2928c78d0f1249448f853cb85b6103a9e4c16707494f1e039853ca78b0c541a6537987a24de29e1c15f02794f063ee87baa77f1c649b2921123454ef61e78778a777061495153b989264e729dbc185275d4ed634183dd0ef14ece4518842a7630a1c1e053af8926166c2ca53ad862a1c2a9d5c393065d4ea63d9921ca74f167c3bc51c387aa470a9d2c09501954e8e1439200a743087c15a53978a864e5a9cfc73b0d461e4a9cec685016613428d8d1b10afa18ec321939ba43a48bc3be53998e424ba29cbc7190eb646c42be88fd0c861df29cac60d0882181a9c9d22f24394e4620e8450a71f1a8c39d860b0c0e099c319538d84ce09029c5c16507394e26445857ca70f10c44258060a70b227446f538391aa23f23e2c8910f894e0604980c2a6ff1ecc470537d82c204f29bdc7110c221d229bcc287078d4dde1398630a6eb0f341e3537384a61efa95cc67125714dc633b921c8eb7222c3d9875aa6df1ebc3ea536d81f604d49b5c7e70f614da604980c4a6cf194c3b848d38906234a9b2c67524394d8e908875e91cf144c47352fb8cea4bec908921ca6c303a406453598b3e1a043bb53078d02167c3b852fb8a8a4bbe241857ca5db10ec26752e784d208aa96ac4870af94b46089813ca57310bc2f4526584e218c2931c6a70f25497613c88c28a0f1964283522b8e8e4502912c41d08a94886448857ca347120c8d1486b8e9e21aa90dc033260d47be3a592faa3bf) (q (ReplayFast.packedGroup 6 0x45dc8bdc5cb20f545de79c87aca2e301dc03e82ff0f593ce607a853c8a4302a435485210b963ce2805c4c50a793ce68228f391f57172483d4f399c4e3396076875505f20bfca45829f00fa1a9c25c853c8a4302a49cf86a919ca03340fe8521208a3c5483d80cf1eb60bfca45827104c609bc27a9083206a414c805907299cb02a43548ce51e72172c78a8fab1eb5435603c94109f6f04c400882369f57020c05d87d50f92029c7a0c29105f13ce605487550d520be479c8f151b1a17347988f3b055a0a74a4584ef0d4e199279cc0e70d520bfc137826304d209c412582f9052202a405587cb0b96420c817903520a61ffc40482052925339605487ad8b964112211c74701d7157456540a9a2e202a49cf86a9084601dc03a80cd01e203ac072863119ca3d0417182ed05d21aaca508f3b1f2e00cc041854b22764f2439e87930c9e196ca4a454b808611bc3a3815b17461ec42d587ac884745c4054939f0d523ce42118fb71f56152c17f926504de098c7a085c922ee44ec86a900b8ab61d1c2f98d3a9f6f46143548203036201e431882ff1e823394355915688474e7c22b84550d4e009c21187990a1607540614f39815245c48c28fb70d5201ec03e820305fe06c40cc854b0d4e498c3cc86f30dfa0754a1e850b0b42194c3b9454b815233941719171230a06640d881af1702152c2cb86530cc60ae479c4fab8d4e3eac2864fb781524e7c3548f390522402c1718ce501e20bfc03c824b04de09c4131820322f609a48a0918b21b63edc8c190a90e8e056c02385170a42081430a8cf4a2f7339407886a905fe098c138807d0d0a0a44251939f230a4ee40d5829f051245ec22b8f41018e17247e7815526a94ee6672918501e20bfc0d882691189402e79c868501524e7c80580b322e245ec5c053559e7645dc86a8f9708de033c024923784a6486a8c2c5c922fd45ee353848f288a14128b8d189036245725bec56316f9402e05490078b364ee22a5d39f0dfa152c3cb845903aa074480585c9200e45dc7cb855d09c62dfa805d18322f6402c28b855f16fd3ede353848f0a163eae0ea87989e8317248c24f3981521aa417c94a319cb445c2e4910e81534e7c67286a724c61e6437e86fb0e7a02a22b5c56b0ade15a4591456b965a158c59c40a98d5202a417182ed05de0ba407986a90ad614f403d807d08f60e9479c456b8d5218a425180f31f5601e410181cb287a15ac5cf8ba312b62bbc2b985750c2602cc90d8f408ad7128c2b4856b0ace25a45798bad243602cc2d28f3e9f574f2479cceff0ad2158c5ca4eff96ce2e7c9aa8ba2815303cc77f80a90a793bfe03d807d08f611cc1d2824705fe44648839353216e445c2f9855b1a7502a626b80f309461494247949f05f20bfc8eb9265052248dc34280b3049609bc1ff81cb03aa0744287922508aa134c20c81ab01523e3c89a91711e72010c067815b08de486a054c0a90ac615bc2aa8c4d174634ec11a8fb68153119c218885710aa212c3e987cb0fca02a47a28fab1dfe033ca1740a982aa048c00580fb01523c0aa4fc4a3222612f4880949f294a119c21894a72953212c3f254a7a22606ac0cc8fbb20260554a3b54a58aaa444c0d58fbaa93f106420d8455220d339607986a90a6614ec23b8ce50f324c6ca45949f21ea528e17182e929432bcc915c56915dd339607986a90a7601ec239847b259e3c1c299939f039607540e883fd2916091c67282e329421e4c37e93af074a2e048c5900b22f648ac2af8ba29703528c2d285ab1701528e5cd85a716fd339688c91071ee6445c85b85f30ab6138c67254a18d5214cc079853b08ee4c6ca45949f0cb2528c262859322ba52841749112a9474c6ca4f86590c9e134c2cd915d29420ba4a4854a195de1694578531b8cb2193c0d6931aa93f196432d864f01664c6c15c549d9f9e526e07e9460a92b526ca4a82b8a93706c48bf5499a396525e42684108c2b00dc30a860f25c53c1e03e80750a75258e9cf86a901de258ca4b8083010e3cc478381a51e79258e07780e900ee128c3548ef501563e6c3e584bd10aa3e3c3188f9f08d2486c00489630c1e10caa4bc0ef00ee128c02180b90fae1f543e480ab1e7a12f479c80390f7e11a43188f40a92b06bc8bf549384360864307838b0475524688981b121e949063349240a91f1734887548d88c61efaa45c0f50a76522603e82fea90f19a4a42c71b2439520e32986630569520634184c78e461de225cc4b9098e19921c2c257006e01140a6920a86fb0e1437f837ca8ff055407d855f026951f640282388777038c1dd411982321c2aa3dc0e909ea031a3f1c0fb0245017e105822680bb017402c805f0432200c3f187cf28f3048400580a286eb0dd41b5870aa8ef03f4091547589e21142a39c7e928e31f74091546f81f6048c3ed87e711b951b610e946b847620143fd54638106518aa34c7c90fa9519e0398534a83f0484a0f8132a8c702eca3187d4a8cb040c0b781330fd61fdaa31c7c90149518604280a302de1fcc3e3545f8116038c062477fa33a472c3bf545d8e0e1bec1c1545b8ea25164461884512021dfaa2cc6e50dda512e9199441a36e0ebaa1ec4990b76165aa19c269044d4906920921ca8570d44976c26b04494b5e182838b06594a960ec920381e2476a8f9c14b285e040c3eb87eb0265) (ReplayFast.packedGroup 6 0xeba988c73707d24cac11a9310aa133b6c2e78e26aa0f12f4a82c4770871540e17982730da554061ad8dd0a9ff38fc6e483271d1553f623b80ef098214f2a7dce2d0bca3a02a7cce211d0e1034737500b81de402aa7bc0ef0a6953d61358226a53f1c7c2f2832ca413384470483271b613e7e7138e8d081a39d27cececf0abe379a7c9c26304853e3e3ce92989ec311ec3668dad81ea14ea643c18302fe00ba513c6a70b7e46424b4c68b0e4e48ca302c5ad190d0d1e0228f49008e3d9c0248f930c0a25a41b98f811f3a289c23a84711f3e0d1c7c74a27808e3d9c0248f9313d63e3c6d68f9f068f1d1c51389f71ec215541a38f449f3b48347a280471ece25a41b98f8100923e4c90485551f1e11c47ce5209808e3d9c4be8327240a3d827cec04913d63e4a6d6c267253d289e3a385e5144d27ae20e843a92d3011c7b380491f2647a47cf896900f601f423881411f1e042c7a2855513ee1d1c1d28f8092d301247c980471ece47a47cf8969028205847c0874713ee158c50549698c0a00ac0858f4512d210ec7c7855513ee27ac3a385e51f020d047b04969808e3d9c6148f810e8e27dc2aa843b1f1d18167ce8f5b02be011c7b380491f2636b46d58969241218148395209808e3d9c0248f93241200ac014824500fa1152904c15f028125a67ce8f5b02be011c7b380491f2601346d68dab06f20dec1bb83731f1648243858f81084a153c09f840703a63dcc3cb826301e225a49a7845908e6126428594f38d420bfa4b4c0471ece01247c986011f3e1d1c52b83ed12d153c613282449f3b011c7b380491f2636b46d585cf0b963e5c7ce847309e251d422b802b005a1094302870b06ee050403c8240a41b05749064223840e088aa77c32105160f029c6c60b271a181aa08c6850575427638894109e5f3cbc84e829521e153b607680f5099d4a8e0c2859b254553ae0729380a9d31b1c35f8664a9cf013402581f6a9c7062c92a94e2a9cb53841e354e3831653841e452558e124952a70c66305160a348ca54df87f24642a6ec27302ce0e9aa6dc73324655366249858e845709ac11554d78cf60f3c9f751b18e6215148d853cd842e4f3236dc54529a51b6636d864f0db117d62eb85f4a9ab057c09f458d8e1216142c691970791534e90e921125a9534635385bf24f9492e9b8923f2495533e0148240a99b40f483084072095532e44e88eaa99323cc45e86aca4ab165c24f9254a6431cc499054c78b1a4a8aa62c48109c9530e9628905246553063ce8772a77319cc1c98217277152fe1f59232a97b09a417b54bb8632043c1a854b9a46619141d7455190564ba42a8832ea96f228c46554b585d20a5aa59c393263952c618d83c0a49719b492553cda5ae0c149e654afa5fa223aa56c873114d52ae136822aa8b71a2c1f3945aa9534b5447ac89111ea1d82a53c39107c64c54982d305081d52963aa873d29430c4c385549f8d1619ac28e86aca92b09ec1d75493840e0902a3ec6ff0695462e8c5890091432284464444f889e23faa22c617277317ac9dc8748a823185c2f453b9914223829aac0f304054ce618c8129069948f615e82b9043e0a24017518b917a1aba8c2d23d0ef9460e0bc9378a2e304fc1fe8140a15314cc29e80e90a1d420e1688236a0e7050408ac117022a1c2a817c1cf01853d064b587b089ab193c32c84ce899b135432984cc9dff0c8414583c699cb117420d8123295210c2614c16104ca29b61b983a292d71f9c09849638066036c3d844bf897e10e2412c6550cc613423fdc8ab014918c619f812c8c2b21a43f8454b8aaa106c218450d823e0c9c2aa834f17e5141e283850c8a431a8c3cd44c38f7a09d641282f0817b0fb41f283e9185102a605480bd210209d403d807d0986445c17182e92672102c8b4915d074e0e941fe83d714bd130e13a807d00ee1aa417f4275815202f484082750543173c8c14275815202f484081fd03f64e7c3548275222e3ce407a9265094614ec8c592630e7a475c86d846f1e82094c0238ee50d52486c6728f3e84eb02a405e908103fa07ec17182ed05d24ce4354939f26ee462c8ae89630e7a063c1cf90db064a0cec02390a9040a086430a947d0ff5091e218884b0fa102f605485cb1f5614841718a6d0b9645c4054939f0eaa3bfc353879905c63bfc35482ed05de152c29e848f0946135c71382e920fe131426184bd1e2a1994835803308ce09d41238631206a52840a3804723e21ec43dd83ff0fa61f2405e80a71eb602140f0901084eb1aa4314906b05d20b8c16b908329420a14124827520a60e7c13582bd205e0cf42f28fb30aaa2e4213ac2d7071209d4150905e8c6318c41d2908322ee1d1c4b5896700fd152e03a80e901de46143188f5b1e2a420c04180330a953bfe35484570a763c1c0398631074a41cc77f4a6d8e7a498c3cb83fd14d9461603a8073074a45da4b1c6a924c614ec78389630a6545c605491710b963eaa536ca6d0b5629c28bbc5cb20a545c68b8847308f6148417180a922ee172c839c55b20e545ee03e943ea2ef4e7c5bf917724c545c623d807d00f61484171939f0b5629c48bb879707fa45c28bbc07d00f61cf48b8c3a51dfd148605486a922e2148426b939f0d52115c8bb853b01ea03a488384e31ee545de2908517015245ea290c0a90d521484251851d22e2)))) (q (q (ReplayFast.packedGroup 6 0x573e1028236ab3f021cacf55cd810a00cc06f814b008a1ec43dd85cd0fce1fcc3e48131026605bc0b69569014a151498a92c925dd54460f49510ab8311ccae055cb8a02075ca2f55c990d20182ae3c4a3014957163548532ab871f2c05284a308710af604280db25e256e2159c2b30caa0af2216c08300b21f243ee80a5085a048aae0c4f508a104d609a94718c2a112a8e0c73f0c5d22168e081308aef15dca388884ab7f1804122547588e651d2adec41d08e210e2addc4c10a6956e606d84a9014956de04280a4ab6b117c223547384e601fa4e3c14928e6271aad9c083019e02ea1b8c10b03ce04fa1b3c37106ce1c2aad8c6a70f3156be13983a6a91b0124a464341802e007c03f433586820cd438554798f9251e2ad6c41f087156ae024841b270d56a619a8226ab4f09cc3174343825a0cdc1a1870aab4b1a94304409182a251da047c08f01221992ad1c4790875568616880b884470984111559f89ba02ea3e0c0350f8156760f09380ab3713bc27d8664ab331a9c3cd559787ca238aacac3fd0481564e387921cab230f9c13d877ea9030f64a40558f884210f2281c5bb0b1d13fe27f85030cc950060ef9400ab1b157c099558b81fa0c9c0905589852a029aac3c80d047556160168029087601ec096558380ee01d421d9581805a089aabfc037029e0114237941aaafb045c09f557b849a081410e55798a024da2a37c14928dd55de33e84d2aaeb11c42809390a3a703d48e955738072119c9055571810e02e2ab7c55f1bd1557e2058e60a0d341a4121555b9cc2103473d55558b9e3612a9dc5cf1d6d4b8e2e58ee2a54b024c92351f381a247ca936c5cf1bf9332632f8cc8a46f0134027945ca333558c73d4cc98576559415c4a598d56387a1a9c1551b61008601083dd06a6385a20ac6131a290d4e01086830dea0f743bc859f0cbe55ac3b986fb0e0a1c1c2ee85e10ea606640d781ab05760ae413482d7016255940788325069a476c1c493c906aa090c17f85530f3a1b3c60583e128924a949a685df087a296466487e90fda1f741a984151b023b046cf8ec5010a036c26f87d901750d4e76383531b9133262ef843d233210546e48cc91bd146666de8ddf199303f40a4813094b3177c21e8e03082a37ea4f8c149138f03ec09844158bba271c48287b70829271e6648a59138e10bc4f84a598c2249b452c4cc9944249b45184c0b8df61c1c1c3932f027602722a9c6fb0e0e07540e7838680431a0c37a83dd0ef2167c2ef843d0b3a197c3b985dd0bc20a4401080b118160aec13495650aa6067c19f8ea91bf23a546bf8e7b007211a406b956902ae097c3e587bf008e090c72441fb83f61efa2a9c1f9037605a42ee80b10bbe10f42f082911d5236ec74a8d7f08d2054406b85530d9e3a7412184a9246e39222a9c5df087a3a5416b85dd1992154c8cc856f1a2946662ef843d1d2a3324309856f1a2d154e66485dd2a76354c6a38cc51aae154c34484830b0612a4255927699a322f44474cc98bba3324a9d842f19a2332e3078cca9993185c3088cc9085e347a605c5dd0d061bd41ee8773004202c43bc859f0bbe10f432f956b0e0e068c05681b5054e0d448cc92e31cf6558c7548e95181217947184c098bba3024606861318154b8e382870704de0e9c0328161023a491a8ccc6f507ba008415386830ef206d42ee87730162167c32f85e105221b3c8cc85df087a4b8aaa8d55b1d8e119476c5309aabe4c2471f52e3aaaa3aa47188dbb1d2a392474e955f2ab605442f28047040a037c97140b18d9618a2010c6830dea0f743bc859f0bbe10f432f956b0e0a1c1c2ee82b9056a068c05880ad036a55c4010951904da0c941a6862f00d201ec22d9247074a03e408e813b0186552c0ac8e611b76392406e824f2aa10086010956eaae3197cab587050e0e17742f086f5009e41a41229205248e0d341b9811caadf55542ee85e11d52398473d8df91b763a5412e80dd04d653d40a880fd08d20c9409087e12416011c0228e491bba4bd61b982448043555438385e10dea0e240ab834d044e0084902824b248e03e47548e611b763a5472480dd08d2011c97a556d81c6022c061556b807e00ec15d556981ae559e04280a2aacb1784a194c1781c2034c6d24c13982e304aab1cdbb064e38c2ab0c5cf1d3951561cf94550749557e12c82531c51557601c80371c65556e23684691d814b8610292e0aab355643dd5237808e48daa3cc7dd28f155663ee8126aaaf132421e5529aa523412aaac035007236f2aa9c0e705fd554601a9356aa9f0cfca7a554d8b9e3b62aa5c04700863652aa4c08b018d52dea5b86aeaa1b1aaca865547aa8e39c41278e58aa8f09741298e429c47551471185c91c3d55162e785cb1dad550e2e78dc2aa831b349bb4dbf9b7e157c6d7553f80ea01cc1d3553d80f601f41d3553b8bba3494a9ccd190c1e3482658ccb3196218446574c178c1e305aa9bc5dd04e618bc03d83a6a9eb1784a7a55358e8e3a1aa99d1cb104d54c67428e81095235eaa97c5e51c3554b60a58132aa5701240228de0aa531774680861119fd549e77395258e8e3a32a91c0bf0a1554863c787a6aa3f0e4c5f0551d9c42546e2e78ed4aa331784a8bc26d044d54562aa8ec8aa27155470d551189f2517aa87c5df087550a62ee9428aa1b0b1c261550b9082) (ReplayFast.packedGroup 6 0xbab70c43b09995b7e0b485929033185c40c48a98d0257f240cc66d0bd622a4430881911960a5c32286aeadbb205c14c509d8cda085c30b909d0bd61ba445256dba60a5252b6cc27725755a4630496910c155b5e39a92e8903f0b4c40f85f6a96f199c30b94b728655b5641088bd05a61abc11693d2ada709fc1719305075d084618b8210ada31a8c39d86088aa31c4c2a84211850a0842b67c6530cc60aeab66c2e9294d5b2e01f803b05655b263518608ad8f213c20756c5845a1822b61c48f09a15b060158190ad7f04640c851eb8cfa47aab5ec07900e60bdab5dc0ed01695ae633c88c2a7470f2c9d152958d1a4a529c2c391046a4e12b5bc07500e60e925e9cbd318360e2c6314bd387222f4aa70d4e124aa0f1ab5ac39321b95ace1e4865b0cc61e6c37e8596a88b1c7421796b30b07150c2c1509d8cce51122c1c4830b0522863338617213a228435756b3a95e17ba20fc41f08795ac613783a4ad4b1a3c35748299052213a5e0cbc12d4a2d3ab53d6a7183a0e2c63256af84ca090ab56c6590b2d227644e88c6ad5709c41804bc185d20b6c5e056a98c263552898cfc10aaa44c2b53c39307222f52213c4270a9d4a5e94b86630b255a961718af6ad4701dc06156a182f20f0aa58d4b10cb646429c2c7290d12184c2fb93850e915a7e3368298ad3b1d3c2a188d497a70e4c5e9569b874a0d3ab4cc1792d295a5ea70925507915a5618d83f707914e2639387311a094c8699085450b664e2447e5693a4c2231ab48c4750c6520d61b082d3104220d2a3ec6f328f94e8614293a0ad1f058409f518b85c6462aa72c18b29c95a36085813ead17185caf756898e6646748e592330c8a4aea0c6c4930cfa0632b43c7270e663102b42c66f0e2e17aa92bc4930b250c66384831924ae165aaf7c68f2bdd5a0e24980b32d031a14269564d8e5a5932b3fc03f00de00f403683a5069159f6a2a834aacab00b421296548423087c108567b82f259e618a9378acef1c242c7444f8c2e113c4b456758cf622e43798772ace709cc319518b8d16199c4b48617231559c616d8279267959be13f9329257e4aeab36c611265559ae90e88eb23960f9c39992bb0c8a597ab20c8eb0c8a5902b34c47508a14ab617192aca8671c7c30b962ca8231a14a0894330571599e0bd8596accb2fc42418bdcacc709e416e91b9267a598640c88f6acbf4e4c919565da90a4afc4715495860e525220ac617082958b61c6872d0e91311e1268c4690d70c6cb16418d8eb20632330c48310d5026e330809aa9b719a4a6d442d82a210b22bbc1550aed56ae22e95aa9073053441c434382ca0d0aa54c5a729514ee638f93b8a69f01449a751cd89064732911c733244557ce33495f2abdf19a4af755e38e4e578aae6c1032b9918162d48604a98f1614a6354598c7e5162b2bc30d2cad59563519654ac9319ecb24562588c25892972c04d25c9562e0a9958aab3f0354acf558981b25622ac6c14f2b19540e33f9502acb705440915463819e518a2a5c4610a954dee394937aac6f03b4b1b565984da58a225fc47b097d114e23a8452abfb0f6cafe5201879e4802ad4c26b2b510dc60ae8370ab7f11e421c557984ce56fa281c4990a0550e61269438a13b199c84e4cc98ca23322aa4c1e32af118c60b286308beb1a4c2fa543784d250daa26c161289923760a488dc91731a7c45c48e58e7a23921a3c043068d27ae23889eaa987038caa44a2787fa289a290c73b0a414e462389390a67f11cc99f535d840e4d72903c471240d47e601f91f8a4470fc4a619222acaf09ec1f883aeacab1cec9c6409b8232026c0c8565385c6592ab28c2e3263e521ab27c3f92961536e9c994daac170c64b0552cba4a64b2c0be83c6ac9b0e443a454b38e2a52cab25c3e5260a565ab24c3dd0f3a1ddab23c3dd0eed591696288f70ebd590e10081ff00fd59068e583aeac7f124c2cd8592a7df0f649f7563d8b0214e43c2563b8c6a18f4a2556398e7e182ab1bc269054e0c02b1ac2710c6558ce46a883106c158c61b98140ac5f11ac07087b0ac5b4de417b562b88e613c422b562988f218bab13c1db270158962ad84db088d588e03e807b048200a40a05621808a053c3df421b840a086aa79c07d00ee53ca9b4c0e909f2078c9b4561f84de43541d2561d82b61efab0dc03910aa1efc0048430ac33039c9c056178cb6198c28756158f92574ab09c2c72ae158462068ff2ac1f193c32d82b4abab03a406351d381de57522fdc27123a5026604d80990cc913ce079853c88a717ec2798452ac1b1304ade560b862e00bab04c0f505f5581e20e9506ac0b13e4b01c0e90a695806350848f0cfa1992a99c3072b2e54cc19752e582be4b929d6c759275957fe1c9932926fe4deaafec59f098d57ee9bc91f12bf306040be9246abef039c8d055f5890212b2af9c2e926e257c691f86b0abdf0b8c35755ed88e6114a442d42f02062212af5c7d30fce02ec0058130abd31a3c16a55e787ee4f9a900d2010e4619543bc55e591e64bf42f755e38e1e4e6aaf0c69d0c0d577e10b908cabbb16f43cb55db82de1fcc3ed49c781f6271a3f1c1490fc557660b0836f0279575e3e495b6abab130405a55a5a1e2172c81c496b80f201d41014839872e25ac41c411b88a2569422a411982360462ae9c083019e0292ae8c41b2b69)) (q (ReplayFast.packedGroup 6 0x19c4b16423384661eba474c72d0e2623a2b16c7510d3209fc46154ad8e2a58b2a19c72d06c20d8c118814f295923a618687510b52150cbe048d79a1650cc5f843b587e20c343a883b511d25ef4421863f11ad4d9e2d7928a8b6b4d9c2da976eac7b0ed4322864b2c794fbe34193eeafbf11bc3df57dd87220d8a911d2232eeb15bc396830d28962e5c3969774a7834f0409257758e1e5dd2b81c5a925dd488e9118715061a1cb4a25856f07b62d62b2bc72d07e20c343789459114620cca2583912d1259341b18361109a15a41298107081e1044a9680dd2e05488e1f8830d0e5a5164911838d0ad220ac196856f2cae0f742b55657842e33fa911c3db2fba595c96289052472488c2b785a917e15f761ed856f07ba2bea911c72d07e20c34378853f0ade0f6cb2b92c5120a48e42d1829124461264bc6522397ca2bec13d869724454d9e34b85b50f09164e2c885930dee4d9abbac30d07e25dd2bedc6530cb21b4a154c29b05521992bdfc6972f7d5f663298592892b02bc24a84d0afaf05740a053fd871a4ff2beac28705ed5f4eb1d965e8c6f150c31b476384fe1d8abe8d22f265150d633f86d28ec71d8c1d74637a86a18dc31f965ead93183411696c8ad8b1a8c39d96c4aecf166cbb3414583be05128fdc26f23f54e9e34093a6ab930fd4bb955b5ab9256d2bdec3f1061a163c2ca85a302d25ef43c057cf8de622e2be6c235108620cc1b0539589021ab49ca84e4af9705ecbca57c982c20502be3c47b0a69536e34594daaf8b05a49d757c384fe5ebabe0d23927be23fc31f92e8a82f09eca0b92bf075d5efe3a8827b2d731204b5c57bda36e0ed22fbc2350bed50d63a588d525d223f44789434af7716f4a7157b98d2e1df29efc74f0efa23fc9ef88fcaf6f17743148ee6902b205499e57b58f3a2392a25c3f30d3209fca2544c787b6131abd9d2e9111a15f244fd1cb113d5ec639183db0ee55ebe34d848124c15c062439700af5b1cf43ca87970d4e170abd5c65b057153662cd94d8abc71a64af157a98cfe0adaa1ad435243952e68ce91cb2971060e0c1849f0b2d5e9e33f82b88d2318449fa45f98d2217e241fc27b0cee20fa450c42b11415a0e2cd9682af4b48442bf57a38e7a5e02062c0e5018959260c29378ac271674b24431f81a6584a18ec31d063d5e8620f958f0b2d5e7e8af8747224d5e76331849d093e55ac017579b8b3a5202bccd59110215e5624c9794af2f19ec3ce8770af2b16ec2c9579387261c9c8c75791808200f489852d7852a4b5abc7c8412e260e82bc6c58f034a165abc0c7972f021e6abc5c7272efd5e2601f803d06a159ae33b966aaf0f1c8c2ce8774af0b4a1c9e557838b725662bc0c69f0f515a360ae968caeff0fb4bb952a187921bfc3cd48c18bae1a5411a88c08eeb1dd49508778aefb22448d1577b84de4f228b7cfd10aaa45ba8c1c6810b3e1de437c9182ae3f5c7c9bc57798b6a22ca9efd2e911164f7abbbc6a10a4e1b52378c74d0de15dd6b1d966aa5270f5494952318cda48c2baac75110825d529cbc5b3272d5dce34c92328e7f1cfc824563f830a58faa0ed67105b65072bb8c303075d5dbe29c92d48aa30f9c393874d07260c1c324855128b3210ca2c46f18c921bc497492c528b323fca5c46498c925162b22d64511c55db68a685551f8d5dae33b965eabcf05e4af3576988f2543a834c2bb040e41a2bb3c0b303815d9613182f6aec706149f357618b7a5d1aa44c07729115d7e2dc9262abbb1cf41fe95dcaebb1a042cf83d50eed5d6e0c29196aeb31cf43ca57578e7a0ff485d56b38b7a0fec0c596b2aeab5c4c46a5753830a0fe49f357518b7a5d3e0bd963eae9b19f429396c2ae97149c24784ceae93149c247939ca5970f5c18a82872bf6231410f92caae8f0ff48c8574588ee10faba1c1ef0f1e07c2a10c0fb029250829b5d36b02655d062df9598ae7f0f4c9d8573d85b6592a84ec39321395cee143964eae730c4c095839b06995cde3518606ad4b0b8cb52549987ca0e4ca4c9596a95b52b409957358b7e1482b98c2e32e615cce1c99652ae631a3c358572f87f65c6ab96c3fb25995cae2d388b2ae530accb93c1b5069149de171868f24ed5c9634794b6a0bb1d1c82e56dd8cee4dc416d82792dba23cab91c611199d4f2e1f493caae431bec18d83f72d2a06249978187248d5c7e0bc8404ae3b0584955571b82f24f9a8e8c74b07c60c3439c91d0ae33472cb8957178cba1c2a18cc31706315c56b05870aae27192437683aeae2312642c9570f8f561f1ab86cd4921c55c2e01d803d03794dd618a9374ae13062cb4a5707a57e4dc2b82c48111855c0e17888230fd95c0634d88c2addf50bc0ab96ee97570e2c1974b5d84260b5c13b82b494eb198c15b480b846e202c3f64a6594ea2992580cb5d05b62c0259fcb3f05b62eaa53ac2db14e95bfe06e84c2adfb19d4b74c483095d3526b7490f8919b2d046a4823511995bee0b49678adf3489428245f78d12184c39485f6adef0fe49d144b3807200cc2595063880e10348315421a84204c2b7ac0fd0241155e01a80390aad5bce30987290e915bc617c90eea9630fe4a5856ef88da4f42b76d6c505a55b5e2eb96d6add70f945e256e9881240fab73c3e504fe0ecab72c9eb099952b600a87eca81b52b4a0656e38bae1a4c461431f863e) (q (ReplayFast.packedGroup 6 0x28a462a8d191a361bdc6ae96f7193e2ed48e588891aba09fc1f296e72e2605a46ab8d4715be289cb958cf09aaf1d2c9d78cc50cea5ebc6788d0b8b72604a66cc8e115be238466c8c9f1452579c62a4cd991c20f9c68d8d1919b21a6413f877f2d9133664708bb4945323843798d1b1a32336468589ed11d6222447988bd1aae1a7c56f8a25145258f4a68927d1a8e33c42d188b29aaf355c3348bb52e62145cbc2ccf129a22b7a685c8e11a32346c6ae8d0b2d9323ac9f84d0b91c2467493a8bb499b3238464f89ed11d6472c9928bb493db238468c93f11a35238668d870d0de615bc5c889ed18761cb41c883e919b234746858c7d061a591ca19883111c234541b096c92c99342e2b7870d1a362e444f68c3b072259246858b26ac935e149b84d0b8ade336468e93a307f62ae266cc56f172227b461d83e91a361cb438686f90ef605ac34c8c7d2ed65c7c59349ed8ade336463e89ed1a3a5cbc55c49ed8ade2e441f6856f0e4e27b4685978b1a361c34bde49ed8ade336463e8b9113da27a455c963d1a3a0fb42b78b911a361c3437c87270d325dacb248b2699b35e2c2b78b911a361c3466c92b31a3933662b7978b1a361c34c0b8d0b1572289c66c921d11d622242d88cfeb02f605c0b4856f0dee2ae4c0cd7610b7a5ab2c0bc56f1a362e44bc59815adce4afcac9578b8ade346c5c8870d0dee5e2cbe2c8eb0ebd5e2e33b8b27233a5f1463e96f72f163472be2d1cb0cea32bc3348d170c6a18f41f296e70efe347434f97c51a16472c31e83af0dde222431d857d0b465d1c55c58138932165ac08c47504da18cac07c6690ec95a469ae82212d2117e602480470bf1603637c86f7079a06141e386630b2d602e2de927ca1b745040c790dab0135af445f4d1b8e46356c2b78d1aa643121c990553993d614225c5c68d0d1e2e2a68fcd171a4a184468f4415882a54e266eccdd19be185c66c55ef91e622f4af754afa34652bc9f558078d4e1412c02c4990b72163ab5fc0992d7d48fe91f9730a8e711eca39580387261c543a453218d2e4c82c00c2e907695ffe2d6848d8e624a6a245c48b091a5d9abd1c517246150f60bd943c99470ff4bd14c8b994615a464557fd8e4e1df2bfdc3050e422352bfcc5a90f061d6c47e54bf8e6652fabfbc6d50db219ec3d157f5841a0902970c24d25c13ede3f588091f6d5fce04180b8afe33eec2aa9100afdf41ac2aa8fb2afdb15bc5fc57cd881644b29e0c15501fa4f02be0c7e102495eee3d186d2a80b501437c971eaeeb123c29384caaeb7172489047c58e9e234c2a287c491f323e42ce975aaecf00543fc816cae3f5c7c9fd529d8a4e1a8494e45b18a8a16c496a574bad0a4be49945737a5e255a2b90c8bd10895c1e07d87c0adbf05ac2b796758ad23422b36c60d29595996b839314acaf120c461564790821ecc95d863d24391a463398690ac7b0fecbdd518387ba460a8f5c75723d5462e1f6918aa36316a48d853eb8e3a4faa2fcc72f0bf157f633e974aab53197cb9052b98e3a4ae29fac67327e92c963ce96748417082cad448f98b3a0f540c283c70df22c9447c4f41808e3d02286c3890a1949463ac9250abeb01d431948a58ce64fd410b88a4ab9305443e054cb8ce23442a19c30d2f9a4c927c7c6f31f1d507e3419646a8271cecb9b52958a4e141291cc51109a1488e10682489a2310bc28995f4964b194c3bc49e7917a279a58bd2bf2649279e34685170d5924c6043946491d34ca4a65966c91af05243dac0fb283d147e13f83ae876b19ac94a436382f65d9a0b5c3b506c605ac91c872d2b9223a42d68b9a876b0d8c0b592390b5216b467e43638ade0ed424c97750b3a5dd40b592390b460fc439692330c8a488c3bd87750e1a0d8a1dac16b24720fc439692330d2e16b466b4363adbe0ed2119c5a91a2105ae2b7977524460d8c9d388ff10660fc4186872d072223f4420931504660d94445877b0eea16745928931162e5c0c2d484830b02234c2a4854702d650cc576436391fe20cc1f8830d0e5a0e441b0836311fa210498a82332eea0d9448287b7114620ac38687232c9a2bec2378253029e504a119d7750d06235cbcd95fd04661b8438988fd111639f42b49703195908ce2b788ff11465dd446b979b0ef61a0cbd887a70e5a2404afe83912c9a20cc1f8830d06c239f41298363029e11bc354832505220d9448187b511fa210497e87510b5215a4be0963d0a8e15240b581330fde1fa43f68803112a50e4119851f195908ce12989e7046539f62b48cfc91af5dd434188fd1116488c46b870d0dc21c4c38a93a70ef22f742ce970317e1235e1aa839f11fa0fc43bd872d061a0ea446b83911cfa23fc451964d10660fc4186872d07220d841298363029e11bc46b85792eea0d9448287b711fa210441589012cae167ca098bf32cca2f74bf5d76f16b1504ea09840f08221bc4197810901ba1f02b2bd7750d060a4491197ea91af5fb446b85510aca2fea46bc8ff11460a4446b9656afdb5dd4341829124461674bf5c7770ef61e9c35496568a3f19c42f7957303fa147a119c2330c3d5a7614282409cfb5a742008e7cafd315a468357e7ad6e476abf2c6a10a115f8e37592eeafc3147433586b0a98b144ca62451f8a3e17429f1c6a127c55ef62d493e086cb011c0228364ae0b19d4b82576f8baa) (ReplayFast.packedGroup 6 0x18641199674a5b344042f29094a4eb039cbb24aa38ac62a8a92ec7272efe2dfa670c139070508ce30c856f04652a968ce9274846708cc30c8aa50e4e238437b85af0b5a338492e943d19ad497692e8a6e99c32a942d782330e461bdc560943d19c108ce552872304664b6499488e0a5b31864552872711d64674bbf85a9171d4976be8977e994b1a842824aa58c324b64470866f0e4e1c3492e92d911c24ca430c872725b223ac8ce877d0d3249dc65288e1154a2dbcaf38b64a5b349dc95cc6190e465fa2959d1a518d12a963938aa4a55b0f9c5b752778ade186292ec3eb27c146c6339925c954b4ca4475919d154943be3be869914dd329665288e12fa21864393977f1a4b15bc5374ca58c321c8c2b78ac0954b0f9c3c0489b87d6226a30ccd2511c21864337870d154a32949598a76994b34944708619265223ac8ce8a77247e43bc54f4aa59a4a238430c932911d6472c8ce870d0dee32945249277154a48fc8d88ba294930f9c5245277a47e2dd45c4817925160f849f3523f8d320fb43c14ca59a4a238430c932911d64674337870d0dee16bc2d4923f24ea4acc5528ca518ed2a96a1e8aa5193148fe5d6943d171143be30c85a30b52603456a50c9a45e1e0a30cc6191a5a3e0e2b18d429a2343bc7c182c721913296af38c34954b579c6289275175929263c187810c8a4b6230ccaa51492186434f8d2511c232946878abf2ec23104b378b94994b329430c869f149233c4bb08cd899e3158c6974ca59a4a2a9452488e10dee32946788d112cde30d4a1e8a969a231bdc5c4943d14ed33c64708d2514922a94652932911d6472c47988710c321a7c33786f70dea34446788b7916d65b648f54cf1a65223ac8e588f30cde1d2c2ea869b04fe59bcb7388c3152e05a423f85bd0b2d3296628966f17592a9652486f7154a329463b8c99287a2a7a652ca490de6329467694d115a932960c286f30c321a7cc0586f7194a12645574ca58b2e16e45574aa599e229244708d250cde4ca447988711a222a9464c8a9f2ea231ba552c8e11a4a19bc99488f310e2344452486190d3e2a94652972f15a92a963798cbd30162a92678ca490c321a7c3798d0f1902602c55f4a4991c23494337874b0baa29242438cf1247e49dc64085a7265223cc475925d11122cb4b7d8580a4ef292469288e10cde1c344f6523f94922384692866f0e1a27b45ca4cf194923494470866f0e961754386921d11e623ac5df88892e562e525dfc27f2e0129266788bbf1a4a2384379923f14922e5291fcd2511c22efc513870d0a8648fc93b8ba323a22daa93bd66f0ac6313291fc6f3177e53448b6c563191d2efe5df8cde9ad3077c0dd4d6780ee355e03d82029a9f05ec9d74c47901a311a692c7230eca34aa3cfc74d0d2e1204461884512024fcc1d7475b885e50349f546a5900220ea30cc6190eb6349434586a5271223843918d2b2fa248ca352c6190eb6349434586a51a1e27d44fc87231a560f8455f879f07ce32023cfc8e10cde1c34a7193890b464e6a3adc75b0d4a1e7c30c8d4f0d1623846ab932911d6467491987311a5d1e7e6b3875b8eb6168c37b94d90eb618642d68d3f11c218643bd87230f3e1d6c2d68d690b4648fc6558533155e10bc28e916d02f65e8291fc6f70932165c0bd8aca9ad7183c5724d698c3216bc3ad4d578eb61c8c30c85ad1a811d6e391875b0ecb158c6a0475b91c21d6c33387650c321d6c34588eb233a1e0c3be87311aad359e352861907da2eb23adc5631a7d1a9630c86a50eb6349467b8d3e8eb718642d4875b0c321a9438691b11a091d6e35286190d161d6c47e878319ee355e1f68ba28d4b18643a688e10baa1c8c6958d670cce1a2c2d486a519f2121c28b972b111e21dc45e88c323aa2f0a68dc667085e120c8d1851d26051a9630c87230b52359c34586a51ac24ac448088bd1a351a9635286190e4616a46b388e10cce34ac2a186f31ace1a2c5e1935107da1e0c48088fd104222f444596a50afa183432596ec9a3723843338723255a2f0a67bc731272d186630c8cf1957e33662b18aca994b1bdc9db4a57a47e4d92529d7a50ec928a695c92f9243918665148bc5145235a43918d6b11c2295c5298619194a32a230cc2e30d1e1d2c33385d507ca09fc99488f311d623dc41088bd1186472c3db922d28865cc4b5296e7081e104c12980d509b21864a17815727a1329651487230f421be466c83f71ad20b8cb8f8ca499b328a46b482e30e461e849d18ca585f20f3487a4a49944e5344620966f190128a647087230e1a1bcc3d48a2918ba292467b8d251ace169c2a1866f29a527b62a189ec98bb16fc9314a4991c2199c39180a90b7e29246958bc319f2145c93b972a949302a42df85a311c2199c99488f311d622f44448a4911662efe2b18ce694932e5466f8a478a2e5cc2514c7a919b228a45238a491a9e2efcb1e95dd194a59bc62e4a298cde4ca447988bd14522eb405497310b7e145c6764cd98f52359c6a88a298b7a02a24f6c5a729a523864708bb51a362384b648b450cee27b447591cb11e633646ae8a2918aa34643a586f304f2355c6a3854319e2327ca54978499e30f94b898adf2e02289c6784d5791c25b245a282791a3627b447591cb19b235745148c550dee5d4c64f83e52dce5c4c0b48d56ad9327b447588e119b2))))) (q (q (q (ReplayFast.packedGroup 6 0x60dcb545723ae463352c1cc2951b0160de30698358ca2195cbdd583396a618445a6582d8c1a1944b5486572f761e8cc1696a90c1a194432b86d11d5a0a9472085e51d9260c623b950eb05f2a84684582dad52183432886570f461b4413785dd0bc23554c158ed30be6090c72d582b8df61c1c38085dd0dea60a6239934eb04f348c3088d2ca63f4c7c9945825abf20f1ac11c5dd0bc23e4ca2e582183ce100aa97d52f1c11607eab08e16b03b5f0c1c1555b8df6197c3838651056e605c17983830806556cc0dc13b03ce0272c0bc65f0ca20adc179925ab02738fc14a8d8aa57f197432892beae3317842ef9718ad531e9cb54580d9b6a1554732580b8eda39babfec6510dea06b40d78778afa701c403486fb0e0a1c1c38086f5035606649a656a98bba18a43d0c7a12d523b9abe8ce411cea0a546c657c383a2080abdece411d1a0c9c6e557a58df61c1438387010dea07440e5934caea7177403b80750c595aa62ee96a8ae33321c9575717aa1e3b1ab54d6a90c2e183c6b156a98bba5aa46ae57158e0e1bd41a785dd1dce39047468dcb064e5beaaadc6fb0e0e17742f0824306fe50cc2014d5f8572069c60cd55b1c2d0a962f082a5169f09a41124a599c4a296470647a18bba1e843148d5e8f4330643d087a5064a35642f08021169e08a410b8e2d072634fa60ccc192e325c5c6af83db0f49357e6ac85dd2e2a357ab8bc5dd0c511e866ac85dd1abe5c5c3d09752af4338f42f28ec2af17197432885df08ee5e16268843cae6f386c6c08dfb01ae0544b9b4a298cde054406b87bf2416486c3e587e11452028c005965a8f4335642ee8d5f1a7e18443d0802107b64632ba9cd590bba357cb8c86291a7e18446ac865f0ca25d4ca7a8c191c7e085c5a782b703723b7aba9c3db0f431e84bdb57199ab217746af97179a7e18443148ea8a54b044c95257159a7e184477357139cfe398c2068e18adff11ec55256fb983a303c3088c14adef195432d86d2addb03c496e56d98cee564ab6bd07f0b9e45fab64c2db05d22592b59c33d0739532633a870f0c2653249b25179a2fa3e6426e91789e671a5cbfe4f199e323ccc792836d04ca0902960c2792581275e4eb89d5005d4dbe9b780baa80f501c646495583165acc37f870912a95ab62059146a7b3042c9ec569b952e0fd453b56758d061de2b28c161280159063d3941eac7b23f4420963387ce52523dcd5970f7259c269fd4071a7d53662a296d6a8ab1a9c3d48798a8870c14390838b2c654ace34a92b28dbb1a6436e54278d060f4c14394270ef150ce1bf81dd07050f160619381078931ee39a8c7aa81b05fc3ab865d093e5c529f9c7572e2e165a2a0c5410e621bc29f0c51514ad164e2ce8592a7a31cdca1953998a864e629dbc8ff2efd4e6e24d80c10a1d4b861f290faa57f02bc26952b98ea2487447988eb2e322efa8ddc5d50cde497c99446ed8dd61b7c37286ed23752a962ee862e8ebb2a9447546dd8eba1b7437194408dbb48cc36e875c949319ecbd848939122240c44992c514914ace1f79325046a4c3416943a384e60e8a94ac26d044948a6190828b0791471e1a5826528a93e0e0bf8351069a09ac9e44d0d84f20b6c4604c7f82fe1dd263dc693245131ce1f4965098d31aa43d34c318dde1b9c37083e72c765f4cb20921c954315bc7c14a9d82fe00fc01e834e92a314a4a9148e182f24dd230cc17f267204a497691c4876705fc037803f007a01b4b4d4365891e4a52119c04725c105fe30c856f046623842ea93b725721d2c337817f06ca4ca447988eb11120ecc5138951153a335c5df8b8c953b15a430c495198e616c463c43b38c324edc1d987238ad231e21d9c6190ad24ae4470861927c21c3461b966f07650d969cd861882ff0d949f082330e4605fc6188a9d0d3e31ea0bfcc6912a24ae40bf88e10cde17545508aa7265223ac9a88a6e986331a44a8836502fe238495c866f046618642ea8a9d2ec22d946188d0d185531a630c8c69273531ee55e87a92bba30fa634ca9d04661bdc2de94d8953b39f430c495186ca4f849db823318fe31ec611869f2ec22a721b2c619257205fc9f088e10cde4edc119870d0dee1bcc1aa836512a231fc63d8c730b7a2dbc1c89649161e5d440bd83d718d24acc2cb88f311e223a443888a31916471cb26809f0c1a5b3c9ae904892a34ae4470966f12a134368d28b8fa6a223aa4aad6ad0f35254630c92b927c21c341d9c30d0e5a25444aa83e32cca591c1c88831109e0d842b985750822103c12796fe86cb186495c93e111c21c341d9966f06c90ece9db8a9c86cb0c3439683e32cca591c1c88831109e103c20883610ae615d41b280dd049e245c261417fa7c208cc39186f302fe4f44686417fa5724fcc470823302fe2e3cb378c39144e2ada0bfc6192572238433782330dee1bccbc185b909320f842cb8169257e05fcc0a8aec82ff1bdc24c82330b72165c0bf81832572238499488eb239605a43799783287a0f8435386f50cfe41c413b83b2a7e74edc37b8c7b287a2a729f0d2b911c24ca44708619257223cc2b48b8d117a5a2a4f3c9e711e54f463d4975ea57f236495f9328a5534dc494392a8a76f08cc30c972f273715a455a5397ae5e169455a51b18baa46c29a8c7512f854c0e104828ea5f3132c0dc84cea4ef1e8c36b4233a4ee) (ReplayFast.packedGroup 6 0x4a542ef95a32aba2b8c21c865d0ca21bd43bc84c7099654dca7c8197035238f47378ed51d863a1c6ff8dc504aa03842328b1d064e27f49e04ccf9ce2027466782db178b2f142b78b98999f008467d4ae38872027401096a919e6333c3658ae319f733ec5a94ae39c7e36345718d5d042e3072571cae3042e5fb26c6c3db1d51333e21c809d0ca21bd43b8859f0bbe10f4328809d00421774bd88ec9163a34746968d23165e49dc5fc4b1d8bba36342178cd5163a333c5f192778e524ee26c6c56f1ab9331e32b86510da61b5c7cf8b4784e65bfa21cc09d168e5aa421c97fd198e1b3ca8e97fd0372607a663c6510dea1dcc0dc8770887302740108b4719e610e4b5486510dea331c36787730ee206dc96e860d2e29331e04e85df198e10f432e86512505331e32e86510bba133c6c69723198d363604e8021168e10e417b96a90c1a194432b86d1013a00845a38cf30df61c1c37a806700de09bc13198232a620dfc6c6877907aa100ca19981a9b1b1c1c2ee86f50eda0d2cb7d920d2ac533ce2f08b4e968f183404e96a90cae19443698b471b1a177404e8021306619442f084c719e536363b68bbd8bba177c2cf8bbc99e75bec11482171c792ef6b919827087a10bc74a4b479aba2b8e2b78d1c91cf239c718876d1c79239e0108b4711ce35fc3b68d8691cf0a54c058e608873027401096a90cae174c32885dd00ee01d4035862f177a363436a80ef0a6203cc29684391aaa2d1c6638cf30cf21a4c2408ae32b5232843a8827b074221d44738d388873177c03b84390bc2008403a82250bba60cca97982d081a53eca9f927707b638c293bc5e53071363603b85dd00ea18bc2f0809d00420894b5486570cba194407680f50da23634a8794ed2e465e843b692770bca3a5293bce391af212a47194d8dad5201dc2ee80750c5e194432b80f50da203c404e8d8d1c2e1db47104d8d813a177407a8bb71aba0b5c0358ae32b5232846c696fb1be70e4cb254d8d87b655825decd8d00ee177403a862f013a0084b5486570ca22d4c6f986d5177a39c26f9c0770bba01d43178df29b1b01dc2ee80750c5e36346f9c0f101ea389403b85dd00ea18bcaa64d8d80ee177403a862f013a0084b5486570ca21b547388bbd19f715bc5974bbd8bc201d40778225302528c63d99328813b1e8c04e8cfb1dcd0276518809d2d5217742f082732a6e5bfc5de943701621c1c37a91e12a112ef613996ff0cae194493b4a5d81da0aac96e4a31813a197c32885dd0bc228c452e8399177a0cfc112833b057237ccb2c8d8c9be702745188a5d177a0cec67d8ea89b1b1774b7f80b11b192ef604e8a3114ba0e6467d85dd177a37cca288ea90c5e5bfc23c92a8a5ff35fc74a84a91d394aa632e8651099e17747188d7f1d2a3a742548b1d052a39840588eac9be728c404e8a5d073233ec2ee8df30f4658a47734df38f4628c452e809d073233ec6c696ff1dcd363632e8651099e3b6c6c68ec914ce37ca5deca3114ba197c32883d70575299ea8a8dca94bb027467d83550cbe1944a7a95372a7a297415d82b704de4aaca2881611b9237a44e385552e2d29761ef8ea89463027467d8a3100ee1774a9f95a7079a3aa2518c09d071233ecb5485dd14620a4496e8a6705b629745db4a678cae19442ee8e7104e618bc23d927694bb19cc5e38bbd25522f12518c65f0ca228c401f92ff128928c6ad48a6719f6197c3289349079659e415d82132bf228c4ba58a5ca6930f4466452a9ab264dfc9bd4df3895232da6f7cd771c1a0a547044a89844a0cec15c486b9be637d42068dec813b21ac04e87a31f3d286e39495fe942330640db94f886e337bc6f982951ae9027667d96a9255202741e887070df65aa404e83710556605c1bf83e10cba1c142ee955b08062a7452d8991148625bc4de93490e961c6c47183072f1a284442194d914350276c118371246e1bec38386f515120f7c54e834f033a04a40d9809d24ea60841bf4a899e12608c1b8923719f6197c2ee83cd2bf65a54c1a82f7285a01dc076809d021618bc544583584e24834544d4ff151157ee91b86fb0e0e0ee4afc837f00d65d92435c5dd0bc260d47c9886aa6eb06a41a752a99d521b2c756486bb06a608c0788371246e33ecb5486fb0cae197432f87070ca20dfc0e892a910d6100c17b956b2bf521aec1181d101e2065c4358402a5530f840fc865f0e0e01bc1798271080657e41e39375035253fc5828c0f183e2d7c38b92a8b077099c121583787920f7ac1ac7a32d521bec32b87070ca21b5c0799837306a0e0cbe1c15f2f8560de37d870706fe60d632b86510bba1b5c369847b04ce18babddce6f1c7a0a546c34d5f84ae096c7154371ad520dc4ab2951930690dc601f86fb0e0e357c134925b06e20dfa6afc7070dea5eec1a68cfb0cbe19442f08ea91abe4a52bddd6a90cae19442f082a507ae4a54bdd581db03a0dfac16ce2b0bca399296fc5e1007e09a496f822486e317742f08f93304648dc37d87070dea55941529437069a042cb46837128660272714ce290bca3932a92c5dd0bc23e4a67dd82d19f654946ae4cfb8bba33ec6b1982d2a4b1e8ca92555ba46e1bec38382f30556496caad837e99f760dc3d196a90c1a194432b86d10c2217742ef8d431d5a0a9472085e51d9211dc21c92250a4e3b4c2228cfab06f)) (q (ReplayFast.packedGroup 6 0x9c4365862c93fb054409049a199e60a440514729881a39920bbc177248d0ee61f58b60859b099cb7f41898c22183c69f409d813a06241f4818907c227f453c418786ba376204ec09d16da02744cf89a103120f8432f8707017a0f240c38a9a8313062432886f50e5228447cf8ead059a06c43b842cd83120274166872914223ab47cf8c570e0e1bd463383b90c1a3a3499488f325fa5a1410993752d4d28463948ead0e5202741668c57054a3af47208a4308011ca604e85dd059a316c62b8bc70c1a1ca4633866f265223cc45e8a1105ae1b2c5188c6095ef36dc2068db49423197c328809d059a315c3948c67178e183457b932911e64bf4b42821314220adc0c481ad037253e2508c09d059a315c3948c67178e183457b932911e64bf4b42821303121c1c37a8b0d163a4fd45ea834f03522842394cbc700420b3404e8b0d15ee18342ee8c5b18ae319439493b918292c763658b4c95ef2f1c04e82cd18ae062438385e10dea2c746338021161a4a541a58af6963b183404e85dd18b6315c38b974b04262c7416b86cb18c21a249204bc7813a17741668c5b18ae2f1c3088c64978f02741668c571d762f1c6338021161a3aa46078e3f042e30561ed8bd4981f00842f08229079e10025e3c09d059a315c754932911e64bf4b428213199e027462b81890e0e1bd4a7f91ef17a9290e1e683d114852edea9d8e18963b027462b81890cbe1c1c32886f5056a0d2c5868af7a6162f52521cb0d042e2f52122c5dd0bc2098c122457b8af638423d0c38b263d0ee632b86510da61e82086c03d0bc2177c049810d005d0b3616683b915ee2c741e68a42963b2bdc1e883b895ef0b3458e8bc7176e1c5c04e83b9031210045bb8e7f07162d7cb3283d715ed2c761dc83db00420b34521c1890bc208a45218e2d163a2edc10b8af6969b5d4cb554a43813a5a9a1dcce910772027420043b9831239ec521809d07720e2c4c88d2287731c1c32f83c71cf6290c2ee86f5153a0d2c1a6818723b20ee2521c04d009e3772518c6890d5d1e966ea8de90be637822bdd5011c150ee69ec8ddc859b027416684011d2217742f0809d04920b342008e4b046a062473f838b182a0ee41ed8d648773177404e85e104920b342008e4b046a3554b379242859b197c38382cd07720f1c152857b046a17746aa87070cbe0f1c0c483cd26f230545a6838b042e38b22bdc7070cbe0ee41e382cd05ae17742f0809d04920624722838b07aa0f349bc8b05182a303c60f82790d2a0b4c518881c877317742f0809d049215ec72583b91c9115ee04e85dd0f4a08d452195f8859b062404e85dd059a1e9411a8a430af6061c20297131cc653ac1638d9c8af7177411a809d0312197c38383c9080a15ec72e838b11c230522bdc7070cbe0f242ee82351aaa062437d87050dea0b2416382bf05b62d3401096791aca30543a5838b1bea365c0f68e8927e615ec6a642cd8bba178404e82491c96390c2028e49077217742f0809d049237c46b681891c8a1bec38287070dea0e441c5840d05b6382c0ea81d91b2a395c9f982c3059a2d4c0109679181e307c603857b8af646ea6eecddd06b63922921cc8b046a2dda701ce031d9529165228e1c8313062404e917b2a1d3a1e237944e9ceb177ca834e039db217cc7294d638bbe166c21e4a459c1617cc7124a2f894610f24b8c9711dcd239e03d950e913f19bc38b95e526510626473818905cf0ceca7a418991ce027473a809d148a28bc71a889f2612557447382e703121aa468e846f1ac615542b785711b8a18940fe81b11b61358e2378dbd0ade0554761862503fa06c470d4a4591ce02746b18e71148a380c3d14e7182ca5aca6b1c2e7013a38d471488e70312227c32b86510bba09bc3698e711bfe17cc62d8e870f46358c1e796df19153a1e04e839e9ceb0cf41cf4e7180fa50a271ac5dd0bc253c2701c8e7013a19443b684c7073d29165338a449bff3afc2f28e34948b291417348e785ce062444f809d0cae19444738dfe9b6715546d94bbd9b0215546b948e7813a1c1c2f086f5073e1e8c010942b05ce1e8c04e839f0ca21bd43bc8165067e06d4b588bbd11cd37fe36996b102ca299c522c5dd304e34724b8ce5b0be63b4a173ca45113e3aa444f82651cb2011c1378e7104d638fc1258ec708ce00e44b88ccf1b92155468e8b2f042e0b9c14a93c11b1606847014ccf836e3b7a4b8c89f1d8e197c328826f04d60adc44f8971036637224b8c89f04ca396404e85dd12e1291644f809d148a0594b598ea8948b227c2f085dd013a091472c8ec71b9225c62aa8ccf17311e964d08a45046a25c20c4c5e1031209ac112802129ea0cec3d28eac83131e9c0c44d8daa2636c26aecee71d92179472041898312177404e85e104de091444f8ee71d92390472d85e51aaa315c11a8bb69ab354bc7124189913e3b9c7648e411cea17946ac82e3176d061e0c38189248d348e32f8707304933ee0f283c6999f348c11a8c42983b177423d954095c707548ed49fd813a197c38385e10bbe25bc5b6897107c62ddc92183c8913f177404e8273287e18ba21cd3f5113e525204ec09d2d52194437a8ae308721dcc3b881b1198d10e621c8ae3199e5aa4364809d0042178494a89fd0eda30740d5981e983b1c1c37a83512a6e466458ed7ed183927f604e80210bc2) (q (ReplayFast.packedGroup 6 0x307c02e8ec105e60c047408153006a482c0238e4d063e01f492d431f806a017476082f306023a040a9920b00922d82179c45b08be2d8202ec3011d02054c08f87070dea01746fd80fd05e60c941a7834d02422c743ed8e650fa618b46cf83d7063e47e4726462d8602047c38386f505e60d3c58e8e65069a3a042f080e9081a101c70d8eb303aa080c1eb807904490bce1808e8105e6386c394805d1bf603f41808e8102a618b409087e11002047c58e8e330bba178476486cf1f260be4726829128710bce1808e8102a617742f08a4305e63e4c7264a4394ba38cc02e8dfb01fa0c0474081530c5a04843f087cd1cca290c6c082950f69297602e8dfb01fa0c0474081530c5a04843f087cd023e178458e82291cca0a443da8d8105623a523dac08501b2028a316c05d1bf60c04740862d02a6047c01a85e1064e38cc74a8b1d2a3208a490282b11cca3b1c1488e4d1b02036402395670f962f1c3df405d80ba2da470d405d86023a040a9811f00ba037406b80d11cca36046cf8b1d007606840259369254a46647628ddf0aba1ed202ec3011d02054c01a85dd0bc210347648e951cca1b3c15281a11f2638cc6c08e4d064e081417c829100ba08ca316c5dd0496097c12d8ec71cca1b3423d862c860323ec18049a189ae111a47dcccf1d29132e15b83de8603132c1808e1b11f61f246fd8a5d1b02268473280fd0fba29e409044cb91f61f246fd8a5d1b0226842658e6494f30154ab382912dd9268606c89a12acd132e1808e1b064a059c95543019bf629746c084cb11f61f24ab482911342399413780f506021b3c7644a5d9bf603f453c84cb11f61f745218e1b02a2048419294f51c66305452e825504b2399460e8ec694f3011c53c8e351c99297674a8bd514ba39925eace1b02a237ec01a80dd0f7e1f5c5ea8d9f2ae20b1c1658e4d1d660db471a4bd59c3600ec265811f0e0a1c1c2f085df0096022c017811d2a22172c76244cb89962f5470d44cb8996399447d8c1f0f92303c5218d80981f2684ab38dfb16d3066476149a18bc20a4414a92ed1c65132e2658c611c35132e2658d9f18ca360404188fb181e393460f804716d23b043e4803502a2268471995d3049a1efc3eb85130175319613780ed1d2a0aac17b49fd81fa27f2265cc651d2a197432882ab0372132c1dd4c65806a303c7268c1f18ca38cc1268b69008e318474a8c6705225cdc667c1a51d85319e07392dc98cb012c13788fb0f92178401f94f5044a50dc19282911b0251e4ab381491bf64a946ef4c619d2a06c47614c1f9d82036c06f8d811486386a607c26524b52da622d8b6895370d544f848fb8fd223ec60f8e3491f700d47268047181e23ec6ef8149153630543dd8c6118ce3b02630c8fb1bbe03ec63287e908e63182633c0e101be3994bbd8e1a98cb23ec6ef87e901f61bec38387010bba1bd49a78c61ab1a3afa60ac5dd18292dfe22a8ebe96d317745bf48fb96d223ec7324c57819e5fca5b4cb691d66315c06680d901ba034c6c08e1b1b3e022c0e880c298af39341278e4d008e00d42ee81550f76305622d8c5696ff569caa84b6982c2303c7268b69058a5ac47324b6987c2303c37d86570ca223ec7328c151d823184632879b16fe027436a83eb16d131962058e1b03a65f9a630c5dd0d521aac3148ec6982b3b2472688fb1cca093c0b08047006a17748ee8ec7178e05543dd80cd01ba034c70d8d9f1423073c10148fb9d9209bc0b08c0f1c9a011c01a85dd11f62844763839d04a605543dd80cd182a3b0462dc6cf05fd305638385e10dea037c06d8e1b1b0250dc8f04c0f9c9a201c37d86570bc20d54607836f182a1e6c7648b7f1d8e094c62d8237040a38cc135822500421e8a62dceb30df6195c3cd83ed01392dfe7628eb30cae3b24726865d0bba4774ad380b11d8211d47328ebf0a0a0b142ad84db16fd30560aa836f1d660d54403803518b62a6c60a8ec718c2081471994f506763a52630d0830476367c2f981e90192140475f4c1598b60dbc7598161009a0d54023880704e631847198205210608dc6cf82c503d2030c732801701160d046c0845b182a1eea630c2730bc200fc03f96ff08b63b043dd80db01c23604a1b8e649537093c1298e6515363b1a62dc161009a177403b8c5b049a093c1298e331cca3b1c96f937698b7033403b80470bba1eec62bcbc72b4e3b1a607c3550fd2303a60fc37306aa303e4f88dde97a3011c12987ba94f3011c0228e4d06e6377a352c1d302850bce07882f306b60d5c6ef97c31d650bce1798a9b0e8e3b1a179cc0f183e3b1c35282f3045a303c62d80f107121bec383981c85e738cc1c487070bba1bd462c8c5518ae06241798b0b042e2f440d4834a8d4b303c719820501e2094417b829114f20e5c352821898af38cc1c487070dea36f41a78c5698b738cc1c487070dea058c0af8dbd069e517462bc32717a1307e07882711d921b2c17f4c0f84a2011c2f08269286e55946c08325072e20ec6078ec8982b036c0678ec11b3e012c2fd4c0f806603c417f86cb0d9e3b04aa880db24152f562e78ec09423177422d8bc714223b1a5e3c45b08c62d86a148ebe969b03c4be14b1d8e0e1bd4152834d2ac92c3607d935694f30c94ab28e33064e29e254dc5dd01623b2253ccdbd03523a52521c1ad1d2928c60ea88be9423) (ReplayFast.packedGroup 6 0x24a0c3c24b24b64c220bbc1ed0a090436ab78ed0815f39140c38e7e8127017404980af021a543c0bb81a72f15148e36787a882ef039402088e72a1e5e2c3948202821b024c02e8e75015e04340cc81af035605dca87807b00fa11c429144a58bba302425281890c2e3042291ce8701ca012c02086fb0cae197c2f085df0a46080c01781d5039e075c999952b0f361aac92d88011cae23ec76b8de71dc63ae46e3825306ba00cc06d815526d902be04980af1b4e06c46cd410daed20172049c0af00ba177c6c995a33062389452e8e0904b200dc02580410bba178470f846d012628bc7068a7901c204343ff96211ba2042c923808b1bde2e1c13292f4970f382ca1c8b61864a4832086c10d1bda1f2c71085df2aae10f46bb84a3010a5622517ce1f0bbe28bc06d8d772aae3882517ca5d1c1254947058093021a389470f846d04b200dc02580410bc2177c5178d77011600bc07c810b1ba2053c7a0835506b638440b296b0945f382c0238ded1c4a387c2368e0904b200dc2ef8085145e1eec3e48a59ab8e10f2517c15b029e38446e8920d067a385a049ce251c3e11b46d88b611aee036c52c815514ba3824a928e0b008e389412c80370082177c3dd87c9012637b451795b68127549470580e7009617842ef8093254a00bc6e880f91e820d74ace8e1894b3387c5b08d7701b636c4712846d14ba382412c80370096010432b865f0ca2296436a8def056e24fc5c392a51ba205242ef8a2f24352e1e49f8d771b6237b4ab387cb02aa1efa5b0c04b0bbe1784020808b005e038c38287072986030c5b0817502392d8632b865d0bba07a4b7c4a799c2238943a38a7894bb389452e8e1104be60c470f846d0bc2177c0ad874714f250dc6798d77052210f44f580db09463874024921a94f3195c3288a590daa34fa52ece253062387c2f085df04d653d4aa78225064a36c40aa8a5d2aae00d4148846d1aee036ca3c8bd124b6382a52ec65d273a2972394c5e10bbe012c045802f0e0a1c1c0e781c90239148e02587050e0e080c5b081cf023912962ee8c13181105de6b192ae815f01740bb852300ba543c23b85dd09ae481c25287290bbe568c03d807700d210f405b80af1da6137476d40af80ba29e402086fb0cae1c1438387010ca21bd45c386d5015e22fa5c3c05d00821bec38287070e021bd41018b610f52074cbfe934c815f2d840e9934d023a02bc9234b8387ae08925b4c67326592d860ba82028a47177426b92071c3a13745b4417780ba148c0bb89eb1c3905de02e983116c105d60ba817696c301742ef95a313d62d840d68e9896c327ac7688a5d13a611b406a8b6093a727ac765452380ba148c5b4983113a629e60d381ab14f1274ebb498311db2118c32e84410cae02dc28485dd1b86274c75b8be917062e1c7018e5305a22e125c3c24506aa0dcc6f1947f0fd21f246074b839d6e3b6432b86510bba1b5473582cb17062e143078b8697d33adc32e84410cae02dc2848e8517d2101c7354be99d0a370c76c87070bba1bd458e8e39069e0c9c5f58be90c222fb24e9cdc30cba195c05b85090e0e17742f086f5182a3e4c70189d31d0a2c7471c834f064e2faa4e9c5dd13a603c40208aa52f4a476a60ac0351db2010c05b8e6b182e09740aa87bf0f96303e2ef843d1daa128c26495d31b092f560a4970690f7177443d4bc788c258725b4d8311c3d21ee36692648fa30dcc71a452380ba117c5b48e212ed2144406a85df2a1e10f425184c91aee020c05287d110f6148c354948914b12da65b4805c96ff157c6f24b698a22117c06a85df154a10f45b0c0b714f206640d881ab0bbe128ca8795a300f601f4be98b6916c2518c6b94b698946197c94788bf03a6518c47d4b61806a010c2f082251bf235fc7548e31010e02940aa825925e12a960d781ad1d4129e632e86510bbe5e1252ec5df0879290e3c785c691f736142e48d88900302746758ce28e533b5c26e8ece8d573e742ad855d1bc1129626f84e31d951116a3480a2863f019c0348aa48603012c9ed405d9d8601746de81b71d290bce6458c8f088a31da164c10b248d076e3648628821b012c086405d80ba0c04740811f04b6095c7328b1d1c65017602e83011d02054c0ed8ddf01f60b246c0831f0242307c179431f86023a042f08325064e38cc74a82b104510b260ed8ddf01f6011402e8ec106023a040a9811f006a35c432b86510bc2036c1798121064a0c9c7198b1d240a54641148e651c9a517476395510daa0a44010835b0d56486c62984c318be129416482bf23750bce0228ec106023a040a980350bba177c3f0920b08b6117c5bf41db86023a0418f87e103b638ccac588fb1bf5076e02e8ec10e520bcc1808e8102a6076c6cf831f0fc2047c38386f510020c941a6812101fa333c6fd48018602047c58e8e6500863a040a980350bc24814a8c82291c9a3b1c148950c83b701747608729063e1f84179804d06023a040a980350bc2076c73288011c6600fc9528dfb01fa048419292052a3208a474a8e4d1d8e0a441588bd11b021f243da4801863e1f840ed8e6500ba3b0439482f3009a0c047408153006a0c9cac581211bf6001c00892a50f7600ec3fe8d81052a08620edc3011d02047c58e8e332b1637ec0ed96188e53033406a80db01be367c6c08e1b0c5b022c817431f80ba)))) (q (q (ReplayFast.packedGroup 6 0x34cca298c671a66341c34c8ccf0b6e19d4b2f872718c226da699c71b12f5341e6338952999f0f9c33f83ed1e9a252a2dbcc670b6e273466783ed12a5333e667866f13d1333e4bd871b1a0e4e4c6674d078e4e27d22dbc5b718ce24cc672c3d7133d338e13f86dc8b6f319c2db89e90e2e254c16d83ed107e4c7c4d48389062a2a722dbcc670b6e273663389f28b6f00ec020897b237223ac8ce89c12bfa27342db89e0999f00ec02097732466253434b95fd129d319e62f83ed27e223ac8ce97730e4e31963988a0898c319fc7a64c5f8ade259a62dc17f262d31667d885cf1f99314e01e803f2d960d2416b8389263d1abe34586ae987b010487f876d21d530962d488932e052f560228bd4983f1c5c9b24c1d80760104249859b2aed15de1c485768b331a0401d8041092616642694c179306185c4c44c158dce4a6a608c3eb0722103a607c5af1e65287e3098a1e97d317549754a798a8a52a2518c6690ec1267e02b967e90cf219c4c5838b1335219e1c8839312e521260c8970a902b0e4c89847a58aaa3e9a2bdc389072625ec2bbc313153914363378677126d0ece2b78a548603020c06784452fe5091652a899f07665b7c18a89bc839317549308811267906862d68944826b20549fa411d87b6015a057c8492929015e0bf83132f1101560fe805700aa37440d78de4814301742158a6680b313c452c405580ae07f402a81a7036a388202ac057014201540d78da700ae02840578055035a1c1432e81af0b2a5ff406a8ed500ae027cc158dc51d3203ec2af805880ab07f402a805d1b62364c2aa80fb01aa048c70f87db30561f9cac68e1c815f07f40ca81a11c2d028602b803b019a1c14383804b014204740ba9380814300ec2f085df0601016602a805900ba15546728cff0aee341c67e86710e22487492296fc80af07f402a805d0856197c3288c1101b20724c1580571cce38346eb855f1cde06ac0d88db5301a0ae407d8ce501422c8a02bc1c93056304406781fd019a017421585dd10f602bc02b8355048a14346e88d931c4a382c5228e1d06ba157c70c8d332a5e5674152954f0375015ea928056821b15544e34057815e072443d982b1822033c0fe805500b2015c066805d021a14347058a451c3a106c2af844b026a219c00895868a1b059c8ed850d2d62154c6d5450d84de316a086c0af039221ecc158c11019e07f406686fb0e0e17746e88d910f4a2b8c8ed838703ae1aac62440af839221ecc158c11019e07f42ee9823048a02bc286810d1bd237643d2857a8a1b28c4708410db046091443d86f5305619442868c15021a549c29181a903561de2086c5dd18aa31646268a79021928c62ee8e25148a15ee3a38c588a1b33cc0108b1d304621ecc1585232a4e31342af86ab1b4213e460740afb046091443d982b0af614340578a3119e600842918deb06b6396a518c5dd182e37a43d28c1317d102bec1182451b2e28c40574c1780ba10ac1ad8e4f1cb238a42af87471a691436c11824510f6058c58e982b182a143460e8c171b5236842af95288a1b017438386f51bd236bc6e98dd91826143260ecc17183a39641ad8e8a983b54a460986ab03ae2ae260bc05d1b6615542b78dc91b7e179469a4c15982a1c1c37a834f0bba30ec61e8bcb14f253fa60ac05d0aaa15bc6df8c4c8393304406c80cf01b607f4066805d0e0e1bd470f8de31b4a39aca928e53182e3a14c11835b0392058c6e18b1d069e155471c8327179507266f186fb0cae197c383820303ae07540e48ed70f36305475b4c17aa4a394c6f186fb0cae197c383816715c6080c75b838703ae07241ae8ed70f3630561e4855d184a0f9c04e4c1380ba10ac2f28e2929f60d6c6e94c119b0e07f46bb81b11afd303e025803d03ae06acb8c85c2981351c446e4beb8aba04ca5f4c7471aa52a2627a8a5894f301742158dff0be638a252cc5dd0bbe57b243dc47b10f528be20d84469017202c09848e78496097412f825911ce39720edc5dd03b5274e2f0824b04aa089c71e49a18d9214ea400c0d701221416a0a95b68127118c905405d80ba5da44008a7904a601742828e75012626842e78e5293432004125925a91cf197c32885e11c562a24a7a4801812607f4049880100ba141473a8e87145e2dfc53c81590bbe239c01a87bb00c21f243ee8869087a01742828e75145e024c2e78ecb2a8a056425184c91b0a274c05295d30b12002c0078da52cb6078c2b189a10b85239e04985cf100201742828e751d0e28bc5bf81590712177caab843d14b2239c6c284a3170f575c3dd48e7806a00dc01988e71ae52dfe3ff87d12a5529e6049805d0a0a39d4aa64a5d81fa1f02400c05d0a0a20040498e750bbe10f4264955494b3370c0cf8dfc9003024c02e85051cea553440095432a8a035c01981591d0e01042ee85cf1d0a1d1c12f89d30b1228bc76580490f761f7452c85632a1e01f492d8e031a75296632b865d0fc6378c02681df254a14242e14a2f93d601724e9c09300ba141473a80d724da274c04280330bbe52343e58a589003024c06b803302b201742828e750bbe10f44f584a3033e49b404280a50f962004a4685cf1d9520062e7880091f709cc3b348e79af2553c6bd480184be0964742954f1c710b2602682c88a0b0174c1885048fff01240238e4e8e532dfc7664505aa36) (ReplayFast.packedGroup 6 0x594a3e7c56f12a51236246895f128e259430b839322850a6604e816b258e0ff439e83d5003a01c43e7975f053211449c747cf9222027496383e1273e168c2e187cf0bce15da3e7c09d0076010403886812bfa123c9c784f1099d179e492891f1226120c3e7851f0bce211c37092208f9f0c1c48745e78a3e4b2497786eb023a24722bbc95f12ce251c4a5895912ba25342ea8711060e0472246c92104fe1d4401f80410baa243c48f89152b2e0e4c34d8487108a44d484c85e711850a6633d806b013a05ac96383fd273e1a8c39e801d00e2170c22885990c1614d436b83dd2ec905ae1ea809d003600740378071048205ac351873b271a5b44319879d11720ffc62e845082d70f54037806d074e0274038862f02d619ec3ce869f0da60b5c433848d053226c44db89771326322c30893108533219c14c964b12e51236038806f0c5e257c4b3896107b318448a1429987c64c14992424584fe4aca0b5c3d500de01b41d382450532219c0b542999a7e15bc4f9416b80e201bc317829902d6450a14cc967136e594c4c5416b82d6287a122c06f07aa01b41d3876d07e2219cbc8895313ea25ecb9989f2823b1cac3e2409d80ae28b404e89450532091410b811c8533015c04e8945145a25bc1ed83d513221ee44de424580ae25bc04e894505b63c2401f908c823b267c4c8409d80ae04744b7809d00d600ec01f806f0d060f74b6596cf05ae0bfc35e91f1133e26f452a8df31321047602b8a2d00da00fc0378a55023a26441d383932132449c10b83dd1289047602b811d04890686a6592172e5505ae30b86111469022633d869f0da5015e02b81a102d602241ec848c811305ac0d0806b00de022417f80570c6e00fc926893d2f260a644c4416b834201ac037808905fe015c31b803f231605ac4d8924d126e5e4c14c898282d718dc0d0918b00ae05acb998995023a260a0d0c63703423194bbf41a180ae2894035806f01120bfc31b803f1202205c0d089b7249a2504b38898b05330f3c4cf41a1811234fc31b82e300ae2894035806f05fe00fc0208667120222f4b5292d911fa210440b85d504fe565cb16898b0342267c4a0876b102a0a62246c727011218dc4d983b71311015e02b8a4f00ae02245258637231628aa1e5c17f23890ede183944a81130f2c31b805705b60edc24687272efe24143db8089131a30448c78577133902261db808907b2260a044c63707da1a641e5848d0e4e5dfc48088212582175433991a9011219ec13c82db05a624143db8817076e0a44784803d00760104608841305320a5c0fc80d10f9e43ac4cf84a712f2167c0e247cf807e01040378071102a440496c84a72232029462387ce902b11fc01d80410eda134c40a84a7187920561ed8978891b0edc02b8a4f13160f661ed899e876f0f2c1488f090c6e0b6c1f682790d32015c3a6803f2f260f643978a4f0ea619ec5128a390ce61ee410b85dd0d3a07244db908d211e11fc1db866487b318dc1e597932efe240440b967114490f2e31b805707960f6433d848d102a55ac14389b7135a15944d44815928215bc499448d879618dc4cf848d125625041838727289512361e596cb133e123436ec98b0b6f15bc4bd448d85ae18dc183964b07263194a2543d99286293cb65867f05ae55ac4cf8287131a37cc4dd43cb80ae0f644a18a4f0cfe18dc02b803b007e1c9c24689bb050e0f2c15b898d07da5dfc16b8393233d1236393863700ae512c18383d713190f661ee83d887e301bc03683a7007a01044db8977102a26a21ecc9410c6e0fb41ed892b0e4e5dfc47e884111c60f5449741a180d601bc1ec82ff2d95015e2db868b0dba319c41f80570d522da4494896712be185c925405787e220fc0d083cd00ad06862db81a1091a598c4968c1f142633dc500492d834216dc24696630cd21a2c16e86dd18ce0fc441f921f11e622f435885110076010424984cf0caa5c24490448d8b6e19a434581a105ba1b7463383f1107e487c47988bd0d62144401d8041091a260424984cf0caa5c24487448d92f633dc4bf41a18b6e1aa436e883f16d224ac0d089cd11f906862db86a90dba20fc5b4877b126a0684246483f938618de62f895287e3319c49683f10c6e20fc63089928c6f0fc44968c67129659ac4a443f1925a1b746338041132e254c4a5894912520c3439983f10c6e5a0c4ae4997925a16dc33489971382264a4cbcc6718c124b636e8c670b6e1aa45b48c53132e31844964c678e321c5c4f449978b6e314c16e82790dba19a4345803b008231841f693712be65dac93788f30a221c944cb84d52da931862db83f529b5314e2db86a90dba2da43458953129224a438c873307d65daa60fc97b2cc627a25b4c06b007600fc0378685050e295e17f82b6939b1ecca4349c38b6e19a434589c1135226dc38c93230e4e597a4e0c3f319c51b762db86dd11fa1eccc0789c1183e27a236ec5b72ffe25642db97ff0cd227844e187190a3a295a2dbc9cd18ce254c36e8c6712662da46338d3313d209e434c85b718ce1d3499491bb11e64bf4b6e84a7236625ea5b4c6dd18ce316c4a9893313d22da44d446dd807a00fc630817f0dba0f2c8e246dd98c219fc2db86750dba252c4d8869907da1c5cb2f8727136d1b762db867526460f5cab58c5304ee1b744af4c618b6e19d46338ccf1a0e)) (q (ReplayFast.packedGroup 6 0x292c33a86dd0e361d2c34d806b00e20854251853700ae005c063803f1c6e3d7c491936511e623acb829351059e26cc1fd90a08aef01ac038816b042a128c29b8057002e031c04e801b007e01bc28a82bf0aee38dc71d8f5f124e15ec8509595210e0bfc16390908af719ac16582cf076a5ebc463457782d615dc035803d00de0bfc1718fb88aef1b740b5806b00de0c9c27382ff05c64382273c06d00de0e9a15fc66b0dba1d2c38d921d0a2a19ac34d848100d601c40b58215094614dc02b8017018e1b7400d806f11e623ac43b88bd0d621ab4306857709ce368c22097af28260afc1218f628aef1454335803d003600fc03782cb05860b1cbd78e511d6a370471b824106da0c9c741405780ae05ac526821513be1b7404e8a5b0cd21c6c4b7857727c2272a10ac2150767015c1d989fa8aef015c36e896f013a296c0b58a4d290e23ac8e59597137a23cc40b806d00d601bc0388b6925b659c44a242158af6243410a82e30aed15ee2bb8215013a15ec171896c8af7289c2df857b0aee1a9c36e86690b6e259c4cd8599136d16de36e871b0e9649f41fd89550e4a1cec5048a191472259c4cd85450bae0c1411a88d5144a22b4924459987de59722bdc6dd0e2a15dc10a809d003601bc171839312da521c47888a32de625844868a2704822524b3696d08aef085416b816b007600fc2bb96c9127a0acc2bd86dd02d60274525871b2c8a25922bbc16b12ca0fa42bb457b87a226ca10ac6dd02d60274036806b00de0bfc10a896d149615ec513839d133a0e2c1f490df07f6594c4dd457b813a085449345779332289c49142158dba01ac037816b05fe027403683a7042a0fc614c8d3e842b01bc03683a70dba01ac0b582ff013a08544b3829987260a6210ac6dd290e23ac8e5806f00da0e9c035816b05fe0274acb821505331ea487342158d4e1b740b5809d0726219c4db87a927f105ae0b5898b0b6e05ae04e805700da01ac0378071074e08544b78a5b14aa0e4c96d816b26522514475867f2396565c7a689bc842b01bc03683a707b2085414c83f11472006c1218967144a19bc41b899b082e26dc246c3e52cb9105e39e83f926010fc64b3869f003601bc03885dd0e7641243038a2504824ca447988eb102e472cb389597128226dc33f91f109fa537a14cc06f00da0e9c1ec821512ce00ec01f860d144a4c4c14c93291282219c475867f2396565c4db828711ca1b2c15b4299842a259c0b589410cfe4ca447591cb2b2e3d344db42158e361aa4037807107260fc4337932911e623c447b92fd1056228c3db82990c1a18bc3a493f52d0a17a437386e90e560854233832f02aa155424686c90aee104420b83e10a4215ecb9a85bd139e52a44ff457b80da01ac01880170186080c7a9935b00860b2c2614577806215dc01d85cf1e4915de06b8a29000a001c05194152cb5123699488f70f6e00ec0188f2d258e0f84208890914510a661c983f1265223c4451937b11d6472c41588f325fa1c6c036806b007a00ec0188017007e010414c80c3040640ac24690971e5644cc7e28f7f27ea08540218467145112361c9803d007600c4020861d0c3612348d98fbf1e463ddc0a880d70086020c979448d8c3618741c9803d007e179494f8fb51eba3bac1858151008615bc3e0429987260a644b0816b2b2e24ecb968c8a87e315bc4f443d9813a293c04e8569141d0a6639d869f0036007403780712092181c1208a2708a105ae01f829105b6085c784908a813b0a64037816b133e01b41d3809d007a00fc993429982d6267c36e409d82d60274036806b007600fc03780710f3a267c31982ff074e0acc14c8941126e24a4495893d07260b8c30b90e4853302743ce816b133e00fc035806f05fe5b2414c8a252bbe262a14cc16b00de0274038879d0c6601ac17f899f2d9243cc03683a72d6a305a0b5c3db07aa0a642bd83f107b216740b543d980e201bc317806d074e26c44db897719160e4c1ec416b80da01c41f8876f0af601bc14c862f0036090c04e816b0e7a0f541d3806b0076005c020848d07fa289cbab8795018e0bfc29d859909aa15dc3e783e5266e4d4a246c3f10b3e0f542bd807100de0a64317809d02d61cf41ee848d0d4e498c3ca85770b460f842f3448d9e1201b4035806f074e01c429a89250db212322ccc06b007600fc037865b0d3e295a1f8c57b003601bc14c824302d60f541f88599013a1cf4037806d074e00643b587710df20e0c8b8837e8ed7027439e864f0d021e543c9857707c20ff42d185e68b33006c0378243013a1cf403683a70032577409f83830df21dc434188148af70a640b583d50ed61db41f8857b013a01bc03683a70036090c2cc806b0f3a0bfc39e803b003200fc09f837d07061e3c384858f0cc60adc40ac6370f9e15a42b789e08f9f28944c587b91281166639e83fd2ec216f41bf86592ced15ee3b6806d00e20f541f88751013a1e7400d806f0532090c0b5873d074e01ac01d80410b3214ec26687cf07fa0dfc181857704fe0f942bd9771144a28e45048a1910862ccca6c459980d602743b6816b07aa01b400c8017144e080c424429982d60f5404e806d00d6006400b801d00e21a8c14c879d0eda4e3c2288a270186080c424809d00d601c42cc85b9093214f428547cf813a1e7449287cf0af715bc4bd89f30af6) (q (ReplayFast.packedGroup 6 0x236a492c017232d248e00b91de9243005c938491f802e494a48ec017248d245600b91949227005c8f64911802e4792017c017005d01fe00b807e8e073cc414a909e8643005c381832306420a1c9f1490fa192487a486c6a3048524260a681308db7169436d49078e9e4e62274c16709d124160248bc6846700dc119461980521862471c72d2fb923563a78bbe91731c644f643f180920fc2456c0e515c5229624789508eb719c43ad43ef87de4f4243ac6712889113e388844e90cf1174517405782fe015a424c24d2b9d02263ce8088907f0344ab8483787f6255240cc68b171520560bf9738900705fc9e247cf82fe4eb23dcc17f26711e560bf94a4869705fc1a5435182fe0d421a6c17f06991dc60bf95168edf1c4440c476b8ade39f23aec6532f391ba63a797008dbb1c5484e46378cda52d2319d0631a91113e393844e8c3b0facb44409b8cba026a00dc0392b55003e0bf94ba800b12a4b0d87cb014a0014007801a8c1f1084ad145e98c024d3a2f3c17f240916de1b9937c8b33417c20491268af71d749b24577870e0dfc08b968e8ae3019403182028a6f41dc7ac84dd20dd0d3e0bf834e8a2b021c06887db0fa61fcca17850d8b4e05ba274d53f0405139e273856f19b1139e55a8569157d0dd60b0957d06ea050a255c5af0b4e2b621fcc01728e50fc6231806e87b300cc5c343b38fb2219405d800f088d0cde1328165066e0e72194c03301b61ef217dd7ad0b890b7602485710ac656d2160c37d27da0e0215fc70f0e32343a14cc70f0e3649a210cc0d72b6d085634688bd10ee14549ca4209914620cc396838d295a0d8430696c483930b2c16390ce82d73dbc7b282c51f1104d668e87b91731048638f827b026a22942038438813b0274832840720a5027620697cc80e3119c218406f806e506a036c56f22d901ae0a7813280af0f3c8e240418c761d8201fc683007b0acc15c8209044d00ee7a99033058e40da018c1a9033a07ba00ec017009a4bda00dc039095211949c340198c9e196c15d40178c6e006c00c8017003a3394497401b802e339400e894100620074483801a806314341ec401b87b21c3c1f2827f003a005c192803d007600c401f9593302a23c447588f70036228c8e587b705c20b7c1d783030dd20c3c1888a9d071210443a4846f02b2482c3de87bb0fc2200c3e48121043255a477b401d84f20f6433b83b300321d2c00e83e507d224444d88993144e175499489a511e623ac4db97af2e0222f4b4589a3135e30744d9401d85b60f6400c8017003a26c498f8389153a0c4c4c98391136d007613c82db07b219dc00d95932652289200dc01711d623dc8e587b7075e103c18183891539006662d8017813a0074038816b042a015c035860d002e292c515860f147e1144a09401782d60afc10a86dd002e25344e489bf290e19a447988bd148d005e035816b0082005c49e89370c2e250200bc06b02d6005c4b2895f0c2e259a00bc74b0082143436e80170d1e1c6c10a95f32cc6145c4e8401784f205ac02b8017042a1b7400c801b003a275c511869b2d9207242438a172ea2248a035c06b00de05ac17f82bf0dba027403682991392010449e96c9074e0fc214cc2c100d601bc0b582ff0dba027403682e305ba0e9c14c8a4e808301ac037816b05fe085401d803f008201c434282b70cc614ec26742ddabde521a160c16b042a1b7404e896d12ca253c33489e7290d0afe10a82bf129e05ac4ea868f013a277433a86dd290e0b8c47988bd0a3a1ac215fc16b057e259428a868d013a25b433a848100d601c410a84a30a6e015c36e801b007e01bc16085a306520bec4798877117a139435684410c1a0b74a09824312c217cc843432980821b7401f90a3007a3f2c19384e7225d0b0602b82c10a4205ac15f89650a2a1a3404e896d0cea1b7400d806f05f623cc45e86ad0c1a5b44aca890c85f719d4a4242dd8bca257a160c16b057e259428a868d12c202744b694c912cd0afe16082be859f138c88142c18cf209e4167848100ae1b740b5809d05821454525874b237223cc47b96e30f6e28d429083e11a7e0e4cb64840e858301ac0b5806f05820bec0388215094614dc00b80c70dba00ec19482dd0af60a541fc8ef2865319e413c806b02d601bc16082fb0d3612040388215094614dc36e809d007a00fc7368fb9212239a419483a12d72232447986b1243a292a167c06b02d601bc16082fb0d3601c410a84a30a6e1b7402085a30a260b3c1fc82bf04f20b6c73690fd1cd25ae447984aa857f0b040b5809d127a0afc4a144ab807e01ac038816b042a128c29b90910dba00f47dc832900ae02742559109243a249c2de85a087f300f401d801b007e3bec78b8f1d064e0b2c1638f18859f01ac0b5806f05820bec34d848100e208542518537002e031c36e809d007a00ec01f80411f1a3bcc7af8f431eda13a42558295065221d49d489428583144c0b5809d0aee292c33a86dd0e361d2c34d806b00e20854251853700ae005c063806d007a01bc2bd82cf1e86368c19393651ef623cc475970526a20bfc1ce89b31eda0fe41608f86859f15dc0b5809d149619d436e871b0e9601ac0388215094614dc491859905960b3c2db97af11d64d922dbc16b00d601bc17f8e688b3305ac04e8a4b0cea015c36e965d2e5a26ca2bdc16b013a) (ReplayFast.packedGroup 6 0x9bc1a743f188ee287a093c12707e21f8235ac0d701a23bb2359c6b50c6a1aca51ec3e907ca309a51cd0e7208a102487d4a3785d20b8c5784a1f81de287a51ac2e905c62bca519c4c12b7d28be028847100fd28b6135835092ff3c047f2897f1fa928ae0b0963094530a540554a2585d20b8c52f499f852a267a511c0d301b23ba250fc34123a5287679083011ee9024e02480929433034c06c8eee942f03bc29e4a1583ba4a124d2c67d2ee9268e4d289a2942700e49c34a0f8abe281215ec4650579091e232841b048d28263c787a29403194432e84ce93ff036c3d887bf0fa61f2cad9851301490ce60bf83390e1527ee02380431e9d27d64fa89fb04ba093c86149fb93ea42b412990e493eb094412f825b216927ce862824f21cd27be1b797c8897312e405a444d8abe563430a844c919b314469f88cd1759266e69f851d0a2e32aa1c6c38d046a266a006c2c7001927b60a987c093d33dcc26e910693cf095c12d9094800b119400247038e0643d24f0c75104fe1a3cb49973093bf18fc9ef46e18cee09e43a584870d36277c461888f11e64b54370937093bf1bac36f94d293bb11dc29e49d785d22bb24eac16701e60fe21d0c74f0a3a120c35888c911165f8c1d049d18f3a4fba4e7c15502b2056c7d649cd8b42153c21381b50842133a4e5c0452bd602ec00087b0939303bc23b95ba934311ec4d0420b8416183c385491f840e17f4027847923f20aa448f95ac938b03eca9649c3822a53524dfc17f277926f64de85a90b5a2cc24decb430b4a2cf24ddc5cf204526de2e78fce93670134027837c9363013c133807e935f4534ba29156935b1a3c3468689170926a62a28543164526962d485ad17f5268e60385a51801267e2f28990826b2fe45978135190926764ce8ad90b4a2b3a4cec5ad0b522b124cdc73306c126666758cee932f16bc2d48aa88c7718ec370857c920f241c44649958a86510a4c9c307075d255624e895491db1744476876093232d142b78b26931b16ec4a54121860e0482453c66b0a3a1ad2439c483085e4faca5788a70b9221cc256461d87d61ccc186861d2c7623ac3b046238e420c1c2a040138be6188c45a8863100a1124009823a931701ec9e3498984da09cc1a748f58cea23d4469498783ea07dc0ff814093070c1c5f44981966630343908d1892ff0a54ab4497b884210ea4bcc595022204b24bbc26f04d60aca4b9c26306e6588c00e496f90160d2c18b824092db00cc06c920a92730394aa4490b81b656da44fc7270b521df2441c3c71dfe1c1c191894c8c8716749da463f8c8618fcbd94247ab7212a41234881820605ba43fc82d0b525df23c1c5a9105a1e043c1889127fd202e189834a801b093c7db87d70172002c006880a90fb074cb46486f82062faa3c2c2690695191e399882d112216a43a685430afa190c32387852ff623f2417c47309ea580a416c5a91206502c3c187810e621a645d147c384f61a2c17497992d3d1d6e1f292b88e7f1cfc3ad85a30d465d1c2d2876f959615bc55a475b8e7e169c3ad8a2715ca15bc55d475b99ea15bc66d44d987ca13623a1c7a72f611116ad9808308891cfe2d485a5305d1c4e29695228c4f023c05a423f847e189c39f463788f614f22f7c5a5174d17b62ff91d889b31bb413f874b0cd21a3c171876111e623ac47b8821117a230c8e587b72bd20b4cb9896a52dce104c20780d509b2094cb774509891e53b407392250a1116d63a796568b0709ac1ce455787ce48cc47e88410f661d7c37191b4866700dc01a833289630f94b69433187d616d2195c90b0662285444f8a3d11f2322c2ce8037065629042588987098e520433d8939146609ec31b868b2f3112c61958a4112160cc450a889f147a23e464589ef0aa228da195c557130e12c41954557913e28f41988a150b3a287401b817f29025e5c49c8a33146e0ba43b7432b913e28f41988a15143a242c47c8c8b006e00e401a8307065620b497e91b30b0624e43339613146512c61c98a36866327bc3ad8987143a1c7c2ea84b119160c1c3a78037007200d42a18557110221f444192fd0f8620bc2f683310e8628da2c1c03700721c7c2f744b1913e28f44f78583115212c44e286711439160e44f8a3d0e260a1c1ea8033007200d44c38583138a02cc2cf8efd1e6e5614a084583913e28f438989ef0a861c842ab8883105e21f4444828707aa00dc01a858302d20f1c1818a3707260cc2389c03912721c4c4c389ef0a861c842ab888125fa46cc50e47139272227c51e88a9138a19e44f784b1913e28f401980391152271424184b110de21fc4b68713146d1d6e44f8a3d115227140198037143a1d6c4f7496d8a86155a4b3d2110b610cce43f882b0aae1bbc199489f806e00e444f8a1c92cb040c0b6496186b650820bac0d9049e4bc43da4017802e05d2164c0170591257e00b97a492bb005c6914959802e5c624aac0172819254e00b964292a3005cb4b494f802e4eea47cc01711f1253600b93e29297005ca714949802e538218ec0170639251e00b92ca8633005c18c418d802e06324a2c01729c9250e00b92e49283005cb05493d802e4a8a49dc017190d17ee00b85fa926f005c605458d802e163249ac017247924ce00b9254925f005ca63492d802e4942495c017268124a600b934c924f005c92748db802e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0447e88410f3e2ccc2a04bf187ce59d4a40870d0a8216a4416889117be468c4698be59bba2fba5efcbe5195a32ec2a88bde97cb16a41f387310a8a1e0447e8bdd17c30c1cbaa4bdd8ac62f722a0c541130733f45fd85511a5d15061f38983060e15a42a08d0e9307158c5f848538ea2260a324c64917c11e7e6018649ac6626421b1c3631541140e649856319090d8e42983630c921dd437b8503181d192642983e70eea1bdc386817f0a0619246ec8db50b462f942a88cbb16721e7c6734be5995a2c8c3cf8cd68c93140c1f387310b5a1e04324890118ea158c5ee8afb2f7e2f9263ac5ad07ce1cc43c088fd108258cc18385690a822cb2635c17b0b290d8eb3a86f70a06375c1b18c0f9bbe31d46358c8918f2323c60792192995377e2b185691901375e1b183e72cea1bdc28194811bae37646da85a31bba154465d8d3519ce532c90c928a9bbb4e241db8b8c9bb32ff42b78bee9baf5204b3a86f702f6165423f85630b5a0f9c398878111fa21044808dd717ba5fac5f94dd78ad2374eacb8b949b93158c6e1c56917ed214e0bd88529b830a548164dbf8f4e1dda495c07700f604b44954aa1954234242b485631a5936f60bd97109b6b41642e591589b5336d42e58da89b6b41f42e490749b6714c4297807e9b5f01eca334da18d7636826d5c285005d36a62e7917c9b4f41fc2e591889b47302c0f84da18d8a367e07786269b3b1e8c8ad44b98d7612e26cbc67f24e5365632986590dad364602e842b1c82396cbde8d5d2af52f1e12e8255049e422257cc327052a2be2319c633178e4132662d51f1989361602e842b0166134a4efc5a913bd3606a4a91b72815277e2a189de89731b14332419181de12e204cc19115ca044c04c4d7b8d42143a6b8c05d08d211747684bc987220e4c5e44d6da27e10248b34c31ab2e4b24b9548ed8cea144c476463b8ec218ec3af43318e660cc2397c74d0e5e4e0c9584893896e1b5a020cc3107ce16a43c1889311fa15f43d980409ad719f4bbb4d65a396358e1f2851e91ab4ca433788d511e523be92c875f11d622248ce88ee9aab0f9cb1991b70f05191e1f586469aa723f43c1479f8d2e19e413d94950f3e4b14372935e944325c45104d4d89a21244b704d4989be136c7aa4d338cd257c45184d23a5f21682686d337058a0b2c7b34d07883611742254ab3a3f20f5c90244ab895642021d9c8dd07661fb250ac1032a59265e14883de863b0c741c044ab8956265c55943218e0e0c82002c0db0009243e345890e8aef1c242bb495f83aa257a0a2ca1502890c5e0c783168e271a84389486f82b221ba199c721066518661e6861899ef02548fa421b849a086a1b2c6a106c92436130890c906f16f441b492d8d1e5b521dec3bd125933d601a93c087b3035c1ec4ccb87d234324a3c685128d2a2e1f483e515152afe33488b8947303cc29d41dd83ba027604e8a38953b2afc54e4881810e2202282c0db0a092cf659e8cca99df0b8c1748aee99d705e40c285c499cb034406b8ef0862f4d7412483170695338e8c286b099b7199c33689909997332c6624cc1998245ca66cc3bb233602d2511c4c50a6525b6231896c8f2f1e5c3cc86ff27ed1ad651186b4999f16840de4cc189c63e52655c94106a1321e06880d71de9319eb2a854e94e7124c95a46898d121a3c5394c658dea1c1c3828928944703745114c618296055c7fd4c5fad3a4d7415b4c5b86ba0d6c8964c53a0063fac1ab8ffa988f0e2cb254c1785c657a20e4d30d245905ae0e4816b182e43e20a6c6a90f5100360a6800c811b023405a4c3d818e07c260fc5890b410b3e1678f6c983b101c81c44d38ca219742694c1785a242ca608c285122930364a0834c9817042cbeb400d86b60032600c317069d2fae02480451fc12f1eb868633081644aa486c20712192b8e156920e953b2a74571908b04b243924f6d0671c2227b46d84bbf881a3c820e4c1c902d52e9e2479680945328a482b4a3f947e415a15dc6510cbe0aea5c5c29f055e19925c3c6510cbe0ae25c2c13f2e8e05025b4d53f0f2a5ada5a2c653279d2d0e32797aa967b185c3098cc0964f0e2c61a4ae985d20b8c5744ad99fe6446c1ae90b894eb194c53a4a3f967a4482161d4cd147e1034205912885270a4c1618300855706f415581be94bb41dc7ab84e320d9089e0a88a5c832300940c8405f844e017c56c4a4194822c9a59ec40922892cc6024804520092a765718a9c948303745204b279482038406c8f1095e300d401b80331ded2b9601396c095b735646f7899094bf297c56f861315b52abe557912920020d6c8664aaf955e3fd41ab8fe8955f0d641ae90bc955b0d641ae90be955755b42df94c294bf185c6b5419180520642514ca5f2241286e5588aad155e29f450d8aaa886f11a42f2843714512b8e12e825504b62afc84b4a9d957e2a7204cc099005d2b662f0870a957f48144fa4a9d84ae097c8494a5f881a43b252dc7fd043929560228a5494af013c131807e942303940af8a1090ab1bf4acc4437886e1f2a150c5cb054110de42a843694ab010c7a34a4f81b6033c7cb4a4d8d4e5d04b5f4a4b806a55624b0c9611f710d061a080b492c343847f789612161291e134826f0691290652080d701be3c72520cf0b01b640f235ac6b51ea2033c7854a3fa1c2102487b4a1f84d2) (ReplayFast.packedGroup 6 0x2c7a58dcb51164223b458d4beb89263652532d2ad173128965128a649663173c8b14a859662173c5f5435998a60d6472648938cfa224c332428fa60630041474a7b997626ca4f9cceb13e529ae5358a7b07222a1254bca970ad22a42734c4f926c1399ebe79796929b03cc8f3401f804a007c0118289129939962398e5898b7434462d900295c71af45714e6388ee14d272cc4c529ed395e34f86a10b8d394eb7b97a89ca3094c0494e4f84ae097c8554e4d86ba431271fcbed225933ee0f5809c878333ec1e04ad99c7e2b647fe835b218d321ebdb97bd09492a2e6438a8b1e29392e5858b1515e609145a44d0d9a1a43ec85b82d11ee5391632a930e9b2b3654be397da801b402486c913f222600347cd4e3f95b20d641ab8fe69c571804c1d4e1d806a00cc77c4dfd806a1efa6a4c46f08ce452a580cb011bf933060ac8e3e946b28d469f4bed9c3a38ac5fb4bc996aa0e4c5b544df89be3302593cbed17922c9a26fc4db09be3e4252ecd4914b938fe0aa814f1f412c162358b049c771d1c821479f82b21e7a581cafb0ade2c0a27fc0c7051e13fa71cc4df09b63daa582c46708de45aa57fcb050b522bfa6e0cf0f1b8240e2714c0211c510ee61f383b894b329645004b978ade2e5a693c56f1a4d2ec63098617176138de2d3905a9c6701240218f789603172c2e4905695d32ba45804e2b87222f2a714c2870d062d0c5a2866497fb2f341c88bfc97db2f245f64e2582be41ca01ec685007938761c583931881386e89e85c9226d386623984f29c1716fca2a4e0987160e4c6264cf98e6e1a5467c4ca9add632a2701c88b11a537fe3938393060e0f9ca5c94969977158c65d4dfda2a6173c82d4907920e22ca6fdc3fb29a21bfcb9f494b87ee252a6f9c1d31be537d602580511af50e061c383812a7a244a59bc2db166d0bf617e86d09be7073c2854de18c260e441f493850dc64f5a602c5d70d2a16d25e7cde1179e0e4460247338e621cca67cc23507d20c141c5883498f71c3c38d8bfc9837350460d8cf9178635846318bd318f537a616d8279052d37861c98de8928b233ca0c9403163524ce0c5893312891cce3998de099fb33f46f8c56f1a5d37a6602838b18a12ca669096cd16511cbe2eb872e88ff516c358809f08fe48e2689d7212e61141e28384751a25379ea1d8d40982f09fc1f28c168ab30f8c2ac4de382c241ca1dcc3ed077137863938c4c8ab31c3c2ac4ddf9e66377691794189bb321146b14559861a156246ac5d511a915668e896470ab220c44714c7b860a31ea6ebc8cb2d4912c618683910961370eafe922506c90826182820898f71ce411a83e9258631ea639c38b18e5227644e86ac9b7f168c1f0894b8316539c4a54d9d9ffe15748ae42158cd608526cbc8b127b934c625b84b88b3316648a34cd799ae416a006c0d30019349632b982b0a1d344e32986590da1335e891840d21e126ce66b856f19cd0c764d9831c99d7094412d90b69517321c0678f5a932f00cc90587bb0fc21f24b7a9567064a265a009c2530025280602e842b140129a65458a6894d70e4c1c58a9694d329ac1f18a688b2b16342ca476599d615bc3b24b87970e0ce41594cebafd234aa65dccdf0ad2335a65cc25b04ba449208dc07d00f2046a65bc70719e60d42649c56916212f765ee8c92995b1b3c4ee47238e463202649ccad0ade32ea63fcc7f191315bc2b18bfc98ff370c5f74c0d90062b946064a779a4a29da63ac33f074d26ee4dd901097c33c542e78f3a85430a845f04c1d88ee56b2608c085010e3bd2607c6c70d7e57da601d0110b9640a208dc91302352fe607991da97e3149ca824be788f226c25f2c31306991b3607a86cd0c6d2f867d5908097bf03f4aed96f497bb15a42b18cb2977f415460e904696675ab487a49cb977e3c6a4dfc757093230446cb49a586b224224c1c3190699253e7e889c7201110f621f843d00fa56023cfc14f0f3d000eaf589cb0f621f5c00193e492571dac687403fa90200fa3cfc15b1fb91dde88885cb207d1c7689e8747230d1c3603b95f48c9f05fca5045418ade350a1bec56f15950d8e1a1856f0ac62e8a1a1cb950ad22e320dfc47708e610a20c8d1f506f904d613297f4823b3a846ce811d026a0d8c6df86810d06195432787531b6a171467588e1037e0f1c17c81910dfe1c2419183430a810d8e6ce811d026a19ec3bb87750df226fc3a984e702f24a4c8e19427037e07041e3839f241a196c331828d06c636a40f88da101de149c063436386c6367cb5d85419452173c82c43638b8207b42939539134906464c58191038207140be812c8323064450b8023125504d64a7811d9b3a139c1b1811d026a31e42b78c8e826b377c08ecc7f0a8260bc2a085630c9234745fc81350baa0c1c38f86831b6a36fc2e08d2d2e92047465b46499a26158c698454187ce192434087791b7e1c340bf85410b5220b4448871d0f3e260c2a187830afa23f43258841132615bc5fe498396462fbc6c08d048f3f0f9c41688910b522f942a197790f0615f447e864b1082264cba48be68e3b0f9c2d487310a8a1e0447e8be11b9119265f88c7f07ce1e7c2d4882d1122192438e91a30f062c8cb1e8bee8e3b32b465c871d17bd19261f3882d112216a4398854511a61e0447f88fd108219244298bdc8f3f260c1f387310b5a)) (q (ReplayFast.packedGroup 6 0x3452166d5250df61c1c380839f2e3a0e1c63284f903da4d8215dc2cd036206bc0d58003033226149018b1d05766022166c2cd303d13a602e842b0e0e0d2c2f292ff198a39ea166c2cd0eda5422166c003059a0dfe0db82a5037206942018707069e1bec2748def0f5228243d19379302e0dfc02e842b0cba194469185bd1b9d13a6383834f0cae19446e344038bba02c4a8442cd834a06e400181b7059a0c9420144379aee35d46b981fd044d100e02e842b0cba19440d281b9036e0d4c69185791cfa38c471e926d1bd90b36a92826f0df6195c38387010ca254dc1cf971d18ca0e1c50486d12aa503860108d790ee5000e00180e1036a06dc0d582cd1832008421b42cd800606dc4ae80e10ca21bd43b981ab036a16742ee862903b632ec60c85e10bbe54dc16681290b8200bc060840316322eda166c5dd0c52195c32e816504e632a42e040e1800606ac0708c19000603840da82cd0cbe194415c8437aa9e267a166c65f0ca206d415c819f0bc24a5421b8175859a05d221bc6510bba18a432b86d7040728246ac8e16830f09cca2840e1836e000a05ac7070bc236ec11440038cbe1c1c32885e10ff6000c0cc81af0572261405a834d0452267c2ee896b1ace18ba05ac70709d2387c1a840038ff6306421b87fb10d602d402c87070042387c1a8859f073e54fca9e85352c0a135c00181a3133d000e735835300ba10ac2ee85e100065abc6ac880080070d541b7836d00aa551c0018b7f1b2502d63fd8707086e0084101886b1c3e0d442cf835301c2194432b86d51cd6387c02e80390bba1784a9f8cc32a420eec05a80812d5e061caa587b10fa62edc6d280b92b420b2c721486b8042374221bc7fb183221ac3fd865f0ca223b40d18e7f0572387c21b8e1691db21ac3fd82030376195c32887a30f521b542628e610b4121ae10187fb0e0e076c73580e11cfe21ac1a695191abe55844be486b84061fec2ee95a703b61c1432f87a31ba237d48bd928f03461684c0c84e68407195c3288df90ca2195c2ee86290dae5bfc03a8079198e06640d7898504051fee70288ed1c92016473581b9036238341a981a50eda017401c865f0e0e28243d483c91cda1684251852f0a62132c7208ab313ea1ffc03087bb10961f244358d770ff636c2435ce6b00ba21ac57b855513d9132e706835300ba10ac32f865105ce132c15b8adb064a02ac125954700fe0e6c71a4e6d8f4639862de84e69c83197c3838651056e3902724c76d0cae194436a87a891db38143b6865f0e0e19440ed8e5d0b1206e40d88e6d056e23b4720c34f1bdf197c3838a09306d23b61a98e6d03b60174215865d0ca24be42bc85a30df654dc50487a3064a5e0c73e8e311c82197c32882b71bde23b2720d26d1c7b02145ef4e31aa8636c2702c6570ca238146fcc6d31bf138160d88cc78bba331c3144c878e0e0d3c6434e01aa9e3062661c6510cae1b546614df980ba10ac5338d1f2f6d37d632f865105721c1c2f08df5069a08a457c4df58cbe194415c86571ba21b5470f8cc29ba31c1c2f092951b970d44a9b492984de1bec38287070e021bd4a24942d1251371e3688c8692fb1c1c1a7920912f9347e2ee84151a3d30061738c009b77387c1a64d7f9c2e3a742e68ea49987280402e842b0bba4bfc2f28ea9167a330a68fc5dd1a3d3326137945095f31c1c1a68cc9140201742158e611b7638c46bf92ff15f239ea6dbca010b41261637d87011309304e32f8651056e5eec4c8498583ae074c63245e580ba38c42f28ea892eb48dc027804d0e0e2c741a7919912ea26146098ea89443017421585dd1aba28825c1c5e10bbe168449d81ba80bf1bec38287010bc21bd45c1805e93db017421580fd044e27b26cdc15102ae36da600c65f0ca20adc02e842b1801362e7138dcb044e38126c4d5250ffd25f66d88ded1b1a25f467a4d839cd6374402a8e3d1dbe3794766806f0fda56326bcc26f0d9e58220bac05d007237e47208d7f1c6239847248467052a011c0ba499f9cc201746bf8e31133e3aa221bc1a31cc207f46bc84370cba17842ef85a1183e24ec6fa806900c614d26bcc1a31cc207f46bc8437894610da6bcc5e10bbe16846ca893a886f01746dd8d7f1c623aa42aa84369ab3557c7484b7f83fa000c6cd48019b1a35645228d1486e307f402e803908562dfc73587bb24361f745de8d73012235d2093c05d1b8e38044008d888157017401c8b7f1cd61eec3e4812701560f641b8412780ba10ac6bc8bbd1ae6360c0938d8a9c1b07f470680d91aed20062aa88009cff307c0d18a009cbb0174215865d0ca2397273ed5551aed373e5348bb68007010c02e80390f621f4c0018dce9b4b364c2e78da49ceb4a3c2d04e1f8bc24bb2070c1fd1c3e03847064e4d83d65132265c65f0ca253d42654e4182b2385a716ce410466396a6afce4d1abe09547164dd182b23742736c5e12a320f5c94a4e6b88ce01721a9c15906a5363602e842b1b1939763b68d229c23056c0ac8e109c9b357c72e4dd1829e37426eac047008a37526cac06900c614f2675c2a7297932ee33d94c09397272c7874ca9afee03dc48897e48be717cc5024c538ade1c8a600cd5d2fa22642590c6570ca21b4c5a386d696332c6458fc3ed07ce2c6e5b7856f16e92c66654856f17320f9464248ed963615a458c8b3b11da) (q (ReplayFast.packedGroup 6 0x15bc2178d5b277e25646a3406380be0174001951d1c42172c76e80591d9a106c234804903fa056401c8ee11a3e1b3c737825d00c2212c21a85e30eca54a497d89591255017e02780031dbd013e001804f03b63b82027c0032a39013618f8051009e013400185dd1dbe395476687290be501562ee8cb080971774314800300ba3b7c6e285551a3d005e7708003802e000c03280670e0e17840258021044a017c3b681ab06a20e9c8cc8c7e8097000c00b831f00ce197c32885e100be06bc0d8804b0a460ae4112899e8097005c382805d085606640d7805f0006197432884cf0b42165c2b885bd0f45005e001831f00ce178400b8021044a0194031806900be1db42cf8341303e3654367899e802f015402f85230006012c02f8203002d017e001831f00a2013c02685dd1bd625c45078ed28097000c0d2805f009601343d180a1ae86139a02fc003009e0c7c033805f00a2288202ac0030cbe1c1c02a80a1033e0f1ca84804b002e013437d87070f462824ba1932f1b9d0286328865700060c7c05086d500aa005c03287070bc239fc0dd943706a24aac4ba40a18f52542202ac0032a12005c18f80650df61c1c7248a0906fe4cbcb584017863e0144027804d0bba1aac5068a03140a18449718a448007194437a8003002e01540db81ab014203843b940a18006005c0d580550142148c15b40a1802e06d40554055802e06ac00b8055036a02d202ac055002e000c32886f5036e1dcc0ed8e2280ab005c0d580a1002e015405ac1b71c02197c32882b9133d028602a80ab03b60282055c7070dea1c1400186fb002e067c9f98db68143015432f8651002e06dc15c85e1252a1774314819f0cae05d436b4055836a005e00186fb0cae005c02a80a1004233cc0d7859d0362066465b811b233202ac4af879b13463a92055c0213011028602a8017015602d40d8819902362c7475685230141046e46d92032a4a45ec4af8553126d02d60558055002e000c37d87050e0e1bd443d8a0103324fcc2d0405580aa197c32880ab057202d402a865f0ca202ac15c80170e0e178494a83510236076ca6e8af882370154383865f0ca202ac15c85e1252a0d442ee8629002e000c37d87050dea2c840cc93f3057502ae0d7801680ab06c400bc6510dea02ac02a80170ee6000c070c2cd1afd028650084e8802f000c05580e100aa17842ef81bb1276005c050852314022e0a050c6570df61e4c4ce8ee480ab197400187052f1a02ac1528055023617742f08f9301420b3472e40a180ba00e47138ee71cb636440fe8d9b08d21ff45e8405580aa02ac152800301c2046c37d8707034a24a4a92930901420f6c1cf971d070d028637d86570f3601743d18e271dce396c0fe8469008e02846c5405581560a94070805d052201540938353059a321cc0b8e271dce5ef40fe8d9b08d238b21a9c0210cba000c382978d00ba10ac3288d22824f21ec201405580420a4405582a501c2000c37d865d0e0a1c1c38085dd0dea049cbc681a507ae5494b8e953d26120d4c02a8dd50b424d3c2518d7124360dc46bb42b79dca172c713412787ae54da070c0ab00061bec38287070ca21bd40dc81a327e6049c15b80e10d9e13143b985a0856f1784a1b811b0e0e0d4415b9199094a3aa215bc5e1286e1c1c1a8918c824f1c1c37a870500061bec0d193f301561784a1b81b90cbe008446285a0823721ec71140ab8cbe19442f280ab02360ae405ac0b5133d046e0558c190156000c37d87050cbe1c1c37a81a327e6046c40080b48237197c32880ab056a195c2f2811b0daa1314077870706a2000c2ee953d19b2396208dc65f0ca202ac15a80030cae1974070900b098a288c23983bb0a1d03860018e228157049c2f080ab04520c942f28ab32a8e06e470681a50cba000c382978d01c21db43d485a1094635ac52c8d710ffe046c6f68db11b1a33d2093c0e10eda02ac0dc81a50cba000c382978d0bca01742158adb00061684251811b8b96049a055c0ab0372069432e80030e0a5e3432885e501c21db43d4865f05220f5c15b9205153a383402e842b0b42128c6b58e1114b235c43ff921b177a10da055c1b91c1a069432886570bca000c070876d0f521b5402e842b0df6197432f85df05ce0adc56d87a32f02189419283cd09961f44a24954700fa01d43fd81e70236349429a8353094602aa3fdc36f07fd132e37d80030e0a194432b85e501c21db43d486d5034a06e43808c65151203a432f82e7056e1e8c31283cd0cba5e342d084a30a5e132a312c65707be537c1cf45e58bca1fec2f0865f0ca20ae494a86248ff7179400186fb0e0a197c38385e10dea068c9f987fb252a20060108e748ff71794312cc190e0e372a2f2c0e103b6000c32e87052f1a3972070cead01c206e46008f9e81c3000c070865d0e0a1c1c5a396ff131209b4bc681b90577197c32882b70cae1bec3c98ee52f7a5f4457f40e19dca3b6c2e68e268007000c15d80e103620b3475640e180060aec16680e1036e3ab2166c6cf0a4600842cf92b681c3038400182bb10f601646b88d89163a321c35495271c22017401c842b1c4e3a347738d5d03fa393c31240e180060aec16685e50ca21bd407045e580060aec2918ead059b0aec00181b7037206942f283db05991796a9282a510f6016402e842b0bba148c6ae8a6712e2) (ReplayFast.packedGroup 6 0xf440e2859f02f205f4aec84a30522054c3d1973b2509054e4fd8fb31e2a41ac81a907b20a6119412881530cb10d7e1e8861309aa0dc401282871dfe05e40be86850592133494880b306be12dc0e292cf0d9e456a1afc3d10c2613541b88025050e3bfc0bc817d0d0a0b24266929101660d7c0e28d4d00f622fa1afc6f507a2184c77f81792522586414388c5040e24f426a837102d253bc2cf81990e520d7c1b887350b8e12aa39ad73b14d6414a1afc3e1252202cc1e8829114861e8cb9d835f154e38dc55b472987a2184c77f8179033213542cf893d0e6a0dc439446f587a224f430984d506e200941438eff02f205f434282c9099a02cc0fc81c5096e1bd43a4872985421ca42e34749816607e41e881c50b3e1cd63d18729ae760e7a37ac1f901661a141e886131dfe05e401292912c320a1c0be84d5059224f41b884cd038a167ca7783e102d22314103872914861e8c148973b05ae0d7c5608a8f14fe1e8455c435f8dea2a645588a8715ae2b841c583050b4e17547fc90c106be241a37ac2d70dea1b2c53596d114361cd456885a722451cd62b7866f11722b5237ac7490e6a1bd454a473587161cd450e474995022a0c55f8a7c8e6b31cc1c5931f15b91ca61e8861309aa0dc401282871dfe05e40be8685059213340fc80b3038a12dc0fc8a73054113361e88eff02f24a44059817d0326067c096958500f613346d686cf14e6369a35ec0d7019e3d6232cca4f2435135632c83d10c263bfc0bc9291050e23140168269127a02cc394939d09aa0664ac1843b0e6a53cc35e47358d3e0bfa35ec5c705fe1af41504729a5220f4414388c504d203d435f82fe8e2f3cfc2e58f1482fb0c8c0be93788c2702cc1e88287282117de3478613113a17da385cf8f197519ee33d879d2f611c1e11a82db04f220d2076c0ed19d51c16081835d0261018e041803300c51c0634a8235103d1bee2b78aa31a7e346c56f46f58cd22a4c5468a8f0b4e294a328c2630ca11b7e79c847b0db711cca09439582b20e5420846d9a766600a1e9c67726e2598414b42e787a61a0c143817f062a4fa4b3c93ef29020b9c10f91bc8dab4de48d691ae8d5706dc1a7467384fe1d6c36f86e30dd23762332d4d107f61bfc1ea96a08aa70f6cbc34519a9660cbc3a481550ae609643e0851903fa1742065d3a50aa6032a32fc3f7131919763398217108a183440b91bf0111196e44888d28c9b175430b864c8caf4d8c2be45dd8cd21b6a05ec0bd0bb919469ae896e8c9f1a34930464182f24a820c4c64103122ee430b8bba8c832ed45d88bb28c7f0c345aa4455ae6a11522eec3b90bb9189e1448daa856f0adc55b4625ad1a06ea308c6a10a1517d612c909e8be70a1c1e8937903465e9a2f2c17f2cf90b3633f82cc8bc75af45a796b10695178631786d08bbf2aa456285f515a50fae1f583ed16c917765b683e316ed02ae055971e8ba713640218c168b2b09dc32d866324f257a22bbc72d27f915c651b8b3e8aa7025c15e450985c6275a27fcac7159223a453843218e321c5c68c401fafaa0c82001c003003d13a6001889289a7000c69844cf80062b8a265c00309fd12e60018e24896b000c6f144a5800626fa226c003181d0ce60018338888b000c5c544378006367a215c0030971106e001864e8807000c6d04099800602621fac00320e50ef60018b68874f000c52643a18006270a1c6c003123d082e001820a86ff000c313437580060dd2154c00305510dc6001926a86d3000c8f54367800658021a9c0030f9d023e001808e8683000cacd41198006046219ac00306690cde00183668643000ca74411580060452007c003001d0c7e001879485cf000c1de42dd80064682087c003021d0b3600191f08593000c83842bd8006199215dc0030e150ade2b78ad4854b4c8466f4229804e00b424e89148407349c69f41dba8324fc4a018cb282eb1e94807412982ca0cfc9554127a2f64dda08dce0917f904462d18a5c81ff165494b40e197e21b6202ac30500a902d607a8cac8163033c22240138d1e004a055c67f064101a637e857680cf0da419b4065896a3072031c04313fd017e22f82dc80bb19ac1d0405982222732010c02127bd01561fa838c809f00d415e404d8a521422025c75911050086320863e802f1184226401387ca484a002c4630025000e0268021000601742158005154a134a002c021000a06a402f40058bba000c4ac80051dbe017423380390ba63714025855502aa015402c8d8709523b5400b86cf1cde239c02780d917aa3794031953513ee348468c8d0f110e1f042f1873501fe1f12031c02102be19442ef94f504d60e9470f82e726aa04ec49a40058006008400281a91d410016306800300ba19442ee8dc50aaa055402c8d87002e076c0588ed51cde12a40028caf13a60954263974b1969017e0018ea080b32a94010c04d0041013e001805d08565e84609402180ba10ac00180210946017ca8e8ee1009e178471081fd02b2172c76e80591d9a012403185551b8a361495f891d059203e409482291b05018e001805d1a3e006c367825d1cdd008602f805d17ba018c01080650ac615bc2178d3480cb0174001951d1c42172c76e80591d9a106c024815903fa3b8423480390856347c3678e6f04ba018442584352f42387ca7c4063800638842e5805d00c6)))) (q (q (ReplayFast.packedGroup 6 0x41147dd80fd002a3fc40fd87db0a2a1fcc88b816d03d64b820fdc0151fe23eeca48904502a20044b7a832503f6524400d90fb013a0b440b08a6d216d00567dd80fd292241140a88011010e034403387d70fee02ec0b6816f002a1fa43ee809118625bd200ac01104fe1a6c0b480b7292204bc0f783e101fa41140a88035010e03440218a15011a0c3462389fd0fc20054916950b1039005626b822f0462482c00a845b088610640e5c451220d019ea4890451f761f7c3f580910ac62852008c1692922411405b8e771ce620fc3eb87d50fbe1fac3fa8011045a072c7f881ef0296285404683e10e72019c7dd80912dea2654440406780ce439ca489045107e1f543e4801121ea0ac44f3909503963fc43eb87eb142a052c068804304c10ac61a2822305220ac4ab48f1e84c300dc2b387be80cf5244822883f0fae1fac0e58ff1011a0d54008801b00ce08dc19f833d0bc9072ea48904503f6072c0089491040b02740858a2a83970044a489045107e1f5c3ef8fbb02a25bd419281cb185202720fdc1eb0e6907761ad808c802352448228087107e004485b81dd212a1f5c404824d040a08e439b81fb0ee643d211bc16500360e720fdc7d50fea1f5c3ef9491208a39dc7398fbb02a203f404896f52b1605b40b785432ff60f8cb6341dda922411441f87d50fea1f5c3ef8087042607747dd815101fa0244b7a816d060e1c841c583e3081e20a419641dd83ba0d1487a41dd86aa48347f8835b21ce05942c14011a16e5244822883f0fae20243f58849212a02347f8826103ba004407e82371f7607ec4f94261a922411441f87d70fd602347f88809109242540a881571f76439c0fdc33f24190776a489045107e1f543fa80870fae202485b8849212a05bc0b687eb011a3fc43e487df02d202dc0ee83e103ea168c04e840916660eac19d920d1f760244b7a85430e42444c19681b9104e3c7c44492ef04310776a489045107e1f5c3f5808d1fe243ec0e5c1eb0e0a445a046c14b28ad013e3fa85c10af2220200dc04f08ba006c80981cb03ca1cd4822404f8cb2006e046838900363fc4a4890450b960d7200dc01b09465244822804f0f92086478f819b826e018e2629112809f0234a489045020601140ad824b0fd221bc4d28909222e43ec1ad81ed216e3dcc133826101a2446484a846f006e1eea00dc01b011a0e24125807500fa5244822815703363c7c027911700c6411406b8033068e3dcc2e6910f0a6a135cad987d70faa4d1c3df9113036e581c7dd910101fa10b2027c1dd009e444a0eec19b1e3e5244822801b049620bc0f4910f1fe21304ae6404fa92241140cd8f1f006602340ab801b07120d1c7b9804f0e5233ec7f8404f9ee60d1c9a381b71f76013c26b84f128c6146c887404f849601d403e8535221e013cade910083370234a48904508ca444a031c82f291d006e0cd81dd2026006c883808d0712092c03a807d03f2132478f80631ee6136c887845f2b9a07ec7f844db80fa01d4125808d220e006c0ee901309923c7c0318f732c0a1cd2031c0d70066055c03184db221d018e22f806289b714d426b942f120a1f5a264c4c9222511960fc8464899307e40468465871206e49a341dda226077488381a303363c7c264911703ca1192264cff10ac211940f08f7309c656cc3eb87eb138a067c7dd446583f211760468389013907760468389292207721aeccfb222d07ee0f3809c8037444c00d819ba922411200dc19b1e3e128c8838049011a092c0ab80d703f6443c25e910108ba006c1ec9013033e5fc20fdd1070092117c1ec896320261f4c0fd95b30b9a1e547b941fba20e27a426d87948337128c883808d098a13248879101292241140ab80df03360124232803904961ec4431801b0ac657420cdc4d7298627a2046d491208a023409bc5cf221d023609b807d011a3964889408da1ce04dc03e9491208a0234805911281c3066c809408d89ae09ac13980e1212a00dc03a807d00f2244c85b804704964c643509503011a141c1dd90131ee650bc0fd87d681c34464236846908c6443c8809107139253f420e80e0826f439ca48904504d6425401b807500fa01e448990b7008e09cc88c8f1f026e0d74382911703d607940f68ff120263dcc394846d08d2118c8879101099a441a394c0d7049601d403e87b12b9a0f643e9910f094656cc26b85348e0b52443d6435da08a052c0a88ff11f760dbc6054137a922411478f826b212a00dc03a807d00f2244c139824b21f61ca47b981370e923fc209bc24b00ea01f403c891304e609ac84a90b7006e52448228f1f21f61ca47b980d72232052c1ae957f0fda04dc382855d20261e560f191168ee706dc889475b9ee61d260f487358b96445a394c0d7216e011c88c80832b421f5c37ac1592fbd196680981992225184e23d89b08b8f097c049450781ae034478f83bb1ee5135603e824b08a2106450944cd89e24e42260c45f08ca441caba910089771304ba244ab8cfe000a1afc0fb070a0c9cbe042c984e624420e2c52b0a0d054e3098025050e0f4477f817902fa1a1426a82c906e253bc948893d016613341af8b4d038a12dc0a98a432695054e3098025050e0f4477f817902fa1a1426a82c901660dc426694ef25220d7c5a681c5097612dcb0c88c5040e054c2e585cf22a5054e9488b4d0166) (ReplayFast.packedGroup 6 0x234c647931516710b4e1b18a2708861aa4101847f05a60be41c882e307d200443c490df11520e7a169c44308fe1a9c35482030d021d5424782bd0b7e49f4acc83e1094a0b4cb66856f16dd1296354820308fe110c454922b0d1e0b8c58194b713210b4e6f082e30d1e0e4413b84b1081e322c4288821117a16541698511045a4f4c359447f8d52080c2df84430d4e132493e8a3508fe2c545798c47098111fe33685bf0d52080c2648a352b320f84353927d08fe1a043aa848f057a09dc22188a924fe0e2c25d84a5081e24b442844c988fe1aa4101873b16920ba425d84c1915249fa25dc4430716199464583e32db511fe354820308861994454927f08fe2c541c583ef15e511fe35385bf0d52080c23f88a924fe289c1cf86650d021d5424782bd04ee110c174838b19f212943c482f916ea0f8c86f44a588860e2c2df959907c25b6c5ba447f8f261bcc983446588ca199c3358c2c88cb1194252856f184e2dac617847f18a912965b28c23185630ec23fc5d506ad1196628856f1871117e2ce8dbc888b4cc424786a70eaa4a7498c8271285a11146e1445d8db2565a221c443144e31042b48c368887289c216c563075715bc626439d962e1d7a101c0a9040602a41188a27280e0e742b18ba118962c5c9f8439d987e2e4cb378d16870b0c1c31f4339891e0ce2054c5bf01510dfe0bf894105750d760598ba686af147424189e0868b208400943398d0a0af2196ca3502190b1618b90ae85631cdc171932b0e0222bc31e8dd684c323d45d6423187f6289cb97839f29a21bfcb9a83a909ae0ac4118826102f248a41e18249036206b40d48bd32256405c7938fc1010a03f40b687f70ff21fac3ec95b31efa28447fb8aad13e109861fd82610563534437f83fb2e6a16fc2478e0b0a4e0d9433e922502f24be41e142618b7e20dc513972d02f207cc0fa8c0b0776333a118c3fb1c160ac411885bf07f656c436786a72e5a05e4b5e92a103e607d43318b8524f63294015807d08a908c62df83fb2b62382c15886cf04c25cbc2df83fb29a21bfc513839f106e5cb40bc8945078606c447588891c3608c408d42b184c20fec70585bf0d4e289cb97839f29a21bfc41b87552e5a05e495083c30caa198c389894506fe23c4475882b11120ac40d8823102362d9c5778c7b16b6438c96b8f2685630fec41b85a10c65098641b85a12e5a0fec705972f0b7e1a9cad89735106e289c13092230c8109861cf82b1179e09842d2811a84c30e7c8b290d704c20b441ab86cb1f3202fc17b82690e3a429c93f8b0b042e3152158d0bf22560b1487186cf1c3509868b290d7058a4442118c231046f15a45d6423191a615a45bc422f8cd614746899596840b02c460b41fb8d560d2a028c05104521162001c67f0eae000c25241e5893205ec2dd8914809f013c20040a98f5202a20eecc830ade329a0e5c5e7057507262cf941e807b401cb41847701663c1c6d6803c833716a44478901182a15f209bc68b0cda0ba413d95910f86231c23f411385d2043617c801081c31c549d540bb96624192046c1132785019e307833880c7042c0a0401b808e4dca00ac6a105b900462739491208a00447b98015011a404a00ac0111ee6019c88780e9292241140318f1f01ae00cc00d87f50f9200547f8814b008a040c042821902da128c417910708c256343f685cb2416445c0f684f92c0a2ccc87d97c708ee0f8c88c9101021a01bc1298fbb212a0ac485b4067a922173c8224063a922411409b80111ee6019c00a8ff10abe441c031882e80cf5244822813700223dcc05d80670fda219425d882f2202441c43384d7298502eea48819b208902360f1873480cf00547f89491011a411200dc0151fe2524482287e90036019c046c8dd142a03847dd4067802a3fc400d80111ee615742af9117220e1404a61401b8036524482280111ee602742e581ed222d006ea4890451e3e1fa400a8ff100223dcc00d85cb222e078c0f6901321f62ccc046808506aa0f8c738896500ce1fda00ad491208a1d6c008c0112026524482291130e0a445c0f281a5166500460ee82051fe252448228015010e034400d80110fee1fe43f587d9142a023405d83550392439c0b283a48393135c1aa949100360e241ad9347216e0d141209095005a0e1422d8443039500460ee9491040a3fc4822814b002a0344021801123e650bc44287d70392439c9a3838f068a098484a4011840a3fc4081808702da077400a801121ce072619e90f48023004434d81dd064a08147f88103292207ec1f08015208a03441c48231268e1fb41a2909513ce0e140e485731071072613f835b03924aea0eec011045e1a6ca48904503f608147f88169016e07c4027810307c2005404380d100364e2c87381dd110205b413f8237103a0b4c1ad8251065a565c42388912e5616c461b432d907215a45e6423784fe222c420972b2576565c5e541dda92241143fb87f90fd628540ee90b726ba42542b383848463023418681dd245a4c3428f422fa92241140fd82051fe205a405b81f1009e052c00a80d1008647cca1788850fae1fac11b90e703ba0e3c85b826126ba4252027c14b01a20d541fe808d110a1fa426b804e840b07ec00a810b13de005488981b729224d1a0fdc015002205a405b949121f607bc1688205216d005600880872922)) (q (ReplayFast.packedGroup 6 0x18a425d431d87fa1cf434087530f16074c15e849106390436354810c8cb34a4c27341c982be4d52086c509021904de5ee81c90d521dec3d386811152167cbae8659026e2f5c36e8c7c8cb31aa43bd87a717ba167ca0f975d115207245878afb07ce19620e4c6a90ef61e9c32d81c91659196e340975d1902167c09b46598726113c63e8641ae662e4231fc3e707da2dba1e9c27b07a518f634697a28c6f0fdc966462b88d611bc8ba462781d20b72307c55f2989180e2e5912282271aa4089437f8a7e4b521b2c36506fd000e1b2800283cb0d940f242e786ca0b9a0a9c36502a517ee1b2865e8bef0d9431340ab86ca02aa114c3650451178e1b289828bc30d944ea458f86ca24ca07fc36501fd16361b28c0c8b070d948fd411d86ca04722bbc3651b6502661b280988ae70d94655404b86ca012a29cc36511f50fe61b283f88a630d944aa452f86ca254a28fc36512a1146e1b288f88a2b0d944a4450786ca1d7218cc365063113ae1b285fa89c70d9449a44df86ca1d9a26dc365124d134e1b288da89a30d94492442186ca248a1dfc36512410d9e1b28914805f0d94017407f86ca01fa1a9d46f0aed06361b2867d0eaa05fc0c683670f1e1e1c1a9858d2e5e4f9c9f485c30232149c2a783bf08424a9a1b3c3670d3e49f427344b78b9e442a1e5c5cb0b9e44e21b8c5cb0b9e45821b3c18d0f124fa40c683670f1219f41b883bf86ca0a2c14693a32e5e5d8c9f383cd033e303497683ca86e3198c2688da9032a4f9a1b3c365031a1e249d1873b0dfa1d5429385310a5e115c1b8836727d2198c146858f2e5e4f9c0cb819323b630321b8c365097a12dc2698429051a0a2c30c802e86cf0f346da418d879a063434f867d0da61b5c23d8367258e0dc21b3c69f0cfa1b4c36b847b062a05fc1fd836723c60dc6ad38365062a0d341a5826d025636ca1b3c3650d3e4fe437e9299125e0d9a0c6c3150d3e4fe40c68eff2cf2178a0c6c36506e20c540bf867d0d3e1d541df818d057a124426d873b23c604642a744db86ca1a7c18a93f9128e0d9433e96bd2d620d2c13482f71b6601dc2f043718d3e4fe4944972f2ec60d9e2e183cd0eaa0d9c145869f06e24c6418a85e289970f941f18b62898741042e4903c891f1a7c15e447f8d16338a22fc5ab0b4e33f222ad75109cd111615a81b914e90fbe13c8c04872b14e4b95436586ca27e42b489e486cb15bc2b18a0c852f0a5c882434f8d1a4852162c4df22f10a5e7b884dd2215098617c8bc10021083e0ee823102e616fc0608443144e1a9c3c987990dfa0f84a1e8261041e0e445cb834f058a0a5a1a7cc8b1922326c11a85a521b50b1699283ef108e34f432d8d4a852f33341f78c70841f098410792c511ee5062107c2610d520a4414b932519162f741c884e3234a0b5c10788f2852f1c3c1c8941911e223dc45187b72c9a0e54208840f0ad215cc12e81fd12ae256c2614261852e0b149928bc316f209845d142c598de323c65388f519310a5e4238891048a334c6a088d31aa1091696288f703b5083e6cb943483bb16fc06083dd0e1505ce06080b30b7e0d944f595fc8183110c2df86a70eaa077424788a5048a4cc4293867d06ce0d9406082c50f3a08c467b84cb041e05cc14b83df07160d3c0ea8df315b10e2e1c8838b24fd0d3e89191210b9a411a0b9c1dd048a16fc99880c10eaa1a9c45283650cfa0b143ce8231099600b4513917b02e50b1612281dd0b7e4e7c222417382e6115214bd30306960a3c0d981b72e99091623f940883bb110c2df81dd08fe0a5c69f8391048a136c162973507c20fec6468c6d081e117c4278e03192d0b1614b82f9048a077426d847f0886289c3328c8b16e62c4c13c823519f22f6c1ed82c4852f09142df81dd09b6110c51386a70f3a1c2c9cf879907f6322c1a78b1516ea09e467c8296869f0e44645801123ae5af4b5890c50ade08d45b742458b7e077426d847f0886091469f862b0e164aec8e5884d07c6103c1c5829787b649fa122c44307c6136c1c8856f294e103c4278841264a2bb20eec1dd0b7e08c426d8443144e0a5c9cf834f0c56392c95d92c511ee233c5e182451ac10d3e22181dd07c6136c1c8834f09c62f721a7c44309b607742df8297273e529c57a824516950a5e22181dd07c60c3426d82970722529c5ee84e3081e2bd442788411ac50a5e22181dd07c616fc26d862b2576211442392c52396205c44888f7109a103c2098389071607e493f84eb119e35045288cd311a619e46a8829702f60c64109834e89d70774221862b25764b1447b8bdd28062d421a7c34b069e06dc3bb85231b51138e20792872349077611881dd191e158c64041dd83ba15a43878443072208c4588964916e1077611881dc89b715ac16d836289932cdc5d044bba21a172488a44a58b96445223fc6a9040616fc23f939f09761db425282f905a6528c5ee851d21d913060368722897716fc25286a905f2528c258d1090b924442252c6a905a611fc252870d0b7e1aa41018a2705a611fc9cf84a501e601d439d86a70eaa1824a0997f509d6180c3b486a905f2528c3bb44a58a7a18dc36d447f8d52080c16985bf0886289c22f866517ba1474335847f094a17dc645856f165112962b78aed2d9a2dba23fc3630d5228d428e866b0d1e1ac446488c71116210440d83e9119a) (q (ReplayFast.packedGroup 6 0x1b485241f9a1a601b4858416984660bbc0fe903c807f45ec04f85a317ba115c335851d0b7e0adc344866080270f743418021098e012c354873b0d46004cb68860b08ea59ccb1a98112e51004e351873b00420f74bcd8683098e012c354875305024e84009969104820acc13297268027008434183dd0ea6012c35488a92f3600fc2908281045a168c39d84c705ce106c29f816903f206bc159821317ba14742e88899112e4bf4410888b25de24ac9f58c9500262ea20b4c04b007e00843a9873b083614fc45483dd0d061aa4bcd817f050208b417382c10566084c5ee816903760cfc10441698a42168c351873b02d20e9c53d8481042a0ae4447857d12550ae62b78cf10afa21d415c888f068a2ed2160c02111521d4c39d841b0a7e1a0c1ee804b2f3600fc29085a3098e5ec404f81a3036a2aac5f28bdd06e619ac28e91cd2e860ada140c73b02fe522486a826300fe489c078810f0502106ca07938e85035ac4328422f867e45ec26981ba826b05fc01784a10f72043c2df9202807f1a8c39d83dd0d060084263804b0d521d4c01f81352da2182c23a96732c6a5ca209ac22f026a0d2c1a486510e1206d45c34135ac3e04d415a422f86da202a01fc68300425ec402586a9098e0f74a9086a30e7622a43a99691083600fc1b68be50356082436f8b00841300841ee87b90d06131c0d581b50d461cec454804b0d52138c2128bdd271e181c28e847b145100fe35196d1302258e2010c03f00420816b9684e680db1aa41718188807f008401f940518d2012a01fc02125261b5402586a907ba1d4c01f82d71c52068cb20403f80424a4c36a802102a6146c02586a90f4e59042e280110332522479c82a0807b1a3c13f864c804301b4010859d1256167c025856f24fe32f464c822f175900861ee802100da012cb3a86f7040a00f401f98050ade1aa4299899b22a100fe2b78cbd1a8e147421791512e8a452201ec3dd2cea1bdc010804b0d5200f401f4205804201b449582c109cd0086036802100961aa4b20859f0b3a32fc64e8c07045e2eba0e1c52f147d043e08781190375058eb958cd1069d01b6102802100961aa403681632c82167c5f18b7b2e6633520b1c57917ba00fe02586a907ba1a0c2cf80b3007e08242df96c306ba149421d8ae50382070c0b1935480db081402586a900da32045ee8b6f0b3e00fc34782e318fa22841ae420980961aa41ee86830ea6167c05993a7007e1bcc35396c306ba566419c852913d6585c313959d03aa0702102c0210096120c33582050a3a08246428b772e62232443684ad085e3282104c04b040a08242b789b9136a2dd413e85a5191d082628e866b1902269c4d58bd716de1c541c997311196228cb798c8b04fa168c39f852118460f84104427d8cd61474b9888c911160b8c347848300ba4bbc2c0827d0502151c2a497668573346c2b78c9e840b012c33582910a3a0d8c34782e304fe5cc402e88c9118e169c436881b040a5ba20cdc57f091615f2010c3950662008464c8c8100961dec354819b18de167cb20419b8b52346c64f4021866249fc1ca804b0d160f743418307079616a421684830cd614740cd8871117a12bcbf08981013e0b5c15c82770b6a1bac3728020885b012c3bd86a92c82167c5ee43cb9256012c3bd86a907ba59043d38d470b3e2f7428e842f135d0cc619883958b3a012c3bd86a92c810cc6025868b07ba1a0c2b7892b0662175433386170e2204dc8c5839512024bf445e85b50bd62d743574395a55a25a2198c56f009631f43208bf2863b36bc9aa42d3a4062fe4bfb42a5a3ee41a20eec3cb20961724827404b89ce502402581dc850f0e64110880a83bb07745504055a8de238a025d409092a07741ee828712564e242d4804b07ce1e0447e884100aa2f74454859f023a07e41528dd324fd0a966ff8c7e80ab24ac2d4938907ce1e04480882d1122077424188d3171a5dbc169404b892a0a1c495940907ba1a0c18e8bdd00aa3204682804b0549015649584830b524e240ee83dd0d06130496686372cf65c7c02583e10dfe1e0c41688ff10f231fc1b1856914f620cc45198030d3230dc220860d00aa5784680431da3061302143d409092a0f7434182870ade158c0368d2f0c6e012c2a1842d066229ea143d409092a07741f38287133229ec2b7856325160e54697428787ce502424a831d09762f72025c179050e012a25dc56f10fe33c224ad40903ba0f7428d86430b3a5e6c0bd86f30dee1be408e8591040207fc2d181d303b20e0405e8aa10e661e0447e884118fe0d8cacb84c089231674be54441888253142728bdd0a22167c05996e4863b167cba442d399fe21fc69c41dd87ba5cb4160879d164a07744e8870b26b25d5c0ec839f268e0b5c5ee8a7b06c60b4c3918c7f17da592a169c56f0ac633f40d0c1a11a690b06321859d02f616f437b8590807b601401e403f807e522c059859f0d0652246a6403f8166167c1ee928f007e3c1c412419197ba0434273850907fa0b4c39e859f11521aa434082f9032254fca9e853b288e12440ff81d30702353437c81ad274d064635482f907fa0b4c32c859f032218cc1008a390582268423b97470a424c6c20a90f285833c1c1fe873d0402074c4a689a128260b020c8c3fd0b3e1a0424a94470922074c0c8831c89230ff43548521082a) (ReplayFast.packedGroup 6 0x142435482f913222fcc68c8b9107261a3c13c90dd073e0644a5885a300b900f6009892b1322347409b8d190e4e0ba433685a90a3a11fa010cb952ce22fda009c0130d5200843d38260804324ac0108b2d007a064400c8b0715f61424b928aec807b24ac0108b2d0c2e1c44333874f0a3a120c2848aed114e1a3c465864d114609dcb268b0707aa593a010c2e90d520be41a1868f04f200840c8801907aa0e7c5f690dc8043199c2ea874f09065a4cbf0401991522f72009c92b0d161dec35480130f4e227c30b8901117a527cbae8bdc80272cb409b80130b663412009c4830d16199c2ea874f172a09e48d3923e801f0084341804b0d521d0c3418021098e0f7400786ff00260884a3e8351036a25da009c3dd0042003c39e86ff0d06131cbd887870f12004c1a6819f0356302c0f984e680271a0c01097b107ba003c39e979b05ce012c35488a908ca004c3148bdd0a3a1e24b5b917b05fe14f48aa818900da0282007c01300420f7434184c7001e0c5c18982870032243415281b506a100661ee80130ea60084341800f062e0a1c8fb841b2f360af421380290485003e009802107ba5e6c17388a900961aa43a98115007a14cc314800f06260a1c20d853f2b1e00641fe838717ba04ec2a789ad084a11f429791550312105401f856f0b4601a417983e506e2418201fc41500da15bcbf088c911164bbc678401980421d4c007841b07ba2054189801300961aa43418629115200f429981152f62006401f8a5f230100fe3c7957d070d00663a983dd004205fc01f868300965e6c0098115007a22a43548533001e106c00c810f2b1e0a1c40a8629135a01cc16b88a917ba5f844658a7b115e169c52f85de80e72d0c27180cb084a03dc23e807e8033205445f85c3003229ec2d385ab158900663548629221601b48c0400f8d060f740258021002600fc454803d022a5e6c17397b10ea6003cb678b45044200641ff86a92a4214cca44852f160101a62e5906c80335b3c1109345083e1aa431485330032464c9a1847d066a070a00cd6cf04422d140bf86a9013608bc17f8073027a2abc232400f804222a4341804b0d5200f42998115007e0f74bd8800f0f1a0064034400f8d060084bd8817f098e0f74bcd82e700961aa44548013007e119401e8533022a1d4c15e800f016201a43cd8077015902c615982210d5218a40fc952107fe02c405f80c300da0b8c5c0918081870c947f7910b2206158446b835b1f720cfc87040bf8566088419280b1017e06ac9e4915312c20b8c5c040bf856605fc0878a290bee109419a40b183a25124514400f8d061d4c15e802107ba012c35488a9002600f415490d52912003cb58843f0bee0d2c3848457085102b601083dd1152012c3548533155e25dcb5b82ff06c60b8c050c3e921ed01de25c8c0b1ad1006635480191686088486a94892d62070a034c0211152012c354803d0a66045401f83dd2f360b9c0348b4321aa5ac423287b9027a2aba034c02111521a0c02586a9007a14cc08a80132f360b9c3a982bd0f36032c4d682770b460adc53b8a69219a3e1c163805d17b900f60108211007e004cbcd82e707ba1a0cbd888a900961aa43a986a7015a2f7433580c3057a01dc13b892b0e9e120c034803d2e8229dc5348a9715760b8c460403d8ea61a0c02586a900425ec41ee80130d4e02b445482112f3600fc061806917ba01dc4958483057a19ac08a82e7052254841ff8629082a00f4285918103aa172c83c403d8d520ffc3a780a1017e075429e948922f6335c2d284c106c633fc01e8d0481431aa426b961708e6386429e8f392d6e02c2034c6a7057a05fc189841b144e028403486272a4260a4b0b40c38d4e05fcb678b45092e0efc09a87b9021e04643cd822f02ce0ff445f407780961a0c01088a907ba1d4c35486a7015a2f743358115007e004c17397b1057a01dc05080c32e82139a061c6a702fe1aa41f0952107fe601c2858443017e56740ea810f037617dc2128b8705ae068c0c4973124761652050c6a702fe0c4c20d8a2700d25484c03850b2d464d3a03bc6a70d061d4c15e804b0042131c45483dd0d5202b45ee866b09ae045401f801302fe5e6c17397b11316049c384816900ee01f423980a1144e01a416e95212c2d0286354827702fe0fd423283a5069a067c0d580a1016e030cba083e103460624036868f2e6248ec16a41a386c615bc2b182b11a7505a638486a90d4e4d3c85485a30b7e1bec15b41278ea6012c01088a907ba1aa4148831f06ca06fc29e84f31e725adc07480b1939602c47b482e306c502b614480ac822b0084454809f009502b624d82bc807f0084454804b007e027e28e8bdc807f004c02586a9004200fc151963704261a0c26381a3035e027c108979b11521d4c05683dd0026012c354862900421a0c454875300da455429981150d4e0af208ad7b1115205fc35487530a660d041df8115014102b63548629015a44348218533094a1a9c27682bc815b1aa40c48415167a1a3c2b7866b2fc2232c464886110da4facb748d46807f1a0c01084c7036a0f7402586a9007e291c913403f8d0600841ee84c7036a0d44189834900961aa40098127115245ec50b843f160a1c2405685730ea6003cbcd83250522583c15a948304ee10a401f879b036a06bc5ee89ef0a3a33040fc81692122))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c0e981eb01ee3852016c0010b923a6a000c47700c2397c05a8e1501ce00b4000803702c2042a01bc06327b201fc96880ef037500b601a80331b7235f40ae80ef00fd00060008ea708de018472f825d016a385409d8114800302d470a80611cbe018c6b781270002391c0878e97005a04ec12d82551cf238bc10387710bda082a016cd6f0bae00d401b832b026e36e471785ff005a019ca8b413b8092037402d85d90bae1ec4431844b0ab63a8c0f580f6826f00cc5198d7c821f107422984bf021d00061278000824f02d470a8461022b3a5c20e94750b963a8a087d5790c02083499f82bc81cf018472f80b51c2a039c0878ea704e6042a087c24b08de000472382650217103473c400181ba016c0008d9903ce03de2058e8e8003011c2ed85d7058e08e440288090f621f5c00080b881cf01e40318142816b11dc031894301e65094031808d1bee092c0af80611cbe176c2eb81d1039e3a3c6cc80d3059655c43eb880910b608e4723826517ce39e407b8ea680c3018474f8eab097a02d2070c26f024d01860308e1500ef173c74d406181e2057c03b8e791d36016c23580e114ae01fc723824b04e209a40238ea71c5e03dc01b88bb112a018419480d51afa18b46cc40e182be018c2ec847908e23a9c74b80f7116a218cb1286a51d4501de03181612d61018e03b8e47022a05840318e9301ce092c129824f1d4e397c26f84eb01c1039e0738db9006a018c749811502c201dc723804706aa016c2ed85d90bae08ec4078805101a21a4085826b021e397c0938e9b08d6258c3de8d7d019a037c06a8a2f1c2a366474b81cf28be135c224412788ee03d400e410f822a042c13583550bb6175c03b8e47047620140738db9006a018c749836f1d1e011c02d962f1d3611dc4a1840b1c29042e1aa85db0bae01dc723823b100e1ff40318e93022a05842ea8e2f04360a44085846b08de3a6c75384eb04e6397c1f882951af9042e1aa85db0bae01dc723823b100e1ff42ea8e2f043604541b580e706a2203c45d880d1b7200d40318e9302c2011c02d87bd019a14e4753861f05d65c7472f40e7822a01dc72383550bb6175c2ea810b241a18c41928e2f049a51b2031c11500ee391c0318db90216043c12686311c5d018e233811506de3a3c03b8e4706aa016c2ed85d70aaa028442f884b101a1f9411d823d049e0b4472f8d9901ce589c031411580ee391c1aa85db0bae39e4128823b100e216408a8db9024e3a4c09ac4670141049e73c80771c8e09441aa85db0bae08ec40387fd022a36e40938e2f17ca203c45d80f71d4e11e4a8b802d0875049e2ed85d5064e087208ace7906aa176c2eb80771c8e094411d880f117603dc7538d6f021e3a4c90684791016019c13691c0821f0d542ed85d700ee391c11d8805008e016c01c84670f623a7c0d581b51c2a035c6be40f78bae17543a3825f08de188203bc3791d1e0dcc73c835500b6175c2ea80771d4e1d1c12f846f0c4222dc45d889510b220f41cb8409080e0c9470a8e5f241a057c07882631b7201fc1938e2f23f20a9c6be80a11d2611c423b8e971d36012419440a18bb217542aa843480ef0de474783731cf202841b98e7906f60ddc6b780770576106c2f3920d1c5e36e41938c7e80ef0dec1bb8d6f0dee045c07b80771d2e11d42f440f786f635bc07b8e9b01be035470a8d99039e0e8207bc0cd04ce11ec4a186131c2a04e406b80d11afa55b46cc407788c2012403b83731cf2016c6b785db0baa03dc749838d101638bc90680371b721eec1938a5a81ef1184024835500b617642eb85d5007255cc030883b10d2212c22584350aca15541cb8b611b7101de1b98e791ade01dc12b825b022e38bc72f82070bfa47e41548507084d038674d80f10197173c70a40a1880e397a03bcd6f04a2095c7238e2f06ee0dec0e54063a8ee37da02dc5db0bae016c03b8e1502a2055c0a58db91cf2376c031835506e64834723946b0141018e03b8e150296376c0a88db9028e018a046c1c7011901de03b81551b7102862ed85d5064a0cfc05040c3810a02fe0d38d7c8163021c056c1931bed028610e8e2e813736e403bc1ab1d3d01ce2d584870a8a195a036c4810d1a19ac4388877117a230c257933b05260d3a034d2331b7e1df202ec3930a3100f61a7803d118d00fe29386a10cfa0bf498c403d8e9e121c32740218ce2085c439401983ee07cc07280c6802700f40bc892b002600841e7803d2cf24f5494083e12d0e006441688910b525c0c469803e802700841e7817f002632ec5504013807a0084009972f1a5100f601083cf02fe00f465d8ac3125616a402e889112064e24877405d925600844548bdd11a62ad201fcb8d235626a201ec0131579008601f929314de00fc949803d158624ac2d4803f2526003c02e923f1202205c0348b2d00423462034d79314c101769498a7e807f00f44958c7f007e2e645b28b950b520fac44d830511fe20ac419856906a6038201fcbed001e00fc6968b2d2d0e463a01fc00f007e310cbc98b06807f2fb4007803f2f2615aa01fc3e9165e507468e403d80260f5401e879d2f6a2fb41cf9126807b2fd469f8393001e2cac1ea8b9305f20b6c86e839f25262af2009c00f125600f400980192e5e0ea49cb8919122e09f4537401387aa00f4009803f1255012e06084e6807f) (ReplayFast.packedGroup 6 0x4534029805b0f810126019912702b65db4029957500b656f47c287bb09465852023c043203a0214019808d224e056c00d81d300921184048890524161f2c3f080a50946011cb468fc72eda562cb7a909f064a10f2023c08d224e056c23080330092024490587e10086407400d9477008d0246021901d010a0234893801b02be074c12d825f2d1a016c87a915f007213ac8ab408d8036074c04890cb012602348a3409383a625aca24409186e60994a6785b6811b02347c28043203a021c00d81d301320d1c758837502fe057c168809301721f5c048835527b20e8c7e3915f02aa11bc6fe4091811a3e1400d81d31d620dd404880a180ee3cc204cc0d3240643d2049c01b03a63ac41ba817f02be094cad7915e81230b440bf830118ae0a443eb8809109208ac84f40438086006a046ca11003500e68a6976d048d006e82f80912696456c045808d2ca2393480e9147003607a4a888624803705840ac83471f0a102c87a826f01c203d4275801d229a457c01c80932ae21f5c00d86f5219609641b99493213d024e16880a1219502360468099203a449c82f934b22b6022c0ac80912d1a3f1c0dd9511098a0d1c20690f501261b342b1915f04be089a04cd15b26963ac40ef9401250a162417d85c30b8a4d1c1bc84f7082e4354363809881430dccb11409b8522044a02dd12704ae016c84f4093a24e3f1c01a86cd22be5e7c12f88872e8a5db2048c0df01ae03448ab8f312a223e12046c1eb0b3100b6235802d28ea455a045c46708c24534b03914e80c703cc29e80631e6200cc27a914f09f245742b084fb008a3ac408181330fda022c893808d089a004406c85c70c4e1b0c8af408d89ae13d48a784f922ba158408181330fda2194433914d03aa451c04686cd22be118c22384192a090236203801081171784269915f002209744b6406380c601de0d7915a80c7038c0458063018d01be8ae80678b96417a031d05f09f2172c8ae40619d62037c06e80d122ae43d47c2806107760a7c15783412985018606f9157098a456a02dd1271d62094412d825f219643d403b915e80a701241a39575229d00268ab8f3102ce03c442e800922be0b2429c914f229a12a42a580479f8e00de0d5915a80131f648ab8f3101b6134c004909f006e3f1cabf8fff032640740428047229a11c48a7959f14223e12023c7cd2b710026798915702ce134c137804718ea0022023d14f008e04a47e34047a2ae3cc406d803302aa024c72890cb22b6011c0cc901c808f1f343ec8f3100a6567c14892751f09010e0cc915a801321743e680db1f8e11c48a6976d02aa12a44558071014e0024148957323f2094c865403781b6134c22d80f102aa55fc0378fff008e25cc865402d88c2119c8a7841d2299005e2829476800300046ed80431b7203ec030806b0fd200b4749805b0bae00dc26b80171d2e018cb068d7c806f17642ed80011bb6010c6dc80fb006e01143d7802d1d26016c23b89c91afa020c74f8d99097a580a031c0011bb6010c6dc80fb006e016c02284d709ea3664067808300cd010e02d802d1d2600046ed80611d3e581c74b8461008606ac4348e150fe228540314077ab4600ac1c6406180b600b474980011bb615742af8ea3099a3a5a01bc035006600dc6dc405b80ee385474d80611b7200046ed805b020602b202dce9b00ee38540308db9011a366402d80910326030c6fb405b8002376c2ae805b1d4502460008ddb008a176c2ec806b0fd2026c3d7408d9d3601dc70a80611b720234048809b806602fa048c0d5005a3a4c0008ddb008a019c26b84dd27223a5a046c061016236e2030c02d1d2600046ed8045006a03ec2e48ea300c2157c02d8e971b324e4406a84d700ce020c0438d7d032a37da033c5db0bb24dba030c5c91d4600046ed80fb006a11ac02285db0bb2175c46e8c090fd23a5c3d78e9f035e35f404180851b3224e46fb405b805a3a4c0008ddb0abe55d474b40438bb2175c2af844a805b17642ea802d08ce04d42198db900c200b474f81351b7200046ed85d7033e37dc081804300b63a5a021d58d0c2a010a02dc067005a04d46dc85d90baa119c21984a31d3e06ac70a80011bb6067c6fb81030072011402d85db105e11cc7328d990a6a35f4672808701ea1ebc3d58e5f0faa1eec3e387b505b2315a033c02d026a36e42ec85d508ce10cc2518e9f035638540008ddb033e37dc08185d709ae005c74b882f09e23664751855d23e5018e0cf8df680c33a6c25480379afa06d474f402d805a385442587e50002376c01b8db901f61554b2d40438abe341a01bc03910ae00b470a80371bee067c74f40378fce00046ed80450bb6176450a810310de157c3d58ea31d2e020404380851b3235f428080e3018d00b642b8039006e15540168db8806f212c3f280011bb600dc3f18db8806f215c01c802d8002376c02285db0bb2069c0c98d7d1bee021408187aa800300b404d8063005a02346fb80011d2600e42ed85d901fa00dc0e78d990086021c3d58857026900de0319425005b000474980390bb6176470a802d006e36e40308ea303d207ac0ef8d991d1e37dc02180d1010e03f4bb387af0faa0f94ab840618b96385201bc063181500b670a806327b236e40008e9308ce1554050884b0fca02449428df68003000474d80cb00c650940308e5f005a)) (q (ReplayFast.packedGroup 6 0x5400684e6802b002c0cf93d480170c541a68091000a05fc005869f11ca00541d2917b2d7a19fc04c86d123c618ba00ac315069a0244b3c96bd0749002e18a8351001603b40dd400b800a0474150858902f21712002c009014a1e8c0028179062a05fc1e183e11542154c9d38bdd0976004a002c0a5000a1e8c28d85c4800b02a436286c90d9e02940568803000a5a3400a8cd700c6019c2e5879f14aa47fc7ee8e0f1ea6384c828846f0aba034c48d8acb159e4dac3df87450e82002c08381050fae4ba49db80b880cf1b3c36480a9015a0014401968d19ae018c2e5903680c7018c7f6842321e5018e206809320ba03aa00ac75901d20052002c315015a0d2c40180a90d921b3c05286a90b1e02c426b8179078659e41e3928100ce0a3460581f128f6335c4de806305b6172c81b90312076410c7ed8e3b06b60012058c315015a200c0548179078e4a0414695d51b4502b627380a50f4602b419f86cf249a02a408e858f036a56940588f2f0ad502c64de82db00c502b605287a301520c54367811d0be61d640bf93a7080606ec0bc84e681531b1436486bb014a0c540bf87a30ef206ac1a68f832bce0b4a053ca9109fe2b32052d72f09cd028611285e481330c540bf82cd09b6087c8e3821080c7018c2d6943081273f7cb088fec812309bc3c2400d862a0d2c1fb83fb2e3e00340ea9347011b09a4a16400d91c20a2c18a83fb07ee5c7c1a58b4f0f72200c09583f702820c541a5806710064d1c0d5800c808b0e641cd807e806b011401a8b0c81170e7c89f408387c25d6203bc0871ddd01c62c48e5709d101be1628b271c35019e1fb935c80cb1d5424740638bde2eba030c3370809017e62e873b041d016e1ef800880a7182cb348608809316141b34015802a0322023ccef0991010e32984448073118431540378d5202a2019cdfb046100b60be8618804f1d3c4ef401b86b2316a00bc1bd067a0702004c009002e010c82f401780363ffc00b8d9d0abe453c0168f8503ae572c013402d8012033c050402780123cc406d8e6922ad005e00480cd00363ffc0168fc7029251bc8ad976d033206bc80e8f3101b6033c8ab8f8508ee00ca004c01b1ffe00b47e380fb002e3e1401391572696456c0048563033206bc80e8f3100d61fa43f687c90fb2242c28995b28013006c7ff802d1f8e03ec0a4812300363ffc01b855f229e009c8ab846b005a3f1c0a48035008a1f849058009224e0d7c128825f213e432c8af82071c55002600d8fff008a00b47e380350292009c8ab846b0fc2482c3ed87e7006e157c8a7915b26960024008825d049e457c8658a9b23d1009e00b801b1ffe00b47e3803900a6453c2398027002e3e1400d8fff005a3f1c07d80451d5e011c024905f006e596c4e3856722b61f6c3f0939108a2572473287d30f9a21748a68419071e3cc4ad98431086a020c2538c57014646c442893ca8093009c0238053229e11cc00d8fff005a3f1c07d8149008a3ac4079894d0a6a19f425180490ace4e44228962b09fa453420c869d09aa284c21882bd00fe212c0b387e5224e049412d825f064a4c9c87a915f053652aa029c01b1ffe157c024c037008f14440168fc72eda15548ad84bd135d009e00b8f8500363ffc0168fc709ae009c023914f0abe0eca023c01700363ffc0168fc709e200e68ae8d9d0b96417c8ad80f3008e51ba013c02d1f8e006c0138ffe802f005c8ae85c922ae03a42e5905f003636747ff802d1f8e03ec0a48035008a01ac3f487ed0fba00e490580492eda048a024c47700b500e600d8fff005a3f1c07d81490ada048a00bc02d1f8e006c7ff8017004f159c2b6946e802f01248a7805322ae4d2c8ad81d70332039480e802709ae06bc7988061002e00b47e3801b1ffe016c07d8149006a011404287c100c6106402f402781ca006c7ff802d1f8e0314a2f802701023cc401c806100c6016e125805b02ce01fa031c0352c42570a030c0e51aad014e00d8fff0abe03a427c802d1f8e006c7ff915b28de5db425e8e62809300b47e3801b1ffe14040248053269603a4239853522b612f4bb6946e80a714040eb9422802f006c7ff802d1f8e05248a6976d0952005a024c50100363ffc0168fc701f605242b19575229a048c3f087cd10ba01248ab934b2b96075c0628f31010256e2024c0e908e6570429a8419094601c201bc01b1ffe00b4a378fc6801306bc0044033897a018c29a402d806e417c016901d22b6006c7ff814b008a06d4798803301ae02149a5808b00922854a3287e90fda15e43e4920b043255a412584a305220b942d090f52c121b34524915f25ce17d2024d05f00de00b480e915b036a3cc49a5808b00363ffc0a580450abe453c278847308a200ac02480f50b063d8429a912722be128c12f83d88093004420691270c621c0c159856a805b067c8ad401b8036457401680668087035c0308f30805b00b48ab801b0b924572016c01b01e6012480e915b0392073c0d58fc7008e055407e81230fbe00b400d915d039e010c7c24049838e0722023d76d00ca11dc25e89dd0a6a56f46bd4043810e1f5c3fb850d2b6500b60d78f308037006c0e9802d00863cc406d81c922ad00b60168f31008701dc00d402d811a449c0ad8043203a006c0af81d3008e453c016813f10fa00ac07c8fc728ea455c02480170952) (q (ReplayFast.packedGroup 6 0x306a08cc00f0ec9045600789968227003c291410f801e328a082c00f2f0104060078bd281ff003c3d140fb801e1ea2076c00f189d03a60078acc81cb003c5d240e3801e33a2070c00f1a8103160078ae68187003c63140bf801e34f2058c00f07bd02be0078bfe8153003c2d040a7801e2cea050c00f1a55022626797a8805f134491480ff0792127424f8323005d020e00793351a8901b6295861080c7003c2de8ca280c30ff4273405f9612158c583405ba43e23cc45e88770cd2169c28b94d323aa1bac3744057801e0532026c38b179100fe00780a7159500f6007805a805b003c02f8202802719f43508012804f302c0f7402181c233b42d28ce680274c64026803e801f00f40078013167215bc5914013807a00840138d09004200f4054801318f224ac682808917de22a41ed8bdd0cf6000433c8d0306ae2e32013c021007a009c5f780891a09009e01080a9125616a400988a917ba009c6408727005a46ac58d402d8152004c58f402784f60f9c61287830dde5102010c02d004200f4007859f115215bc93f802700c2015c69f84e70cda0ba4060816319cd015e733805707c25cac964949480c30184b95888f102e22f4031863d1a7d018e454927f0f3a5d7405f8c9e80c301843ce975d191d01862cf800f1a7e0ba4058800f18ee030454f4057801e02845654027804222a42b7927f005a00f40138d430be21c842a185a900c602bc958830b0612240447f88fd11620ccc44580610335009e0168021115215bc93f803d0b3e2a8400780270e4a34ec6aa80572eba0f543d3806d2136085c69a406d844652ac8244057807a323a013caa1115249fc390859f015216a4323802706060c1c64783d522b2313407185c4805b00f401088a90059008601e8021015237c2016c0a917f602a40448d2e804300b40109293007a0df2016c02d17ba00f42a08b1f10fd011e17c8046805b2f7401e800f0ade2b2c06081a119cd008601e83ab00422f74241874f007a19e42b78ba3199634ea010cbdd004201b401e800f00ae00b4041867b0ade323c5038a0b1a7e03a43b780a1818226ca041c03d0a8100b6550817f062a478c054802d18cd015e010803d001e02a41f08083079e0c5490094ef27ce5c6c0c0819f00ae163413580a0810715bc51e8b1b07c63132036c87f07720f84b8d856f2d3500866448bdd0042022401e8d3480cf130c2e5806680c716a4397403d801e15ac05480e5020a03ec3a7854500da00f406180631542158c34f879d0112003c07680831881030e0448d36807b041401e8aa080c71754080403d81f601b4007804b0ac603140078089165a022468c80891a7e0ba40078cdb0baa018c13d8121007a3372031c5d505d2336c63b8063007901b62b184e7020a03ec2b4810f17ba49fc1ed88d3111e030c2d2874f001e00046968cbb018234fc66f899b00d9043e4548dc88217158c4954105815204144548bdd0ad2158c009892b1902151461241059b921cc42d6874d001e02a42b18105060e0f9ca2c878111fa2104b19899117d2151449541058ac602a400980891901040639c871f2799024e5df80930812103487440fb815203de3b580f199e224aa070c5ab0b4e34ba06ec3fb276102feb388b1a815302a43bd855301c229ec05f80a907ce16bc94588fd10820ea43bd800f18fe0224b1980dc817f146c054877b0aa602fc2b18c8101122f5a05fcbd90112323a054caa1017e139c070975101521e7429940bf817e139c2de800f0b3a02a43ce82f909622ba40448a34817f139c2de859d017d03b60448d19165a320421c827b0cba5252075c58b0a6103a613d87510d1a145c17492310cda2324468884110265e3c3db88d9075e5a7c24084850912104c188830f2e1e0862073d1690b964192011c0230bed038624884e681bb2ce45a98b150c462cb206ac4cb16360fa461040c382fe49fa044c0c309ce022441b80d4806700cc060408998a602241c9973d06c502262b780890e56003c5914089801e03741c980c30e2a5ccc22e95332c965264acb82df05c2183416b8151108602244c8893f0c36214c08087c081bb003c57640c38e2a2a84393800f0726030c18385511bfe0f9c1db94b90de2209c42688df065e103cc01810101ba0974b2d87e10b96208c6c082f1089e2642061c00f0186324c07080d48187038406a80c3154103962b1801281c71dd408e86f3040207fc0ec81d30701038628d800f1542314c6ff83e70b9636042b540d98d520be4a51801081ab15bc00940d38a8615145f740cb85f2289400840c985f215c400840c58a36004a057c3e7015d030ebc98b1a817f131c0bd97d8805302fc14b40238052008c08c8366817f38e416740b58d520be2058c3d52de102b63a5848124be499a054c5bd02f6164a023c0470021029638787510c72473cac940998d1e1a345ab4093977e446c20590dc81230c547c1407187ae0bda033c4b72081018e13c8b7480c317e451d405997d6165a024c7a7001100d628885c918b1005635b86c10579002e18a8005001639141e394d70eb25b5c15083c100e2307a006c1490069002e00296d70016535c006818d0b42067c18a928d02fe1d641e183c71dfe145433180490f220aea006c00500160c5404894d702fe1d6400681290bca067c1e183c71dfe4a0403086550cc60a340248058801b) (ReplayFast.packedGroup 6 0x2e005940881130224a0440c98d520322002c0052811005600a940880b30164a0440498d5201220b5d7a9281105a635482608007000ca04406d80da502200fc01f2811059e255940882cb394ca044163885650220afc5772811056e389940882b308fca044157afb650220aad6f72811054ebfb940882a30da4a04414daa0650220a5d049281105269449408828b1b24a0441438d8e502209fc6c5281104f6361940882771afca0441378d76502209ac6b9281104a6350940882471a7ca0441218cfa5022083c2f528110406367940881f714b4a0440ed8a565022074c5272811029e2d480a681c702ac06140df96b6158c5ac4047840a011a021c663008501b60e2806c81970594065400f82e6003a00fc0f5003d033e07d800881871a5c8e4403598b200d42e58fae81273cbc2e58dc08123139c04981f503e6003c08794c30121024e27381f30d3e46443cd8c0b0dfe1bf404980b982c20ef41cf917b145a01fa049d28901261b3c5804027833e009a055c7270e6201aa048cc0b037501a61bc935c80bf079c7d240559e261724788401380260fec082404da416292c3f096f502e900ce0bb97e48043017c01080ff106e00ccb96972f00260fec08285a3009a01a404880550a8a046446788eb11ee22243db92d527962df2048c091023219dc2b480c2812330cc07180ec80d3017c01080ff106e00ccb96972f00260fec08285a3009a01a402a8c4480d301a42b48c5080d3046446788f70f6e4f2c11b405f804203fcb96856a809b01340808bcf164e1b841c5805e804305e41d4810700420f8405581b103b207540d781d10356024428a839f00d2406c7c08f2d1ff63044067810302da1fe43e695c7015102ae01083e1020e002c034800b073e0084083905301562a841cf905302f2406c1d480b9024216a48a040b9873e414c0bc901b07c20ea40b887f90fb2037c8a081ed03d63e047fd8c61010e02e4a1789310d32135c9b3890101d221dc2cd860f17b9037e3fc87d901be079c7c085af285d037e3fb87eb1ff616b450a40ab81ae037c0688f2d22763e0426294c301560eea090c1ed03d63e047fd80d1010e040c0b687f70ff21fac3ec8a15264250ba034d6a7009a1a645f681012d4e1c64bfc8bcf00d223f43d9875e80d35a9c39980688043041cb8d8aa1073e00841f58e3e8043158c2b780208237158c08d410780260fec85d40e9933217048a040e58c7624aa071c67714f21b845b340c380d6030c6288a791869038629582a081bb03d4150402f831600ba06dd021204e3f5c7d48f0501b611b400640cb84d631d2062c6c901f502fe33b83d31bd21b8c6b28810814f00646a940a5aa0e12f411480a880cb01141c1404781f6011c2b4832c804719fc3aa802300c900ae1c885590055026e35480fb07a2002200dc6a9003501ae0358d430042323c0708ba3138219bc69a406f8b722154685406b8042323c0708acb00d634bcba8806317ba31346828675061a0f8c38c8763174501ae03580fb159601bc6738ba30042323c07088d51a6901be0108c8f01c2110c0b98ba3048a4c92035c00900d60f5c59c8acb00de313404d97571a7d01be0108c8f01c20c341f194171a0901ae0108c8f01c231ec93f875f11d6472cacb8ba280432b2c0358d2f01c20084052806e80432e8c070806b1a5e5cb40198b3919ce0084370406b80d620dc565406b81c2350c56580a518f601ac2d1963f12962f745d1857b189901ae05388eb233a01ac6a140af84fe0fcc34c877e814f0384052927f18f646e49b28b3902a62f72052c3cd024901be63d97c51a8616a48ce806ba47e2e8a02ac1232e5e0e2c63d806b07d2029cb968b3915fa1d7c182856f11e220ac4198055025101ae5d1803f8ade2e32015c72d0e1e0f8c18696472cca0294418884f11c60d84208840f020e01ac0fe824f0fde0e7413a401991161ecc31d401380261cf401f85690ac63102009c4e700261cf439d86ff07f600cc0bc972f0f2e0f0c1e4839f051a488c00c802b039e57541c581dc80570e7c0bc81f5130e06c4015845906c605ac089806e803703ec196400b879a002a009c01b0f0e1e44057803f0e761bfc9fd808b002600ccb9782990ebe23ac4448563125616c453d40138152170c00980ca811720dc273401b8f0e1cf400d83cd0716022a00dc7870f221cf439d86ff276253bc1e181450492006cb5b92dd02f20f146868362815f00fc39e873b015e00ccb978569024102be0628569007d029e63d9648807f00fc053972f01d1029e39e803f01da03841c8873b017e1c94057830501ba0fec01980e30d264b3405380e507d21c1a06ec0e9007f037409a803f18f61cf408d813715fa59245ad4137807e04d463d873d02361cec182813726e259244798b9f17464bf43488b9c826f00fc09a8c7b0e7a046c39d8725166a2bbc1f4823506c242143af413581ba1cec39e8c490bae31343a5805f16ce19dcb6c8a910d2a09e447980c1106e230c61984871889037637f83d102664ec201fc6ff079a04d406e873d0e7600fa09ac6ff079a1cec023818d17ba19d409a88cf001223cc3c483c3030a5cbc5628a7107de2b2209ad72f14c5011e07d804682671e24004412ba7e224aa094c3051755049e18d83c2824b03fc004401782f6005a007c00f040500de00780368247003c6f34121801e)))) (q (q (ReplayFast.packedGroup 6 0x6e009801b0072140c58f80a68037006c3348041002600742468bc4803b19a43b088f31042263c2e98b5e8037004c0248c6907ae01040b44013806e004c003c669000e006c02380372ea200740318bdd0ec223cc43888bd09665cc458d816d0cd21d8447988bd0ad66004086401b800e01241eb801a800f00fc04d803f00762f7428e8007009231a401f803b052205ec2bc804305de00d40d881b9036e0134811949d1e75013617182ef18d200ec148817b2b8a16ec052804d01ce05ec2bc87170602300ca30949b0206017c7a2404d88165fbc532403582f65e5401a404380220a741568d330eae1a1c15e84991031001e01f803b17ba19a401b801d0ec223cc45e97311636033c0038d33009a0ed4343976101a9001e00e8669007e00ec5ee876111e622f4b9888eb239623c44158871006e57142de829102f615e416b82ef05da001c95e80df03621c6c1618389263a084c02196670dfa0412003c4b307c20ff41c283af0762191432582830d5a12b425780a308d20c04a3087cb01f2001c07e81030f7e051c0968f4303ce3e8a026c6690ec234cc47586450d1e02648e58993163500fe01f803d016231a401b9751003a15ac05a95c505d243b201fc04718d2036201dd0072d0611dc4bd8d4e8073011c634809b01b100d6ae2917e80530fb41b14025873e046c89f402381565ee200ec455013e000200ac37f063d004e08c80f714f6004c38785dd00b600fa009c4e701e2004c00e8037008e005200ec669117219a40238c810ce62e5200ac9d918ee276c26c8b88802701ac2b180a080033984000400d8242124c2cd842100790006273800101f6048c0099761015a00343cd92bd03ea1bf40c180152d6e031a00ac09102461e6c37f81490eaa00e408d801d03b900360919761000203ec00a800d0046009460585e2804b046c30190468047003400a80fb0002008c37e8789011603749a3402383e202b409187550f262c0400ec0572baa02540b1400d802a03ec056800102461d5400e81f1001a015caea8597012a1bf40b18792801b02b40f894c30f3e048cbb08013045236a415081dd0f12046c192817f063203ac01181b703f600d49ae808d00a6019c520805104b62a1420691fd00aa003408a8fd2803b005407d80ad02465d8400082290eaa079c00e86f70dfa0fd403d92d314f6009402681dd0052103401d404d81f602b4ba78dae8077044429b402582461bf43c986f702025af40378da8803b079c00a81232ec2004c00080fb0af216442cb8653036e06e400e8025063200e60fd83d7042615ac08c84c106c60b6c05f4025819a01d4058811b0522041c62f80250072172c794949b1f8500e67868f5300760c02012d00d0b96406200ec001002a03ec2c881b7139e06e42cb84930cc6079c05681232ec2004c2bc801d0f2614c4058811b0522077470e8113028a36bc29a86b502d6116c23980691c6627d40a087b10f7e03e43f987cb004a00e42e5900c8073559c03b816e804b4064ab38f28803b03ec2c881b90b2e124c0f38015015a048cbb080010af21e2415080591b5e14d40a0807d01f20bdc0388291023645dc38b90190d7a518200ac0fb015a048cbb08755073e5adc8bd817f0632018419e801513de12d400e81170f12287c02c401582465d841cf833d067645ec07d8229015a114419296b7000215e43aa81f1011630f466094c30dfa00940408097012a2bc43c9938d0112058c00a818f25ba2a1401a80390876019c5208bdf178e036c02687bf001a17343e5897e80c303ec0919761073e0c640568061012502b600180c08127048c07d80012ec25adc04586fd03e20e7c0bf917b045230f4a6180970376008c2c1833f012615aa045cd0b030630f2030cc0b13de045c05c4001800203ec030971124ae0f84045811914f613045ee836303b619d43768b8e80c306c4030406f8b16008a030c0ad0dfa06ac00080fb0452162c37b80230e1201bc0308f8280df048c3c9800101f6166c0d7804b00dd02b600080fb0452048c3aa8d0b0b2e127c24981af035604cc3c9836500df01841cf811b22463ef4bad80a501e6044c0a2831d223a3524be190dd03aa15547f98cb914322f52000c0fb02461e6c290919100de147c95e86ff0dfa01449d781ab03623e0c1cf811b0002446c8919015223e046453d84c117ba156c27083e3075a19d40568c3681f705ec27340ed837a0aacb5d40e58e1e0c82062c88d11e24fc40724057812e13bcaea402d840a05c2002c05709ce03ec09480ed01d2001402283f7007a0534297802d015205ec001402d89ce00b40b94005818a00141cf40c580ae139c016840080af03fc02b810f09cd015e02b80ff0eaa04fc08080e9073e03149e484e70182059c09b84ef068207840a5413781fe015c060839f07ae0e7c3aa80c102ce4e841208174818b0e7c02b80c5000b0f3400240c580ae03fc1cf813f0eaa04dc07480c509ea13bc45683ff06824e6c0f080c102970a141b383d7015236d2062c057026e03b407f8789018a09940a5919b020203a42738175873e030410883d703ca02a4688836282e703fc6d3410d946223ac8e588f31042174c575931516c5006e00d80570ade04320b8c3d1024905b61eb80ce8237046c5f640478d52011a067c6a9019d00ce019940881c30384a04402180425022011c0232811) (ReplayFast.packedGroup 5 0x4400a801b037a05742e08d6d038206f40038017030e33240ab89788037000400a80ff09ce07ac00981b71f92373400f89b6802b000407f84e7001e07ac8328fb3002a06dc27381eb03d2003c01381270031005600080ff09ce003c0f5906500361702008c00101fe003c008801503663f4200ac00102390046000802a801b000427380ff001a004400a81e91f360074015c1b90249007600080ff09ce07a40078f4b01fa2a2c00e8ef4802b000407f84e7001a00440078fe31e923f6407e94c31e06035c00e401183be078c7a4400d8002139c07f800d03be40240d28124801b000408f800f024a005401585c1000206e407f96d701de139c05b81ef001a01e409c8161004a01c404e400d8002139c017875701fe5b5c0778007002204d409e97c707f2023c00680b3051e0542008c00109ce00bc3ab80ff2dae27248b78007006231ac38480350022459c31f82cb173100d600382ab0276050c21b803d143e057a018c49f092603b40ab402b8002003c07f80b7151600c4808802b1e2900c6000811f001e06f407f8031203e381c00f89ba8063000407f80b7001e2a2c0158d8f1e6a2f8400fc40b0022170407a80070b36161c29a801900fa007a015c0fd003900560008125001e139c07f81eb1fc63f6406880fd002a3c0c00ec0010b4617042bc946102322a840718a7a802b06e4804400f8002003c0d88124801f00042e0800109ce074c0e681d703b203fc2bc801506aa0074007901f2006220408187f70fd6053c098401d89ce006e017801980022c6200ac00109ce076401780ff002a046c1cf80bd2259005627381d9005e074c0e681d700260004192857909ce00c405e800101fe003c80f90031f92021c0a78bde80270004092400382f616ec001400f800203fc7c540018232139c00a80010026006401680070886003c5ee88f5277e01ac0158c78802b00040098019005a001c2d284e700d6110c0158c528003139c00380011256004c00c802d144e15bc00a8c988033012c009c4e7003229ec009800700025cbc03582990ebe23ac44485b1021500662b78a7b0026001c000892b0b4e001c000892b005a0d8c3708b2312ce5062009c01314f5005615f8bad073a3142009c01300d6001c000810b00d6039403940138032130400980070002506401588eb111215bc2b4876b002a30da00cc5690026130400380010036121c3879419018a0064475882b1146225c44492d51166160437386ef0212034c4f1805c8037001c000876a8027001c000845e800f139c08c800700360afc009804918d2001c00d86490cd2487c475919d0052032491a890f07a21cc430289c11735)) (q (ReplayFast.packedGroup 4 0x6003800f093216ec0ad943d0a9a1c240bd9795000604a400a801703f627bc002839b07324b7401989110001005e00384990b76056ca1e86fd0e12000c00b81e703aa47e40708064802f001c24c85bb02b650f437e87090dee000c094875700da143c022934f02b247e4670807e801f001c0bd97950bf60082002c007000a07cc0d88012800300040a9400d800203fa005c00f001a0004273800b2e9e003c53d8aa102321a5c0558557098223bc0618ddf005a2d0200ac0010801003e000800b09ce2664ba78bdd001e020c035940311d6467400885af24b900460008aa0801f16ac53d400b8002002c2e0859b0b4600360008119154229ec0ed922f0045002e00085c100020044006812f001e139c07f800702f606f4b6b89c922de0464550894f0c3a0d5400584c08023000400780ff20fe000400881b3001e0472008c00101fe139c008800f0382005c00a8f9b03da35b200bc007067a061c1cf8cc9002e0554b4c4017800e0cf40c380cb1992059401e401580020044006812f001e139c07f8007016e07bc00a83f70017002c012401580020044273800f001a04bc05b81ef01fe4094000804e802300040ce8124801b000427380ff001a00440ef8fa5033e4022008c001001a03fc0088fa5201206dc09240118002003c27380ff03d6) (q (ReplayFast.packedGroup 3 0x2c2738005001e00640038005001e000c01e80010022004c0d88008802700142dd80e68023001407d80052f2a139a002c0110026001408c8029014e04ac5d68c99015e23aa009c4e70022004c1b18119000a0fb434c80a7025623ac8ce94bf18a1004e1b183f7001600441f680070012459c0d880a901d202ea002c0110016135c00980050b5216b42738015035206b40cb81b11fa23cf4812808501fa05bc3fb87f90fd61f6446e95b32012073c7cd4015800a00542e5907e802b00142d48013034a06dc0dc85a30b9615bc2ba8c030e2e3ecc042947701fa576a002c7270232001431a8ddd0ef9001608c95e306c5) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34321 : (runProg 6 (evenMask 217) (s34321,get4 s34321 0) p34321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h48 h64 h78 h87 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z7259,(R u1 Z4 1)⟩,⟨(R u78 Z786 78),(R (R Z4598 u107 107) u114 114),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5389 u107 107),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2649,Z6282,Z2649,Z2649⟩⟩,⟨⟨Z175,Z3712,(R Z7487 u64 64),Z175⟩,⟨(R u53 Z1039 53),(R Z4944 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1874 53),(R (R Z5548 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),Z6502,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3884,(R Z7666 u64 64),(R u1 Z396 1)⟩,⟨(R Z1234 u96 96),Z5084,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2021,(R (R Z5756 u106 106) u107 107),Z2021,Z2021⟩,⟨(R u121 Z2939 121),Z6758,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4282,Z7840,(R u78 Z633 78)⟩,⟨Z1390,(R Z5260 u87 87),Z1390,Z1390⟩,⟨(R Z2319 u46 46),Z5998,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3234 u64 64),(R Z6991 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,Z7385,(R u65 Z26 65)⟩,⟨Z901,(R Z4676 u114 114),Z901,Z901⟩,⟨(R u65 Z1694 65),Z5420,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2690,(R Z6334 u46 46),Z2690,Z2690⟩⟩,⟨⟨Z244,Z3776,Z7533,Z244⟩,⟨Z1107,(R (R Z4992 u15 15) u106 106),Z1107,Z1107⟩,⟨Z1919,(R Z5576 u114 114),Z1919,Z1919⟩,⟨(R u117 Z2835 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4098 u15 15) u114 114),(R Z7691 u30 30),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5145 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2050 48),(R (R Z5780 u106 106) u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2956 57),(R Z6829 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4368,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5281 u87 87) u107 107),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6074,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7038,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3591,Z7431,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u87 87),Z4705,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1765,(R (R Z5470 u106 106) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2727 53),(R Z6398 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z322,Z3803,Z7585,Z322⟩,⟨Z1131,(R (R Z5019 u15 15) u106 106),Z1131,Z1131⟩,⟨Z1963,(R Z5693 u114 114),Z1963,Z1963⟩,⟨Z2896,Z6606,Z2896,Z2896⟩⟩,⟨⟨(R Z543 u107 107),(R Z4178 u124 124),(R Z7731 u64 64),(R Z543 u107 107)⟩,⟨Z1329,(R Z5169 u124 124),Z1329,Z1329⟩,⟨(R u57 Z2086 57),(R (R Z5814 u107 107) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u44 Z3060 44),(R Z6883 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4474 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1495,(R Z5309 u87 87),Z1495,Z1495⟩,⟨(R (R Z2448 u107 107) u112 112),Z6145,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3355,(R Z7124 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,Z7455,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R Z4911 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5505,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u117 Z2749 117),(R Z6454 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3859,Z7637,(R u4 Z353 4)⟩,⟨(R u32 Z1190 32),(R (R Z5045 u15 15) u114 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1994,(R Z5715 u106 106),Z1994,Z1994⟩,⟨(R u57 Z2917 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4234 u87 87),Z7784,(R u68 Z580 68)⟩,⟨Z1363,(R Z5208 u87 87),Z1363,Z1363⟩,⟨Z2207,(R Z5866 u124 124),Z2207,Z2207⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6958 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z745,(R (R Z4554 u106 106) u107 107),Z745,Z745⟩,⟨Z1553,(R Z5357 u114 114),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z7195,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R (R Z7289 u46 46) u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z4610 u107 107) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1612 32),(R Z5403 u114 114),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z188 1),Z3733,Z7499,(R u1 Z188 1)⟩,⟨(R u117 Z1059 117),(R Z4951 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1887 53),(R (R Z5553 u107 107) u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2807 53),Z6522,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3939 u107 107),(R Z7674 u46 46),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),(R Z5093 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2026,(R (R Z5760 u106 106) u107 107),Z2026,Z2026⟩,⟨(R u121 Z2944 121),Z6779,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,Z4298,(R (R Z7850 u46 46) u64 64),Z639⟩,⟨Z1394,(R (R Z5265 u87 87) u124 124),Z1394,Z1394⟩,⟨Z2325,Z6018,Z2325,Z2325⟩,⟨Z3244,(R Z7005 u46 46),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7396 u64 64),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),(R (R Z4684 u114 114) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1706,Z5430,Z1706,Z1706⟩,⟨(R (R Z2713 u114 114) u124 124),Z6350,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3783,(R Z7565 u64 64),(R Z253 u14 14)⟩,⟨Z1115,(R Z5004 u15 15),Z1115,Z1115⟩,⟨Z1937,(R Z5585 u124 124),Z1937,Z1937⟩,⟨Z2859,(R Z6562 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z472 78),(R Z4122 u87 87),Z7699,(R u78 Z472 78)⟩,⟨Z1308,(R Z5152 u106 106),Z1308,Z1308⟩,⟨Z2060,(R Z5785 u106 106),Z2060,Z2060⟩,⟨(R u57 Z3001 57),Z6836,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4382 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1447,(R (R Z5286 u87 87) u114 114),Z1447,Z1447⟩,⟨(R u48 Z2404 48),Z6094,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7065,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,Z7436,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u87 87),(R Z4712 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1788,(R Z5476 u107 107),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z6410 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z332 u87 87),Z3827,(R (R Z7593 u30 30) u46 46),(R Z332 u87 87)⟩,⟨Z1136,(R (R Z5024 u15 15) u107 107),Z1136,Z1136⟩,⟨Z1968,Z5698,Z1968,Z1968⟩,⟨Z2902,(R Z6626 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z548 4),(R Z4194 u87 87),(R (R Z7744 u30 30) u46 46),(R u4 Z548 4)⟩,⟨Z1335,(R Z5184 u124 124),Z1335,Z1335⟩,⟨(R u57 Z2102 57),(R Z5829 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3074 u64 64),(R Z6916 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z733,Z4498,Z733,Z733⟩,⟨Z1499,Z5316,Z1499,Z1499⟩,⟨(R u48 (R u44 Z2459 44) 48),Z6162,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3373,(R Z7144 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,Z7466,(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R Z4922 u15 15) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R Z5522 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),Z6469,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,(R Z7643 u30 30),(R u68 Z367 68)⟩,⟨(R u32 Z1197 32),(R Z5057 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2001,(R Z5723 u107 107),Z2001,Z2001⟩,⟨(R u57 Z2922 57),Z6716,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,(R (R Z4243 u87 87) u124 124),(R Z7795 u64 64),Z599⟩,⟨Z1369,(R Z5218 u87 87),Z1369,Z1369⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z5870 u124 124),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3198,(R Z6972 u30 30),Z3198,Z3198⟩⟩,⟨⟨Z749,(R (R Z4566 u106 106) u114 114),Z749,Z749⟩,⟨(R u32 Z1558 32),(R Z5367 u114 114),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2581,Z6226,Z2581,Z2581⟩,⟨Z3424,Z7221,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R Z7306 u64 64),(R u1 Z15 1)⟩,⟨Z859,(R Z4618 u107 107),Z859,Z859⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5408,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2668,Z6306,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z208 65),Z3739,Z7506,(R u65 Z208 65)⟩,⟨Z1076,(R (R Z4957 u15 15) u107 107),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5557 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6534 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4066 u15 15),(R Z7682 u46 46),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z5106 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,(R Z5766 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z6787,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,Z4310,Z651,Z651⟩,⟨(R u32 Z1401 32),(R (R (R Z5271 u87 87) u106 106) u114 114),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2344,Z6034,Z2344,Z2344⟩,⟨Z3256,(R Z7018 u46 46),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7411,Z35⟩,⟨Z928,(R Z4692 u114 114),Z928,Z928⟩,⟨Z1734,(R Z5454 u106 106),Z1734,Z1734⟩,⟨(R Z2717 u124 124),(R Z6362 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3789,Z7572,(R u78 Z268 78)⟩,⟨Z1119,(R Z5010 u15 15),Z1119,Z1119⟩,⟨(R Z1949 u46 46),(R Z5667 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2883 u64 64),(R (R Z6568 u30 30) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4149 u106 106),(R Z7708 u46 46),(R Z514 u15 15)⟩,⟨Z1312,(R Z5157 u107 107),Z1312,Z1312⟩,⟨Z2072,(R Z5795 u107 107),Z2072,Z2072⟩,⟨(R u57 Z3011 57),(R (R Z6847 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4398 u114 114),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1470 u30 30),(R (R Z5298 u87 87) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2412,Z6110,Z2412,Z2412⟩,⟨Z3323,Z7079,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3617,Z7442,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R Z4724 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u107 107),(R Z5485 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2738 117),Z6425,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3832,(R Z7604 u64 64),(R u4 Z339 4)⟩,⟨Z1146,(R (R Z5030 u15 15) u114 114),Z1146,Z1146⟩,⟨Z1974,(R Z5702 u124 124),Z1974,Z1974⟩,⟨Z2906,Z6646,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4213 u87 87) u106 106),(R (R Z7755 u30 30) u46 46),(R u4 Z557 4)⟩,⟨Z1339,(R Z5190 u124 124),Z1339,Z1339⟩,⟨(R u44 Z2140 44),(R Z5835 u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6934,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z737,(R Z4530 u114 114),Z737,Z737⟩,⟨(R u78 Z1534 78),(R Z5324 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6174,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3380,(R (R Z7169 u46 46) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,Z7472,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4928 u15 15) u87 87) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z5530,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),Z6486,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,(R Z7649 u30 30),(R u68 Z377 68)⟩,⟨Z1205,(R Z5065 u87 87),Z1205,Z1205⟩,⟨Z2008,(R (R Z5740 u114 114) u124 124),Z2008,Z2008⟩,⟨(R u57 Z2929 57),(R Z6721 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4252 u87 87),(R Z7817 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1374,(R (R Z5226 u87 87) u107 107),Z1374,Z1374⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5923,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3205,Z6979,Z3205,Z3205⟩⟩,⟨⟨Z753,(R Z4572 u106 106),Z753,Z753⟩,⟨Z1566,(R Z5374 u106 106),Z1566,Z1566⟩,⟨Z2613,Z6242,Z2613,Z2613⟩,⟨Z3430,(R Z7237 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z7350,(R u65 Z21 65)⟩,⟨Z885,(R Z4638 u124 124),Z885,Z885⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨Z2678,Z6314,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z218 65),Z3761,(R Z7521 u64 64),(R u65 Z218 65)⟩,⟨(R Z1100 u30 30),(R Z4964 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1911 117),(R Z5563 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2821 53),(R Z6542 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4083 u15 15) u106 106),(R Z7687 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5129 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2039 48),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2952 57),Z6812,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4354,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1422,(R (R Z5276 u87 87) u106 106),Z1422,Z1422⟩,⟨Z2382,(R Z6061 u30 30),Z2382,Z2382⟩,⟨Z3261,(R Z7031 u46 46),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R Z7424 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,(R Z4698 u124 124),Z940,Z940⟩,⟨(R Z1760 u106 106),(R Z5465 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2723 53),Z6378,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3795,(R Z7578 u30 30),(R Z302 u15 15)⟩,⟨Z1126,(R (R (R Z5015 u15 15) u106 106) u114 114),Z1126,Z1126⟩,⟨Z1954,(R (R Z5674 u107 107) u114 114),Z1954,Z1954⟩,⟨Z2891,Z6590,Z2891,Z2891⟩⟩,⟨⟨Z525,Z4169,Z7720,Z525⟩,⟨Z1322,(R (R Z5162 u107 107) u124 124),Z1322,Z1322⟩,⟨(R Z2080 u112 112),(R (R Z5806 u107 107) u114 114),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3015 57),(R Z6862 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4411 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1476,(R Z5303 u87 87),Z1476,Z1476⟩,⟨Z2441,(R Z6129 u30 30),Z2441,Z2441⟩,⟨Z3341,Z7112,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R (R Z7449 u30 30) u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R Z4728 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1817 u107 107),(R Z5500 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2744 117),Z6442,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3840,(R (R Z7629 u46 46) u64 64),(R u4 Z346 4)⟩,⟨Z1183,(R Z5035 u15 15),Z1183,Z1183⟩,⟨Z1981,(R (R Z5711 u106 106) u114 114),Z1981,Z1981⟩,⟨Z2910,Z6666,Z2910,Z2910⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R Z4218 u87 87) u107 107),(R (R Z7763 u30 30) u46 46),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1347,(R (R Z5198 u87 87) u106 106),Z1347,Z1347⟩,⟨(R u44 Z2193 44),(R Z5859 u114 114),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6943,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z741,(R Z4541 u124 124),Z741,Z741⟩,⟨Z1544,(R Z5331 u107 107),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6190,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,(R Z7187 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3686,Z7477,(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R (R Z4936 u15 15) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R (R Z5542 u106 106) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),(R Z6493 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3880,(R Z7656 u46 46),Z387⟩,⟨(R (R Z1230 u87 87) u96 96),Z5076,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2012,(R Z5750 u124 124),Z2012,Z2012⟩,⟨(R u121 Z2934 121),Z6737,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4266,(R Z7827 u46 46),(R u78 Z628 78)⟩,⟨Z1384,(R (R Z5255 u87 87) u124 124),Z1384,Z1384⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3209,Z6985,Z3209,Z3209⟩⟩,⟨⟨Z758,(R (R Z4580 u106 106) u124 124),Z758,Z758⟩,⟨Z1592,(R Z5381 u106 106),Z1592,Z1592⟩,⟨Z2639,(R Z6254 u30 30),Z2639,Z2639⟩,⟨Z3446,Z7245,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7264 u64 64),(R u1 Z5 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4600 u107 107) u114 114),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5391 u114 114),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3715,(R Z7488 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z4948 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R Z5549 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),Z6509,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,Z7667,(R u1 Z398 1)⟩,⟨Z1235,(R Z5085 u124 124),Z1235,Z1235⟩,⟨Z2022,(R (R Z5757 u106 106) u107 107),Z2022,Z2022⟩,⟨(R u121 Z2941 121),(R Z6763 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4290 u114 114),(R Z7841 u64 64),(R u78 Z634 78)⟩,⟨Z1391,(R (R Z5262 u87 87) u114 114),Z1391,Z1391⟩,⟨(R Z2320 u46 46),Z6002,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3235 u64 64),(R (R Z6997 u30 30) u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨Z911,(R Z4678 u114 114),Z911,Z911⟩,⟨(R u65 Z1698 65),(R Z5421 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2691,Z6338,Z2691,Z2691⟩⟩,⟨⟨(R Z249 u14 14),Z3778,Z7540,(R Z249 u14 14)⟩,⟨Z1108,(R (R Z4993 u15 15) u107 107),Z1108,Z1108⟩,⟨Z1924,(R Z5578 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z6557 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4106 u15 15),(R Z7694 u30 30),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5148 u106 106) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R Z5782 u106 106),Z2053,Z2053⟩,⟨(R u121 Z2979 121),Z6831,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4374,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1444 u124 124),(R (R (R Z5282 u87 87) u107 107) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2401,Z6077,Z2401,Z2401⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7047,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3593,Z7432,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z966 u87 87),Z4706,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1770,(R Z5472 u106 106),Z1770,Z1770⟩,⟨(R u53 Z2728 53),Z6402,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3806,Z7586,(R Z328 u87 87)⟩,⟨Z1132,(R (R Z5020 u15 15) u106 106),Z1132,Z1132⟩,⟨Z1964,(R Z5694 u114 114),Z1964,Z1964⟩,⟨Z2897,(R Z6614 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R Z544 u107 107),Z4182,(R Z7732 u64 64),(R Z544 u107 107)⟩,⟨Z1330,Z5171,Z1330,Z1330⟩,⟨(R u57 Z2089 57),(R (R Z5815 u107 107) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3061,Z6895,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z703 78),(R Z4478 u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1496,(R (R Z5310 u87 87) u124 124),Z1496,Z1496⟩,⟨(R (R Z2449 u107 107) u112 112),Z6146,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3357,Z7125,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7457 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R (R Z4912 u15 15) u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R Z5506 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6458,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3860,(R Z7639 u46 46),(R u68 Z361 68)⟩,⟨(R u32 Z1191 32),(R (R Z5046 u15 15) u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1995,(R Z5717 u107 107),Z1995,Z1995⟩,⟨(R u57 Z2918 57),Z6702,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4235 u87 87),(R Z7786 u64 64),(R u68 Z583 68)⟩,⟨Z1364,(R Z5211 u87 87),Z1364,Z1364⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5867 u124 124),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R (R Z3183 u30 30) u46 46),Z6965,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z746,(R (R Z4555 u106 106) u107 107),Z746,Z746⟩,⟨(R u32 Z1554 32),Z5362,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2574,Z6210,Z2574,Z2574⟩,⟨Z3418,(R Z7201 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R Z7291 u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4611 u107 107) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1614 32),(R Z5404 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z6298,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3735,Z7501,(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R Z4952 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),(R Z5554 u107 107),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),Z6526,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3954,Z7675,(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5099 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2027,(R (R Z5762 u106 106) u114 114),Z2027,Z2027⟩,⟨(R u121 Z2945 121),Z6781,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z641,(R Z4302 u124 124),(R Z7852 u64 64),Z641⟩,⟨(R u32 Z1395 32),(R Z5267 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2326,Z6022,Z2326,Z2326⟩,⟨Z3245,(R Z7008 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7400,(R u65 Z32 65)⟩,⟨(R Z916 u114 114),(R Z4686 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1712,(R Z5444 u106 106),Z1712,Z1712⟩,⟨(R (R Z2714 u114 114) u124 124),Z6354,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3784,(R Z7566 u64 64),(R Z254 u14 14)⟩,⟨Z1116,(R (R Z5006 u15 15) u114 114),Z1116,Z1116⟩,⟨Z1943,(R Z5660 u124 124),Z1943,Z1943⟩,⟨Z2878,(R (R Z6565 u30 30) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z478 78),Z4126,(R Z7701 u46 46),(R u78 Z478 78)⟩,⟨(R Z1309 u30 30),(R Z5153 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2062,(R (R Z5786 u106 106) u124 124),Z2062,Z2062⟩,⟨(R u57 Z3002 57),Z6837,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4383 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1459,(R Z5288 u87 87),Z1459,Z1459⟩,⟨(R u48 Z2406 48),(R Z6098 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3317,(R Z7067 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,Z7438,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,Z4714,Z970,Z970⟩,⟨Z1789,(R Z5477 u107 107),Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z333 u87 87),Z3828,(R (R Z7596 u30 30) u64 64),(R Z333 u87 87)⟩,⟨Z1137,(R (R (R Z5026 u15 15) u107 107) u124 124),Z1137,Z1137⟩,⟨Z1971,(R Z5699 u124 124),Z1971,Z1971⟩,⟨Z2903,Z6630,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z551 4),(R Z4198 u87 87),(R Z7746 u30 30),(R u4 Z551 4)⟩,⟨Z1336,Z5185,Z1336,Z1336⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z734,Z4510,Z734,Z734⟩,⟨Z1531,(R Z5317 u106 106),Z1531,Z1531⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z6166 u64 64),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R Z7467 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z4923 u15 15) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z5523 u107 107),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u53 Z2756 53),Z6470,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,(R Z7644 u30 30),(R u68 Z371 68)⟩,⟨Z1198,(R Z5062 u87 87),Z1198,Z1198⟩,⟨Z2004,(R Z5724 u107 107),Z2004,Z2004⟩,⟨(R u57 Z2926 57),Z6717,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R (R Z4244 u87 87) u124 124),Z7806,Z619⟩,⟨Z1370,(R (R Z5219 u87 87) u124 124),Z1370,Z1370⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z5872 u124 124),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3199,Z6975,Z3199,Z3199⟩⟩,⟨⟨Z750,(R (R Z4567 u106 106) u114 114),Z750,Z750⟩,⟨(R u32 Z1560 32),Z5368,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2582,(R Z6230 u64 64),Z2582,Z2582⟩,⟨Z3425,(R Z7226 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R Z7342 u64 64),(R u1 Z17 1)⟩,⟨Z864,(R Z4626 u114 114),Z864,Z864⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5409 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2671,Z6307,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z212 65),Z3741,Z7510,(R u65 Z212 65)⟩,⟨Z1079,(R Z4958 u15 15),Z1079,Z1079⟩,⟨(R u117 Z1905 117),(R Z5558 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z6537 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4074 u15 15),(R (R Z7684 u46 46) u64 64),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5111,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2032 48),(R Z5767 u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2949 57),Z6790,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4314,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1407 32),(R (R Z5273 u87 87) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2345,Z6042,Z2345,Z2345⟩,⟨Z3258,(R Z7021 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3575,Z7412,(R u4 (R u1 Z36 1) 4)⟩,⟨Z932,Z4693,Z932,Z932⟩,⟨Z1735,(R Z5455 u107 107),Z1735,Z1735⟩,⟨(R (R Z2718 u114 114) u124 124),Z6370,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3792,(R Z7574 u46 46),(R u78 Z274 78)⟩,⟨Z1123,(R Z5011 u15 15),Z1123,Z1123⟩,⟨(R Z1950 u46 46),(R (R Z5669 u106 106) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2884 u64 64),Z6570,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4150 u106 106),Z7710,(R Z515 u15 15)⟩,⟨(R Z1313 u30 30),(R (R Z5159 u107 107) u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2077 u112 112),(R (R Z5802 u107 107) u114 114),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3012 57),Z6850,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4406,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1471 u30 30),(R (R Z5299 u87 87) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨Z3331,(R Z7081 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3619,(R Z7443 u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z980 4),(R Z4725 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z5495 u114 114),Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z6426,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3833,Z7621,(R u4 Z340 4)⟩,⟨Z1151,(R Z5031 u15 15),Z1151,Z1151⟩,⟨Z1975,(R Z5705 u124 124),Z1975,Z1975⟩,⟨Z2907,(R Z6650 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4214 u87 87) u106 106),(R Z7756 u30 30),(R u4 Z560 4)⟩,⟨Z1340,(R Z5191 u124 124),Z1340,Z1340⟩,⟨Z2145,(R (R Z5854 u114 114) u124 124),Z2145,Z2145⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6935,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨Z1535,Z5325,Z1535,Z1535⟩,⟨Z2507,Z6178,Z2507,Z2507⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,(R Z7473 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R Z4932 u15 15) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R Z5532 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z6489 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,(R Z7650 u30 30),(R u68 Z378 68)⟩,⟨Z1221,(R (R Z5070 u87 87) u124 124),Z1221,Z1221⟩,⟨Z2009,(R Z5742 u114 114),Z2009,Z2009⟩,⟨(R u121 Z2930 121),Z6725,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4254,(R Z7819 u46 46),(R (R Z623 u14 14) u15 15)⟩,⟨Z1375,(R Z5231 u87 87),Z1375,Z1375⟩,⟨(R u48 (R u44 Z2259 44) 48),Z5958,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z754,(R Z4574 u106 106),Z754,Z754⟩,⟨Z1568,(R (R Z5376 u106 106) u114 114),Z1568,Z1568⟩,⟨Z2623,Z6246,Z2623,Z2623⟩,⟨Z3441,(R Z7238 u30 30),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7352 u64 64),(R u65 Z22 65)⟩,⟨Z887,Z4646,Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5415 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6318,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z219 65),Z3762,(R (R Z7527 u30 30) u46 46),(R u65 Z219 65)⟩,⟨Z1103,(R Z4965 u15 15),Z1103,Z1103⟩,⟨(R u117 Z1913 117),Z5564,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R Z6545 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4085 u15 15) u107 107),(R Z7688 u30 30),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5135 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2041 48),(R (R Z5777 u106 106) u114 114),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2953 57),(R Z6819 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4358 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1423,(R (R Z5277 u87 87) u107 107),Z1423,Z1423⟩,⟨(R u78 Z2383 78),(R Z6062 u30 30),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3263,(R (R Z7033 u46 46) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3585,Z7427,(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R Z4699 u124 124),Z941,Z941⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5467 u106 106) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2724 53),Z6379,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3799,Z7580,(R Z303 u15 15)⟩,⟨Z1127,(R (R Z5016 u15 15) u106 106),Z1127,Z1127⟩,⟨Z1955,(R (R Z5677 u107 107) u124 124),Z1955,Z1955⟩,⟨Z2893,Z6594,Z2893,Z2893⟩⟩,⟨⟨Z531,Z4170,(R Z7722 u64 64),Z531⟩,⟨Z1325,(R Z5163 u107 107),Z1325,Z1325⟩,⟨(R Z2081 u112 112),(R (R Z5808 u107 107) u124 124),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z3036 121),(R Z6873 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4414,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1484,(R (R Z5304 u87 87) u124 124),Z1484,Z1484⟩,⟨Z2442,(R Z6130 u30 30),Z2442,Z2442⟩,⟨Z3351,(R Z7117 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R Z7450 u30 30),(R u4 Z155 4)⟩,⟨(R u4 Z987 4),Z4730,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z6446 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3841,(R Z7631 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1184 32),(R (R Z5042 u15 15) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1982,(R Z5712 u106 106),Z1982,Z1982⟩,⟨Z2911,(R Z6670 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R Z4219 u87 87) u107 107),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1349,(R (R Z5199 u87 87) u107 107),Z1349,Z1349⟩,⟨(R u44 Z2194 44),(R (R Z5860 u114 114) u124 124),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6945 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z742,(R Z4543 u124 124),Z742,Z742⟩,⟨(R u78 Z1545 78),Z5336,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6193 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,Z7190,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3696,(R Z7478 u64 64),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R Z4937 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5543 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),(R Z6494 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R Z7659 u64 64),(R u1 Z389 1)⟩,⟨(R Z1231 u87 87),(R Z5078 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2013,(R Z5751 u124 124),Z2013,Z2013⟩,⟨(R u121 Z2936 121),Z6742,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4274 u106 106),(R Z7831 u64 64),(R u78 Z629 78)⟩,⟨Z1387,(R Z5257 u87 87),Z1387,Z1387⟩,⟨Z2310,Z5986,Z2310,Z2310⟩,⟨Z3211,Z6986,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4586 u106 106),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1595,(R Z5382 u107 107),Z1595,Z1595⟩,⟨Z2645,Z6262,Z2645,Z2645⟩,⟨Z3488,(R Z7247 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z7272,(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R Z4604 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5394 u124 124),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2659,(R Z6290 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z180 1),Z3726,Z7490,(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R (R Z4949 u15 15) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1883 53),(R Z5550 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2789 117),Z6510,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3886,Z7670,(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),Z5087,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2024,(R (R (R Z5758 u106 106) u107 107) u124 124),Z2024,Z2024⟩,⟨(R u121 Z2942 121),Z6776,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4292 u114 114),(R Z7842 u64 64),(R u78 Z635 78)⟩,⟨Z1392,(R Z5263 u87 87),Z1392,Z1392⟩,⟨Z2322,Z6006,Z2322,Z2322⟩,⟨Z3237,(R (R Z7000 u30 30) u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R (R Z7394 u46 46) u64 64),(R u65 Z29 65)⟩,⟨(R Z913 u114 114),(R (R Z4682 u114 114) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1700 65),(R Z5422 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2692,Z6342,Z2692,Z2692⟩⟩,⟨⟨(R Z250 u14 14),Z3780,Z7555,(R Z250 u14 14)⟩,⟨Z1113,(R (R Z4999 u15 15) u124 124),Z1113,Z1113⟩,⟨Z1928,(R Z5581 u124 124),Z1928,Z1928⟩,⟨(R u117 Z2844 117),(R Z6558 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z464,(R (R Z4110 u15 15) u124 124),(R Z7695 u30 30),Z464⟩,⟨Z1288,(R Z5149 u106 106),Z1288,Z1288⟩,⟨Z2057,(R (R Z5783 u106 106) u124 124),Z2057,Z2057⟩,⟨Z2999,Z6833,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z688 78),Z4378,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5283 u87 87) u107 107),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2402 48),Z6078,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7052 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3594,(R Z7433 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z967,Z4708,Z967,Z967⟩,⟨Z1782,(R Z5473 u107 107),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6406,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z329,Z3823,(R Z7587 u64 64),Z329⟩,⟨Z1134,(R (R Z5021 u15 15) u107 107),Z1134,Z1134⟩,⟨Z1965,(R (R Z5695 u114 114) u124 124),Z1965,Z1965⟩,⟨Z2899,Z6618,Z2899,Z2899⟩⟩,⟨⟨(R Z545 u107 107),Z4186,(R Z7735 u30 30),(R Z545 u107 107)⟩,⟨Z1331,(R (R Z5180 u114 114) u124 124),Z1331,Z1331⟩,⟨(R u57 Z2095 57),(R Z5816 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u44 Z3066 44),(R Z6900 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u78 Z704 78),Z4493,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1497,(R (R Z5311 u87 87) u124 124),Z1497,Z1497⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6154 u46 46),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3359,Z7126,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R Z7460 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z4917 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z5507 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6462,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3861,Z7641,(R u68 Z365 68)⟩,⟨(R u32 Z1193 32),(R (R Z5048 u15 15) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1998,(R Z5720 u107 107),Z1998,Z1998⟩,⟨(R u57 Z2920 57),(R Z6706 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4238 u87 87),(R Z7791 u46 46),(R u68 Z586 68)⟩,⟨Z1367,(R (R Z5212 u87 87) u106 106),Z1367,Z1367⟩,⟨(R u44 Z2245 44),Z5868,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6967 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z747,(R (R Z4556 u106 106) u107 107),Z747,Z747⟩,⟨(R u32 Z1555 32),(R Z5363 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,(R Z6218 u46 46),Z2576,Z2576⟩,⟨Z3420,Z7209,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,Z7296,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4612 u107 107) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1623 32),(R (R Z5405 u114 114) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,Z6302,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3737,(R Z7502 u30 30),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),(R Z4955 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R Z5555 u107 107),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2809 53),(R Z6530 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4054 u15 15) u87 87),Z7676,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5101,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2028,(R Z5764 u106 106),Z2028,Z2028⟩,⟨Z2946,Z6782,Z2946,Z2946⟩⟩,⟨⟨Z644,Z4306,Z644,Z644⟩,⟨Z1398,(R (R (R Z5268 u87 87) u106 106) u107 107),Z1398,Z1398⟩,⟨Z2334,(R Z6026 u64 64),Z2334,Z2334⟩,⟨Z3246,Z7010,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R Z7401 u30 30),(R u65 Z33 65)⟩,⟨Z917,(R Z4690 u114 114),Z917,Z917⟩,⟨Z1723,(R Z5448 u114 114),Z1723,Z1723⟩,⟨(R Z2715 u114 114),Z6358,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u78 Z262 78),Z3786,Z7567,(R u78 Z262 78)⟩,⟨Z1117,(R Z5007 u15 15),Z1117,Z1117⟩,⟨(R Z1945 u46 46),(R (R Z5663 u106 106) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2880 u64 64),(R (R Z6566 u30 30) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4130,(R Z7704 u64 64),(R Z490 u106 106)⟩,⟨(R Z1310 u30 30),(R (R Z5154 u106 106) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2066,(R (R Z5787 u106 106) u124 124),Z2066,Z2066⟩,⟨(R u57 Z3003 57),(R Z6838 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4386 u107 107),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1461,(R (R Z5289 u87 87) u124 124),Z1461,Z1461⟩,⟨(R u48 Z2407 48),(R Z6100 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3318,Z7071,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,(R Z7440 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R (R Z5478 u107 107) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3829,Z7599,Z334⟩,⟨Z1139,(R (R Z5027 u15 15) u107 107),Z1139,Z1139⟩,⟨Z1972,Z5700,Z1972,Z1972⟩,⟨Z2904,(R Z6638 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R Z4206 u87 87),(R (R Z7747 u30 30) u64 64),(R u4 Z554 4)⟩,⟨Z1337,Z5186,Z1337,Z1337⟩,⟨(R u121 Z2128 121),Z5831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6932,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z735,(R Z4514 u106 106),Z735,Z735⟩,⟨(R u78 Z1532 78),(R Z5318 u107 107),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2463 48),(R Z6168 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3376,Z7160,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3672,Z7468,(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R Z4926 u15 15) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z5528,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),Z6471,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,(R Z7646 u30 30),(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),(R (R Z5063 u87 87) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2005,(R Z5729 u124 124),Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4246 u87 87),(R Z7807 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1372,(R Z5221 u87 87),Z1372,Z1372⟩,⟨(R u48 (R u44 Z2253 44) 48),Z5903,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3200,Z6976,Z3200,Z3200⟩⟩,⟨⟨Z751,(R (R Z4568 u106 106) u114 114),Z751,Z751⟩,⟨(R u32 Z1562 32),(R Z5370 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2584,Z6234,Z2584,Z2584⟩,⟨Z3427,(R Z7228 u30 30),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7343 u30 30),(R u1 Z18 1)⟩,⟨Z879,Z4629,Z879,Z879⟩,⟨(R (R u32 Z1631 32) u64 64),Z5411,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2672,(R Z6309 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R Z7511 u64 64),(R u65 Z213 65)⟩,⟨Z1088,(R Z4962 u15 15),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z5560 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z6538 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4078 u15 15),Z7685,(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5112 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,(R (R Z5774 u106 106) u114 114),Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R Z6792 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4346 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1413 32),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2346,Z6050,Z2346,Z2346⟩,⟨Z3259,(R Z7023 u46 46),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3577,(R Z7422 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z4694,Z935,Z935⟩,⟨Z1736,(R Z5461 u124 124),Z1736,Z1736⟩,⟨(R u53 Z2721 53),Z6374,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3793,Z7576,Z277⟩,⟨Z1124,(R (R (R Z5012 u15 15) u106 106) u107 107),Z1124,Z1124⟩,⟨Z1951,(R Z5670 u106 106),Z1951,Z1951⟩,⟨(R Z2885 u64 64),Z6577,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z517,(R Z4154 u107 107),(R Z7711 u64 64),Z517⟩,⟨Z1316,(R Z5160 u107 107),Z1316,Z1316⟩,⟨(R Z2078 u112 112),(R (R (R Z5804 u107 107) u114 114) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3013 57),(R Z6855 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4409 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1473,(R (R (R Z5300 u87 87) u114 114) u124 124),Z1473,Z1473⟩,⟨Z2415,Z6122,Z2415,Z2415⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R Z7444 u30 30),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R Z4726 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1815 u107 107),(R (R Z5496 u114 114) u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2741 117),(R Z6434 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R Z7622 u64 64),(R u4 Z341 4)⟩,⟨Z1153,(R (R Z5033 u15 15) u124 124),Z1153,Z1153⟩,⟨Z1976,(R Z5706 u124 124),Z1976,Z1976⟩,⟨Z2908,(R Z6658 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z4215 u87 87) u106 106),(R Z7757 u30 30),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1341,(R Z5193 u87 87),Z1341,Z1341⟩,⟨(R u44 Z2151 44),(R Z5856 u114 114),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6939,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z739,Z4538,Z739,Z739⟩,⟨(R u78 Z1536 78),Z5326,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z7182,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3682,(R Z7475 u46 46),(R u68 Z169 68)⟩,⟨Z1018,(R (R Z4933 u15 15) u87 87),Z1018,Z1018⟩,⟨(R u68 Z1854 68),(R Z5533 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z6490 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,(R (R Z7651 u30 30) u64 64),(R u68 Z379 68)⟩,⟨Z1224,(R Z5071 u87 87),Z1224,Z1224⟩,⟨Z2010,(R Z5744 u124 124),Z2010,Z2010⟩,⟨(R u121 Z2932 121),(R Z6730 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4256,Z7821,(R u78 Z626 78)⟩,⟨Z1377,(R (R Z5232 u87 87) u124 124),Z1377,Z1377⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5966,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3207,(R Z6982 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z755,(R (R Z4578 u106 106) u124 124),Z755,Z755⟩,⟨Z1571,(R Z5378 u106 106),Z1571,Z1571⟩,⟨Z2634,Z6250,Z2634,Z2634⟩,⟨Z3443,Z7242,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R (R Z7361 u30 30) u64 64),(R u65 Z23 65)⟩,⟨Z888,(R Z4673 u114 114),Z888,Z888⟩,⟨(R u65 Z1689 65),(R Z5416 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,Z6322,Z2681,Z2681⟩⟩,⟨⟨Z225,Z3763,(R Z7528 u30 30),Z225⟩,⟨Z1104,(R (R Z4969 u15 15) u106 106),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z5565,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),(R Z6546 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,(R (R Z4086 u15 15) u107 107),(R Z7689 u30 30),Z436⟩,⟨(R u121 Z1276 121),Z5137,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2044 48),(R (R Z5778 u106 106) u114 114),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2954 57),Z6823,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4362,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1441 u96 96),(R (R (R Z5279 u87 87) u107 107) u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u78 Z2384 78),Z6066,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3292,(R Z7035 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3587,Z7428,(R u68 (R u65 Z63 65) 68)⟩,⟨Z943,Z4701,Z943,Z943⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5468 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2725 53),(R Z6386 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3800,Z7582,(R Z306 u15 15)⟩,⟨Z1128,(R (R Z5017 u15 15) u106 106),Z1128,Z1128⟩,⟨Z1961,(R Z5684 u124 124),Z1961,Z1961⟩,⟨Z2894,(R Z6598 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z540,Z4174,(R Z7727 u46 46),Z540⟩,⟨Z1326,(R Z5164 u107 107),Z1326,Z1326⟩,⟨(R Z2082 u112 112),(R Z5809 u107 107),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3038 121),(R (R Z6880 u46 46) u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4418,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1485,(R Z5306 u87 87),Z1485,Z1485⟩,⟨Z2443,Z6138,Z2443,Z2443⟩,⟨Z3352,(R Z7118 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3637,(R Z7451 u30 30),(R u4 Z156 4)⟩,⟨(R u4 Z989 4),Z4732,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5503 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,(R Z7633 u30 30),(R u4 Z351 4)⟩,⟨Z1186,(R (R Z5043 u15 15) u114 114),Z1186,Z1186⟩,⟨Z1984,(R Z5713 u106 106),Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z6690 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4222 u87 87),(R (R Z7767 u30 30) u64 64),(R u68 Z574 68)⟩,⟨Z1358,(R Z5204 u87 87),Z1358,Z1358⟩,⟨(R u44 Z2196 44),(R (R Z5861 u114 114) u124 124),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6948,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z743,Z4546,Z743,Z743⟩,⟨(R u78 Z1546 78),(R Z5353 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6194 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3707,(R Z7483 u46 46),(R u68 Z173 68)⟩,⟨(R u53 Z1036 53),(R Z4941 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1865 u108 108),(R (R Z5545 u106 106) u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2782 117),Z6497,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,Z7661,(R u1 Z392 1)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5079 u107 107),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2014,(R (R Z5753 u106 106) u107 107),Z2014,Z2014⟩,⟨(R u121 Z2937 121),(R Z6744 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4275 u106 106),(R Z7837 u46 46),(R u78 Z631 78)⟩,⟨Z1388,(R (R Z5258 u87 87) u106 106),Z1388,Z1388⟩,⟨(R Z2316 u46 46),(R Z5989 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3232 u64 64),(R Z6988 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4587 u106 106),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1598,(R (R Z5387 u107 107) u124 124),Z1598,Z1598⟩,⟨Z2646,Z6270,Z2646,Z2646⟩,⟨Z3489,(R Z7248 u30 30),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z7282 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z4609 u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1611 32),Z5396,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,(R Z6292 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z186 1),Z3729,Z7495,(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),(R Z4950 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),(R Z5551 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z6518 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z402 1),Z3903,(R Z7672 u64 64),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R Z5092 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2025,(R (R Z5759 u106 106) u107 107),Z2025,Z2025⟩,⟨(R u121 Z2943 121),(R Z6778 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z637,Z4293,(R Z7849 u46 46),Z637⟩,⟨Z1393,(R Z5264 u87 87),Z1393,Z1393⟩,⟨Z2323,(R Z6014 u46 46),Z2323,Z2323⟩,⟨Z3243,Z7003,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7395,(R u65 Z30 65)⟩,⟨(R Z914 u114 114),(R (R Z4683 u114 114) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5428 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,(R Z6346 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z251,Z3782,(R Z7561 u46 46),Z251⟩,⟨Z1114,(R (R Z5002 u15 15) u106 106),Z1114,Z1114⟩,⟨Z1931,(R Z5584 u124 124),Z1931,Z1931⟩,⟨(R u117 Z2846 117),(R Z6561 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4114 u15 15),(R (R Z7696 u30 30) u64 64),(R Z466 u14 14)⟩,⟨Z1302,(R (R Z5151 u106 106) u114 114),Z1302,Z1302⟩,⟨Z2059,(R Z5784 u106 106),Z2059,Z2059⟩,⟨(R u57 Z3000 57),(R Z6835 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4381 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5284 u87 87) u107 107),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u48 Z2403 48),(R Z6086 u46 46),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7053,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3595,(R Z7434 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u87 87),(R Z4710 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1787,(R (R Z5475 u107 107) u114 114),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z6409 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3826,(R Z7588 u30 30),(R Z330 u87 87)⟩,⟨Z1135,(R (R (R Z5023 u15 15) u107 107) u114 114),Z1135,Z1135⟩,⟨Z1966,(R Z5697 u114 114),Z1966,Z1966⟩,⟨Z2901,Z6622,Z2901,Z2901⟩⟩,⟨⟨Z546,(R Z4190 u87 87),(R (R Z7740 u30 30) u64 64),Z546⟩,⟨Z1334,(R Z5182 u114 114),Z1334,Z1334⟩,⟨(R u57 Z2100 57),(R (R Z5825 u114 114) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u44 Z3072 44),Z6902,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z732,Z4496,Z732,Z732⟩,⟨Z1498,(R Z5312 u87 87),Z1498,Z1498⟩,⟨(R Z2451 u112 112),Z6158,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3372,(R (R Z7136 u30 30) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,Z7461,(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R Z4920 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5508,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u53 Z2754 53),Z6466,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3866,(R Z7642 u64 64),(R u68 Z366 68)⟩,⟨(R u32 Z1196 32),(R (R Z5054 u15 15) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2000,(R (R Z5722 u107 107) u124 124),Z2000,Z2000⟩,⟨(R u57 Z2921 57),(R Z6710 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4242 u87 87) u124 124),(R (R Z7793 u46 46) u64 64),(R u68 Z589 68)⟩,⟨Z1368,(R (R Z5213 u87 87) u107 107),Z1368,Z1368⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z5869 u124 124),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3196,(R Z6970 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z748,(R (R Z4565 u106 106) u114 114),Z748,Z748⟩,⟨(R u32 Z1557 32),(R Z5364 u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2579,Z6222,Z2579,Z2579⟩,⟨Z3422,(R Z7217 u30 30),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,Z7299,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4614 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5407 u114 114),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2667,Z6305,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3738,Z7503,(R u65 Z207 65)⟩,⟨(R Z1070 u87 87),(R (R Z4956 u15 15) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1900 117),(R (R Z5556 u107 107) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),(R Z6533 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4058 u15 15),(R Z7677 u64 64),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),(R Z5105 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2029,(R (R Z5765 u106 106) u124 124),Z2029,Z2029⟩,⟨(R u57 Z2947 57),(R Z6783 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,Z4309,Z645,Z645⟩,⟨(R u32 Z1399 32),(R (R Z5269 u87 87) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2342,(R Z6028 u64 64),Z2342,Z2342⟩,⟨Z3247,(R Z7015 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R Z7410 u64 64),(R u65 Z34 65)⟩,⟨Z922,(R Z4691 u114 114),Z922,Z922⟩,⟨Z1729,(R Z5451 u124 124),Z1729,Z1729⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6361 u30 30),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3787,(R Z7568 u30 30),(R u78 Z263 78)⟩,⟨Z1118,(R (R Z5009 u15 15) u124 124),Z1118,Z1118⟩,⟨(R Z1948 u46 46),(R (R Z5666 u106 106) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2881 u64 64),(R (R Z6567 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,Z4134,Z7706,Z493⟩,⟨(R Z1311 u30 30),(R Z5156 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2068,(R (R Z5793 u107 107) u124 124),Z2068,Z2068⟩,⟨(R u57 Z3010 57),(R Z6845 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4390,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1469 u30 30),(R Z5291 u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2409 48),Z6102,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3319,Z7076,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,Z7441,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5479 u107 107),Z1803,Z1803⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R Z7601 u46 46),(R u4 Z335 4)⟩,⟨Z1143,(R (R Z5028 u15 15) u107 107),Z1143,Z1143⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨Z2905,Z6642,Z2905,Z2905⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z4210 u87 87),(R (R Z7753 u30 30) u64 64),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1338,Z5189,Z1338,Z1338⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5832 u124 124),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6933,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z736,(R Z4518 u107 107),Z736,Z736⟩,⟨Z1533,Z5319,Z1533,Z1533⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6170,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3378,(R Z7162 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3674,Z7471,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z5529 u124 124),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u53 Z2758 53),(R Z6478 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R (R Z7648 u30 30) u46 46),(R u68 Z373 68)⟩,⟨(R u32 Z1202 32),(R (R Z5064 u87 87) u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2007,Z5731,Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z6720,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4250 u87 87),(R (R Z7814 u46 46) u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1373,(R (R Z5225 u87 87) u106 106),Z1373,Z1373⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z5914 u30 30),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3204,(R Z6978 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z752,(R Z4569 u106 106),Z752,Z752⟩,⟨Z1564,(R (R Z5373 u106 106) u107 107),Z1564,Z1564⟩,⟨Z2585,Z6238,Z2585,Z2585⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7349 u46 46),(R u65 Z20 65)⟩,⟨Z882,Z4634,Z882,Z882⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5412 u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2677,(R Z6310 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3759,Z7520,(R u65 Z214 65)⟩,⟨(R Z1098 u30 30),(R (R Z4963 u15 15) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1909 117),Z5562,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z6541 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4081 u15 15) u106 106),(R Z7686 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5128 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2038 48),(R (R Z5775 u106 106) u114 114),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2951 57),Z6800,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4350,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1418,(R (R Z5275 u87 87) u106 106),Z1418,Z1418⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨Z3260,(R Z7026 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3579,Z7423,(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,(R Z4697 u124 124),Z938,Z938⟩,⟨Z1738,(R (R Z5464 u106 106) u107 107),Z1738,Z1738⟩,⟨(R u53 Z2722 53),Z6377,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3794,(R Z7577 u64 64),Z281⟩,⟨Z1125,(R (R Z5013 u15 15) u106 106),Z1125,Z1125⟩,⟨Z1952,(R Z5671 u106 106),Z1952,Z1952⟩,⟨Z2890,Z6578,Z2890,Z2890⟩⟩,⟨⟨(R Z518 u15 15),(R Z4166 u114 114),(R Z7719 u46 46),(R Z518 u15 15)⟩,⟨Z1317,(R Z5161 u107 107),Z1317,Z1317⟩,⟨Z2079,(R (R Z5805 u107 107) u114 114),Z2079,Z2079⟩,⟨(R u57 Z3014 57),(R Z6859 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4410 u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1475,(R (R Z5302 u87 87) u114 114),Z1475,Z1475⟩,⟨Z2418,Z6126,Z2418,Z2418⟩,⟨Z3339,(R Z7106 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R Z7447 u30 30),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z4727 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1816 u107 107),(R Z5498 u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2742 117),Z6438,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R Z7627 u46 46),(R u4 Z345 4)⟩,⟨Z1182,(R Z5034 u15 15),Z1182,Z1182⟩,⟨Z1977,(R (R Z5708 u106 106) u107 107),Z1977,Z1977⟩,⟨Z2909,Z6662,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4217 u87 87) u107 107),(R (R Z7758 u30 30) u64 64),(R u4 Z563 4)⟩,⟨Z1346,(R Z5197 u87 87),Z1346,Z1346⟩,⟨(R Z2161 u46 46),(R (R Z5857 u114 114) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6940,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z740,Z4540,Z740,Z740⟩,⟨(R u78 Z1543 78),(R Z5330 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3684,Z7476,(R u68 Z170 68)⟩,⟨Z1023,(R (R (R Z4934 u15 15) u87 87) u124 124),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R Z5539 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z6491 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3879,Z7654,Z384⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5072 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2011,(R Z5747 u124 124),Z2011,Z2011⟩,⟨(R u121 Z2933 121),Z6734,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4258,(R Z7822 u64 64),(R u78 Z627 78)⟩,⟨Z1381,(R Z5234 u87 87),Z1381,Z1381⟩,⟨(R u44 Z2266 44),Z5970,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3208,Z6984,Z3208,Z3208⟩⟩,⟨⟨Z757,(R (R Z4579 u106 106) u124 124),Z757,Z757⟩,⟨Z1591,(R (R Z5379 u106 106) u124 124),Z1591,Z1591⟩,⟨Z2635,(R Z6253 u30 30),Z2635,Z2635⟩,⟨Z3445,(R Z7244 u46 46),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7369 u64 64),(R u65 Z24 65)⟩,⟨Z895,(R Z4674 u114 114),Z895,Z895⟩,⟨(R u65 Z1692 65),Z5417,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2689,Z6326,Z2689,Z2689⟩⟩,⟨⟨Z228,Z3775,(R (R Z7530 u30 30) u64 64),Z228⟩,⟨Z1105,(R (R Z4976 u15 15) u124 124),Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R (R Z5574 u114 114) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),(R (R Z6553 u30 30) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R Z4090 u15 15),(R Z7690 u30 30),Z440⟩,⟨(R u121 Z1277 121),(R Z5139 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2045 48),(R Z5779 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2955 57),(R Z6828 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4366,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5280 u87 87) u107 107),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u78 Z2394 78),Z6070,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7036 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3589,(R Z7430 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z952,Z4702,Z952,Z952⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5469 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2726 53),Z6394,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z316,Z3801,(R Z7584 u46 46),Z316⟩,⟨Z1130,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1130,Z1130⟩,⟨Z1962,Z5686,Z1962,Z1962⟩,⟨Z2895,Z6602,Z2895,Z2895⟩⟩,⟨⟨(R Z541 u107 107),Z4175,(R (R Z7729 u46 46) u64 64),(R Z541 u107 107)⟩,⟨Z1328,Z5168,Z1328,Z1328⟩,⟨Z2083,(R (R Z5811 u107 107) u124 124),Z2083,Z2083⟩,⟨(R u121 Z3040 121),(R Z6882 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4470,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1487,(R (R Z5307 u87 87) u124 124),Z1487,Z1487⟩,⟨Z2447,Z6142,Z2447,Z2447⟩,⟨Z3353,Z7120,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,(R (R Z7452 u30 30) u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R Z4904 u15 15) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z5504,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z6453 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3858,Z7634,(R u4 Z352 4)⟩,⟨(R u32 Z1187 32),(R (R (R Z5044 u15 15) u114 114) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1986,(R (R Z5714 u106 106) u124 124),Z1986,Z1986⟩,⟨(R u57 Z2916 57),(R Z6694 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4230 u87 87) u114 114),(R (R Z7768 u30 30) u64 64),(R u68 Z577 68)⟩,⟨Z1361,(R Z5207 u87 87),Z1361,Z1361⟩,⟨(R u44 Z2198 44),Z5865,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6953,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z744,Z4550,Z744,Z744⟩,⟨(R Z1548 u96 96),(R Z5354 u107 107),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6202,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7192 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3710,(R (R Z7485 u46 46) u64 64),(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),(R (R Z4942 u15 15) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z5547 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2783 117),Z6498,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R Z7663 u46 46),(R u1 Z395 1)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5080,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2016,(R (R (R Z5755 u106 106) u107 107) u114 114),Z2016,Z2016⟩,⟨(R u121 Z2938 121),(R Z6747 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4278 u107 107),(R (R Z7839 u46 46) u64 64),(R u78 Z632 78)⟩,⟨Z1389,(R (R Z5259 u87 87) u107 107),Z1389,Z1389⟩,⟨(R Z2318 u46 46),(R Z5990 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3233 u64 64),Z6990,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4590 u107 107),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5388 u107 107),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2648,(R Z6278 u46 46),Z2648,Z2648⟩,⟨Z3491,(R (R Z7256 u30 30) u64 64),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34321 ok34321)
