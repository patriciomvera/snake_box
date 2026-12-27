import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35689 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 999903577189629978) (lf 90117)) (node (lf 125906229469349) (lf 16912449541) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1152999579327774732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1384601) (lf 3178841) (lf 8560289137286418513952) (lf 1384601)) (node (lf 95119232770189) (lf 6641611587432091074604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 1144034160576168026) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693613) (lf 140747018027022) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 3506557) (lf 8191246182614638837816) (lf 14026940557)) (node (lf 103916265447589) (lf 8412526041208705155118) (lf 103916265447589) (lf 103916265447589)) (node (lf 1720516) (lf 15233925140) (lf 1720516) (lf 1720516)) (node (lf 8121147479) (lf 828752495148040212) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022454287) (lf 98964972896308) (lf 1153043564893814872) (lf 18144022454287)) (node (lf 12685107373) (lf 963869283820683316) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 140754334023716) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 8191093041535610290198) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1138823) (lf 3391797) (lf 7010501426313609642016) (lf 1138823)) (node (lf 127004935774371) (lf 139646903238768) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 9298086866831360507980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 8560027917512914272268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3244383) (lf 1153029267752779812) (lf 9887797105876965343236)) (node (lf 3154436111) (lf 98967589650476) (lf 3154436111) (lf 3154436111)) (node (lf 122609573945487) (lf 139654889193596) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 7305739393590442262542) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243022086067363844) (lf 86868935032839) (lf 8560145037491505184828) (lf 1243022086067363844)) (node (lf 93696104730988573316399126) (lf 112161863598126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 138004279394324) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 855787287454646292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521357582479) (lf 12482723845) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341871) (lf 1035926877858742324) (lf 8523341871) (lf 8523341871)) (node (lf 122610245099679) (lf 1130517868027969592) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249059064) (lf 7674692293861860409366) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1351813) (lf 3350935) (lf 8560118000500578123808) (lf 1351813)) (node (lf 466985) (lf 774706004842872862) (lf 466985) (lf 466985)) (node (lf 6107521091) (lf 9298140911126400680014) (lf 6107521091) (lf 6107521091)) (node (lf 1007725) (lf 8560181039900245147660) (lf 1007725) (lf 1007725))) (node (node (lf 81604190059559036492267526) (lf 3228009) (lf 1153024869840420902) (lf 81604190059559036492267526)) (node (lf 385069) (lf 9298077842039919706156) (lf 385069) (lf 385069)) (node (lf 62127843434573) (lf 124803965157388) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 1153030365788028942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 11543830572) (lf 1153030369009254462) (lf 1677910037)) (node (lf 1116994424494424216) (lf 136351119769646) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798001593970114710) (lf 103360737280026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 114355383959572) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1318945) (lf 112157702848519) (lf 1318945) (lf 1318945)) (node (lf 105015844126878) (lf 13825065014) (lf 105015844126878) (lf 105015844126878)) (node (lf 811075) (lf 124807186972732) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 936831192039817238) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204805) (lf 3375437) (lf 7305793446681575456800) (lf 204805)) (node (lf 11745468587) (lf 9371783745845017919518) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 125358687682646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 1044913185855012878) (lf 2056431) (lf 2056431))) (node (node (lf 7600842271574514024582) (lf 3539315) (lf 7010609525898806263864) (lf 7600842271574514024582)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 1022399588314824718) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 140747554865172) (lf 2056419) (lf 2056419))) (node (node (lf 50029859659795) (lf 11677319173) (lf 7969930297422576746566) (lf 50029859659795)) (node (lf 1126003273486450858) (lf 1144013269854765108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 52232909905947) (lf 1022435873407041568) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020088513050675216444) (lf 891795194289274902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013854883) (lf 1035947770123173978) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 16912449590) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1044959921408114758) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293461) (lf 1044923081459761178) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 999907975236206618) (lf 286727)) (node (lf 8412526037914533249156) (lf 17046741118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 126456320278586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 140746883760140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3293529) (lf 8560036937906308562980) (lf 1812045835)) (node (lf 130303739076749) (lf 7895990184446622285868) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784527) (lf 136354743648356) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 7231844330904412749838) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3408255) (lf 8191291218610912624696) (lf 1543675923)) (node (lf 103366241173668) (lf 9371756733043346669614) (lf 103366241173668) (lf 103366241173668)) (node (lf 48934106587207) (lf 124805710135316) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800631) (lf 1044925280483049492) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121431) (lf 1144013270325116980) (lf 1153049062854688862) (lf 34636831121431)) (node (lf 139100905971885) (lf 8412697181293080428596) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 1022421580158320678) (lf 69825364451407) (lf 69825364451407)) (node (lf 140204310257855) (lf 7674593214670058078230) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1204363) (lf 3359031) (lf 6789149504627947126816) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1144050653250650119) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 7674674273965792755724) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731940491) (lf 3375461) (lf 8560226089090658467876) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 9371756731943835041836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439694991) (lf 1144039658134306916) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735087) (lf 1153022669206519822) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 810742494416699397) (lf 8191246184813662093372) (lf 47832447049751)) (node (lf 3825655849) (lf 8486430111093989425198) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 846759199962005526) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543862660726840) (lf 936853181466918932) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122606352326799) (lf 102263507779642) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216705591) (lf 9298276004821570879540) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579599) (lf 140749837197368) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227907) (lf 7674701301061115166742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3522881) (lf 846764697050382368) (lf 188423)) (node (lf 12416524455) (lf 6862972508620426952734) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 138552290541646) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 8191291194421656813580) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 3391851) (lf 1153025969352065062) (lf 96216999387275)) (node (lf 7583670313) (lf 8486430109994477797420) (lf 7583670313) (lf 7583670313)) (node (lf 12396576851988690042896) (lf 1022407284762116108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 1153040261392826382) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 94566926385196) (lf 8560226103384309628990) (lf 2214797333)) (node (lf 34638710399003) (lf 9371972905825460846638) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549304248486510664) (lf 138004279394330) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153058409375531192) (lf 1044953867785797652) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805829785) (lf 1035941173053407310) (lf 10805829785) (lf 10805829785)) (node (lf 516157) (lf 981902372551442486) (lf 516157) (lf 516157)) (node (lf 1859779) (lf 140750105632828) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 8560262110191096102934) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335897) (lf 3457359) (lf 7674737335355692335136) (lf 335897)) (node (lf 11745452195) (lf 9298086841542593069086) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 139652339056726) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755))) (node (node (lf 139279) (lf 3424633) (lf 8560136028093227171896) (lf 139279)) (node (lf 31339638579237) (lf 9150620983040286703660) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794259) (lf 1022408384407977998) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 17180082196) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 1026916381478387758) (lf 8560262136579375169606) (lf 10404224882845061103626)) (node (lf 4094124077) (lf 102266661453876) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 1044959918857977888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946156) (lf 140747554897942) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 139646433361974) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 1044959922079203408) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227927) (lf 140748494503962) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 140751447654426) (lf 548875)) (node (lf 30239724216359) (lf 1135032459483644004) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 139650460008506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 1153003977374351372) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9597722763) (lf 3440987) (lf 8560118002699601379364) (lf 9597722763)) (node (lf 1062944631225090188) (lf 9297942734051098345516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364581849158054887438) (lf 136354877866086) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 1153009475066789902) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570224147) (lf 8926396423) (lf 1044936275599786040) (lf 5570224147)) (node (lf 34638441930775) (lf 11677384750) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 124807320944660) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 999890383049900052) (lf 17114800375) (lf 17114800375))) (node (node (lf 17044242358287) (lf 1089590) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 12080513076) (lf 1564735) (lf 1564735)) (node (lf 52232641437727) (lf 1130525563401519142) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445881521099733975230) (lf 6936804516513626652694) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3522871) (lf 8560036935707285307424) (lf 1597587)) (node (lf 1384489) (lf 6641602572536254922782) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 138552156323916) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 1153024868095590412) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11611021453) (lf 3359079) (lf 1153043561404153892) (lf 11611021453)) (node (lf 105015105872015) (lf 102266124582956) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 9298276032309361573990) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911023) (lf 1153024868229808142) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279848181766) (lf 837764092583575559) (lf 1153040264479834172) (lf 84023517546408279848181766)) (node (lf 8120639541) (lf 963865985285799982) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 1022439171270885398) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956299961) (lf 1044942872669356052) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 122608365592727) (lf 1135009369000722439) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638307647519) (lf 981886979388424246) (lf 34638307647519) (lf 34638307647519)) (node (lf 1144036915530088654) (lf 1022421581634715708) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3227973) (lf 7231979448788838760480) (lf 1237127)) (node (lf 15637881001) (lf 98966650126366) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 1035941171509903438) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 1044912086343974924) (lf 614443) (lf 614443))) (node (node (lf 96217938911371) (lf 3375473) (lf 8191291208715307974694) (lf 96217938911371)) (node (lf 925713) (lf 963864885774172204) (lf 925713) (lf 925713)) (node (lf 114912858316945) (lf 1022425976460066828) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 1153049057485979662) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1135001673158066220) (lf 1153049060707205182) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 9372080992216517935150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549304248486395928) (lf 1022418281220735008) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1007675) (lf 1044957166320730132) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 117656670568534) (lf 2617548835) (lf 2617548835)) (node (lf 499769) (lf 14630469686) (lf 499769) (lf 499769)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 1153043560464629782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187975) (lf 3244369) (lf 7969930276531855818784) (lf 1187975)) (node (lf 12550758539) (lf 125354929586206) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 1144031961552912470) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 8559964868217642598414) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3539321) (lf 8191210153817619808312) (lf 5435957261)) (node (lf 33538661720085) (lf 9372080991117006307372) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1022421578547707918) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 855771894291628052) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894349) (lf 95665028186119) (lf 1153049061244076102) (lf 12684894349)) (node (lf 68723570860077) (lf 8043699249423435006004) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967331868874) (lf 1022418281489170468) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2089087) (lf 7231844335302459260950) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 15435874311) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 8043708259921224646714) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 1130525566756962392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 936849882931986458) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 140753058463770) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1117019159478976519) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 1144016568390123578) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 7674566187574735667212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3195229) (lf 1153024869706203172) (lf 13624270987)) (node (lf 1433647) (lf 7527082324569524437036) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 16912449648) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 6936723447322287325198) (lf 7584211047) (lf 7584211047))) (node (node (lf 115460667523219) (lf 927828393717252126) (lf 1153049060304551992) (lf 115460667523219)) (node (lf 93696104730989123407855654) (lf 1135002771930923054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 15234465812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783959) (lf 882806686598234132) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882915343) (lf 9060614198) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 8486529193584326639668) (lf 8523341883) (lf 8523341883)) (node (lf 12913288357382577569822) (lf 846777891659677752) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304291885304) (lf 7969822184643240591382) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 172037) (lf 3440955) (lf 7231952427191074488352) (lf 172037)) (node (lf 7046766631) (lf 7600833264370896437278) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 9298122896727891165262) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093864) (lf 7674728317161321299980) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1171471) (lf 3506535) (lf 8560118003799113007142) (lf 1171471)) (node (lf 1071952929991475342) (lf 8043699245025388494892) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297806) (lf 1144052852273938544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211049) (lf 7674728318260832927758) (lf 7584211049) (lf 7584211049))) (node (node (lf 963853893275631750) (lf 927836090298646572) (lf 1153049060572987452) (lf 963853893275631750)) (node (lf 136901614280857) (lf 9298140893534214635566) (lf 136901614280857) (lf 136901614280857)) (node (lf 8191327264458147414166) (lf 124805307432986) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 999907975236206612) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 999903581619609750) (lf 13691297868) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 105015911243935) (lf 1135009369000722486) (lf 105015911243935) (lf 105015911243935)) (node (lf 1144036915261587614) (lf 936852083230507068) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139271) (lf 3211591) (lf 855771896305139744) (lf 139271)) (node (lf 3959791659) (lf 10603642910) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 9298276019115222040654) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 1153049057351761932) (lf 2056429) (lf 2056429))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 1153040263003439142) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 9371927868729675431980) (lf 3959873587) (lf 3959873587)) (node (lf 14027440272) (lf 1130531059214909452) (lf 14027440272) (lf 14027440272)) (node (lf 2056439) (lf 936831191234035732) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 95661135872007) (lf 8560226106682844512324) (lf 14563877015)) (node (lf 105015911276715) (lf 12080037940) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 1130507970812559392) (lf 16711884953) (lf 16711884953)) (node (lf 2056379) (lf 828744798566563862) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010400) (lf 15301640246) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076771388835266596) (lf 140754334236734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 855771894291628058) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3424599) (lf 1153035864554209312) (lf 1253509)) (node (lf 3020201997) (lf 138549069316126) (lf 3020201997) (lf 3020201997)) (node (lf 936861435992506508) (lf 138553095848026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194637) (lf 882783596853805070) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 3391869) (lf 8560172056890246201400) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 7600869301964008489006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 1022439170734014478) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 87967104499732) (lf 7852564533) (lf 7852564533))) (node (node (lf 1540236) (lf 12080021509) (lf 140751447752784) (lf 1540236)) (node (lf 68723570810925) (lf 113261777895476) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605901) (lf 1022431475628900388) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544365527102) (lf 8191075027137100775446) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565667) (lf 1106032) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 117660227125306) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 140754334580840) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408159) (lf 936852081955274778) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 1044939574134423578) (lf 155653)) (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 119859250413626) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 720652908340871180) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 756688309946728580) (lf 3211609) (lf 1153043561135718432) (lf 756688309946728580)) (node (lf 103915460059277) (lf 783720896786710572) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 9372081016405773746266) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 6125039686479826386958) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 3539325) (lf 8560181064089500958776) (lf 14027071633)) (node (lf 846777897163571364) (lf 8486313017503677579310) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1769668) (lf 124805307432980) (lf 1769668) (lf 1769668)) (node (lf 8121147447) (lf 882795691481792532) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636831121435) (lf 98965107114036) (lf 1153049062452035672) (lf 34636831121435)) (node (lf 139100906021037) (lf 9298122882434240004148) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938767) (lf 1022418281623388198) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358887647) (lf 8560027923010472411158) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204359) (lf 3424565) (lf 7674584212968361459744) (lf 1204359)) (node (lf 127005338443943) (lf 139646433361927) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 117661435084876) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 8191102043237306908684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 8191246171619522560036) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 810742498443296812) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967695) (lf 9298194966416557129828) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 7674674275065304383502) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 86870479208478) (lf 1153025970828460092) (lf 1237015)) (node (lf 1515577) (lf 918829989012013102) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 17181728788) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 936852081955274772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282391) (lf 12483338298) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341855) (lf 9298194940028278063156) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612367) (lf 1022439173552586808) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249042680) (lf 8191201127926667378710) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1613957) (lf 3375425) (lf 1153022670414479392) (lf 1613957)) (node (lf 860201) (lf 9150359766565317345310) (lf 860201) (lf 860201)) (node (lf 13893214411) (lf 9371927887421373104206) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 1153030365653811212) (lf 893003) (lf 893003))) (node (node (lf 81605370651179753903570950) (lf 3260777) (lf 7674701309857208188966) (lf 81605370651179753903570950)) (node (lf 7583686701) (lf 8043708252224643252268) (lf 7583686701) (lf 7583686701)) (node (lf 44535523155985) (lf 1022399588180606988) (lf 44535523155985) (lf 44535523155985)) (node (lf 974965) (lf 8191291195521168441358) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1026915279751708677) (lf 7969930293024530235454) (lf 2214797335)) (node (lf 136351858360472) (lf 138550143057966) (lf 136351858360472) (lf 136351858360472)) (node (lf 1777753) (lf 124807186710554) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186360) (lf 999913472794427412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846489) (lf 1135019265344110668) (lf 2214846489) (lf 2214846489)) (node (lf 139650796044462) (lf 1035941170838618166) (lf 139650796044462) (lf 139650796044462)) (node (lf 811043) (lf 999902478013808700) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 8191291199919214952470) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204817) (lf 3457357) (lf 7674728328156437577760) (lf 204817)) (node (lf 11611234467) (lf 112160789856286) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 14362214486) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958091) (lf 140747017977870) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3252619) (lf 7231970454783723536440) (lf 1187857)) (node (lf 12550824083) (lf 138550008840236) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 124804099424270) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 87963077918740) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 11678031918) (lf 8191291226307494019142) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 7600896326860307644468) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 124805307924512) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020088513050138345532) (lf 936831191234068502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013887651) (lf 119855693824090) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 17046683702) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 140752723689542) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326229) (lf 140748226035738) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 114355383959578) (lf 548871)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 12483166266) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 7674521151578461880332) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 3342681) (lf 6936804524210208047140) (lf 1812062219)) (node (lf 130304812884109) (lf 8043564137036567134252) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104501263) (lf 138553766936676) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 7674566188674247294990) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3441023) (lf 8560226100085774745656) (lf 1812111379)) (node (lf 103366442524836) (lf 837765192095285294) (lf 103366442524836) (lf 103366442524836)) (node (lf 48934106587159) (lf 124806918242324) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798679) (lf 140748494503956) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165847) (lf 1144013269854748679) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980091061) (lf 9298140896832749518900) (lf 16980091061) (lf 16980091061)) (node (lf 52232909873183) (lf 1022425978204897318) (lf 52232909873183) (lf 52232909873183)) (node (lf 140203773386943) (lf 8191102048734865047574) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3408183) (lf 7010510433512864399392) (lf 1335435)) (node (lf 1035920284480454790) (lf 1144052852743716988) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 125358016593996) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 8560117989505461846028) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11610988683) (lf 3391845) (lf 1153035864822644772) (lf 11610988683)) (node (lf 105015105904807) (lf 11543167020) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491847) (lf 9298276031209849946212) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449731119) (lf 7674692289463813898254) (lf 7449731119) (lf 7449731119))) (node (node (lf 84022336846697872777953286) (lf 810742494416699399) (lf 1153030368875036732) (lf 84022336846697872777953286)) (node (lf 8120639543) (lf 927837188266770478) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 1022420479572934678) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496542763149099064) (lf 1044939574134423572) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122608365609119) (lf 102262098051079) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576082975) (lf 9372080995515052818484) (lf 34638576082975) (lf 34638576082975)) (node (lf 122609976598687) (lf 140752723574840) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260675) (lf 8191210135125922136086) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3547567) (lf 8191201133424225517600) (lf 319495)) (node (lf 15637749927) (lf 95668115193886) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 139651802185806) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 8560226075896518934540) (lf 909355) (lf 909355))) (node (node (lf 96217938927759) (lf 3457387) (lf 8191246172719034187814) (lf 96217938927759)) (node (lf 368657) (lf 9150512896649229615148) (lf 368657) (lf 368657)) (node (lf 101553901283135817486237712) (lf 1022408384273760268) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007735) (lf 140747018567694) (lf 1007735) (lf 1007735))) (node (node (lf 3825410069) (lf 94565516541959) (lf 1153035866567475262) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 9298194936729743179822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1549287205854838808) (lf 17181925402) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1024123) (lf 140751984590868) (lf 1024123) (lf 1024123))) (node (node (lf 10805829777) (lf 1135020364855738446) (lf 10805829777) (lf 10805829777)) (node (lf 516153) (lf 14362001462) (lf 516153) (lf 516153)) (node (lf 1859747) (lf 140752723607612) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 1153040261929697302) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598041) (lf 3490127) (lf 8191246169420499304480) (lf 598041)) (node (lf 12550791339) (lf 117658348077086) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 9371972927815693402198) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 7010438366023221690382) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3449251) (lf 1153024871048380472) (lf 5435957263)) (node (lf 33538930286629) (lf 9371981911925203976236) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 1022418280012775438) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 738678302235164692) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 1026916381612605486) (lf 1153040265150922822) (lf 10404368998033136959498)) (node (lf 8389107771) (lf 9297996781644673400884) (lf 8389107771) (lf 8389107771)) (node (lf 104576584816600607743361050) (lf 1130531060557086752) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606910140) (lf 6789122477532624715798) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 1135043453861691446) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 140751447810128) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 999890383049900058) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 1044953867785797658) (lf 286739)) (node (lf 56628540203047) (lf 126452763590758) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 1026922977138868282) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 936825693675929612) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3473755) (lf 1153022670682914852) (lf 11476770955)) (node (lf 1062952877763674252) (lf 9371729710346070769708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 138553901154406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 8191093037137563779086) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 783713199668314119) (lf 140749837140024) (lf 5570256915)) (node (lf 31339772698647) (lf 1026916379263418414) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 124807857881108) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 1044926379994693652) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636696870935) (lf 1105974) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 136351522422836) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418591) (lf 1044959919260631078) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099197104318) (lf 7010591492808599076886) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597603) (lf 3309881) (lf 1153012774809681952) (lf 1597603)) (node (lf 2751782949) (lf 774706000950558750) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 139651667968076) (lf 7047094345) (lf 7047094345)) (node (lf 136355080093924) (lf 7674701295563557027852) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13758505101) (lf 3408231) (lf 1153049058962374692) (lf 13758505101)) (node (lf 131403384938639) (lf 9297996777246626889772) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 9372081023002843512934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 7674701296663068655630) (lf 17114718415) (lf 17114718415))) (node (node (lf 118208171532435) (lf 837764097751072812) (lf 999902477678247996) (lf 118208171532435)) (node (lf 8120639513) (lf 9298122879135705120814) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 1130525562327777302) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456473) (lf 140750642249748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122608365592719) (lf 1135009369739460666) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672815) (lf 12482723894) (lf 69823216672815) (lf 69823216672815)) (node (lf 1004422578034032798) (lf 882808887701962812) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3260741) (lf 7305766425083811184672) (lf 1368199)) (node (lf 1044936279962468516) (lf 810734801861902366) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698504331) (lf 9150621001731984375886) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 140746884349964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124955787) (lf 3408241) (lf 8560226090190170095654) (lf 113810124955787)) (node (lf 1466419) (lf 9371909854331165917228) (lf 1466419) (lf 1466419)) (node (lf 14027440332) (lf 1022431474018287628) (lf 14027440332) (lf 14027440332)) (node (lf 811059) (lf 82465117093908) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1144008871808172039) (lf 7674737355146901635140) (lf 5973155865)) (node (lf 105016045559987) (lf 837768490630168628) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885015) (lf 846764697520144416) (lf 16711885015) (lf 16711885015)) (node (lf 2072827) (lf 140752387293204) (lf 2072827) (lf 2072827))) (node (node (lf 3422855203) (lf 117655261069319) (lf 3422855203) (lf 3422855203)) (node (lf 4094107681) (lf 1035947767908483126) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280644) (lf 1130525565012131902) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 1153049058022850582) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253511) (lf 3342673) (lf 936836689597956128) (lf 1253511)) (node (lf 6862972516324592599178) (lf 126454441230366) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 125358956118106) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1153003977508569102) (lf 1941613) (lf 1941613))) (node (node (lf 270353) (lf 3187075) (lf 8560145035292481929272) (lf 270353)) (node (lf 93091568025198314593337380) (lf 810743594062610478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022425976594284558) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 882793492458504212) (lf 8121131061) (lf 8121131061))) (node (node (lf 12617777292) (lf 95666572230702) (lf 8560262142076933308496) (lf 12617777292)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 137453853434066) (lf 846766896543399972) (lf 137453853434066) (lf 137453853434066)) (node (lf 14093884496544902529118) (lf 7305631311597431685142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414894044227608580) (lf 15436144742) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940561512599404548) (lf 113262180548666) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563297027211302) (lf 1044959923018727518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 999900278654697498) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 6125057710773940551712) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 1135033558995271782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177349128326) (lf 9372080998813587701818) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 1153009474932572172) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 909820592747806859) (lf 3244381) (lf 7674701308757696561188) (lf 909820592747806859)) (node (lf 3154468903) (lf 7600869300864496861228) (lf 3154468903) (lf 3154468903)) (node (lf 122609573945543) (lf 17046683760) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523751535) (lf 8191102044336818536462) (lf 8523751535) (lf 8523751535))) (node (node (lf 1243006692703223812) (lf 981871589245796382) (lf 7305766440476973973564) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 1144009971319881774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 124809468690452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 936849882931986452) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696838159) (lf 136347495350279) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 1026919678603984948) (lf 4228309039) (lf 4228309039)) (node (lf 12913288357382309134366) (lf 1022420481854636088) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 141304291885304) (lf 8191183113528157863958) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 303109) (lf 3473723) (lf 7305739403486046912544) (lf 303109)) (node (lf 335909) (lf 7895981169550786134046) (lf 335909) (lf 335909)) (node (lf 5167996995) (lf 119860592590926) (lf 5167996995) (lf 5167996995)) (node (lf 136355080077480) (lf 1153029266142167052) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 43432789811215) (lf 3539303) (lf 1153022670817132582) (lf 43432789811215)) (node (lf 1071961176664260750) (lf 112161729380396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 124805710831654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211025) (lf 1153029266276384782) (lf 7584211025) (lf 7584211025))) (node (node (lf 963857191877664902) (lf 11543085061) (lf 7674737351848366751806) (lf 963857191877664902)) (node (lf 101716906541208) (lf 125356003328046) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571222) (lf 124805575901210) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 1044943972181000212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581619609742) (lf 13691314252) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 140200551866543) (lf 13690830902) (lf 140200551866543) (lf 140200551866543)) (node (lf 9371950412022486253726) (lf 1022431477239513148) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227913) (lf 8560181045397803286550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3227975) (lf 8191210140623480274976) (lf 204807)) (node (lf 3959808043) (lf 1116979577059983390) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 9372081009808703979598) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 78067070566414) (lf 1941707) (lf 1941707))) (node (node (lf 7600770206283894702214) (lf 3359091) (lf 999890383050342438) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 125355869110316) (lf 12550840499) (lf 12550840499)) (node (lf 14027423888) (lf 140752723214348) (lf 14027423888) (lf 14027423888)) (node (lf 2023651) (lf 972859988789870612) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 95666571755566) (lf 1153035866970128452) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 1026919677798301748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354006220952) (lf 1022425977802244128) (lf 136354006220952) (lf 136354006220952)) (node (lf 2072701) (lf 846759197344481302) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 1144031961552699397) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 15435874358) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1022431477910601798) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 882793492458504218) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3473751) (lf 8560262115688654241824) (lf 1384581)) (node (lf 4094009357) (lf 139648580960286) (lf 4094009357) (lf 4094009357)) (node (lf 8707800064226900869260) (lf 139652607492186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 891790796242763790) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 3416479) (lf 1153029269094957112) (lf 10805715087)) (node (lf 103916265447603) (lf 7896017207143898185774) (lf 103916265447603) (lf 103916265447603)) (node (lf 14497235140) (lf 1044959917650018318) (lf 14497235140) (lf 14497235140)) (node (lf 2023543) (lf 999887084514967572) (lf 2023543) (lf 2023543))) (node (node (lf 12617777292) (lf 12080685108) (lf 1153043564356943952) (lf 12617777292)) (node (lf 103916399665325) (lf 9298086853637220974644) (lf 103916399665325) (lf 103916399665325)) (node (lf 191321265094732) (lf 124805576359972) (lf 191321265094732) (lf 191321265094732)) (node (lf 115457101795695841518534718) (lf 8560009908611962896406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 8486466146488078221370) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 5903597691702104670220) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178785) (lf 999902477677985818) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 140750239547418) (lf 90119)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 9298140900131284402234) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 936825693675880460) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 3227993) (lf 1153049058693939232) (lf 1138699)) (node (lf 103915460010125) (lf 6862972516317008347180) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 126459138850916) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 6789122473134578204686) (lf 8389500973) (lf 8389500973))) (node (node (lf 936836693155233932) (lf 3359103) (lf 1153030368606601272) (lf 936836693155233932)) (node (lf 103366442524850) (lf 810743597954924590) (lf 103366442524850) (lf 103366442524850)) (node (lf 1761367) (lf 137999446966292) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 936838887815544852) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165851) (lf 1116991671687872519) (lf 140752387293276) (lf 52229017165851)) (node (lf 16980091067) (lf 9371909858729212428340) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 846767996055027750) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887615) (lf 1153011674626949142) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335431) (lf 3473717) (lf 8560027928508030550048) (lf 1335431)) (node (lf 127005338427555) (lf 139647037456496) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 119860458373196) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 8560036924712169029644) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 1153030367264423972) (lf 9887797121270128132100)) (node (lf 4228243471) (lf 9150395803058917769260) (lf 4228243471) (lf 4228243471)) (node (lf 122609439695047) (lf 9371981942711529554020) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 8191183109130111352846) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650343447) (lf 783720902088310828) (lf 7674728343549600366652) (lf 30238650343447)) (node (lf 3825655861) (lf 113261375242286) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 17181925396) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 1044938474622779412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326807) (lf 12482723847) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638576148527) (lf 9371981916323250487348) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245034143) (lf 1044959920468590648) (lf 122610245034143) (lf 122610245034143)) (node (lf 3162371) (lf 8560136009401529499670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3408193) (lf 7010609512704666730528) (lf 1105927)) (node (lf 7046897705) (lf 9371720695450234617886) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 13825343566) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 7969930265536739541004) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 8191210143922015158310) (lf 81605370723237347941498886)) (node (lf 925743) (lf 113261241024556) (lf 925743) (lf 925743)) (node (lf 62127843434513) (lf 124803965206540) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 8560226076996030562318) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 1026915279751708679) (lf 936853182272372798) (lf 3825410071)) (node (lf 1116994424494424216) (lf 139649654702126) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882121) (lf 124807857881114) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315055288) (lf 1044949469739221012) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214846481) (lf 981897977524863054) (lf 2214846481) (lf 2214846481)) (node (lf 139650796044446) (lf 1135020364117164086) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876195) (lf 1044938474623098940) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 8560226081394077073430) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335889) (lf 3408207) (lf 8560172043696106668064) (lf 335889)) (node (lf 12550774955) (lf 9298077834343338311710) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 136353804124246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 675618011176157198) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3375481) (lf 7674692312553558081592) (lf 1140973581)) (node (lf 837768498751226002) (lf 139649520484396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586579) (lf 1022405085873045518) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 114354578210836) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 11677319175) (lf 8560226107782356140102) (lf 50031738707987)) (node (lf 1548349) (lf 7896044232040197341236) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 1022439171941974048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 999881586956779542) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8338730055520019054755) (lf 1135026961187028997) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1135032458745249846) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 1022435876628267088) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162391) (lf 936838887815544858) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 999913472794427418) (lf 155659)) (node (lf 8412526040113757855876) (lf 125353251962980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 136351925076026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 8191029985643268849676) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2885804043) (lf 3359067) (lf 7010591500505180471332) (lf 2885804043)) (node (lf 846771849111306380) (lf 95669054717996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 139653278580836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 8191075022739054264334) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 3473791) (lf 1153035866164822072) (lf 5570207763)) (node (lf 31339772796967) (lf 918829986595913774) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775721031) (lf 103360737280020) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 846767993437601812) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121423) (lf 102258474139655) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091053) (lf 9371927873127721943092) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451359) (lf 1022431475763118118) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106334) (lf 8560036930209727168534) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3424567) (lf 7674593220167616217120) (lf 1597579)) (node (lf 1035923583082487942) (lf 1144052852877934716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 13691125836) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659625) (lf 1153022669072302092) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13758472331) (lf 3424613) (lf 1153040262869221412) (lf 13758472331)) (node (lf 96218744414351) (lf 94565516623916) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 9372081021903331885156) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 846754801445732366) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 810742499986800684) (lf 8560226102284798001212) (lf 84023517438318590189256710)) (node (lf 66524279136297) (lf 9298086850338686091310) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 1022425977131155478) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956300009) (lf 140750239547412) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 105014031999119) (lf 102263641997370) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 918836583665713206) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579551) (lf 140754334187576) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293443) (lf 8560145016600784257046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3178821) (lf 8560136014899087638560) (lf 581639)) (node (lf 12416524453) (lf 783713204097630238) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 9150611994532729618510) (lf 14698537163) (lf 14698537163)) (node (lf 811083) (lf 1153035863212032012) (lf 811083) (lf 811083))) (node (node (lf 113810124972175) (lf 3539307) (lf 8560181054193896308774) (lf 113810124972175)) (node (lf 925741) (lf 9298086849239174463532) (lf 925741) (lf 925741)) (node (lf 12396716465226540187664) (lf 1022418279878557708) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 8560289127390813863950) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 94567060602924) (lf 140750239793214) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1135002771931398190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549304248486510616) (lf 1022407286104293408) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1040507) (lf 127550328897556) (lf 1040507) (lf 1040507))) (node (node (lf 88521290481808) (lf 14362386518) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228325409) (lf 1035945568885194806) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 140754334220348) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 140747555438614) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3178833) (lf 8560181050895361425440) (lf 598057)) (node (lf 11745452171) (lf 119857371365406) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 9298194958719975735382) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 7231799294908138962958) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3473785) (lf 7305766438277950718008) (lf 2214731789)) (node (lf 33538930286613) (lf 1135001672419770412) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 846754801915494414) (lf 1728659) (lf 1728659)) (node (lf 1126035161941164210) (lf 828750296124751892) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10404369013426501148690) (lf 1035923580867362862) (lf 140750776664134) (lf 10404369013426501148690)) (node (lf 33539064504365) (lf 9371783757939645825076) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 140752723378208) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140754468946108) (lf 6936696430122569564182) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 112162668904506) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 140752723771472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 1044926379994693658) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3260711) (lf 17180622874) (lf 548899)) (node (lf 88858040197222780681601030) (lf 126451354222599) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 9371972912422530613306) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 1044912086343434252) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3490139) (lf 7674692301558441803812) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 810742494550982700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 139653412798566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413527748780) (lf 8560027918612425900046) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 783713205641134110) (lf 8560289150480558047288) (lf 12013723795)) (node (lf 34638307581975) (lf 95665028251694) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 124808529051668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 140748628738068) (lf 16712130775) (lf 16712130775))) (node (node (lf 52228882915351) (lf 8926396470) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 138550545711156) (lf 4228341807) (lf 4228341807)) (node (lf 69825364353055) (lf 140752723427366) (lf 69825364353055) (lf 69825364353055)) (node (lf 9408965512754617893054) (lf 7305739397988488773654) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 6936804522011184791584) (lf 7158066364012550996100)) (node (lf 335911) (lf 6862963501421172195358) (lf 335911) (lf 335911)) (node (lf 7047159881) (lf 9298185946023162839116) (lf 7047159881) (lf 7047159881)) (node (lf 128108541542568) (lf 8560145011103226118156) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13758734477) (lf 3424615) (lf 7674674288259443916838) (lf 13758734477)) (node (lf 855780147877691534) (lf 9371783753541599313964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 1135043453861691504) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718383) (lf 8560145012202737745934) (lf 17114718383) (lf 17114718383))) (node (node (lf 711652314142883974) (lf 918828887084204039) (lf 140750105575484) (lf 711652314142883974)) (node (lf 94300641405253634983526424) (lf 119858445107246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804116066455) (lf 1044959918186889238) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 936857579513495572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 855771900802154638) (lf 1144016568860000314) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672799) (lf 102262098051126) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144036915530088606) (lf 891816086956720188) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3383707) (lf 1153029266813255702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3342661) (lf 7674701306558673305632) (lf 1630343)) (node (lf 1400875) (lf 9150395795362336374814) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9298194954321929224270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958125) (lf 8560289126291302236172) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 3441009) (lf 1153035864956862502) (lf 113811198697611)) (node (lf 3691421747) (lf 119858310889516) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 1022439170599796748) (lf 114912791199888) (lf 114912791199888)) (node (lf 679987) (lf 720658405899026452) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 810743599498428462) (lf 8560181070686570725444) (lf 10805780631)) (node (lf 105016045559979) (lf 927840484519755828) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384921) (lf 1022420480244023328) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 140753058463764) (lf 2089211) (lf 2089211))) (node (node (lf 2886000675) (lf 117656804786262) (lf 2886000675) (lf 2886000675)) (node (lf 499745) (lf 1117012562409111606) (lf 499745) (lf 499745)) (node (lf 107598678076773038304280612) (lf 1044959920871243838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293455) (lf 828750296124751898) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384583) (lf 3359063) (lf 8191291205416773091360) (lf 1384583)) (node (lf 1417261) (lf 10604118046) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 14630649946) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 720654007852548110) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3219847) (lf 1153025970560024632) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 6862999539014284247086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1022431474152505358) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 891800691847462932) (lf 8389566565) (lf 8389566565))) (node (node (lf 1310860) (lf 1135002772669693998) (lf 1153040265822011472) (lf 1310860)) (node (lf 8389107765) (lf 918833287546896436) (lf 8389107765) (lf 8389107765)) (node (lf 137453652033738) (lf 1022420480512458788) (lf 137453652033738) (lf 137453652033738)) (node (lf 14093884496544902529086) (lf 7674566193072293806102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 95119098552483) (lf 1089648) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940561512800755716) (lf 8412643141396086767674) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805726957799) (lf 140754334498910) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244315) (lf 1044936275599491098) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 6789140497428692369440) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 138547391594608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 113263388508236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227497) (lf 7231862344203410636812) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3342685) (lf 8560145024297365651492) (lf 1155085)) (node (lf 3154468879) (lf 7896017206044386557996) (lf 3154468879) (lf 3154468879)) (node (lf 131405666967751) (lf 138555109113976) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 1153012773601722382) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 10604290078) (lf 7674701321951836094524) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 102266258800686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110882003) (lf 138003608223764) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 1044936275599491092) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 138547525812278) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 9298185932829023305780) (lf 4228309023) (lf 4228309023)) (node (lf 122610245099727) (lf 1022421581366280248) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304291885304) (lf 8560117995003019984918) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 565253) (lf 3506491) (lf 7674674284960909033504) (lf 565253)) (node (lf 3825541157) (lf 94568603549726) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 8412697195586731589710) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 7674737324360576057356) (lf 909421) (lf 909421))) (node (node (lf 43432789794827) (lf 3178857) (lf 8191201136722760400934) (lf 43432789794827)) (node (lf 1071961176664227982) (lf 918828889500385324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 138001326563388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 7674737325460087685134) (lf 7584194641) (lf 7584194641))) (node (node (lf 963857191810515078) (lf 11543814188) (lf 8191246185913173721150) (lf 963857191810515078)) (node (lf 136351858458792) (lf 126455514972206) (lf 136351858458792) (lf 136351858458792)) (node (lf 9076770979996205891734) (lf 124805710135322) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 140750776483860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8191210140627843072142) (lf 1035940073541779532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866527) (lf 112157702848566) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 972880880249536572) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 1153030366324899862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335879) (lf 3260743) (lf 8560145022098342395936) (lf 335879)) (node (lf 3959775267) (lf 102265185058846) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140365) (lf 119861129461846) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 720654007852498958) (lf 1941675) (lf 1941675))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 1153043561538371622) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 126455380754476) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 140754333827084) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 999881586956746772) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 837765197128482862) (lf 140750642446404) (lf 14563942553)) (node (lf 1126004373065261234) (lf 1035926877187260468) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794139) (lf 1022431475360464928) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347548) (lf 855766396733440022) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013838499) (lf 14630821978) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 917558) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132901) (lf 1022435875957178438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 936836688792256538) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253521) (lf 3490135) (lf 999887084515459104) (lf 1253521)) (node (lf 33538124849165) (lf 1144001175227334686) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697804) (lf 9298194960918998990938) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389501029) (lf 936826793187557390) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 3441021) (lf 7674737348549831868472) (lf 14026940559)) (node (lf 101716973740197) (lf 8043591159733843034158) (lf 101716973740197) (lf 101716973740197)) (node (lf 1769682) (lf 140752723230734) (lf 1769682) (lf 1769682)) (node (lf 8523817079) (lf 1044923081459761172) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 12080021511) (lf 1153049061915164752) (lf 1302559)) (node (lf 12685107381) (lf 8043744285419708792884) (lf 12685107381) (lf 12685107381)) (node (lf 191323345494106) (lf 1022439172210409508) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304358953199) (lf 1153009475603660822) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369609413) (lf 963872582355566650) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 140750105313306) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 936856480001851418) (lf 155655)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 125356808634426) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 1044912086343385100) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3277145) (lf 8191102056431446442020) (lf 1006739467)) (node (lf 130304812884133) (lf 7527055302971760164908) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 15301738596) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 7010483402019495477262) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3383707) (lf 936849883737489464) (lf 1204243)) (node (lf 101167217918116) (lf 9297969756748374245422) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232775721043) (lf 124805575901204) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800663) (lf 999889283538255892) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 1135006071204577332) (lf 140753058463836) (lf 18144022421519)) (node (lf 12685058221) (lf 119858847760436) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938719) (lf 1022420480646676518) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358756543) (lf 7305658333195195957270) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597575) (lf 3522869) (lf 1153011675298037792) (lf 1597575)) (node (lf 783718705347707014) (lf 1135043454599921784) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 981896876469731404) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 7010591487311040937996) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 7969930278730879074340) (lf 9887797121270329483268)) (node (lf 7449468943) (lf 9297969755648862617644) (lf 7449468943) (lf 7449468943)) (node (lf 113813078204559) (lf 1135032458745348196) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 8560117990604973473806) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650327059) (lf 783720902222528556) (lf 1153029269363392572) (lf 30238650327059)) (node (lf 66524279136309) (lf 8412643134799017001006) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881943) (lf 1022405086409916438) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 140750105313300) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 12483354682) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 1144013269855240244) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699612319) (lf 1130531062167699512) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 1153024868766679062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3440961) (lf 7674692299359418548256) (lf 122887)) (node (lf 11342766245) (lf 783713200205316126) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 136353267253326) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 936825694481678348) (lf 909411) (lf 909411))) (node (node (lf 81605370723245044590043142) (lf 3359083) (lf 8560145025396877279270) (lf 81605370723245044590043142)) (node (lf 368681) (lf 8412643133699505373228) (lf 368681) (lf 368681)) (node (lf 62127843418185) (lf 1022405085738827788) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 1153035863346249742) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1035922479140667399) (lf 8191291221909447508030) (lf 5972893719)) (node (lf 1531963) (lf 9298185929530488422446) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 127558583386138) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531562716496056) (lf 140751447654420) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1297054836638023696) (lf 13825531982) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139650795946142) (lf 1144027563506122806) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892579) (lf 1044959920737026108) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 1153035863883120662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598033) (lf 3440975) (lf 1153029267484344352) (lf 598033)) (node (lf 11611234443) (lf 113260301500446) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 138552827412566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 5903633721598635327502) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3408249) (lf 8191201146618365050936) (lf 2214731791)) (node (lf 1482805) (lf 9371972904725949218860) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1022407284896333838) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 127550328356884) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 11678048302) (lf 1153035867104346182) (lf 50031738707979)) (node (lf 4094124085) (lf 8043618184630142189620) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 1130525562998865952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 1044917583901573142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 1135026961187028999) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 138546787516470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 1022439175163199568) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211543) (lf 1044925280483049498) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 1044949469739221018) (lf 286731)) (node (lf 1368103) (lf 125351842578439) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 138550948364346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 8559964867118130970636) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2885902347) (lf 3391835) (lf 7674674287159932289060) (lf 2885902347)) (node (lf 1062952877763674276) (lf 9150368781461153497132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 15435956326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484301) (lf 8560009904213916385294) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 3539327) (lf 8191327247407931654200) (lf 1812127763)) (node (lf 34638441930791) (lf 981880382318624814) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 124807186710548) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 936839987327189012) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165839) (lf 102263641554998) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135011022429913260) (lf 125356405981236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 1022439172344627238) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099734106302) (lf 1153012774138593302) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3473719) (lf 8191102054232423186464) (lf 1335443)) (node (lf 1035923583015338118) (lf 6420241643651337650206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 136353133035596) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915945) (lf 8560136003903971360780) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835723) (lf 3457381) (lf 999889283538714660) (lf 112711552835723)) (node (lf 105015105904783) (lf 1116987273641377836) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 1135033558256975974) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 8560136005003482988558) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546404981246148614) (lf 837764092583575557) (lf 1153035866433257532) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 117659421818926) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 1022431474689376278) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299993) (lf 936856480001851412) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 122606218043535) (lf 1116994970222804999) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705567) (lf 927843783054671926) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699514015) (lf 855787289937690684) (lf 140202699514015) (lf 140202699514015)) (node (lf 3416479) (lf 1153025968278323222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3195205) (lf 1153024869437767712) (lf 1171591)) (node (lf 15637749925) (lf 810734797969588254) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 9298185947122674466894) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 8560262104693537964044) (lf 811051) (lf 811051))) (node (node (lf 113811198713999) (lf 3285391) (lf 1153030367398641702) (lf 113811198713999)) (node (lf 925737) (lf 117659287601196) (lf 925737) (lf 925737)) (node (lf 12396716465226405969936) (lf 846753702403866636) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 1153043559927758862) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1116987273641295879) (lf 1153043563148984382) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 1144009971320356910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495359512) (lf 1022408385615937568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 17180622868) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 14362402902) (lf 1335331) (lf 1335331)) (node (lf 516129) (lf 1135024762163740726) (lf 516129) (lf 516129)) (node (lf 64328477483045) (lf 936853182742134846) (lf 64328477483045) (lf 64328477483045)) (node (lf 3211535) (lf 8560289131788860375062) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 1153030366995988512) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9298140884738121613342) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 1135024762163953750) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 8191029986742780477454) (lf 1663147) (lf 1663147))) (node (node (lf 139277) (lf 3506553) (lf 7674701319752812838968) (lf 139277)) (node (lf 31339638464533) (lf 1144008871808729132) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1022420479036063758) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 846764694902669332) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501148682) (lf 95666438012974) (lf 1153043563685855302) (lf 10404369013426501148682)) (node (lf 68723570860085) (lf 7600977391653600460852) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245066955) (lf 140754333990944) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105000063164) (lf 7010483406417541988374) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 9298077849736501100602) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 140754334384208) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 855785088431357978) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 140752387293210) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 126452897808486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1135009369001164858) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 7010483400919983849484) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3539291) (lf 8560136017098110894116) (lf 11476787339)) (node (lf 1062952877763625100) (lf 6862999537914772619308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858300615) (lf 16643981424) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 837756396002066439) (lf 1153043562746331192) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 1116988373153005614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 138002668584980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 846777889042399252) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696870927) (lf 7516635143) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 139650057355316) (lf 4228341791) (lf 4228341791)) (node (lf 12913148743045081579550) (lf 140754334040102) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304359002361) (lf 7674674279463350894614) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 106501) (lf 3391803) (lf 7010591498306157215776) (lf 106501)) (node (lf 3825541159) (lf 7527046288075924013086) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 1153025967607234572) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 8191183122324250886182) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 7600977387255553949740) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781587041621250719886) (lf 1144050653250650224) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040714415) (lf 1153025967741452302) (lf 16040714415) (lf 16040714415))) (node (node (lf 7895918115861830975622) (lf 918828891043889196) (lf 1153043563014766652) (lf 7895918115861830975622)) (node (lf 136901614280873) (lf 981880383795314734) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571270) (lf 140752723296278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 972886377069330452) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 999887088878010510) (lf 1144016568389681159) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 69823216607263) (lf 1116994970222805046) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915530023070) (lf 1022425979681292348) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 57349) (lf 3162439) (lf 7969849211738563002400) (lf 57349)) (node (lf 3154485291) (lf 918821190502891550) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1135020364117442638) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1153043559793541132) (lf 1941731) (lf 1941731))) (node (node (lf 113811198828687) (lf 3457393) (lf 8560262118987189125158) (lf 113811198828687)) (node (lf 3959857203) (lf 981879284283686956) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 1044959917515800588) (lf 114912791199888) (lf 114912791199888)) (node (lf 111830139851395718072385586) (lf 828744798566531092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 95666437537838) (lf 1153030369411907652) (lf 12416393367)) (node (lf 103916399648939) (lf 981883680853508148) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043033) (lf 1022421579755667488) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056411) (lf 720658405899059222) (lf 2056411) (lf 2056411))) (node (node (lf 3422871587) (lf 1135024762163740677) (lf 3422871587) (lf 3422871587)) (node (lf 466977) (lf 1135026961187029046) (lf 466977) (lf 466977)) (node (lf 107598382910851810972958756) (lf 1130531062570352702) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326223) (lf 846764694902669338) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3408215) (lf 8560226086891635212320) (lf 1187973)) (node (lf 4094009381) (lf 136350046027806) (lf 4094009381) (lf 4094009381)) (node (lf 1062963875027697860) (lf 136354072559706) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389533805) (lf 855761998686928910) (lf 8389533805) (lf 8389533805))) (node (node (lf 663569) (lf 3375485) (lf 7674728341350577111096) (lf 663569)) (node (lf 93091568007182266614972436) (lf 7527082325669036064814) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 124804099964942) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 936836688792256532) (lf 8389566517) (lf 8389566517))) (node (node (lf 1540256) (lf 1144009971319816199) (lf 999913472794525776) (lf 1540256)) (node (lf 8389107757) (lf 8043708256622689763380) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967331868874) (lf 1022425978070679588) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902398014) (lf 7969714098252183502870) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499043) (lf 917511) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 9298086856935755857978) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 140753059471464) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277083) (lf 140749836845082) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 6936714450018637217824) (lf 1597573)) (node (lf 96218610196643) (lf 138547525812336) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035945575865442438) (lf 9150512914241415659596) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738633) (lf 8191093036038052151308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 3162463) (lf 8191237164420267802660) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 8043591158634331406380) (lf 4228243495) (lf 4228243495)) (node (lf 114912858267791) (lf 139654620758136) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 7010591488410552565774) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243022085866012676) (lf 10604306462) (lf 8191210156016643063868) (lf 1243022085866012676)) (node (lf 93696104730989123407757334) (lf 9371783754641110941742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 127558583386132) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 140749836845076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86441664369572614550798358) (lf 139646432886791) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 9371972909123995729972) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612375) (lf 1022431476971077688) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249059068) (lf 1153022669743390742) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1155205) (lf 3522875) (lf 8191183119025716002848) (lf 1155205)) (node (lf 7046766629) (lf 8486276979910565527582) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 9150566958536455831630) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 8191246158425383026700) (lf 893027) (lf 893027))) (node (node (lf 43433863667727) (lf 3211625) (lf 8560136018197622521894) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 9150503889449974857772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1022395190134030348) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 8191246159524894654478) (lf 7584161873) (lf 7584161873))) (node (node (lf 1253401) (lf 11543085063) (lf 8560181067388035842110) (lf 1253401)) (node (lf 136351858458776) (lf 11677859886) (lf 136351858458776) (lf 136351858458776)) (node (lf 9076798002144061472918) (lf 124806918242330) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 972891874627551252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 999903581552427150) (lf 112159112429644) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551768223) (lf 981897974504865846) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 103360737542204) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7969930271034297679894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598023) (lf 3342663) (lf 1153025968949411872) (lf 598023)) (node (lf 90067113590792198824411146) (lf 837756399626174494) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 9298140915524447191126) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 936826793187508238) (lf 1958115) (lf 1958115))) (node (node (lf 7600842271574581174406) (lf 3424627) (lf 1153049059096592422) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 11543642156) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 124804099375118) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1044917583901540372) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 837765192095219719) (lf 1153043563551637572) (lf 14564139161)) (node (lf 1126004373065261226) (lf 1135006070465806388) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 52233044189211) (lf 1130517866417356832) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050675347516) (lf 882787994900316182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 16643981366) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1022439174492110918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 999887084514967578) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384593) (lf 3539287) (lf 140748226527264) (lf 1384593)) (node (lf 103915460059301) (lf 9372080983420424912926) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 9371981937213971415130) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 999877188910268430) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 3473789) (lf 7969885253729721565240) (lf 10805715085)) (node (lf 103915996995749) (lf 98967723868206) (lf 103915996995749) (lf 103915996995749)) (node (lf 14497235140) (lf 140754333843470) (lf 14497235140) (lf 14497235140)) (node (lf 8121147495) (lf 140748226035732) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454295) (lf 12080701492) (lf 140751984623704) (lf 18144022454295)) (node (lf 139100906021045) (lf 117659824472116) (lf 139100906021045) (lf 139100906021045)) (node (lf 191323345494092) (lf 140752723410980) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358953183) (lf 7674584207470803320854) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 9150548933142830039098) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 8559928838321111941132) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244321) (lf 936853181466918938) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p35689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a296cc5850b1230da96bc7570eaa4b5663d92d39876163c62e52d182b204d2967c2d705b22d7a966c31b2597242c416c8eb10594b2637c88df91d6237c36b482191f62082442c8e311094b1e3fd92c591e61f32961c8852583238c3ff52bf87320e7c5dc52bd8e0a1a8429e853b0b0210043bd924f0bdd1f1647a87c4a577040c04152b980921f9c09652b793d227b404152b580de07bc959c8070f714ac641b882a8f7b1ef408d88cf0fbd484e0379213110d4abe3dd88e310e14ab603787bd119e221c2a8480991c62022955c0fd01054aa60a281530a2d1dbe3a9876e907f0d3c41f856ca54f040c26c519d8702467292ec7550d6a497241fc83f1096225a952c7550e2e1ab43c752a38ea20ea493652938e1e4a4a3b4c7570ed14a8612c825d03d94a7e3a98768a5074a0c3c7487991d621e294ec4e90ae1219634e84c10ca62194246486b914e21aa94dc84b107d22de46c88b6a44f194c913883aa4471d441d49222920b1d4416c83a7069520d648288350eeb1d343ba86d106954a668e088f6a4a31d441c99222a3971d441cb816324a20d3432891caa4a30e5c8cb43638eb20eec35a867108a611449288362a45716fc91552978e0a1a843b9525185c2494294ac6670dce15d2949c12906414a4620385eea51f0fdc01a528d888611da945c44709d215d292ac759231a0d848c782e105c64952944c3850eb21e843b647f191e61fc2943d21300dd46363ac866f04de09c48c648c9849e18e2432c8c911f62192419c8a510654a1626f8516a5071b7c1ad52818d361dca465c8cb0ca5494e38c878c91f31d2c38387768aef1d6437582e105c6494c2bb47af8f5e23e2921c74f087a1a0c921527f84d619c293ec75904d60eec35a87950dbe0d8a93dc0d7097149e61fe8476a4ef1bac27e52738d2649ca93ac54309f949ce05a8292911b241c44651bb8eb2114c8dd92728ef31d343bc52738eb209c41b052718d4e1de28d9c759236549be47c88fb108949b63848776a4d713ac27680348a7f1d641de8794843f087c15f45398a7e1b7429c52698d521d3438483b30ee9499e227844b006949963a6875d24c748bc930c74d0e0a1a843ba45f38b7e17ca92fc5c70d5e105c38d8608a3e3110c8f8525d87761e3a92dc24b048e1792463c5c70b9608a23dac7b5118e194a44ac65311ee241c46347b18f622252922c759248949663418579109316243a692590eba23dc3da888d120a212292cc589087e1a9c3a686c30d8e1dcc8de8564a4af23ec447525588a6494e2288034888b11242228034a37b46f4447525185c600d2927c8b5121549362e485cb0069492e383858f0ee5218e46c8862a493464c46851f18d2647c2923c43d0e9a490a922c3850edd490e48487af111e24143da88f70af21d743638564a4831a6c91fc74d0ee948f62e286890bc948ee3ac8362a4730784117523781ae09ac1dc82baa46b09ac15d52338b8a1a348f85231816a0a42917d21b120948b61e88318916b23ac45a433f867e194a915c4070be548a63298893244f23644655225816a0a52911c2d906951dce3a68772a44312fc360521f82be0d1290ec88d2437241c47b481d91b2207290cc81d11b2243290bc2270d6208aa90ac053044e1ac48e85213919e1ef2908c3df0835483e021809508da02da906c041048e0764104520b8fb623d43fe416f89de15ca0b6c16f001a05b2904c2db06b5481e36f86eb0a6d147628e85250dd9481612082432081480e901907b086641c2901c435086241da900c5fd23c917fe2e385ff0ce147fe0ec8206a3fb01541f18443083147ee2e285c907fd47e6829842920b947ce123828ea0cb47cc832842b20ed418683084250846418a830d069085641828fbcd5b084a35728fad1f520da108c83251f5885210bc83051f3886610bc83144218842107c20e849b07be11da210c4a5084147c63ac82650ce147be0af91eaa3db1abc2218670a3c309848f0501ba03640c41199024a03708e411f901aa3cb014c8f251eb80a6092404151e987821ad41e251e7801e000411e81eca3cb08ac019841ca3c7126c26c51e18d620ae28efc0550105477684291db8d7e41e28ecc5c70eaa1c5c37651d786020cea8eac1710611201e47a8806a39f014c8e751d1848e47428e9c15b0399474602981d90455473e115801d0105473607f81031c51215e47988568acf1d2c41a883d0f6a1ec447b88950ace15a436386430ec9472e36a856aa39318fc3b291c791ee1ed441a88db0696193c36b463f8c7e191436b834b238b237c4758838a3871adc25e51c1920e20d28dfc74d05b21c241a891a50ee946f63d78908a3771bac2bb518ba31615da8dcc413006946de19283d8a36b1d4c1c6876e8bc717142f151b386be19743b751b18fd2238c3e848498e9a1a9c21f87730d9e15923d9c7b3109146be0b18350833f04a40cf51ad8ec619141a551ab8eae13bc2ce844d0aed46a62e283fd0bd1469e37b868506f21d7a8d0c34d0d9246828d2c909106f23ec41b51a385ae0d2a8d0c34f0c8a1d7a8cfc74d111a223c3da87af11ee24243ae863d0ee54676132835e867f23ec464433d867e020419e519b8dde1a0c3af51998de60cc439351978e9e058c1a751959086464e4838904a3231a141bb8762a31f15d43758360a31b15d48c5c4f509ee00d2210c3e30841) (ReplayFast.packedGroup 6 0x46fe3078722a35f1e943d551ad8df24c4a8d1c74d2579468601b92f8a3231d2c977436384d60d8a41fc751107d219621c8864a31f1d2c8e4518b8e9646b27edc04f268919063ab918a8c7f190431f49078e96468247dc70b252123d63aa928291e719dc923442180aa1082475c759231d23a63a891ae91c70ea48df48e18e9a4d2a46dc74d264d23663ab8fda91af1d448d148cf80924b6a466c03b2541232e3a59190918b1a4c912421f84d2087a461c74d24d9230612691d6869f1d441a745d38b7a174a2f7c5bf0bdd07be01d81ee83e300ec0f841ed807607b21f9c03d07e50fbe01e83ee87e300f41f840a3806e028a052c0370149027e01b809e814300dc05040a7806e029a097c049025d04b6024812c82630124098412b809204aa08ec0390239030602380c0818b011c06240c3808e030a063c047018d085e02582168433012c10c42158096085210ec04b0439048601c812087eb00f41fa41f3807607ca10dc04b0435047e01c811e823700e408d440b809a102a206c04d08191026026840888230134208440f809a103a3bbc74d0eed17c62df85f0915723ec45547bf920e1efa458c907116121d648388749053241c4144017919e005a429c8cf10a5205646788149017233c40547c9919e1f22453c8cf11851f4e46787d290bb233c42e47a991c61ea242dc8e31181214647188509027238c40947e991c61fa23eec8e30fb9212e471885a9063212c41848279096209a43ec8a710f922b646c88ca914b236446b489f91d623a2411c8eb1045227647588ac9083210444e485590822152445c841111521ce420887290bf210442f4899914a231240bc8a5102d2036452880c8f4f23d43d3484f91ea226240dc8f5109d1fce47a87f28f4b23cc3d2480f91e6227a3e0c8f3101d1b5e47086d68f7f236c36b4653919a194a12fc81b04bd01be3e0806e8f731efc03747b78f7201ba3d5c7b700dd005e3d580168f5b1eb400b47a98f52005a3d3c7a7002d223e2c683af02c60d3436a874d069e1944368864b0ef6242447d888f0ad949c63a6927086971d441a543518ea20d421a6c75106991d763a5875c8ecb1d2c3b247638e961d8a8cdc74b23351dee3a6877a8ad31d3c2b4456d8e9e15b22b2c74f0ac915ae3a7856a8bab16f42ea45d78b7a175a2ecc5bd0bb14cd602a9334a66f015499b5331809e4cc2968c05125a146763ac919ca4a71d54929523980a648e290ac2472429485e0299216a4b7171492d521180aa484291bc6b7246d492e353924a82df1d5c0b752098eb248228ffc24723fd48061259200844f014c113422980a608a2115c053045508be029822e883b015420e441b80aa106a20cc0550831107e02a841e8f231d543c8478f8eaa1e3a3c9c7550f251e363aa878c8f2b1d543ca422d80a608b2103c041040d15ce3ab85728ae31d5c2b845758eae15d294ec75725391db63a9876c83cb172c0f243e78b920f9a06ec04f01b9038602780e08c13171c304413780a204da09cc051027104f6028813c8277014409d40df809e037a06cc04f01b1036e02780da816f00fc05b413580a204d22f2c5c50bc9179e2e285e68c0f171c30346058b8e1812301c5c70c0508160208204841b0104106420980820822105c04104150ffe02183fe86b71d641ad435d8eb20d721afc75906bd0d863ac8360a34f1d2c8d345e98b8a17a23b5c7530ed512660278498a65b1d2c99653298e964ca2945c75725153dc60208f70a52b1d5c94a48c780a6231a8fdc04323f54d2e1db8593264d1e963d28016a69303cc07b903ca68f0a84523534581b2025c86fc0990ce12d3686f86bf21a92bb6768818120312a4657682c5059a2a42576cb4d05822bb29a1c41d0b920f9437653418dda046499d533f8cd209c413786ed267b13c42798034a67719a4333809b24994ce682783d721d5126607e849926614cde24b933587c6106a999c6db0e814cc604c80daa65f013c02982b8a65b1d3c3a88c04a65717142f28743049a4c5a994c74f0e9a320a993c6a50e0a1dea992d11707ae420a991cc490b1e319a990c7150aa61d1298fc5530a714c7627384fea63731242c48c78a633113c069809aa62f1d043a1815f06754c5622184b89fb713a43764f7180ea00941044e899d123dc40c88fda906b1d2c41a53138b7a22a440f85d505e6182c1918742a6231bd433e875f8e961d7a987c71124b94c3641688fca32b46541ec521b84b649423b0c74b0ec1468e12d91a2906b1d7c90d883490d32364434530b8b0a1dca931c74b24c61d7a984c51f0dd94c060f59300a60f0b5c179530585ca1bb2981c04105b60df418453018d0216f437c837305aa0c942ea88af85e6209645788d910494bfe12c836924a14bf616a832506314bee37584fea38b471436b52e1a5c201ba97cc06f25c2029a97bc4e90a014bd62a98536a5e7236445752f19b0209e466e47bb91c61eec037480390e6071c4208802a55f4abc03752b380de4acc0f652ef8dea19f42de8307060a079c1b285d50ebe4bb645688eb11f91f363e688f325d71fec0e352e982ae020a973c8810fcb23cc3f248dd91f6237436b47bd8f7a01ba960c1c725821fa2972c8830fb723d43ed52e38af230ca970c7c50f714b7696e8daca5bf15e44dd52dd87ae35ba96dc10902594b5e6fa875525ae4b6696c8c4b0b06)) (q (ReplayFast.packedGroup 6 0x52243ca805528fa5244a4d94670c5e1e8482f549b886241542139053093e3a1c20b843520ba17f481585f7085a41441ef84d1057a0ffc150862b165e15145a05491884e414c21a905d0bf217dc2189055085a41441ef94890f2a17f4815905b09b203f474382bd05422c945a285950376292aa44c49b0a621062a3ed47d09fa51f482b843120aa01f426d947d20ae10b4828843120aa52247b7842720a63bc4084947f1d0e127ca485489a8fa415c2169051084e414c218905500fa019c29781172712120c24f8e87027a05f4a4484daa9330674a4bc8cf292b1f9ca49c7db023552461ef93d50831523e3e08804a8fb1554a3e9055085641442129053239210cc82e85fd205605647b78ef10212057c81b808100d601b42ac863b0b9a177c81082ef03a204740f8948d901a1f82a45c31303a20862a44c45708e2385ca3cc08728f1521e3e287cea8fb521c0ac8f6f1de2042403e947d20ba47e4217849f20a23a1c26d947f9de201ac033845708e2385c043811b28720282a3ec559290e120c2aa8ef102be40dc0ac8f6f00fa01cc03c80811aae356426d86390c76110c357868b07fa17a4338905128fe076c2118e8720a6126c82d947d0a02021493554878aaa01f4a4184d920a9521608e94450259520e212842b20a64e24828548185be00d2a3fc49f20a647e4211863b0bbe4142a3ec06b00ce067408480c30fa21fa40958313240240aaa3cc0c328f21f3aa3dc73920bd1fd6087816b025a1fa43fa54798f8a0282a3bc089013e05ac3f887c2a8eb024407c80da8eeb1d44a3988ad107624343ba54738d9a1b4ca38d23f28df46941a551b9a67a515c29b8133237151b61828309049a081aa35c2d5064a0bcaa34c1870286517408787d10fd204b2a33c043010551965b58aa786d22a9a559c37306ce2acaa31c091016d31b61e180d707892fee5fd836b18d9518644f872491df21f447746438b0a190a8c7c70f05b2463a976d2ed0ba5517e368834aa8bb022c0614f03807200f401d8f02a8b7327c3078c8ca8b3055c1a15457a67a14eaa2ac1190069514e44f890aa8a307440f6544f86ee0dac1ba8a96a89b09941af544b82aa04eaa24c0fb01bd511e08e94458fb61f9aa21c6af0ce151060c88e86a87f208c17a5433873a50ca904c26b241150f611f9286a8770eec135925d0dbe48eaa1cc7c90fbd50de16b8367069950d65c88c8703d62b7aa19c1290e1e50b247ac3bb11e950c616983608acf058c2b3542f8d061d8aa16c32528570b5418d542984d648eaa13c26507020d6aa12c1290635159e1b583970acd508e332923a920f0dac483542187821e3aa0fc6af0e36105c301541d83d61be42ea541b876a230aa0cc65106a1505e368877aa82b0dbc46b54138dfe237aa08c3ab04b623a2a07c261057550361308670a81703b4053540983d60bca9f9c68327e5501e1018308a4130df490453ed86fa4fb28dbc375236d50161958726a80717149b2540184264a4a9ffc71b0dd94e9e35793a6a7e31bdc34293f0a7fb1a0c61653fb8e221e429fcc7130c1132de3848703196d4fbe16a86f727dd4fde101830aa6b71a0c9ad53f5840617929f9c68515794fc61bc8764a7df16fc38688dea7db0b6c1ae53eb84e20d7a9f4c89f0e4d4f9e3df88f6a7cb084c86453e386261c9a9f0c66f05254a16094870f25094f7e16c834c8acf159c1a653dd82b204ea23dc0ff08f54f6e1798827904e1b5a9ecc249045923d635a826b11e94f5e328856ca7ab139c27e53d382b60d0a9e8c3f709f54f3e03e84daa79b0b6c182536187024d8247cd22f11f10a1e1438670a797055409a53c98fb61eda9e3c2030d1a17a29e2c447273946d634891b4a7871adc33853c1913e20e29dfc15d0ab54ef6132835aa777111c2ba53b985b61bb2957d2af09954ede19882f48c871bf43778642a76b24243d7875ca76719f437a875ca763025c07053af84ca48229d6c26f275709c493553a982b6020a9c6c71327194e9e20b84b2a74b111c94e53a38c56491a9d0d29d0cb61da29cfc7170d5a1e329cec693016a11f28cfc68506ee1d7a321d19f0aca190c324875d245e1dca9cdd1a50eed4e6697985d2a6eb1c4c2e3841709ce4c842a99374a72f182c2008602a71b18ac30186070caa1ac492d938d044d4e5627484faa72748bc3af539183ba08129c7c6950ce14e360ec85e4a7170b5c1b79382a7130f7c20c538789d24e161fe8500a51f0b749478500a7071d7c94c834ca7031ab438b86090c064dfe125863aa6fb05fc7d740c984da032415d537ba0f241bc2438e90a6f3139c37653778496089a9bac6ed0a7a04549b35373a4ae15929b8c3ef10aa01ba9b7c6f10ba54db645888e4a6d71a242f153698f5e239a9b3c15702694d961288634a6c71bc43078724a6c309941b0535f86fa0d829aec2bb057a09a4115535ba43a1d929acc7a70f9d4d5e3f287aaa4f31a2c93c53558d6a4d4e388878ca6a3111c2b8534f8d124a7a9a6c6b524a54d2e35a8792a68b1a0c3ae52478d16491a993c6ef26271a0c2bc9291243a1d7297cc86911254bbe3599252a5b71a3c3b552bd8a46156a950c68f253d4a4626f8579250710f42b2526d887e1592923c3fd0bc5489629c853709e604d28ebc71122d71acc3c6486790ce21e428a44b58cc612d286cd0d90bda45aa8e4c3df0839) (q (ReplayFast.packedGroup 6 0x86419a860f03e1355e2ad87130dd9028e27c86ec813b028c829842520aa027470b842320a2147e23880c98202136a051c09d1c2e147c05190571aae415421590510192520c90885230a5617dc2fe8e87037251d2743d02b1ede416c74382bd037a0a840ce8a4a9ab31f0410b40c98146415c778809d1c2e147c01f947d0192094439f91df0ab603e4a4c8e868193355c82a809d1c2e147c0519057206e51ec05190570856414477883df0a3e51f4035806d0ab614ac20b8f6f021235641ff85cd0bbe4084177811d0fb21f7c3f2880b019207cc743827523f303e4a314d59885641441fe86329aaf027470b851f0146415ca3e8d570936127482f87390ab614a43ca87390f41355e04e8e170bc3040426c451f80d6019c82e91f9086610bc82a9051020211c477884d50906126c24f905b1d0e3f64085819928ba0fb608d81058fba1f42064c0a320ae01ac28285230a56416c7b78109033a04b204ec3ed20420104a3e80c9005e008c083851f049e020c04e8e8701fa415421590510bbe52b413a8206813b008c020947d049e020c0838031013a02e408285e120a6108c82885df28fe0ffa2f0c4ed1de2028c82b947d1aae3564a4c824f005e00c420e85f90ab618ac37682df0411147e06481071de20fb481080410146415ca3e806b00ce41748fc8433085e4154828811b0fb24b1428f8e87010e52649c484830936030ca52905a8a3f00a401180fd093e0374041938924221ac411185290c0903261f690210a3e41748fc843320aa032403f82470bc23a1c82cc49f09b11786815905d085e41448fc8ef128fa01ac033808729320a849c48483018a1f4409c87dd1ede125e084811a819347e482e842f20a20f7c219905500aa3bc402080a320ae51f46ab8d59010603f4743905907fe1784a4c91c927121abc24b86710ab6076c38980350c0a032411354998146415c03585050a4614ac82d8f6f0212526282cc0fd1d0e3bc4051905709a251fc9c481090a563dba28fc3ed2042093c051905728fa355c6ac851f20a6108c82884f90bbe416437681dd2952082282cc7330c6e1c6c2ad451f8146415ca3e851f0e6614a42ad451f87da4084a3e80a320ae355c6ac94b105ce52d482890590a3e52dc376451f80aa1bac28f93430c56156a82cc3ed2042093ca3e804123be10ac82a80fd1d0e526c77894af040e17ac2fe82752056416422f8131293d52de1f6902129530bfc17e94a8a96b01541278ef10082028c82b806b00ce355c6ac84f90bbe0f7c376812103ba1f7c10380350f9209d4042809ea9630fb4810824f0146415c6ab8d592962414427c85df0dda52ce0ee8208a9630fb4810824f28fa01048ef8ef10856415407e8e87293608241028275010e028c82b947d00d6019c04f87c70f861f74962811b02123dbc295813702fa030c2ad84830c56107aa4dc08707da4084051905700ce01b46ab8d590066073c0ec81dd20561bb4150851f20b2107422f85eb0142526c10b54a9a08a0f4481b548f8bbe18ea1f6c3ed1de11f2e035806700da07b440687e10f9611a608e800d013d0fb6a58948f04f251f4a59813107da414c211905128ce01440278f6f1d0e04240438468826301ac033800f002604c21f6d48f296251f402a82792966519c82880a320ae01ac1f687df29510fb6033806d0f92202c05383ed03dd52ce035806d04960944815903703a20bbc090948d03d952c613c806b00ce01b482e91f9085e41441ef8ef129621f1c04f80a7001a003c22b811b07fe1f7c2e6880b03dd52c605190571de251f403587dd0236041c0848f6f295714ac09c548f84f252ac82e91f9086610bc82a905101fa3a1c04383df0146415c234948f1de204242e68f6f07fe14ac2689388a95f01fc31a54ab84f252ac00680871d0e03f482a94ad80d6019c7789059023611743ef87c9014d52ae03f82790146415ca3e806b00ce3bc404f87c70fba52a609082e705de40dca4ec73f0681523e033806d08d2004ca475491901a1f2aa47c1ef10124d1e3e3809e88d301ac0338ef10263027ca1c811a814701ac033806d086a10c4213842d20ba4154829905107be52447b7813101fa04047438e17010e028c1ff948f0b9a177c241849b2042416c13c850f033a030c3e887e9101204b400981ee814710c482a81310202385c07e8e87010e01fca488f6f085a4144213905307be10d482e806b00ce355c6ac845708d211bc2688419083614142f585f70bfa19c48159347293e028c00987c70fd204b40c88fd8a68f09d413c90210bbe1fb60ed8206826352447b7842d20a2109c82983df00aa10c482a843520ba51f4035806d1aae3564a33824b049e09448159021206e0744189934708ae11c4234846f1c2e09e4a4e8e87093e106420d85050bd617dc10c8671102e025c3f680db02fa04c2a4ec06700da0a84043949d04294d1e125902b1ede094481b831309ae126c24f849d20b63a1c0de82bd033a4d1aa53c49f01fa135aa47c43520ba10b4828842720a60f7c1ff85df20421734218905500da106c26b85eb0bfa04048158e1703a20a84a4754a583323f62a51c10b023552462139053085a4144a4891c90a5e49d2a50c7d31145523e13c8217291e07baa4fc06700da0a840438217293b028ca4dc7c5102152462139053086a41742fc85f708624154216905107be) (ReplayFast.packedGroup 6 0xcac5ac5575aae6321430c8c8eaae7183c3098c86aae3470440f556f828604b2ab6c5c50b96093c104556b894251d2ab4d2a123f555962e285c726ca10ea44cc8990f7155862e385c90a461072aaec06f10aa0fd24f8c3d71b4927ae2e285c713d627c430689f6a9b308ac15b54ab82be020c1268290a5a71dc496c92d2a59735446a682ef1a0510ee6b683d71b550fae33f83eb0876119a909c5c50b8e020431a4a298d361bf491f499b8b0a2fe202ec04900ba39ca4c2d2130a9514d632a865d05750d0642e888680bb33fc67e804d00963b0474e899b0bfa180402e87410e8614aca6c405d99fa33fc0258e9d009a3b044cd860129aa01744d78ec880bb26142e6853500963a741a08ea919fa33fc0268ec113361804a6a85fd1da217ac02f805d0e42189c45388872ad255b409c49858a6a012c74e83411d520134760899b0bfa3b449068e971452261476451e583c20b92514c04b1d3a33f467f804d1d82266c30094d5135d2866906955b13fb1a342f1499b80963a740268ec119fe33f44cd822b005e078429791e502712616390898505de398a4d7c1592955266e0268ec10102266c764852b083a00c409c499b80963a741248ea904963b4429a85430e421d244c28325133514d60258e9d009a3b040918cff19fa55acab085310a5614bc76482d303c20b6c29a822b045e092c124934d1da23aa4390899b135e28a450c870907520c8496592608a6b0134760956100963a742958ec92ad617f4768853504923aa439089fc8a6b0134760804b1d3a17f476895610a624e7cab28cfd19fe14bc2958ec92ad655741a18e911d5214d43908eb713360e7c514556599fa33fc0268ec12ac214bc29581552aba3a42ab0c04b1d3a013476095612aca055c0ac91e51d523b242fe87211da15586173800700b65594ab68e632ac2220aab2c04b1d3a01347608cff19fa5592ab6c05b00be05642a88ec8aad70b9c0258e9d009a3b04003805b19fe33f438e8e63023a1f8c4459569240255940ab81590e9155a60268ec100b6017c282852b0a9e3b22ab3c4e709da04e2ab2c13900625354300841c8a6b05540d1813b026a0454297c52f0a6a1bb2aaec04b1d3a55940268ec103c208acaae83d728b23aa2ab2c2492ac70f5c75455618fb604728f2c08123c9557e124822aaabb17f43008740aab7076410255598dee1bd4580555784124834127860486b70b84137835aa6ef18249bb8602aaab17a412785e2aaa71a2c1fc85e88ba71bc42e955518e621bb223dc10308f5553e07f847c8c83014402781be8aef1bac2bb42718cde09bc1388640aa9b137c2b653e9873e230c19593e91215552e384923eaa93171c38d93788fef1f4c3fb535ba52215e49ad5547a7261dca413c1eb104d23ee2df88faaa8b055409b55438dd6463491d55418eba4874936553f8d6616bc29f47bf85aa1c3c3df5531882e507ca9885410c124b44125802f044d185611f8614aa7b167c3ca553ba0aa0f2c81e553982523f1aa9bc157027554d69b48726916322c447b553391fe229436045778ae2114c2bb5531882e1c6c29b530b8e0e4c2aa97c68d052554b630c8722a3db171c8f6552b9216227c391548184c6099ca405529a536243c91f5527873e48faa92d4f30e45548e391936d0bdd548616f8308aa3f48fc325834aa60f0cc4983551da8a648fa413d46b05aa209aa8dc24f0419546616a87beaa2f13ac1ff55158d360e643ba55138c561d1aa88c4072496163c48688690919543e091831aaa1b058ca1b550b8d921b0c363882d10f20c6c28b83230a861d12a84c2590695541e0ec8226aa0b09441a152498d361bf430c9249247d4eae37594c927560d82a81c2030d1a0a3aa80c8ab11a55186a30890aa9ff18642ea94fda9e61c92a7dc3fd29f3140ca7bc50129eb139c2ad45d38c32174aa79c8ab11cd4e669cc88eca9e30574a77c103039953b616f830483ef0a5c14981f704ce00d2a75c4e909f953a630685d2a9cf1bdc1b7875ea7eb1a349fa5249a4921b02a70d4e125a153960d192d0a9c7134c26d80fd0979538608a811729bf1ccc37654dd832251e2a63c06b00da0cd4a63811ca9b70bbc0f65443883a10648fe9442a9b3055c39b94d78272535608b81150dd9534e22186b72819534620494cf90be1f5aa66c6b1056d532e084811c890318d49fc863a88f3120432d8478900703d440184c8a9930b841378360a98f20cc3f054c588460f6c08d947d07dd530e2f68216a98307e4a5fc68d0bc90d060ab8249068120662f68217081e217c40c54bd8bb611bc1ff54bb8cba19bc23e44bb82b603eca3344b5896a12ea4bbc04d00923ee24afc6ad0f2925664bb895f0752256230ac04b0076074430a82170f8220143d5861b03dd35666ac8804a97318e4a5bc0810ab552d603e855aa1b343648c154b19d0e136aa56c12b00260852a54d47d023552961e8910ca93f13a42b953158d664c52a4dc6dd09f9526635a83bf0f25520e32a866308f95036349940ca8ff06542af9476a8fb21543f1547b829a528aa31d1c1256b210c1ec526f8d7e462230ac03b0c2a183495a505780fe1362829c4290f7541468db926f205719dc37b83750ebd408632d866f051d3bc6348876e9d0f11ac23986709c2f08f401d8049028a4a1a032c2510e7e18ea031c1d100c6019440b8833101a)))) (q (q (ReplayFast.packedGroup 6 0x1bf49f455a58292569240cc42910314cfe3ac933ea68701549a148658cf22192a94c7092a5123161c388c4ad170394b4542bd83220af2b0dc10f2c3559160759644a943022ca5056658dfa5992b23c0eb2c8d574e04595d2ac73050cb1c56bb9336300aa6ec0e529b954463539510a8e7191ca3956b185b25ac2aa5c69b2a9515360ac854cad1b052cb4652b180a24ac2addc14b2b75575607595d4abaf03acaeb55cd885e5732a28c14728a156461199590ad73052408d547981ca51e225dc2510975530e11c94c2a9b708f4a6d53638dfe4d8ab51c1592d4558c61279630ad27093cb4956b787161dbaaf3c24d2bcd523e127948ea93b0944a4e562f849658ba2e9c6750ba523ee35188faa9cb0454a7253f38cee4fca467c141119d5a7e07c969eaa0f091ca83405d808e0172abec0f92af9257e38b895ead6b1a3c3b7521583b248528ffc04123fd5ace35b80d7057d54a61d4952924455ac612c83a906955abe0c3818b1d494ed69da954aacf30b7cb3c56ada726552ab55c32b0e494c1e37993068ed70e343b556a9839607240415553a3820d2a462c203118a554c13382632a4200d2b53c63d0c8a51c2b52c3ff005a02dab51c52d02715a8646e882b0631153629081388a931524035854cad3f0244a3a86b701b10d06286969f0682152ab4fc50d090a1022b4ec71b0c0d5a6e00880c4ad3309b415990dead2f12240ce80c6ad2b1adc25b56938bbe0822b48c03d10a21eec00583eead1f199433784bcad1b0bbc090568b88be51e2b44c2a12b3d5a1e9c08632ad0b0abc33856838302567ab40c6550cca0a3aaf4c06b00ce57a2b3fc7390c755976080965cacfb040c26d567b8bee127420d567985ba00d295dc033040d1186341843d0af21182958c15525750c8616c832125620d2a9dcc759277159de35a83bf0f1d58d616e82df24cd1b3621c84608d971b743a242bdaba2043cb1a42b5857a199415a46538d9a1b2c32956758d121dbab39c65d0edd59c64878778acdf242441b93deacdb4a9431a566ba49a0f7c37682e1006953a633a94e8acd313bc2cf8570accf19dca7356658dde551ab31c2670135238e12d88e2acc319543ca54958212525224bc141092d597e2988136acbb11c405b565b820e046ab2cc08100fe0732b2bc0db01b2120c14c8818acab1064af0841caca71174b27c0872c9d594631991a98d1646a2b27c0e50141593624184d8ac970a04338561f890a587a2cbc55f0b2d59260e88214abab022caea564788ba5372ab9d573191d59160cb95d4aad706bcab55643895a06a4a3a564190be01bab1fc2ab0ce158f694388019002071ab1dc72f29a958e60bf81c6852f1c7419e428d851a197414b563782ba040caff5635a36204aaa49c15d2b91153e2a79493110558ce288854aac63177c31b549d82be5272ae3c40d2b8e0fc2b17c5fd045558b60af9600ac57057c2ad562982ba58a2a4bc10902821414a4b562981f6589e0d481cca94303ac244855f018652842cc562581120282b11c14903165822b10c7190b525712b0fc425081158762af8a6cac37050c0bf92c1a58204b2b0cc2510105585e2748574ac2b057407d81ccab2705740e6549582825254ac9561384920ceab08c65b0979583e04380e501855836a6a8136ac174f3c2ad560982125692b03c45907dd581612791deac071acc3c9560184a20d12829c04d20a557fe00d8023010557f60ee82e4803300640108082abf70bf437644698f8a11a2afcc45f014153d603e94f4abef01f403f82fb067557d608184d4abe70f841ff55f191ba22cc2f955ef8936148c20c55ed8e2a1c4c20e55eb809a0f6c9b855e980da09e409881ef1012202c3e387df013e003408d55e785fa0822af2c2510c6d578e1ef91c9083257863578604abbf0524a5155dd8126025433855db8f76001c08d55d98bbe0ffaaebc489031e030aaadc2472ab5575624380c2aba7064415080c0aba30644a2e47bd80721ef2ae7c039029a10c43de55cd87b617b420555cb89ce1502ae4c03f01fe020aae3c81b10b157163598794ab8712d422184b329061adcac548d786ce0e5446b55c18dde1d7a977c5a925dd56fe1c48ef0ab7b129c2578670a923042ca6254518a2204b2052c0a529225142addc10b05de0472adcc5fd26694b0e0e392c30a9556d60e88817101a56d2adbc1d100961edc3dc8807102e56d60f682c1042950f601d8147009210d4a1e55b38286043c0bf92c1025556c608592e5829a046c972854aa66312a499855af895a1062ad6c02b01b156ae11981d103e156a6273855309fd569e0a08109032a525aad2c1c72416046aad1c4ad2711568601e842d250d567e04580c0ab3b0f541eb8d9aa8d314440739468ab370e641cf8bb29a0f341c6b88d9b05e2342aaccc6bf1ab9565e22d80f1014d56560a09593821204aaac8c2f128a1563e3ef811aab1b03e4ac5c09101b15626020803f0529561e044809eab0b03dc0748cf49a1f06a415f4d07ab0a343c1758d06ab0b0bb41778d74a56707449595583a8a64982abfd57f0f6d56063dd87b70f8e11a63ed8468aaff1f6c0904d098cbe199c2598d091a3555f604880dc9b27090c11a8d92aaf71fac0964d098b8e347c68a8d090d7e344c24285ed18a155e603f807d0689492633a9248a5cf04b4973854a97432e6c3078ba0aaef) (ReplayFast.packedGroup 6 0x4714474571b874e0b640b1971aafd7184c2f757e98dfa4a02985c69b26155f9e2e386331bed20960f5941d05f3209417c5471875a1aa412d947085d317541748724afcb035c35b927b0cde0aeabe7c0b9057d22a68e088a8aa7b5f3ca9e5741887e5d02bf1c78f0f221acc2d957e18cca0a4aa8fd1932382547abefc6a70b2a1dca2f9c6a10be55f762c28a6aafb7186464243ab87565052becc0fb01b55f5e2e291ff06055f566188c4909823262be6d7cd16e55e3638c96772f195a260749688afa759a43319786afa3301c1b58c8aaf9f198cb3457cd972213045bc57cb8e321bb2bc6d78d23d25e1a2d2c44d0b495f260f382f28b4b169494e47758b4205ba343c6870ee95f1e17f86ecaf8b1e8c3c857c3a32a4982be0c7870ed95efe3378574af7b010418447758d4e10e43ba57bb87262f8abdcc6b52a7b1c64a9e57a787425e9abdbc6df0f295ed64809344af671e843b657b1871a2a82bd7c0d705695eb62c98c5caf575df456f82c1167d5e76bce8b6906ea303abd4d79d21d55e8e3a697a2ad8b5a9cb6246d38ea220dc36957a78d5248faa2dd45b19295e961d18a5ca37b46f493657a190725e82bd1d4730dae237c94d97a19216547aa39c64f28e55e4ebc98c112f3f0e8458e5799af325e7c2ca858d18755e7e63d858b18955e761b5836717295e6ebcd8b9506e62b8abcdc37506ee2a82bccca7b14da162453357978b122fcabcac68506ee4e4abc9c399072a2d123dac5bf087e1ed2bc8c36915c549fe3aa86b524fd5e3e2239668af1b1c642cf8790af17168c8b557898b5a1e42bc3c59f24a55c362d383bd2e191b4e36988dcaa1b0e5ca865785872e0d2abc1c7190b5a14fa1a7c397069d5e06b9d8b34aeff0984939577d859a0b14546577b86560e4c4789404aef306d43c381b691e323c43d983d8a88f04240a09446aeef0efcbbac5af2b89105620a9376aee70e4c9835519aa325012368c3310da1546647287032a315dc63568602a5731e9c0a092b8aebf1c6435a975eaedf0cc45c8576d8d1217a2bb5c5af12bd5d7e2d6975eaed3010c02085e88da30dcc3685767877a4fb2bb2c0fb1fb55d8e1de919caaef0cc4abb57618d6a5d7e1df8794a80b1c0ca02575d9cd20e743c390371d3e061c7c9575b888e11f2a09c5bf28255d6600b87deaeaf1f7443851c7848658f231fc36b0e960e4c16c870f0c7e471c3af5755a3821b4aba9c6670dd95d46b3c86ec8da7193c369834aae9f1a4c05a974da8d6079c148574b844a5332ba4c03f02e94d7e16d935ea84b1c3ca1245e38c160fa42f1574787720d7aba2c6df0e8d5d0e94c919eae831aac456573f864a0bd25e1c69d17852cde02980550c112c163378290949b085440ac8150fd5290652082c114992a8e58282c115452b5e56b82c1166d5cf621e8464ae770b6ca1457398d32184c37f85f0ae6f4da48155447a88e04aab9ac10b0239482e90581c6ae67184c37f8724ae3f16fcb8f5731838205da982c03100664c12366c4c10d994f0697f93c12d555cbe1c993deae5b13bc37647b58d461ed21fcc03307f25baab95c56b0ca20d3ab94c69d2e51413634796b6915f0f441eb904c8da319ec0f5861929fe175436888aeae53130436057278ba65406a8086c0ae4b092415a5723a3f205d2b90c25524a15c7e38588deae3b1ab438b8604ae371d44448889711be4a6c3278350907f058c41f5081a1023a3c0ce8f7aae3309a411281e4ae2f010401f828c986b19e433a8c34ae2b227c395520987724822b89c68711595c461f08454ae1f2f9c1628b189cd339a481f8f6b033a3a12b57c20f25f939a6b578f9b031e39a29d7cfd5207e06547b5437b86f64ebab78c17f1f252fae03f807d06852ea6b788ba9064a2faab78c32b2de132d61dd8caf84d60d7a138c2710aee0d82653ccb5194e183c6574cb18c3232c2b86d23b0cca19bc3ca970b8dba15c2b84c46d08ea19c2a14c3bb285153fe33a94feae0f43841ea9036ae0b20a447257038caa198c23b57018f6623c2b7fc3e908ed5bf6b398360adf718acb7cc7130c09443e30581e70bc92d3e5a796f915dd105602a8415006943fe3318570969f0b341608b4e9f33443c7cc851321fd5be61628a92adef481c9688540adeb00b406d56f3aaaa18e42f156f186622d7ab77d25b2ddb18e42f256eb8bd2555410256e9916e17ca93dc6b724f55b9e1cf954aadcb09ac1dc923aadc70e8c2c68776a6e74c2c26f858526e62422b70c6f12db24f049ef481d903a20bab6fd2f304ee1752b6ec0cd09695b6e3849193238248fc3259250adb31864b5544f7adae15cc94e84f708a600d2b6bc4f508a215c2b6ac69308fd5aae38196aaada70f0cb68c2db26c15b3e3af929912095b3637e83d12d915b2e132828ead931864a30d461145155c6128863aa60f0d9c0f595092ae24c1ab63c36b04b64c4494c9250ad8b0dac3af88f723820e6438492510c964e4aaa9c8f70c96554ab61c58d02c61de43bb864b0c921b3c41f56c18ebe48bca0d56bf8df21864b5656bda8a628a29c9d393247d5056a7392992829542616b836d2a115ab619387030e4957c62df95f0a9630404a584d578b8e355a8dcc5ab2371468e2df91a2a76b19dc9da55b58cee5ab211ec23d2b694b0e0a892c2ac13050cb04454f829a153aaf5c4232bd5029611980a4a7d3)) (q (ReplayFast.packedGroup 6 0x2aa20f4c111236a3282047c4e12d7e239441488e7104220dc38186f129fe07a416c839306ce5b841a582f50636023cbac46d794561b5c578838b14592bc60888cb9059a2bc2516c111145a0b346549675197128b6578967515cd1b5e36b84dd0de204443819815145a0e2c65c46d78de216f408882d90ea21c0c46e86d711ce4a6cb6c92ff15dd28b637881110e066054b98836915dd28ae08882d90ea21c0c13091b5197228ac5168295195a16f437896d911ce237426e9814a5cf4b9cbbd836509ce13f42a1984d8dde50144739251906e1ebc92886450ebd5dee27386ef06d65cc627e85432e625dea973c11125ce1bcc378984d30b62eac6568cb9145628b41668af104c20a52c2dc6f10de60444c2c934f173d61661c5876cb0af0b34554488f875e223a6acc2331ab15f9e2e297e6afaf1ba4beb47b58e9e1ed21fcc68b07f15a5e0759696ac8b022cb2254a183325282ae9c0e92ba56076383981ca7ff1d5c9ff45f38e0a17cabc4c7192f1130d633b8c34a83b1a04a0e454d822e153225dc04f0975579e0ee95e6b0ab0e14bd488eaacd70154b3556578472595aadbc03b2b6d614e03f84daa5cf4b9cc2942958d1a0e1c9e38203052a501c1fd80ab2cf1614e0888ca0a5cf614c273832b0e064b9ac29c11130a346d457254fd86561c0cbb9861929fa174abb9c111174e5dcc577467f8c1e19fc9b1581589fa14042a19814a5cf4bfc9738838a9e71a04307941d29e64d8ac27c1490f79613638e87a0b0972ccc5a5840716595fde16c97f72435612632a9252a44f096c913921ab06304446358ad330622e12c23c6910ed55dc638b9770a7b716f49ed58458f1a47a43c8584384d20f02c20c1291f5d60fe0ef822e9737184c3078b9aaed31a24bb4583d81ae470ac1dc6990d8160e60459838a40f1d5438c86ed0a82481c0ac898ba9aa04d218ec703009601244c58327063960863d0934ea7b707ac9ed548582125212be8c25b06950bde38d98208223044417b57b1a53a5ea632d876ead87083c28356ad8cde141aa0cc3c5056d1ca641697a08cff53cc33f42f78e520ea417b8a2919310bde17b811182221dc4a08c71d2f6522261b382f285ef0bdc394c36b2f6115f6131822685ef15f448582f71112242441b92ff18ce137c44f811115c61ca42a194110de2322c93b9406a823227c1d4870305b21d441a396ab11be5e8c30585bd27ea5f42951c3df07fd238e41b92572831222608887710e3a0cf4195879d2f512206c0c83c285ef14142be8909106e242c44f84e705ee4bfc5ca8ae324ea1ca61958703280a1ca4378860b27ea322a17bc909106e242c44f882d10460ea438182d9064e1bcca8496ad06360c6439384350472051c2a588891102220c3f287db092e0bdc95188e328220594096457d98f215f44848837121620b41d4870305b20cac97f831b0632083cb61811109d22b8c6338261025229e4a4f85750cc6343c0bb457d98f2242c41683a90ee21c7416c83470eea0f143ce8703229a15f444d8f2d0fba0cac24b831aad870ea438e87710f3a0d1c1e194eb0ab6057cb614d0f8356343ac1cc1910fe9609e34d86c0a5cf227cc1345e3828e4b9a231c6c10bc6118aa0cd4190ad960de1ff8500b06b198c23f58338ea21aa412d88acb0631bc416c832703d654241b69809107160be37996acb0531d4412c867b115954b6378952cb03f227cbd051bdb03e16248de4c5f94de04a462f467f8de219fc2ea45078d6e141ab61c32b21e94a8e0e89828822304441b292a32f622e54b61836502225ec41668c98ad870e1c571488f911e4694b61582d86560c6ac15d29b121e20f43d884df0b0a1dec324856caeb35d6424b58258cde0ae2bd8c7030dde5b12951c6f3304904461c581108713184c47d411187120d9412c95290d360444379838b172135660e88d5903e1141e06b82b88713044437997b082230d941d482d90e065e8444f97a309ba04441939826822304441b2870307520b64bd197a1113e20b49518389127e24ec28352a386ca1c0c1d482d92f465e8444f882d12fa25e4283c32b2db65014b55831b0632210c21a82390a16051c1ec80f3130904461b296b125364704487884325460d9438183a905b25e8cbd0889f105a0caca0296ab07b20c6c21a85070286062c08892e6b053205c406821726c607bac13d2750e4d60961b2870307520b64bd197a1113e20b441183272d5a0bd4393831b021210d428592e4b047471441d5821882e1502c0fc6a70b121deac0ec6a70b1e1deab62c2d907525b12c0dc2610571606638d86b10c09238e35488e2b02f02b4224847caa5f0994a97581587d25492a15c3272855604eb539392af1720c418d53ff8b8e4ffab85c5a3089a5c2cbc55811822a04f2c07c24d2d01603633182b8b01750545cb57278c325c9aadac69b2b69602641182f2b00f0f7cb4a58058cee1d72c01c4d92905600620983e6afff1a6c3538c44affb014402781b4aff7010c01f847ea87f50fc47e44158e3610529ffc4ef27fd2096307868110495fe612c9528afef084c41c882d06314e5e21c86c1272e1232bfac24b05695fce03f80cb26b95fc6a6a813cadd35ba443d574b84d25d2abf7c15702714ed634d93b4ae3f5c7c47e55258c3254942e957ed870a0d7a8e2c75104b210e4b8948e9849608b2326c6510c9a) (q (ReplayFast.packedGroup 6 0x15a62c58568869f0d3c64e8765992e46d41668ae0869f27fc4fd988f0eca30bc1a786f70dea2e4c644868b07fa46a428081fb09da49ac22280ad08fd0d3e1a78bde918b1d443af88ff11ee5d54c0a48958b7a19f444a9310869f0d3c53b988f0eca30bc47a8c0d0dae3194baf84e716825b1c9c28c88869f23d4606839702c6623c3b28c2f06d661d4570834f17260b5c37b9437270620e433e8823191246a40f398788ecb23d4606836b0af21a0c21e98870f6223d4606876514ee058c2b4856b30121b1c36a839127051d963b285790d0623d460686c90dee1bd45c98c89311a2b8412c988306964a6c48187628ecb15e434188f5181a0dac3ad876511ee470446286d509be31942d687192ebe5f145a083912fa1231634188f5181a0dac2bc876511ee47044628c652ebe2d0490d8bde918b23d46069883231e2f7a1a7c38702fa621c3d888f5181a27fc4fd96b5118a3274644867d0dea4a641b58c77069e2d0464b87a32446372c3aa986129a6311a94cd3c5070e02d4a75817b277e1554a77434f870e5ad464e89fb13fe231464488f5181a096c0b1836b25320d3ac49c5d9113a23f498846378b8e171431b573d8d0615e4b9e589187165ecac2dd85b11ed623e9118c96a8df09641b88399106b20d4c4786c928dd623e91f86c31069488e64f8bdf11ea30341b588f5181a1a6c38483a9247e24243d79667172620dcc478ae1070e488c98882552a063222c47c3712d6162261d4954ab10f20f447a8c0d3112621c5705889b11232744808c9711ea30341b593111912599c5c9988d93fe27ec14a588b8cee1d7ac44d1b5107a2b8447a8c0d310f4bfc5ef58858c120f8c20c588391ea30341c98bdeb103093c103426f85c209bc91d48f591ea2b84c3ac2cd192d6026c3a8719301161fe1848305049a4f4ac3ecfa7030e3ac2c3dc3fb0a0161e6a358bdea4571a8c91548f5870223d2c3bc39d236d23d647a96d117262f7c19e8325236a32743ce837521d561d62c0858b2b8a311a47ac8f5302746d43d148f591ea2d041628c96ae5b5324a3656a78eae5cb2aa9c3992d4e604caa9875eb0e70e9c5ef534b87224d2c5a083a517bd61c60208306b0df47fca98d5310c0928be1668a2eb0db1f743d4805b023961ae2d698678f464e7a959c04b256543fe87f8794b09b0dacc26572fae5e0e5c38182d90656619ac34c7a325dd619ec16986582fe0f62c30c36b087e0e5c0b1858b30c24e0ac31c4df02c615b2918c69324614a6694c9310b0c31b542b655238e02101c3519522a0fb41fc3c3907cb0bf076c13956bd85a21edaa96c6fd2a594886910927aa7270ebc1b89392ab07183cac1552dad7a54b2a91c60f2a45560e1cf95832d55617637e88fd11ee227c8c98725079628a2c2dd19324d1305e5fb811117892f9e5f38111182d5fa637e97e8b077104c25957bfaf7e4d7abf4c36b262223dc8c9983aa8a71bf4bf494532a5960ee1cc877691870e7c46158318732517a917d22f0ef1517e3bc87770c96517ac10c5a72ec1605612d9740b013161c63257c98b1249c2a0bc74d0d4e10e4456883b121a505c1a556e9add2146abdac69b0ef15dee30688faaee7161c94857598c1a60eaba3c5af22d55b1638496c4aa63093c31d48b18d5e54c23aec6772e7222c43ae4cab8d4e16243b948998c2618346554629913218a2ba1c44d0b4615c2b98c5530b655afea1c8496aadf121c7e3552786621bcc39254ff8e221e5c8b554fd8b5e475aa56c7072501520637e8772a7e3057404153c38e12549a9ccc4e70aa614ea9b1c4b3096e035c2da53578e221e52989c86909294ace11992b2a5cf1fa440994aca4a3021c060510f827604d438a94d49b530e045784cada6c6183c9cc4c818de6208c44f946b221e60ba1c1c3831de131c61e790f4904f0dcc4134c6ba31a6152578c26b2e8d0de69f8837903d6602447e4ae78b0e4c4a56cc37d27992b4e13593c2945b1ec4bda4a2b89be160c93647b58f6a23da512c42d08621182510c1a70571000e2f180031309188e2c1935a89c3545c2814295870e4f1c14a940707f65202047c4e10eb60d1c04783c302221c741c9832b06d6188a4edc1090f79188e5a7879b21ea448c1c3833c89c3023c08884e1236a2d3a270cb51058a32e218ec36b24a1044eba192fe811f4b9c04784e10eb60d1c38e879b02220cac1b5833d1b521bbc16c87510e060e4cc2690f5078a05f451086770ebe4e0c47e8903105a227c46f87b3063a0c6cb55811307b2142c0a386210c4655bc16889db26ad28860888c9a89c31c74047875b0f361bbc973811106d661342a184e129d628841668ad30dae2b62510cc7119021b5e26f863e89c30dacc26832b07261bbc08882d90ea21c0c13083871b92138436b86770ebe23f4416889f11be0c6c392850b0c164fd463546d799522884512829489c30dacc26832b07261bbc08882d90ea21c0c98888fd105a227c46f831b2db2142c63841e9a47a556c302408f83d21b5c088808f0de60f76c2b8ba6811f07a497386d7011e2bc4516836502220cac38e83dd059a608457343dd82220b646548aef174e4f0497f860b107248f441197c8811f0cac16c87510e0616f4378977329fa186401e872511ce23741ee82d902221bc438186190e4a2394414831d0ea216f447388dd0b9a0e4c1669831011e) (ReplayFast.packedGroup 6 0x474415c82b7078a225606881ad28a9173e32f8669056e5d4c6ea4563992a0c946d583dd0f3d0a5614a82a30ac6173c1be8a930b8a2d2464a85cb04160a7458445cf8ac60e041514563852a0f745a885c516921bd41518c9507862c7c6ce83251612044c1c38a9287bb0a8c1c5985107ba17148da8c950b96082c6b882cd2f0d0f768da832507b90a9e125822a85470a8c6d88563312a0a9c8da8c950cbe19a41e283c307ba5f5c5108d548ac762542b18d2b192a0f140d18d548ac70a9c64a8d9b0cd21ba42e286570b8e172c1898d870456474412591f3060635d46e38aa9173e2eac5b685cf02250a9e64a83251b350a8e15182a7236a158c5548369312a2db22b1c37306ce625455a42a7854e2eac1b3989518350a9e1ba9886854732543748304852b171c2e58299045e0a541e18d890426500c1518db106d60da465991b515d50a8e2e385cb053208bc14a83c31b12084c64a8d9d064a2e94151838b19650a8e2e385cb053208bc14a83c31b1217141098ca52d8e500a14ec325053707ac6b84295853a0a6433486e924760f1c374866906c20d9491d85c70b8a084c6528c950db61b9c15182a105360b0457591b52da232cc5d2874b064a34fc67581b31b460a542b18c7e853b171c2e58299045e36241e3945b06ca171c2e58299045e34f465d8c951b061b6c37386e90b8a0c941eb8d4f034e06ac6748d8f052a0a741538b4f236a5b445cf8bab171a158e2b18894a8b732546c183d11b0d500e6048213163d4f9e26f870f27cd325664a981d0dce55a4a01833d0e7a13f2a01d81d192a17142e4904d07fd4ccec4f8d5a992b4cccc4d94030db61ba437085c70f3e37dca2d855326863252999d4030f3e37dc999945ab14303bc13c91a0b13f353c2f68d68b13362646fb4c959bee36546f185ed1929627637384fcb137171c2e5955eb10f0ddc1b59886b13336542f68de2b12f1cf419e578799525e1c5d358958cd21ba41b049b5872626d2a01c5c7280550760d391d2963719a43748b1b072648ec58f48a9a83a22a4a84545b8b8a171ca2d588f86ce306ac46c37506d62db2af2c5c50b8e5792c43c6e916da4d8455452e3a5c63282c41ccc704f23532c3ccd3f07ae34e2c3ac6e70cd21ba432b85cb0b920a440559454b0e723f48d35861884a1ef2c2ec6e9060e0e3a2b4c43f0ad160ae23883feb03b1b9c28058158b8e1724295841cb01317142e39808ab6f03bcadb45f18e1617c2971d2e318f560265cf860d174935fe32b81710edd336e6bf827919b55fee0d181ccafef35fc6d582ef1a45231e12588c6af9f1b6c37386e90dc2068c9a057c593e235a2acec6e9060d3556ace8d5507a23542accd5991ad15e1e0f58aeeaeab0034b5c57538b8a171c12586348be74a5c92785f2aea31a14ae0570da15609e472656f78d1a18ac2f2569b85820b344b756118aa61d02b02c36b0ec5190e26f8642abe31954b0855159d8e122c8b35481a2f645bc2438ecea82f13bc9a853ff9902242a9acc71909de327a3b2c44d0ec94d2e359844309794be638c84e7193d4a6621c9510a37f1bfc8df522d8d4e5202915c6ad0e2e2cda911d2230792488c37786fd07a25182911c6770dde6174ae051d9808258128d2c9af0a5600c420c4e7b9cf6484473c50ff8e120e7c97e4c9f80a201542a04c9d8dbe5bda64bd359018532462c0949e91775c3436f86eb21fd1106220856c90630b641c9870f042615c445988bb106e20c4916921a991319bc32e97fa98ef110c1fb9800903b4a4c40e82a898cb113494e4c47841e5f3a42fc3992a1101be03787bb10be1f44b4d840a985f0c94b504c0d86364a6c1e9834c97bf1aa441a4ae1867a43d253bc579268927ee1fd83e6920b10fc51592f9092923d627497428ecb1acc25e43518b0a137cc1588e306a22424325877a8ae31c2c915416f8eca1e8c0b7434f8eae199c2299750852b1d5cba9857082df0d3c63b88f5181a0a5453b890502de3274c23934f15c2322434089fb0df254240f5883b25e617644ffc3e925ed27ee0b78c9d30b22e4a0b7c34f18ee27ec33189ff172605bc1c3988f2f0e2d06a7593bf02ed27fe1a78c7713f6198c14a8a77311e5e1c6328bdf11ea303416b890502521c3c192831b10561ebcb338c9693f70d3cb0b8c76920b23d4c398c0c82df2b8434288f5181a0dc412c829514ee0d3c63b816f09d224120b7c34f18ee23d460689ff13f613bc8d5816f277615d462385810b3e30bc2288453193e59e41d793ff282e16fc6484905869e31dc47a8c0d04b229dc4ff89fb277615cc2ba8c2f089a11442298c470b7259e48ec8bdf192224142df86a330450a561a78c7713fe27ec5a091a5193a1bdc37a8b93191253ac2748775052a52d42ba8501241e47969df8174a34b0d3c63b88f5181a46d494f92a1274216943b68ae10ce630bc2d38c4706ca096464b84392a2a327a5a0d1a517262d04c2c8c9c9683623c1a78c7711ea30342d3970b29324e7c5ef8c471682324416c86ab0e1a084c8f297d318c947961a78c7711ea30343a884072be213742b951a5869e31dc47a8c0d06ce469464f85a7269652649cf8bdf16823244192870d2fed46961a78c7711ea30343b88399311e32743ba98470b4a31945708c472a124694c0e518f8b8e1c6c20b86af05ee1bb430494d523c9372e22780d30979))))) (q (q (q (ReplayFast.packedGroup 6 0x51468d8cd51afa0bbc08494c72b6d11a666f8cbf19d6339c0a5968d05de03bca1c846886e3171c027805319e633ec67485ed13e50a6e32b91fb0cce11f436d874319fa057407f804323d6197c334829a8587195c8fd866708fa197c334975319fa0a6ea3a957d034e0ada062d81d018a0a6c1b8429d8cea5c9a14dd81d10961b9c27e85c70906484460d8c7f008617142e483ff0dce1ba424186670aea0a6c08c865708fa03fc0ae85c50b961724c0b939d02e200d4a3695930b9601d42e2820900a6197c3348d0f0676341c14e892d0586260a436c14129090a762e2892712d6255414e895a9097040cb26429b834a0a6a308c10f0bc50dc62e384832422356c2438d5d02c332540ba40c5b03a1b9c2e285c70b9203141b88d5b24220ffc22b8161192a126c6638d6528f20674265cd27302a13f20b0c5c7242202e432f86670dce05821b8d81d0b8a17241b88c9507fe115c2658cd128f205f408186111a5a05540e64611ac9e1f1c3ee84971a25132e64a80b90086103e02a86db0dce1ba437084fd302a4d021b8c0b9303a197c33386e70b8e103cc0e83710172199c32f84b70b8a17241ff86690dd2172c9ce8cb31a2662040b88d7f1aee47546db836115350dc642580b90cbe199c37386690dd217142e388c7096e37846898cb323f6115c05a81711afe15d46a28db706c218442658c5518120dc45644611989e2b1c1b88bf4899700e421980eb008e183430884cb255e21b40a0814d258a34b46ee945d02fa066414d8dde93b71f2404f48c78cbe199c37385c7081d212e05c865f0cce1b9c2e38ddb081f48440b0c4b92ac213f2062d81d02c2103c42580c51bd210a433384010cbe02e425b88c71ba237a405c865f0cd217142e382bb054a2c9c594860d1655231e68a86670cbe02e425b8de9008e02e4ac28243118e056c33385c50cae17244ed48c79bd2090c33385c50cae1724463815d13b70ffc23e87d501fe5fec69748c79b3e37a436d85c50b8e37943a3872118a6158c62640c58dce17142e4810307fe115c062947902fa3382062cc95018a335a3eac14113b503160748c95008633140628cc32ba21f443ee8cd2818b3314045824301d210a408180470172014495881552676041c66087bd029633348f5824d1996332415081d1018a530c40b87d48feb157c28987f4909703a42e285c907fe115c200884b0f8e1f44b278b630206325446380c702fa1b9c670c1cd1977057427e48c785320a844638cca96c717142e483ff017232ea425c5c50b920ffc22b84010172197c333884b02fa51e46708b6299a7125c660484b880202e442580870116334c64a8cc4909702e4200884b0b8a17241ff8457018a1f3c3e280a119a6338664a87dd0b8a171c31a9365049e3334664968d1981334e2e285c907fe32ee32f866716c712dc66986670cd21ba42e285cb273a35fc0b8988106c20c246dd8d15153635e2425c299118e212c1508d8c9097040c90981cc881f17142e48d5d192a0ffc6638457006e021c07280a128f21f1c3e1817d258a031414c840f118e0a846a7440f8fba212c0238d690852340c24b8d27081e35440a582450f75103ec4d8d6908521004999840f0a0a54da0b0cb6302c2358a5b1c161303a199c200865f017212fc25b8cb30cce19a437485c50b9635fc0b883611b8234648fd939d28da17142e5820b153635ea0b0c6670802197c05c84bf096e607433486e90b8a172c0b08d39196635fc0b883611a8634048fd939d28da082c69d8a9b85e22d8c5bd8371153532ce33385c50cae172423e83fe8537149c2d941618b8a17240b0845707fd0586200842501d6132443692c52baa03ac264819910de213c43887dd0cce197c05c84bf096e62740be86670b8a195c2e483ff08fa15ec0b08163197605c414d8d651a06149c08d9537196532ee33486e906c22fca659c14b1aa1329633e86f524c532562e285c9305531fe6f384871bbd30a639c8632983712242458dda97df521c04f4a6598522fbc0b18a64982b05bc5d2c5c50b8e55d25c6c7470e4205ba5b6c08901de027a234c03904f2027c234892b001e1f2c3db4b498fb6125a58fc24320a52c6e043809e8c1f042c3074b09a98617b400a840c8c6f094439f8636956b06840e64aa981ea071a530c04b04721eda510c381078526d60aa97fa931317142e386328c1f052408e4215846e0c4c10a45cf8db65d4c3a145638c1e05ba14dcaa902fe06046704295852a0e44334829b17c61ba491d85ce8537262414a83910cbe19a458d829b0547013c02982be85370a545f18563136a26241c88b1b0546325432f86690b8e0e4c5b6832505360adc15d91d1079e61d40d08d5093132f8c1cd829485472f8c14a839b05460a541c88b1a912b154c3a342a3852a0e4432f86690b8e0a8c8e882b68b9f0e741c98a6085372ad42e28c15192a172c105829b16d9158e33486e9052a0e4491d4295852a2f8a1eec6f502250a8e64a959c852b0f741518c950cbe1b9c33486e90b96172414a932f0ac6262451085cf16120f1458f889505712c7e1e28c950b8e4744ba997c530ba068cc3a4a2194422c262b182a306fa2e5a510c2950ac61ba464a8989144260245d34989b0e22622510cc950dd228841834aeb8242013421493c89553349c0c88ce4944319a432f932f0dce1ba42e385cb0b92) (ReplayFast.packedGroup 6 0x25dc6998d31055a0ac415996992b7a19c406d95b91f9e1f341f189768fff0b8cb7243e392220f8c02293350832180411182250106515c0ae81b88f9b011c73789770d7e41647e14667a9b65234add4637832e567a30fc17502ee0a2c05b46178d0a4e4a265c2ef1e4910ee30c9222881f128426c43718a1e043c0ca85e2847b1c2416c8350823b293409540c5818a08f40a48039303a47ec22b811d192a03cc21d866706e21ff43ff84cb163e33421b8c0c5303a047464a80f3047a05248fd8457038e05f41b887db0996046c24b840f020e4d9c6614371818a08f40a4989d01e6199c21d860b007217142e386373136364c1b887b70852378c39e816f0c3e185c642466788766074c4e85c712a918de062823d303a047464a91fb08ae070420787cd30f1103e20780c488770314c4e81c10b8a171c31b8667185210ea333c63713e2031231bc0c5303a627408e8c95047a47ec22b86371259133e2a0855a89971f143ed84ca823b21bc4b584cf023a37a433382411b49047608e824310e104762678433023921c64f5823d10de03142678149038212ccc3c44cf92d621bc4c188c7099e199e438804d084a199a463c5c70b9608c41158d928ccf031411e81490966351a267c983313a057c32b896b10de60748fd866708fa031411e814908ae010c05991eb1b26133a438c23d313a03146f09561302a231a267c03908661afc26788710fba576a4c1c98312d630546f44983b13a1cf46f685c7303a62742a991c90cae1cf40af896b23f6199c23e80431096323c05991eb313125aec4e80c5038217142e386330e72559208ec11d018921be07980c4847b6074c4e80c50b8e08f48e4855310de57944c1486fb03a62742e3823d2392154c0b78ba51a3d08f6c0e989d23f6115c0628d191a2625ac68a80f3084a2624267886f109e15fc3ad86570cce11f402183d7079e342c6888d2302be08f439e879b01661e1c8f58d08931362742e285c70d7e348c6148d1e93070f5c685496bb03a325406281c102e925568e48553182924b666b87cd1a8d231e6f996231a691f3607695df0dc350e4b12466982160604ad24629884a4a1a2e7c429250d158e0be953689975d540504371b1360dc2259c10b0f7911a61289466881f0f5c6664371809a012c6c542c38de232b20b0c1810f9a5a0a08ec3d71b3d0316c0e811d02c2031214dc0d103990586c4e80fb02ba05840e6423f812205e20b0c04f008603ec8fd86670cd2195c2e585c9058611a423e803526321362062c161023a031411f981c852b0c44a4a423f852a4a54021823f118e325420742958dce32ea11fc371047e073402186db0cbe199c37386e90dc20a6c0b897cf26824cec09981a519f21e5425e92d305290a6e6718cf319ee47ec021865f0cce1b9c33486e919de0d840bc8c95015a33d425b924d0232068c0d28cf119f20d242af848517e108fe2e285c90b9d058614d85c50dce171c319873909f9047614d80c5303a1b9c6728161047a04744aa84fc847b1cecaf2411db03a031467285c502c2171c31a8d510482357407b8d03029600e42e485c507fe013c02186670cae172c125824f1a9e3534965804b047e358423e8091006a041c08e87df0fc24a1c11e91f706266054693423f8a8662720b0c16102ea340c02780430b8a172c2e480f9012200d4083823f029a35841ff9599125908fe6ae80f71ad212cc6a6823f1aba10cc265804f0b92172c0218091006a041c3de8d0289971b9c02680490996356a259cd69009e010c33385c50cae171c2e585c909663574219896b1aa2091468191fb0072052cacc847d01ee03e40488035020e260c6b086290e3a1ef450a8563141d18a66ae80f72b3235a421980430b8e05bc2a985592392020c6ad8247009a4ccc31449839aa235a436d8543171925ae6b484b30b8a172c12682070cce4e748fd44b3809e010c37380fd09660934041815f09f912ce2e384b31ab610a464a8cc7006e17142e58d5112d609d410591ff05ce353c0778d03029604843ed8a6092d7354412285c70966356c214804d0b8a17241ff8457192a331c681814b01de468214dc0c5053635b24aacc9512aa331c07785c50b920ffc22b86371a0635440a580a70f8e1f7409082e72ada4b2a4aac5c50b9609d4c409882925b115c6ae8d690866171c07b84cf10e21f7408d8497027e052c69380831aa260541249333191d173e2e783fe90971afc6fb45cf8cce195c081954e8587172c2e4804f0122212a14dd81d00861b6c33486e90cae171c2e585c9313a0574ab482c30536040c64a892d0aa61d0c8e484d9039a0dc404194ab066e05e498c838f006a48ec2e797ce925b0a6c081815d277e073467e86db0dce171c0d481a10a8212ce24f921085370b0c8fd80430cce195c23e829b0965212e2348034896703fc32f86670dce1ba42e585c9277e33f40278091006a11a406d8119302a149c25944698dce1ba423445cf8dce1ba40e684698342046214dc65723f6199c23e80ff02ba197c2e385530b9e0a6a161d1fb02ba197c33386570b8e11a44c482c308fa154c07f85cfa39212dcb1384b288d317142e386330c6e3254081815d0cd21ba42e286570b8e1c742a991c90c6a173c118824f060e0a442349629156a34dc6ca8dab0cd2195c14886e9060e212c6f18cdb2fee144c54e484b8626)) (q (ReplayFast.packedGroup 6 0x25163498267015e0a4249ec01b0dbe1bac64f9801006924d653d8a5907522972496c157221d249688794588fab051c09647cd84da035404d432189822fca0f5c26b056d01ee44691c1239501de00d805125d1010e18895948083006c18294ed0dd64a3a01fc03d08b610ac9b8401b80360c84021803f00ee01044b4407780ee0c8401f895d12ae01ec00d86f5022607ac4924041a78e01020f5c3872e2d01de981801a80830c8403b403f858a27d200dc32100360b144b1401b864200fc02087cd2d36252414681eb12f6006c50e832112de00fc02094150ce61a0c1488c89137d1f36190896f073626520f5c381135101ee00d8a0280f354240f591c12359006e00d8321007e0104146807780ee2494162894880ef0c84b4d401b8716006c3e6401f84f2424a00dc3850035007637c9408803701dc38887972ed20c8403d931700360f04b36401b80ee1e5c388807b00f20cec3a29317003a006c172976929fa18d403b87110f2e1d4c190801d003e171c356939f26ee147420c44cb899643a41788f1c80ef282449e82c500ee24f416087d5129101de03b8a1d058a24f2437c2d728e11f561c6971689970bac265461d86d604de1d6893480ef1f3403b804313ea56a428084e9125a04dc92189dc80ef26e402180770b024e9449695a90f9901de021803f08f212fc4fa86770f9a56a430e98270c1601da30ec9f511a2464c09bd4ad139901de02187cd2b5201dc4fa803f08f21364221847f0caa120c02091a910de01e400d894513d2186c306861d13de180c8f1849f1c3e42bc783909f1d2603bc023968b0faa05f409b8f80928b27d43ad877100ee27a430685d113de180c8f180430f3e457a49ec32112c524d612d8bde92630b543004921897e609a2ffd193103d0c8619089910bfe5da44f445ff864224d44988a1d13d217fc38487cd008656a402085c50bce46a42f4862b13a226fc32c8a13073e0ddc35097952ff2248437b89a913c6260416d84e929be13fa49ac2cd13d2010c02085e90d1a24f2498c041008628342f4868d1291247602487d4864324d44c880430f9a56a42ff87090a0213a4496832112122472190c0430a021bac26e85ff0e1216f43a6832114061bd498888dd06ca0b54bde897a864320dc2ff803f02f20c841b28385126224f249ac5ff13221c243e680432b5223dc8c989f50d361dcc97b892d925a2732498d6b1134524b62c289dc924310f42bc9372923b1ddc1cf89908f9b01e402194f88bff17fc50446018b7a4b222ffc601123a17fc03c80432ebe156c28145ff8e221f342ff96772eee5d843cb8a0313ba160402195a91242268c498920912f61bdc4e6807709b200fc021935b125924c61b28af0924301dc26c803f00862484496c4791371248634185792c0a23dc44692911399246e33b87629233060c0c08eb2922306640c88f78918f3a340ca8e6690e31bac280486f8086200e36e85008f9b010c97b46a99fb251047b7460182fa17fe03c8077039a5d222f9c693052111be06b968f2d650f8e04380e517de49421e9d3690e550c861c682610d225622159c053009e19bc33182be85530aa42c6859513890aa648c85891235032e02589771f16032c1548e0d06420acc34591ff07a63e047e782791296251435f85d11f8611bc7d942b3808e39bc4bb83e305663f3c35f89f685670acc19082a91c1a032c2ed85dd1f663e0422d827912690ace190804b1f1625dc8ff82b28643032c3468693008e39bc4bb92a31f660c841f1d4a71f850c864bb804b1f16032c34683d31f9e1a4c1548e0d0d7e116c4e042a98552032c0238e6f00963e2c4bb957d093e3f0c190869305121a34159cf8107a63f3c35f82b3141d0f4e12585fd0c690c861e98fa312ee011c73782a92afa127c7e180f92b1605f424180cb0cba47e422b83e31ef2069c7d58f6506be0d24190893087c7016c02f880287a725dc0238e6f055255f424f8fc301f2562c0be84830196016c02f828b23f205c422b88031ef10c8606580471cde012c7c5827504ee09ec7c08e0d23fe1a2c8fc42a9808e39bc0258f8b05623eac15483c91f450aa615480471cde012c7c582b11f560e1c1e783cb1ef23e6c0ad96128553012c7c582a923a23e040238e6f05623eac0038059064209e413b8e0d1f4605c47b28f791dba060cad243218552011c737804b1f160ac4065865512ee251c4a5832112a61e549ab8719129e48043098fce8643012c02685f2856717449518fb2855325dc0258f8b0bfa3f3c0238e6f0562257c7d582a90d7e3f0c07e90588553265c1cf8a228197011c737804b1f1625dc6998d31055203f47e18321055a0ac415980cb019e3eac33895b9266a3f3c4af86bf17ba288c1da89208643011c73782a901fa3f0c07c8e0d00fe012c7c58977044e08b4a8381df0bfa3e041488fcf04f21afc4a542a9808e39bc0258f8b12ee34cc69883e30bfe56f40ef82a9044d015e02b800b0012001c002805905e261b49a342a992ee012c7c587cd0bfa3f3c69980471cde0f8c2ff84170c0234c4ade8255095e3f6c24f8fc304923e6c35f897113a6265c38782a9144614fcae289ab0722069c19083d31ef10aa6023804b07661aa415492190ef51f364bb804b1f160f8c69980471cde17fc698983f2b7917fe06e802d012e02642ff841a87c7011c737804b1f16) (q (ReplayFast.packedGroup 6 0x33a621683f099cf0b3456a4ce58aa605ba2bec2610af9338e072958699bf00dc077928699b703c4b1248658b7e101c4324cd7832e0f8a2e9c36f0ba53356087819102d52c8e16682c1164504762e286ec801f00e40a480f30f55003611a92e70fa20304006800f0239334e24480c699a31c2438a85532642139c4a983230c160c6c09191a2999b1c4c315874299971b541a64cc984464c5a462c39506d62312663d1b12c1d3316aee80b69987099c0559318998317ec8e84cbf816652ea65dc24d06751d861b58399247e242441b87af0ec21b248c549438e2259da497c8fb249e492a494d8252d290be601d80391252250c49786f905ae0be401d803d0df21762659c03303b65c241ff4169821e064c0b44cada5c22db2433d59105e2202c3ef8a12891b1c2c20386a30b0610fc26f88670919006e00d92aa869f006c1a74c9f80365aa264ec01b27e131ae00d8c6a84e3006c13844f7803613da64ac01b2561322600d963498ff006cb3c4c77803659aa638c01b2955315600d954283ef006c0fb4c5380364eb22bbc01b0aed313600d91b89853006c99e4c1b80364a3a5fac01b267d2fc600d918c86c7006c1b14be5803649525efc01b24cd111600d8444974b006c9354b8d803647aa5b1c01b23dd2cae00d91de806b006c01a40838036020a593c7552f951d2611693d904961d2258fc01b27552b4e3c38f9295931b9c36e86e32fe12b1e917988a84531ad43568228953b05140954629809a18a24dfc15b137d24162c1890486a31c1c1a84a9b8dd63272526c03b256528fe378952294771c0cc1643798dee0de24b4c5ab12d12556260895494731d645694a2381f6507250ec663310928562c392848ebb1bbc3ae48eb8de223aa509c141299525de07e89768f9b113c3e64a0f86ee5d4202bc27d00ad138e07396828883138c22048bb877a22ea278c4f118ed1d962d18764941b039492840cb8092032a504c59f26b1280e379951893ff0e4cb7049f58852595a412c6f3104922c638d88b091130b5c44449f18de254924f4c74f2e811b4637986d0923f1bc4b6648f38dfa5182475c6fd2d91238637896d891b70e7cb6d4819807a57aa3bdc23910311b3633c86cc8c8b575c9638980807f116cb4887c701420014008803e8c5303d43144617833a050408485130fa655ea2e9c7af106e0b5ca73864506950edec2d9344815f1a341fe91a903f2140400d83fd09da49ac22280af08fd0aa63839552804727e41548a0b0046015402784b50b6a247c22684b70d5e1a5c332969500e601c403a83b7139e259c4f9870711c2243448492f30f5e174c50386770ebe0d9430b92b70c1a1754b6f81e72d02250230bc67711d6269c30b83ab1282540c4bf45d3939e238448692f30e0e1dec4f689eb2cea25fc1b2886f0ba51dee4ff94e8876f0aa40118055009e12d42da844d096e1abc4f986c90552282c0118055009e12d42da891f089a5a544e7896711c20edc485882d2802264a2e9d855134d008e2e982a91416247c4dd89f92356277c0278055139a12d42c0869b00461adcb4a82b307220e0c4f987050ef623cc2738a0713d210563d0929e87071c6c59b4023803646ac4ef8023004200944b3838313e61abc20a4383876e19e434d843d0e9a16fc46d890d11e660cc4568a07134e095c1c1894093df0e14b3a45d3855201540278443096e1abc4e6847707d25a5450584b50b02247c4fc896713e60edc46d890d25e601cc038807509ce49e44f492b70ba605ba4e9c4e70aa613f24e6c6550cb612da154c2a9141514e60c6819b1ee9111e084814129890aa6154891f138e14e42dc84ef088e26ec4e689ed13d205bc37e97df1216227ca75854313a6281c4f5919912fd27ae34496b693a7150c37e97df1216227c48684ef0d4e015402986ef13a61c9c305969d13e616fc198897f2f7e4fd44d391c5128127a602a80510aa61c5429e49e382a2053c39340bb8872130c05d8492939b165401385cd07fe27349ca49d38dfa54acbef444789de271c039807100aa014403a844724f24adc4e9853d0e2a1c6c4c9816f13e61bc4ac149d380e601d4038844724f24adc48f8595139b150c2a9816f28a627e229cc91f0b2a14e44e889cc8a731654027805113c639bc0bf8e7e855316dc50582a9123e277c4e3843f13a227344e992711216242444f92570a72278e02a8051030e27767dc84871f8514e64ef891f00aa014c02780511d3639bc0bf856d0d8e1b3c26f89cf0a724c7c2a1816f27c6264a4e9c04f00a206340c48e6e93a301cc03881cc939b015402790751d1a121c83549c5947e28e42038a3a8963074433344a9896212a433849c18a4e4f724dfd579039926e639894d48a67055c09a813b0a6653524d5c0fd09b126a613d8b6c9347006cb0c416181ce05823e9c7d310ba030c0088408932f0424a2849958cea19dc5f2499184760a7cb24498987b6108c1f8498387b6581a4c0c18f038d25ee01b80e50f5525de24f80da92e3139c38a92f492df01fc31c496b80361b743a086cb04a24ea24b4c01b0d6e1c6c20b8609307a372c1129267267a04cc2a04963885610cc8aa495d82b214842ad49578d3a229443484c1272d255621c869d0919254e38a9610929f09641b4978492970da4a84833128c5252616a83270039251e4a3905f0796410a4a3c3d718e1) (ReplayFast.packedGroup 6 0x5c47128fed0112378a009c895028a3c1c56c8f1306260b3416282d107960f447958f251eaa05c47038ee70112027c3e387e910264b9c00981950f0e3d42009c313028a0f141e1817d053204ac00982149f1b0c54a2381931fe9225644a8d1f1a423c7476f815507963cac7aa81a31f55225656c82e7112a3ec47da489585a20b3417383cb02960f4409087d90fbe4b143e48f8d112a3e940b88e0f2b0e3d9a44ac1551fb23f040d18711112a04ea7c6cad91f723f7c7c68fad204e0f127efcfdf03460f127efc155218e375c6ea8fdf221d2ad60aa80fb1569409e0be81a71ece5a247384fd982aa1d548638dd51fb23f7e0be81a11d6a5a248014fd9827604d438c82df26f13f060d18155109604d41c594ec90971d540aa81a3027604d438c9869254e1e8ca6a884b22f93ee656c8fb9078a068c3d08fd29f731e848a84fb59b4a369c8798f9d1f6705540d183c5027604d438c94d49f630b341e482d121d205c47158ff52b0e042c3e387dd023d3eae09a813b221e0b7c2768b270f413e2e77e891d1ef5002e0a495df09661f7c005885307dd350e6a18b969f03525c2ad4f79919e511424b4f6f8a563d960ac855a9ebb026c01a4f218eaa1d4c3cf4f17811605aa786c7550eae16d2777c3d11ddd3a0e02580471d053c1e1208243046a42e276ec23521753a4e11c8245205108de818823720813a3674380b69cff51f44c4406f808e121c212806e9cef33dc9f580349cd7442435f91149c3f0b8c54d432f865e0c6c0a387269153186445443d38dde0dd419883d32b8120fe21e883e9c3b3d747ec81871ced383670681970306064c7334e0d8d5206040bf8e6a801b0a840064911918e24440bf81851cdd185e2458616918f383448888c69c1b39d47ab819d1fbd37f61528315001937ce0d394489bdb198c04d4de9884a121430b4de7a3a607340ae87449bcb585cb984de3ad7e027a6e5ce291d46442487e90f71b963c6a6f0c14b0f79377e78d8ddd87a23c8a6edcfb71f2e3b647d88e0b1ec63f040a5845f2921372e2118da38916368a22ccdcb1bb6394c22c8e3a9bb7116c22e915c803f1e5c388801f02b64a7c32a878d039a61646e8c07f0675372e8ad8e4d08be45e23c6c78d03561e3a6ddd70d007d34c6a408489090a3b0200fc01f0f2e1c443a2815d253e4d3c32a865b0d1e4a8c3c6878f2c2e4c840d581cd0b66040c07d89cc803f1e5c388801f146f1e3c32a929e8caf38042438e42807f3934763914b1a62404200fc7970e221d140ae929f269e1db432a868f0d221e340d581cd02e20e2c03f8103041a007c8ad8e4d21563d1cb86910d22f20bbc22f8a98803f1e5c9a7929f0d221c443a2815d0caa1e340d581cd00fe1db41c5820d01f6038c3a987430cae53840b8868f1b7600fc00f824104f23c2c6e08f84807f28dc01f90931f3e08ec6e0403f848200fa51bcf4f1cc63ba4770845d032228da01fc14b007d371e22e848729b900fe6e08fb5085600fa6e0c91d092e10ac3ef915d1d761f24b294dbb9c2238247168e3b048210ac48e4db787ee00d205fc2130b22101c05f4db18c664844b794dab87f6179a4d1c6df0e8618c4041481d82c622348e093d7232d08f60b1823c8d57056c08189a28b8b17143468670803b0db412c82d7234e23dc8e0834b11fa208c1e5801c817f02fc3559293103a20bc32893128037013c00d4da381ca185a6cfc2811b3b076c1024d9b8cc219ac25b4d95890e5914a67840a845705641248b2b0456485cb5186029b2710d40a889849b1f00e4ac04d8d8bbe4aecaec4d8b81f606a4ad784ad2de92c263e088571611362620c938909d613fa6c3d4d52a89360e28881090a9d0aa616b83670dee0aa24b5c96b09f924bea8886bf125d35fe35896fa9afb4aa41ec814302a2145a488c181122135ee35b93629aa300ac6a84d7983c208aa6bbcaab02522b3a6baca5114ba28f44548a709a4f4d0c693841c9ae3052c0a78ed49adb3f4418a90dc9ad35fcc26d4d459a8a2b526b2c7690cb6585a5e6c7090e0a1c1c5e64d4f85ae353a6b1c0ef01e603a470c81a91bf9358607b80ef1c0935767c28e97204e3fa48529469215934fe69f8a7b18d2161c63d4d5b8bbe546a0dcc641037e06e407d80829aab078c1398d5180520b926a7c2d517653536029824b0105351e0ee820a80f30b5c1b6807896531a7c34e8699165135162c28ace9a872e1c2c28b7e9a7f34fcbd68a6c9a7f1634bee4d35967e1304592493589822b121d7c935075e34d269ec715273134ee605832186422fb269cd0110d7e406269bc0d70a6934d65f183a718210a8e32e8655054534ce01e803b006e3872698c2a519ad34be38483189a5b042c0848f5c9a574b6496a4d27806200cc1724d238b122b1268dc2af093219c21bfc2db06fe5bf268cc6f706de5b1268ac30506161b7c16e98810e85344e22884530069344616e820681bf038406f802b00fe089a687cfd12a6e445a684c5a7293d341e16b83670695340e228834e9a031d6c3d14cfdacde622267dc711304133e603e833a91bb0e7416a874f09be04a446e882b2859142638088b5113e504c2f785090e4533de171835c86071bc444e889f0baa1c940f38323060533d67908f17061e3c32193c3270e061c9a679c2270492092c3a14cf1a4b6089a677c8f72c0933ae1278251060d)))) (q (q (ReplayFast.packedGroup 6 0x2c716940b013e115c04384db01fa3aa2005c51f020243ec26d8ff7085e115c00549db829204843ed803901e6090c21a87b7059a24fa10ac215070e0e2c3cf89db02e9214681c88511ed5276e3aa80c50a3e140437587e9060d00160a684350242363c3ef800513b50fd635f8e4d225e26a469c433587ea0cd40a582e702421f7c40587c90fb24b1400986bf15d234140ae82cd058a0b441e583d11a2e05e41c583871a3e34e4ac38e4c9a3f03141738f210f461e7c3888d1f014e2db404f900b23ce117c7f28cd7200d347e7198e471c261e1ca4f8e490abe2b5268bc17101fe44747fc81cd034e05f4acf8eaa9a0b2ba41fa833502960b9c09087df0f92004c35f84fd14c21bac18281711c9a341469c4ae987ea0cd40a582e702421f7c3e487d9258a040c41981711a2e2ba40ae84db09b2073422b848302fa0b3416282d10796029c0638e37034e3802574c3f510660e1c08180130d721afc27e949b0a061d1c37583e909b60c1c26c924723fe57841668adb0c1a0a745744d1787ea336641983870716040c53087a30f3e05743888cd89a0b03bc16695868f9758ec0eb43f5866a052c17381210fbe202c3e483d700261afc06287cb23b641cc6af8a6107ea05ec70c838b01de1e8c3cf8711059a027c05391e708be408c8318cd789f25f1a1fac6bf20e6476c0a582e702421f8c42087d90fe20fbc1c5879f079641543c383f520e9298627e949b0e8e1bac3d1838b06091f2e19a814b05ce04843ec885707ae004c3e5817490a310bc48e484b8c3607ca3e5c215070e0e2c062851f0202140437186eb0dba13ac27384db09b20c1c92384830fd247fc3cf90332caa419cae6906e87eb0e1c7ee810b0abe15ec22b91f91d16066478b43ef87a2411a19ac2d10f96031400986bf19ae0e2c1c3817114c23d047a38e051dca1e8c3cf80890e221d1c4e983350dd613ac27c83071e5e10bc22f95f90f8e21441f783f507b6173479a91ff2ca90cd63888ee51a2e5f1c3768f0505be09e40eb8ed9066a212c3c38f4294c31f2c66b8171070e004c12181031a0a382477480370112347c37586dd09ce0c1c3a193bf1e96136c0a9843508ae491c05091ff0f8a298478a4d1f806e040c27e815d09b613640e68457090605f405094790f8e398c24f81a11e7a3b840a290529a0b1f2c0818cd7070e0e2c3d1879f0e221d1c2ac8cd9839a1364bbb977c99af004c35f88331bb9225682691b52cea5a92419c3050dd6140428f81788f970b441eb80131dfe1afc77b821507161e7c3d187110e8e0e1c6828ef9018a090c3e586eb09da13e41838ef3085e1fa4701845f10663b540248145059a4682419c7a30f3e1c440eb47e98202136c26c9247015a1acc74681db174a01d410347cb87ae004c35f8ef70a02147c0ba4215860a1bac10a433587963ca210dc0c50f461e7c38887470ab2274c3aa960c842b05ec28f85008027004c10a838b0436410478e80f3059a0b141679119079e43cc19a8f9d0f3e1e1cb119114866b3c740a482e702421f7c3e487d9258a03cc6d38da5070e3fd45b684e31c563a9c07c809123f206b406c969f05620abc85c97091d0e012c87c910b085612ca10dc215070e0e2c00982e70482086c0a283cb07ae41748428efd092e1f643f092c510661e8c38e8335062640c47f0977d05320ac474780e90322567a10dc2150716004cbe283d71ef635ac84287a30f3e1c443a385590aa658ec09c42158026085482083d521d1085600988ae83af1d1c2ac8553027104c63d187a12cc21dba009c2e7002604c478e81d702e238ac7fa911101de042c08f87df0f92589422b845d2cfa442a0ebcf1d00a60c1418590e90dd6091c0eb84051f3a38ac13d80ef1bc602247fa4131842a090400982e70fd20e2c0b880c50436225424b81090fb21f7c3f887c910160b34168891d19ae13f466c813116da1f2c7f38d4920325f1c39787a299b313f4062817107160b9c66c8e151ca239643d1872f0f3e5f1c3c38e211caa479c2af819502d5335e02986eb0dba13ac2738307242a07648e89507174a180c3e68418912b381c7738f4d01de0b347aa884b1ea21e1c3cf484b821e51fa3f4c2150026014c182830b0dd6091ca83840504360ac43f484970fbe1f2416682d107a238bc58d8eae8fd30f44792421b8fd2125c3ef87c9059a0f2c10d47e987963caa10dce3516da400a10ac01315b20b9c10a821b029604843ef87c90fd20e2c0b880c5059a22543aa8cd719c20554887884a99c3383c5b68f6699af068c0d38e0f1ece338c7384895878a068c3cf8fd28fd3075c1e88fa4880b524c27e421b9a3e34847d98ede842b004c1738215029604843ec92c5058a0b441e58fad1bae37548a88155156a3eac75a900302fa567a10ac0531a423b7c7958155156a398415281d702e2381c7738cd704f23c2412391d105fe552464f813a83af055402994ed061604d412381cb0105004e56c82e7112a004c78e90b9092e1f643ef92c50f923e3487981d707820f1414c82cd042a05c47158b6d1fe9085678e84970fb24b1418286eb22321e1c88a8ce1020603ec88596971d4d075e0d38ff52ba63a9a009c8951e0e2b640a28013092e04243ec87e50f820b3416282d107960f4448e87e906260854097821b03aa075c38584050d3217bc459883706960c4c5d947e9a17e) (ReplayFast.packedGroup 6 0x293435f82431e8e249c30791670fb21f7c962880b02a20c048558a611f8e247430d82cd03e5298629582c5079e138c8a58ec7035a54da0a8c04103fa47740058151149b34e48ee80f305ce3d546fb860f0fb61ff4b1c8cd702fa06146fc8fd30a6646224edc38b0f4507f6052800b03fa05da400c75502721e04a6a41fd871635220a8c6bf02430f5489740a58082029469c91dd00160b9c27e817709da139c1c397ef02421afc7a389db22e90486090817f1fa504860798cd71ea902960a882430d7e53ac020800b09fa140c0bb84ed09ce0e2c18087a30e3a0ce409c8801014a3dd49019071021224746c1854f01d241a42878e8b2b4641d2052c17706020e2c3d1833902720df41c386bf10020b9c0a481210fb61ff407981c7014a0b345678d7715aa161c7e14151808207f4a75800b05ce13f40bb84ed09ce0e2c1c3837d06021e8c38e8339027205445f787e311162934901907b14c21542526ccd7059a35dc5588ad502c63d9a0a8c1fd1e8a3bf476f8f491e1205442188049007608ec956495d85a22472493c039048603cc0a48aea814b090c40080a51eea480c8388fdd123a56c407485111d16568c83440a585ce03cc66b8149079e05f409080a50fbe426c7d4943d228520067728ef71e7e3c140a88ed901e650f40bf880083fb03cc07b9076814b1e1c1e240459dfa0f3c795404180160b9c0fe838b070e0c0417d804102b6040c0b880c5008a35245c691d309b2136c22b8443014a249c39b93bf0a52147470a40a59a9636049788cdd1b2e022405249278082040c02284d909b6110c00581fd23a6056c5c680c502e20bec1c393790146156c23f83370cba327c2838334808b07f402081710206002c0ad830107160b9c27e949b0a0613ac27684e702722e34af191d309b6136422b804512ba1e7c4938d170fbe1f24168824315da2934b128fe8924f090c4938ee11e963c2c7048049028e62824aed7750b5e288c9a540458206056c5c682e7008a2fbc3ec87e51a3e257407480ef1bfd347e08191d302fa136451184a12b8a1e7c7174d178242284c0a68fca95db38446d38e4292bb2fbc3ef880b0fb24b14576845712ba0ffc11d85cd03e656ac13c8e2497df0484509814d1f912bb63ec87df258a1f244ae8a4d0476363a526c279014d257674a8f831fce574c84440459dbe3d247038f091e263cec0a380ef04f2109c526404182ea002c0fe838b1c66057c6a480411dfe0c04080851f12ba2e34280901b0dba13ac273855b2caa0cdc00d8e9101d23482020c00b03fa0e2c7018e3302be352418082e701e639040228aed0072052409087df008203f400d84a1093e2fbc118821522de588c7de483f89be20fa020caed05ce052409087df0072011472080f3001607f41c58e031c66352424182fb06020e1c0628d170486377402e9287085e186c68f84d117d61cdc6ea85e71c7601048504dd581464a8c32c85e49a3f136c9238d5e9a2f052409087d9258a03cc68b8e3497df0b9c0a481210fbe1f2426d84571cb242cc13c940a95db0114720800b03fa0e2c7018e3302be352424182fb06020df4576801b066e156c06284e7164e31b46ea4aed81e63b847858e631c12061c043827917dd011672080f3001607f41c58e031c66057c6a4848305f60c0417381010a3e031426d8b8d0a023c0c22b86dd09d6139cb2a855b066e020c00d80451bae052409087d90fbe4b1457682431a3d2bb60798aec9baf03cc72382431bad391e0798edf1e123cc479d814304762062720c00b1c6605d44aec05102be040428f80830a020cdc4ae4aed95da38d616280c71da138ce70981749c5f3f4c46791830a2245c270ad83d2ef9384e28f85029bf703a40778dfa97df2fbcb074e0389b204040ba412f821204ba6eec0390486017410a9287214a390c30d95e89baf1cf439b8ee11e7a3494051814310323cca6eac3cf1e59369e214891c9b4b4e2420c8da187ca14026c7ce4f1c82383c213891c9ad75d8406e4d21a3ea34826afc2cd15b5352639e87a29a4324747be4d1fa50e085421791569a2f3f4c0c38ed09a0b10d448e4cd9810e378a66bc14924160482574c18f030e3f3a530c14d02823dda0a8c14302a23b6a493c43508523cda419cee91dc23d2c79e94691cc507f6005817703fa05e22e7cf551f023f4a19ac2cd058a249a0fec10302b607f426d851f248e02d428086eb061251b41268025292507f627e85030dd613ac238830907fe09349fa80192cb9010613c8ada80275c1c1e783c92069002e19a80130d7e0b9c062800b220e44346d08f1b14c2173c020838b02e21e7c3d18e291fe21c44077810b0112047c3ef87c9013e57e413c90f719ae423a020c0130d7e0cd4005910d14c2173c0ae830b1066038c07480ef1d4638a4027823f2b9201040fe80b69067002c19a80130d7e44342e7824302f20c1437585010dbe0c2ca768a6102ba3c6c01c82e701fe22547f887a30216274c0eb811f1f2e1f7c0a0821521fa2cac12395e28b9f004c35f833500163c6c88682e7207a4d240a481210fb61ff40bb838b0f3e071c0be821b1f2e588c0c490ef0f0e39aa10ac04d0b9d002e19a82e70016040c10a8f1f106605c47168ff701de042c044811f0fbe1f24050845709b5085666c800b866a004c12182e7042a410c78f80f3029204843ef87c9059a)) (q (ReplayFast.packedGroup 6 0x2b64c2c850107ea00b457691e91596180c55f817495db140437483871596180c0ba8cdb01225fd2565c0ad02e92b060028aed060d04763998ceb1aae047431a40a5814a05d244ad7af18da5a521fad48f07ea0c1a052c501018a2d341c380050d96002cc2c88950ab24c84399967725ba029416f81391836054430191f9036e2b046628abf00fe0f7c1fd83e12c7e1202560c6630d6e585c2d84abf998a57740388c7e82a34e140a8807517de18d244ac5010a3e2d340628387000a002cc2c860b291e0c1c37286df07ea32b4b3b80a90c06331435b82cd132e2b9449a8abf24462b021fac8950d620fd255fcabf09822b2a66dc6df0dca18ec31c83fb0d622fbcaee8c7e995b4e140a880750c75306ebfe81b502a247e25a6c0050d96002c18294ed06161b7c1278b4d0ab24c8409c8c1b195a09d49fb86351a2a020ca4980e319b534560138b370cca49ccc1b4cad80162d34002830b195a345266dc0fb19b5338678d8e291d4633647cb4cdb99ae0f447938e311f4e33647584cd79e3e3e7c7168cd91d5132b62ef85009837002c4d44bfb878a503a5f7c6b1166d2d36002830b15db523c2804a8f969e0b341629223151d2bae1e1894694c3404483c817f1f8d276e2d8932493534ce41ea83d120851b2e00589a90d9613f24d4c00509fa1bac183948f0a05265e88683d720f1225631c863300ea0fec63f43f58dbe2cdc63f83df07f64dfc304400b800a002c39d89db000a002c44a800507ea002a44ac0652cea35221fac73b03f9002e005838b000a01041fa46038bb61a521fac00b070e5df4005860305fe0fd43aa800513b61cb416484ed09d61b9c1c3838b0c161ad449382cd128222544aec5dd03f6101401a4927a3fe18ac8e8489595b646445714603a4ee0c1a2a7ce5b1dc6061c769454d859a2502202c26d21be0ae21fac00b07161e7a005c005060a0c2c375800a86e334d4590422b81d23a2a0fec4fd0a061baca47830882a30b7c37580ad183504c631c922b0105029667583070c16177c103863519661ac454891911abd010639c87a2801713f42808739291d0016173800b0082001469c80a502621afc7a38e4d021603bc08f87df0f920fd4ac383012e1904c61738e591eaa03bc085811f0fbe1f24ac389a904f242cc1809138814b01040028d39001602940ad82e702e203fc09886bf04863d1c01c810b023e1f7c40581511f8e05040fe824d16562bac8b341fda25e3d1c1b890aa82a30b9c09886bf000a01047a38d390216047c3ef880b014a05c407f800b00a207f40a8824d0a9a10120a8d12f1e8e0c24a908151215504c605280ff02e201040028d390016056c1738f550216047c3ef880b026245f407b8fd30a9e09345959171084a247411a822a8a9f44e47aa90b306e309dcac8822b971a2d32098c13105ce01040028f551a72042c08f87df1016029407f817100160144115824d292508ae89c8f5506125484859815185ba09dcac8822b169904c61738041000a3d5469c810b023e1f8c44580a501fe05c4005815b09fa1bac184824d165604c48be918322e23f4c0a684312c6504c600581fd014900160988151014a002c02082e702f20e2c18088950c06352412186bf000a0dc44ae84350c363914af490a686e301241218d611dca381479f8f05006e10d40a38279195900161218ed91c163dfc0778279000904c6052800b02e203fc1b880a5001604c407f817102a2090c35f815b008213f43758309049a2cac4938a61132e00e40a084970fbe153c8b08aeb85a208522a7c109048610d448e80e90f46474c38e8d830a9e3af428781a922c5265e0b880ff09fa1bac184824d14c2056c59584e71e463cfc79a8511132e474a530d04d236a59d405b802b040d265e79a879f2ee25d9c8e88bfb0bda3c3a493c00b014a056c07f817109fa1bac184824d1656090c35f80411db23d8c7df8fb70072053421a947b009a1f6cb5e42c9818a1bb20a8c151124e029400582e702f20e2c18088950c06352407b899717de1f7c3e48a6115d6247411d82c91fce2db47104aeb8862131c7278cdb202529866708e0f04f23e0a4cbc0f71c0e3d3476f8f091e921174024823b04f2051c21891a0912b352427e460382b6559a0a8c0a5001605c407f815106e31cf43d1904d236a59d405b802b28da1bac44a850082a3002c052892706e204c407f817101ee056c17384fd29362fbc37587d906121f941268b2b02a2298411a8603171a435a301d1d302fa265c86692150c064742530c10900922474ae7842522d1054659580f71ece3f240858fbb009a05421b8c13101fe05c47a68f251dce3b7c1b88f490e7a1e843d191d30ee241348da91f91cc252847a88a4d8b5a4efa1b8cee708620dc47a891d303560f24795413183fa03fc0b8815b0e7a1e8c8e989b5209a46d40d28131016e14b40148138924f010400582e7201e3d14085811f0fbe1f244938e4b01de26a4ac3912d04f20c04854492785a201047a2800b014a403c4938fc501fe0b9c085811f0fb24b140ad8a4d0e7a1e8c8e9904d236a05f48fc82c52b3e3b12526cf4509fa526c281917309ce293448e8235171a434a526c427171a578c8b2492782e244b407f89b5079245220fec15b2ace13f20f9c4e7027100167df80051c15054616795ce814b01040fe8d3923ba03cc052800b05ce) (q (ReplayFast.packedGroup 6 0xbbcb4687df05a20b34405884b1c2d22be35f88ae99130f5c9028c890d7e4092644c00501ee1afc77e8f8b05de131c5b982cd016a2a82636c0f718371afc7c54b4d80761744217955c964738146d38e3c96373bdc3f0d065123a3dd2031d5e30a3e41a47ba8ef7207a41dc811902d0852125c48e82ef0626018c3f04b09809a012c7c34ac180922b02493c4bf20ca10cc21295e320d9201617682ef203d08de1188927046d0ce619c880495db38e41f18eb8959733741f18cfe9583011c7334abfabe619c255bc0f101ca3b1a547c0392afd041608284e29517064c021429b853605ba524c14b029205047b542379d2608da4b5c42b07e125767268b1b1d8d027eacb809f010e3aea0e7ce911c36021c0e74019803202da493c053010522567068e1d031a062473243dd947a29e452e8a7107ba2962270c4e109f920ce3cf87a30e225dd2402c33701051fd68f4968507811fb63f6917d0852459a3f6c433084a45c2374c1950fe91b9e5ef91c28af7157c2bd46e5974a140408c8db68d9710a45844629830e05fc73d86291cf9180e7f18e9103223df229cc5391ded153e79a8ee51e821fd47a145399cba3be477d94a11dc512ee488854e88eb14e482a434f9d8e061c7e3414f829e050c76b430182fe582214dc6132fb507f61c9839b149107de22b964e823b0e64bdd40a5b08a1ba42d9400ba4561ab408e8034800b0014052825103fa1cd439f800b070e13f428186eb09d613b418494072bb218d405a92730d26199459b81f68017002cbbe40c7859a0b14545400b814a07f4002873f09fa13b419c89d30272031c28184bb09d61baca75873504a20c8c00598590536545caec862b061247241b2837d060259dc35a93550f1e379c2d98391020612dc33782b9041e070423a8677059a0f644238845105a1ebc3af86c9147a2aac9498ace8603472438e83011bce16d408184b5069d0c068e481cb09b6473c1a796ad11290a6e28184fd09da0ff431a86b117de25acae4810329760ae4112844501362e920e7ce1b1dfe378c7be40c78d961bac052800503fa1cfc28188052efa05d400580c7000a02940fe87352cee1b2c27393550e7e53ac19c86e30dce140c37286b50b66120c18084ed02726164173829b2a2e180c8fc85cd0c563314aee91c900e22e940e78d5d047607c440587df1a2e20cc77f46e5814a00140fe873f0a061b2c37386eb0dc60ce412886e50fda0cd423440c78d961bac052800503fa1cfc28180c7100b0e1ca03817b016a545a063c0c72ef91fb60bd830901663632063c00b014a07f400286cb018e05d223ac2cd15c5031e37186eb0dce1cfc28186e506020a64276833909ce04e4a75871d30b20b9c709829b2a2e180c8fc85cd0c5647241a78483096a1adc6ae85b5198a577411d817d00e2038c5d281cf03e2201440592c50fbe031c68b8e62869f16c4695834e85370ff423a829b26c91b960bd83090bbe4d94a3686b119651b2e052800503fa1cfc27e45dd87be4a8c315841a87c30b144b3434fa2de3d4c7e8918122f610946c141fd869e0014052825127a6140c00280a52ae2176c0fe838704a218e4a4783e12efa0a6e375971905350fd612893d287c313f41a7c005014a076e0af9504814b002c00286cb014a1b8c37586dd0dce13ac27684e709d213e4183830519d60e1c1a7855903b605c41f083350106040c22c84790dc90f861f08de71b0e01c4071810301f60fd435a8927057225743f643f59a7e16d472b8f5322f63f441678dc087c3153464f41db814a1bac18283872efa1b2c1a78559014a1bac1828387000a33ac183817503b6153404141db80e202a407c8ba503b607ec0ec82b90d6252ba1a7c0a509ce1b2c9df80a50dd60c1c0028ceb0c7607ec2ee8639060a0e1c37386e315b2002c14d8335174a05d4aee86ad15d50a6e37386dd0dc61ac45f78ba5023b57740ba40a5969a0e1cbbe86cb000a0a6c399800b26422d34052850102ba05c41c38ad907ea379c03f8071020603ec08e82dd05fe2a3c9aa834f0f9a3224c038c7e869f37942d983e1069d2a3e1e282b51b76485cb1782bb0cde52ecb0b96950b6634c41668935156d0476183811d1b1a268e32c866b08f90fd636580050536002c9908b4d014a14041f4815d070e0d94c2c860b03960fd41668ae30cee120456d89411345120698886f525d90fd66a6830719d604742ef91d90cc2120214dcb4d014a1404365815d070e001456c800b30b2182ca4783070dbe0a6c9df83f5151e07341e092a512dd2a3e977878d30d616b4bc486551b62194e0d1854087eb2a3c548429b969a02942808005291e0c1c16e82df05a61b2c0ae8171070e150c56c800b0c160fd413687cd053659f455f81cd026a038c4b780fb0d62026c15d843707220d940b7865319ae0cac55546538cf65c3435d832104b20d2c41d8839253660a444f86530d8a1c8a55fc26d039603446a68ded05710a6e1368021270a111431d809b00fe0a6a543c2c506e2265a374c6b329fa5082052cb4d070e0294bbe46e596460b145434151859a290a052c6e500162b049aa86b5169a001436593210ab2616496e811d0dd21ccc05283870a02054430181750a3e2afc8fc83df07c25a546f2415182a205d2560c00b014a2b6456546e5814a2d34002800b0dca2b02565c3c5128d1b9637486e5070e) (ReplayFast.packedGroup 6 0x5de48da80c90eaa001411588c7240a11d435982ab163511d606495990f4646d4106c20d055b139c28042ab94e25f340b786d114790836a5a8cc50ece05da0c6c6b3097212d4225841c80c701245844045891643f201dd655096a1152005c3ef000a0cf400580ad018a1d5403187832e1213e43bf86ed03c60fbc1fe878700760fdc2388543031a013c01a8107008a05f4a3a84ad2d0e0542022c3e9041a16bc2d693892d0e4e0414d80f32b4a0112106d4752c421fa20c6c00b016a02b4062875500c61e0cb8484f90efe1bb40f183ef0f465ad41c2827306ca1e1c01d9779112a001405a83fd0eaa0fa406284f90dda0b4c1fb80ad031a148c9c082b501e6014c01a810702de29cc5288a71147a5694412418d8a861fa2031c3ef000a0cf4031406f92be1ad49ae40638076002c1fb80ad08e202cc05a83fd09f20fbc2a180050f465ad41c28063010201cc2aa863b00de05420a7c475031901be0a7846d08e20fa406287550f0a1e04b8486ed03c609cc01a9761055e0aac08384b92bc63c1cb8e87e9122212ec079803902361f7c3148f61042a3d9a031c0c50eaa156c38c8b2700de15046a383910f0a2cacb848d552ec20abc15582530c1622bc6ba403b8eaa031427c820d0efe1bb400587832e12078c0568471016602d41fe83ef000a1e8cb5a838504e60cf43aa80c509f21dfc3768d470f0e00ec0be835928ea0ab4b1084ad2d0e481403143598d52383473a819b1ead00ee3aa80c509f21dfc3768d470a8600ec04085550c7648141ac85af2ef24e24156806286b30fa43f4413199123bda01dc55b026216b42d4852328ea5a1c115803a841b002c05980b507fa031427c83ef0eaa001410685550e322c9c03785411a8e0e443c28b2b2e120d646aa975f055e0aac19e8253118e182c6ba420d80160ff427c83ef0ab602040af863b016a0ff40028081041a0fdc2f547e982de29ac380816f13e229c22f5c13f00e602b423880b50f465ad490283850bd6257c8e487e880c7018c07b803a8fd30b4401d45eba40a03143aa87850f025c2437681e304e60aac01a82af00c63a0c0838c89124e03dc3de447582fe06240c59000846f3e6c0c28f58837b12d40de83d7059a0f3c4e290ec8153513c548400b87de604c005406fac421c644af84748017031427c83ef00de52d45938505015201c403f91f900161d5400295790bd625bc31d86ad07f6176cbbc894b2a7a5884b88867103c600d40838237100a06367068e1d031a399211bc14f046e1fa24a5d7790f0e2014457c3d71cd120161668a3c8fd303cc96045eb8f4600149c887190a3e48f495185410f0e05461eb83cf060243ba037c4f907de0014037815088eb48442a0423782fe062470e406f818a1d54b5285db00de33120a8c2370f450276062828505160a0c2f28abe80df1df435686b30f0652e46d8854080771fa48348f751dee369c83b400b87de0014402948f2c5a002c11d82412039002e1f78805291e147c3d191b523f208ac06284f9000a002c03f807d296a25bc31d8719164e17ac2ed89ef02a217f40f08cf10a820b9414c8787020e11d404e901d1ed63bb4742903b00760504037409d9582027476a8f731ae2618204ec145013a3bd472e8eeb007601ba04ec91d079602720a8d7790d5a1c64304925f0a46231c4af8151072222bc7ba8f811ded22be19097cd129628f2005d1f9018a1d5405b8177005a00ac014876700165de4aee94b90d661e0c9089206900b0fbc3d191b523f2147c27c8005046e55e49028804846f46d411b4805818a01fca5a8b27100a4a8c428d39124792016a5a871900fa08ac2a087870fd211d67ba8ef71d1611d47c047e98d7e201211bc0c50eaa02dc0bb920f2d4a00a404983850ece48f4338877d2bfa1bb2115c0f7045504c61188131046d117e121823b04821fa4848414f8292053a008c03d0f761f1c22f95f900224dc21f7c3ef02e920167c5842520d9082e6a3820b0b961bb23f4c23114323c1a1f7c7970e7a1ce43aa83ef115e2014428814f07ae3c6c78e8ed71a163c6408080f30486012428084db08ae02d45a687e91e01214652483d701e6212c08084d90d66136c05680b508ae1d5428080c50fd23a3463688511516090c11d9090951703cc40c8a8b1f3a440cb1191e322292a2e079842f123a0f547c8485187aa438a425d0f71f2e442c2178243123920161f7873d0e7248144028eed20820b444284805915e0fbc3cb873d0e721d5428080c5100a3bdc08084db09b202d405686b31d1a31b47774805a40a1d5428080c505a220143f08101151520163aa80051096040426d84d9016a02b43598e8d18da2014659c2cd154131b63758005071e50a419a8c529517136c05a87e8915f0fbc397873d0aa61ce400288af151631b407a8a490d7e3e7487c8049021210ac3de823104763c1c50c9090915f0f5c4574cada8525df2644c6bf1df922be4578c8887df1e5c397873d0aa61ce43aa851f018a028c1f78301207a3e5c78d93490286125cb1187db1cd61ff43c381c7031243ba180c30118db1afc78e4301951603d435f8f9d06023fd2545c6bf20810fbe28f8005195a31b41eb8f751dee125c3ec87e507de0a147ee838f15160d4c82a4c6d87ae22be002920518da0a144574c6daab6249c6364cad8a3e32241eb884ba40a3dd477b90772046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cb7b828102e202d481084db09710a0691585c7001657140d383912a7e23d499686b32ec2072c0e08755000a0a341b280dd0972136c4a286930dca19c4169825505020b14b878b47160e2ce459983250b7a1be438784df2d410a061629559311623dc48191c10f660d2c1ec8af5064a2c2a06ec65b160900b63aa8d27031a4d2c26d40118efa1cbc2a987390eaa001400886ad2ee214fc20c83e5026100463be872f2ec25df4008877d00161cbc39c821b005a1e14a4f8179016a0314055875501ba0a2414086712e221154275850081bb5d8c0e584d92ec2007c2a987550a860014a5f8539143200ee1758a49058a2c0457a836b169900b63ca86550cca2d2c14940118efa1cbcbb0977d00160314a4f81710efa154c20f81cb09b2007c3978739043605743aa80052ec600b43c281a7002227f492394bf0d1a028c1fd827f23a219c46a8803a802300140ae81cb083e05c4a4f9763005a069c1c8827506ca5d8426c817d03821d542a180dd03ce4834783801108f20fa403182c5145e19dcaac988b11fe23f49798823124e1764a358b1280c71af435f82c500c62c1c2408b0080c7018cc258b19064a440a031c48120a22c4a008c41f00c6527c29c8c351432004206ec27501ba06e6a5d85f281bb527c20f8539186a117c50c87e90023376c6e581451652107c2a182c505a22bb45179559311623fc45286c115822c8c48e80111e8100b626c976102fa1e540dc81bf0caa1994a4180dd052200b4042824703fe0ffc50c83591bb652542a781451e352d3684a912d0ba2449229cc4f90a712d2e2f581be9637183424047cba54614023bec77d0f961e8a3bed3bf0015086e3be89c104352c265cd86191731132e35f84ca92bf3ffc8a381991d65086e3be800b12be1ce400f821a92bf002c0ae877d039a1d547b794b529ea14b44af94e5018a028c280495f8f2a197c903477d801605743be87390082156c3e5d1b52ebe5df23bec00b034a068c3aa877d0e5e4d5c32f87ca8efb002c0d281a30f460014062877d0f2a1c649df477d834a068c4af805102ba1d54332877d0d6a5fb4a6a813909ce2c9c64f95fd2472094a005c005312e002a1f3c035174a0f9a560c42f0852454a50cc2c506e1078e39c855a8017002c0f1877f0a4e286255fc17502ee02c41c74a1982b21d54062855b29aa1ce40eb42ed85da54ea457c73911910bb61eb83cf21dd0bae17588af1e460bbc84a41f3a21642a41778f4483c7078c40180c5001605643aa850129aa07ca0f1ca19001600140f181590ab614b4062875529aa58840ba85eb037604d2175c8af05da0bac78244cb8996425a44cc6772a66258a400c8991962328a0f1c0c509f205643aa87850f02200437694d50a564b440d683bd0eea05d40bb87a302623544172851f0ece078c25a86712e121152545c65f29ad11de23f847701661362524cb7b17462e2c2468b82945f2cb45998b4b091a2ce2259c149096528663978553001605643aa89c5818a535a4b1c6f73115252e6048c0117ee1234602492796022c1caac94e9160522be8478f1b05e2439244ac6892dd5212e1248d78884303cc2104825a2ca108c8ac47e9809a01247db47e18b664cc4b0b46a999c209e484745c98c765a1c04092bc8a7304c41ff4447818a57cc9c7442181ee03bc70c400b801605d2207d57702dd0fbe212896286b30d648778fa90626430a1acc3591f2e0c3c7c4435986220c5485a420d94c608345364301ab1a16bcabe42af912a0d62106c57914f106f677294951ec5054679494951f51053e2638a6282631724982400b87de002c098815f29ed04c60a781bd01f2103c1f7814f0f4646d400581bd23f21404273804f01222e94098868f01f21e0c3c384770cde110c06e82b7044a52e40a841bd82ee053cbbc83ef0f4646d43c1800b0eaa1d9c28080c52bba139c27494f5198a16cc22186710ab601cc5d282692ef904c61f7814f0f4646d43c187870016083404880f923f21a3c207804f0a022e94273845708ee19bc22180dd056e089421094b9037a04c407b90631eea111c834420d87de053c3c1800b0eaa5de40bb87a3236a00143b38501018a577427384e929ea33142d984570886156c23b8671010201cc09f849b1b3e2e942f481df2cfe08320a7c3ef000a0cf4180814f016a002c1f787550f461a3c40180c50bd61acc22195c50ce20abcbbe420d9e0e018c8fa82d1041a3e2c7798b4d1dd50c06bbc814f00160fbc3d196b50d1e0e1428084e7018a200c05680b30eaa156c0398ba50d52140405684e70ab601cc5d280c50a72200c23b866f0cc61e541e080f305720894a5c83008a7302d427384eb10061d54002855b0a72020490294b90c761ab48d4955b1b3e510c304453989ce200c05680b30eaa1dc42ad8073174a14e4354c4d90d665714c218e868a732b0423b822b0a7247f48308a490419053e1f7814f302647e2314c0f32b4917ae07c80911ad651d22a0d55b13fa48320dec1bd026111d673c81871ebd0c061eb830110963c6a155c2c5145d08363de891d02163d5a0ded065240a306c3f0414f87de1e8c0058755029e06f4356820c837b18e4319824f2ed9053e1f787a3236a032400582ab08ea053c4af87550a021bac36e84e7268606f223ac3ef0f46002c3aa8785041b46d4062820c85570fbc3d1800b26d6) (ReplayFast.packedGroup 6 0x1413a838103f2338403189fd0a0213740de80410d661f34a07826105722e943c38225031906f61928bbb1a9e06f2031c381000a028c1698063064a07ca016c00b02ba00440e694b5003e1cbc00e86b301f6040c06281710eaa0014016838f0416110ca5d8479096e026c27c80a305c631da105c15d039a52d4397801f071e078c35980fb00e201fc062875503fa21c4280942918a648ec1c8803b03822a4416682c520a22a0a0fec0a305c60b841ab939117be026c2238dab006900b6005815d00220734a5a801f0e5e078c00e88f50d66040c03f80c502e2086c3aa8005070207e401689fd297e028c13f82d30b8a07f4031cb73170e2dfc5b48a5100c62e520fec15d039a52d400f81e30d6603ec08186bf03fa1e1c252940f05020c9402141fd8ee207cc19291111d4e3fd4a508e6a83e72eec0deca5917662f845e88bcb00c7161c2bc8566805b05740e694b5003e1cbc0f186b3090603ec3aa85390a021374031866f01ba150415c802c80c705740e694b50eaa1cbc29c850109ba007c0f186b3090603ec08184b90f0e503c016c02d00830b145838af515e62becaac863e805b05740e680fb0d7e0b14588832522223a9c7ce8ff52c8e38aa00ec00b02ba00440e6807f02e20d9410d81c1000a007439c80410c7653d48da838529f614046ad802d00c606f41668aa506562a52031c15d039a03ec08180e300c506f607d810301c61aa48e64063859a3384198806280770b341628a80805b1ce430585432f9a05bc3798321100a0cc41cb88f10e550076005815d0022073407d810301c601fc062817106ca086c3aa8005003a00b401d84e70aa61c643d18767070a2c9c280939107d248f429c975b037a0b345188a9715b62a7c5528a9502c627fa0dec1f30d720b3456d8ce1053a018e1928aae805b0074005815d0022073407d810300fe03140b88365043607043aa8543000a00ec27385530e321e8c1c28b270a024e441f4923d0a7232fca41802d2ee2148c3ca839100c62d640b78703059a27c456d406382de1bcc19883d90d7e5c54423402d8f46139c0628b27272248f42808719242235e4ae582b90f0e018c14d8b69050200b486390031e56427416684b0805b00b41c98397148d018e0de8063064a0b1458b8a8316264c1c58541bd837a0e740fe41bd858a2c5c54186d1162500ee00e800b02ba00440e680fb00fe0014a5a801f1b4a0e3cbb8977d0d6a0eec9ae401d8016057400881cd01f6040c071807f018a05c41b2821b0eaa150c0028275236a1e8c2a9872f1b4a5dc400e87870f0a527c01d87e919c207e40a88261057235e48e880a31a66376c22f8145037a2b0441241bd8f7624743e38e051dca338c72f415182a206f20fcd247273a11e406e94b3014506f61628b0315fa2be42468afa82a30b1451786f7164a2cd45978623164100ee005821b00220d940b8815d039a01fc071810301f60e048da87a30aa63694bb8801d0f0e527c3c283910e5e03143aa80050782098415c820f1af24744051829108f219cc19097cd00760c94031c6bf050100ee52c8be105ae1bdc2e993831166058c5e98bc90d761afc2f8401d84ea0074670803b0f06503c116835900870b14588403b80de08b41ac83cb12be054200ed1b50f4600743c185b3281e13a49dd8a18803b01bc9ab948314310046005815d0eaa0014008877f0b5e16b40f1801d24565c74bb88c9f0832088c1f281312ec65df200ec00b02ba00442d681e30b4e16bc3c1877f0f0e06a40e5817d04361d5403181f9003e1364172801d037a0d648e7803b06ba2bc491c403ba3a2014c2a1800500760aec10f826d174a04c401a81071bbe0bac08f8a490fb2513c3f28fa121ca010c88e403ba3a2150c11785cb03c2028c2f3803a837b16b42d7801f0b4e05f42a18005041632d40de420b82fa0014105835d04de0d7c91c865d05264e446a380752dd60fec73b420b8a8600140dec1bd02a2082ca2783491295082e79194951f410076005821b002206a43c3877f0f0616bc2d6815d03c6018c0fc801f05ca107c3aa80050902556c15a801d0996556c10584f907de5e6c7838cf505a21afc48e8fa4803b06a4aad82b5132600741ae826f06be39dc58f8d470cde27ea00ecb59003a132e9238a188903002c00881a90f0e1e0c2d785ad02ba078c03181f9003e0b940e584d9000a153c8e7977d196a14d415d925b0cde12042658b690726171c35f912089975e6c2654481800a007424096ff2f99171ea278aa68a9f0ad41494481932a00745af8b5316b62d741b58b1a803b2f645d98aab003a2f82172c1a9000a0e3c91a977c8527094c19a8c9e83f3002c526801080c7002c0ae80110b5a078c2d385af0f061dfc3c381cb04361d542a18005236a5d8c26c829300c605e405580b5018a07e429c8501143213ac22a803b05130a24b25406382e2018a149c1a9281d018e2d685af083e072c26c976304ea06a40ae81c10eaa00141b280c5281e07e403187e91ac6338412083cb1e52452489d8d2d08523782031c41f0d7e018c14041f993fa52fc0fc81ff014657fc1724063883e46d40028a1908f20fa41e580628503440c8888ea71f3a3fd46e38e2a805b0e6c1ca8b528023086c3be872f2ec20044bbe80050016072c2a9872f2a7e57140d3802d0e725c749158c9f04425d84a83820f0d66)) (q (ReplayFast.packedGroup 6 0x4d548eb939f0a8605e41b2815194320542427cfc721aa0c4c8864847b0fa413a412cd9d0ce11fa619e89a88fc34a8caf984b68f171ff4427857e8f0b14e428045c98c725a1c464807504960794031453596862cd42bc8b20839f0b340e743b188b22dcc5dd9051186102fe1d880be869f0d3c83c44818c72093cb2843dd8282052c7cf430188865a52090c1210a6a02cc05a8005251612042d986b300164a843aa95930602147c0bb88030f0a5f8a180c00b02424a8424085350166564c9ee80b506024a2c2d9845f0b92180c1ee8121090214d405a800b28760aaa180c48102424a2c00587112fc614d405980b5000a16cc35992a10eaa379c18081770f0b0e3c062835529610c063888481024214d4059800b1bce4a2c05a80050b664a8422f878506024c3c9ee83dd0c061cfc1c789a88f0b048424087110a6a02cc0058de7016a001495093dd096605dc1c7930f055514d68f2800502424a2c24085b300164a843aa87112fc6110c0ba81792b2613449ce853503f11cbe0798dfa8903048400592a1000a12040d583bd0be31cbc0bb4481800a0484240800b25424efc2ad817702ea056405a81b50be20c020f9c6db03e51df67e986bf1f8d1206090800b000a1204388967702f21cae05a977c8903156438885af0e56136495080c5090206ac1de872f82ea02d41c74481acee1d543c7948302e20c04240472b8166072c0ba46bbabfa0e3c35cc69304c60a42115c65530690516079822a801b43548868fc71d8e03a40a2800c861f0c5418990f4829f3ebc7c7830f1f3d04860a78177277e053c0bb814f02420072354c9bb140e15e44ef41218e22053c00594fd2cee1aa40d584d30016286409090788d531c4400594fd029e59dc2698a19225e0f248a546239d8e40440c88fc68c07477469c817f14c21afc7e945f1a8760e3a22ac4551fc63df40c9905e8bb300a406d447d9cb21afc726445588aa40140c48f6888ab060c9be414f88aa002c0a7934f253e1a449df94b508fa200cb5281748b475c8c4e6447d8016053c22a929f0d2219549df878f08fa0e442ad8159253e1a449a7800502ea0e148fc84b302de29c451e8a51115229720a7c4552c16053c9df87890ab6057c2f8454f9eaa1afc7a3414f8bb21154a5a800b2b2658ac0a785a30a9e180c2fdc2e5132d053e22a85d9296a002c2fd959302ea03142c087550b6615f40a78603a7ba12ca0a7c20d029d17ee3c797e30cc6585a2ecc00b2e8e59dc2ec845509a6002cb158a868be3002c4a345d988aa4efa2e5c2e5071e09d48088fc71c9a043ca3b45c7a2f21afc8c344759d1211d40c0817f1cd917168ee8d3903023b1a259c60309663a040c38f688afb47e4ac6828b04c212a22b3c6ed0e860bec98b4541943245e2265c24f272112ce0c0817f1ce5115622a84cb096647e4b0a817489671504265800b0afa159a0a7d17901ee053c02e907d202a3d3c16784b28acf05d406480050e22002c35987550ace0e3c94f934f0cba2734951887126865df415c85fd199115f60028711003e0e3c2b3d25d2ef9153ea3a817501f61f822a0c00b08aa16cc6b284cb0e2200146f280c50cc623643c7853586a60e3a27cceff07ae3c7a265c455099613e4388800b2e165f8c359838d070200142ac8755018a2afc0ba828b050612a41e0932f0572020c1258b8d0e8513e6388800b2e165f8c1c080050ab205c4ac9807f020603ec1e086b30e22098415c931706764804b4a80dd241a33348e844cb800a11542ac87110eaa16cc27485011bca0314051845308a21c4400586630cde134c1c683810eaa132c55f817501b6027439f8d4d05722a1a265c1712b260374afb95d90e851296a1c94a2839f073c1eb8cd688ab002c22a871108fb59dcbbe4455800a169c388800b29fa1d54bb184a508fa06ac3c5817501560a2c14180c50ce21154275813088fb1c44005967729fa15643c786550cca132c027957d08f9132e00594fd0e221e3c32f96770ab21d54240827502e2134c50c803e894b0e34bb1800503962afa246c62f01051206a6b81b488fb020c6388291049e1d0a0fcc0c503f10bfe17f939088f716f437a93b30e9e4f9a22fc44324f11126221868f08f90a76574829d1ce10fbe804818b1ec1026e224809a861747446bc83068023004406d430586160c121f3c4451b6e0f9a1f2c35b1ced0d6607d82bb0a6a19bc23d430b9a220c2a175cc7f06090b9653184c114cd0a760c58ecc845307641144293a392200a143c4432da90a0627496d7274a60da13fca7314e229ac5338a3f02dd08b632d93e0843f1954bf04063974a018a10dc68d0afa0a42105c6f7172507f613f828683f3028c23c41f3ae12200a04ec2832e1202720f1c69308f906f61e583d720b5025eb7785fb03c21bb2005c005312e002a031d87b006901061628af6803b057401640118056025ca6c400b8016057400e8011005b073407f8178803b004410d800b02ba00140e680c500fe040c07d801d0d6600b427385530b520bdc3d184b9262a25bc8da844b164e140442883fe805b0074359800b02ba00440e680fb00e201fc06281710eaa00140f194b50e5e007c016838f0082028c0fe82e305c20d5c22183f71eb901064388cac805b00b4005815d00220734a5a801f0e5e078c00e88f501f6040c071807100fe03140b8821b0eaa) (q (ReplayFast.packedGroup 6 0x1fc31d8144836f00340b8800d019202d42f081b701ae5df20dbc00d019202d42f085ab08d606dc2958e14837f0e348fc41bb859a2aea0dcc6610cd612f2050c6590cd611fa01fc55310a24a82006c175118e15543ba817d014259f40e581b903ea00340d381a12f12197c14a86bf0fd20b1467292e30a6a488c06b931a801b155446381750142072c0dc855303ea59f43ba817d001a01444da852b0106252c0a88541007e0ad46a68d390db6157c61f9789037610ea01fd77d143209d401f41bb82a234e40ff86db0abe0b34561400d8aaa231c0ba80a1039606e42a981f5000a59f40e084e702fa14140df83910376003424182f711e218cc14e400d8aaa154c2a1800d25460ec20ddc1bf02fa61ec28083dd090612d4478829d23b2176c0dd83e7871e0ee4bbe43dd8a861504006841b165618b414ec54f0e563e047e3400d82a222a43058d4d001a05bc35e97cd07a631220fad67d02fa16ac29381ab0352150430b865f01062864bfa872a837305d446380a1000a59f42a9855509ce1dd40be8753269e611c1c28501254606e40fa95cb0e3618cc2e38d390a9e3e0423a847083eb14b429c41b9918e02849a784e70a020ffc1c28753000a149409840a182ea231c2a9855509ce05f422b938503ea52ec05081b9009e069c0d080830cbe1afc2e784990c66092ca66977c837315542a988c702ea4a840fa829d000a11e44d194bb018a026c0dc8641037e14b4295813303f211dc35d83e6837307d4a5d88c72542139c9c280052906257c0dc8a212ef906e61dc82b9071e48340dc429da90652ec0be8527035606a415d865f0d7e2444bbe40a182fa01fc071863b0b8e34e423e854f0112028408587c70f861f743f894a302d60f740a5855f034a39aa0fac8c72542139c9c28175018a4a9c2d58443000a26540fa804f01a6128c24f81a12b961b6436f977d03fa1ae437241f5a542139c9c292a7000a265497785ab02061554bbe8381053a1a4c1e18641037e020c29581332d1e0f9c0fa8290932b48dc1c7869304c20a44906850692bf16b492949278b5612d429581b68a833b2c72985410532249a4a5c5ab096a14ac0df41bb8522037433284b8836b06d429381ba922312642e747cb89ce1f2a478ce531e9e3b2c7e68cc7119d231e2a9885180161e82427c69301ba11fa40ccd2315a91fb6a2181df2ca91cbe0458cd48cd303d4ad241cf8e5e073a0a2d1dd1a7205142a786692ac51fa688983cb22991cae2a78d3908fa0f74a51845d0dc303c43704295a22e453c7a982951fa11b6e937917a887730f4621843b1881197e7a3914b221a0a547e345b58b6a16e422696168c3f57b41ef88028c2f014c15a83e086ab45e47a78ecb22da3f348c280e91bd107ce062875906aa0d4c0f980a32e0618222fad5010ba917ae6a28ae48b8b015401a8ba507be14020dec1bd21e20f3c81f44d7a54618b48e444bb8146198430444998d2611e4a5d948f0521120616282cd151111de1fb80a305c20b8c1ab809b006911d62af8ce688e33f0c35f8fce83e717d40f943ef9a26585a14ec44f2cc50a0e14191f883ff07fca5f4293980615e4607427f8cea19ec56d417b82f63f8c7be8195210505ee23b817f030a3f42090d1dd1a72171435f885081232fdc1b38b7a803f02447b2801e8123007c0ac800b02421d543888a8b26a5007e0bd8121001609fc149916b08ea0a4c090800b22d61b6c36f86b32c0609fc0bd85eb0c2e52d400f8755012212643c991f905120a2c18487e88123002c09086170cbe0242149c27f001604840bd85eb0c2e52d4048801f273e107ca3a84d708ae1204238829d11e2090c07983ee84ff002c09085eb0c2e02449cf94b90c0502462f5801f02f6002c090939f296a02448b5827f052611d6238880285270a4cae1427f8bd605ec00f80912c160484005916b0dba5d0c9cf818d297247e42e39847041902462f5801f0122002c090939f0902150c923827e812317aca5a84d502f6007ca3a800b02424e7c20f85eb29720b94048854e87df12ec48888c708ea052440c83ee8bd717ac005812123ae17840bd45eb8242002c8eb817b0e2217ac30b84b3001604848eb817b0e2217ac9cf841f003e475c0a88a668c2f007c0bd85c981fe564a0a8cd312a2a5202054c3d122310276002833c81231fb476391671f8e45ec0748616803f0484005817b003e5264395400d909e003200fc0a9003e002c090949902f64e7c3aa80c5296a0544abe809123f245ac35981770c3e1b7c36e8803050656f408c85c90139054609081b701534efc00fc00b024205ec38891d70bd606dc0058121293205ec9cf91d70bc2150c00f8171000a527c054873f02a22864a5240a98242002c9a9939f23ae4fec1de87112932150c3a19317049a5a040544927859a0f8a14ec29d210123c67be9083033a3a423c9cd1b1fb51e463c987909153171c23e88a91a62117435f86bd18422dbc1e98c1e82f705d40bd93be8f271e4c36f942291531fb47e38e4d1e8e459c8bd8da31d8d21460c281811d99197e463891108ef3da40c5901682f70484005935323ae214423b88a902f511de0058121273e1c448eb935310a21d5432f86630caa11dcc0183fd2bee52bc3a148a9a906040cc01465f8cbe028c11540a58e220292054c0a902a12146002812100164d4c32a929f293e) (ReplayFast.packedGroup 6 0xafa561cc1718b12b0641d829c8a170b64285984c947318ac51c938c957f1ac4112860885d3227c37986750c320ba4300450b8c7e0c74285882b14752abec1192fe954f255c449450999965caa186d733061a1422544c68b15112a9626e84fc953b1abcb7c47458dbe1d1254ac7b1120250ba545c43f245228aa544c3fd2dd517fe2ff88c2950f44c47d3850f226d2a0e1cf89fe94e32eec530c4c11781296e189851a92af19e44ab4a4d85ae0d42524c6ef02dd291e10785708e530b643948d2e947b4c443af868515b528e69c489fc945f1bdc37a8b8e94431c4ca894a19ab3614924ffc6f72b6927ee2c18c448acf1d0c19b856683c30784679466b91b60c9495a46618cc219ac25c49f18dbe1d0a4cac16f053655ca4c5c41d239236823dbcfd7032a3db20e7c037250e1edc3ef87c52e6a561c17381ce930709040748de093032e9427e497b86620c9452d496f98aa15d24a5d3cf29dd251e9e78dd109b524d61268204924f01f426c409b84da026a397d55b0e5d244602580471d351cd633b93fc8ddb1cd437645db8bb641141e5903491f30c4454e48f1974a4f4401a48c7a58e517245dcabb126a2b7a454c6ef2d8121465f68c3302222eea1d7c3af2f4a30423fbc67d0dea624a161c2c318111fa68bf8fcd0a2245b23e5c109309d13ee36e84fa8f875ea4b0b472d8e5a1bb23b9cbcd0ee51df63898a1c8e5f367415c472b885245820f9c68503e51b9633895dd30bd1b4e11282b88d7b4ddc91c46bb85ae0d9c36946818cee1a6ca37465f8d421a14a3746538dba1d02322c7f70e5d185e13180348c0713a42da85728bf7090c94345db87920f44b8345cf91f21d7a2e5c00515bd171e3d8856c8afb0e7c5d8454f800a302a145c28b181d15062d686530f291496608808f811e2f8a290cc8d180e04445ec44f987424654bd344bb9936302c0888bdc896f5e5c60144b18dfa0e6416b981f23310a4e1498bec893305f425984a10b6d11f66058399193511d67de8fd30bda3e3a239d16f231217b486e446b872e174c422987688bf0cac5d94421a53659c21a9c04f00aa12d2172cbdf09710a761ca97d0850718ac4fe421b911e31d20f9c67d15b501e6340807883c7612494f41b7ac9e521c50641978886078a0bdc699178505162128d94824304840a28193032e39ca0a2ce8103363da2090ceb71f5e064480240f9811611d204bc3db0846103201fd1ff070e4832006c00d118e154c60a97e6801b003401f8159026a05142a9803f0a4e056404b800d118e3dbc090817b02e214b4002949d036e4bbc25a958d01f247e4141969f1a9a0e04a0c41b78bf606dca6a417b8aa600fc2938159000a05147b78521118e00340ba96152b2601fc4b7863b273e4d3c28081350a5a00bc08a94d509761d64330822717f60e3a0a2c8c7012e00fc29386db0b8e154c7b78521001a15cc69c855f028a585425a81511875051669c855f08fa29b2090c553007e056404b8f6f118e0034950814502e204840bd9475000a02d405985f129f63534319977d03e60ad20bdc45f09f104862939417118e003405980ad0242570c06d414582b214b44d1898a812f025c0648144812f154c463803f0a4e3dbc04b800d29e200140a2846b016a178423985f114725df20a2c00d29e205d204bd2a109a6126426d403f8aa6231c006803f0b9e05140b8961502ba564c273800500fe01c4071957902f60a744b7863b0e361404a4785db05ca188c1a984170d5e497c17b8d9b096e025c10d851d089e018c171838e86a705bc166842119ad0b96172820d0a9d0b962ae91ab2d4e172c17283530cbd05ee2a9800d028a0014ac9957900fe0574b0a8171007e231c9a78616828b173c01f8553118e00340a285410aaa0014a4e81750a4a12cc0bd80f928ea47e46a6857d04ea0a146928d4b1b5a365c2588d808a4b14942a7cfcd1f023d3a292c20d235617ea210c3312f9905162e7803f0aa6231c9a781450c7618cc125871b253e19543e58608828b231c0068555084206fc6b28603028a0482210c42109ce47749a7838b070a1d4c3be854f0a02588c36d85250a71173e01f8553118e00342e781712c2a0574ac9800500fe55e4a7d86178c760a762e3829d0e56188a2e7c553118e00342a0855502ea02d405980ad29f613e406d84b31009150601f8553118e1df42aa86031f02153a0e7c275071d00fe2a988c7001a53c401f80c909b601fc07e8005243e073a01fc03f02ea11ac05a85e108e65df451c80050be113e631d86330496497a24cd29f01fa57c223ed1dd1a72180c0c285270db511de073898088eb03d432244718d362b1a11ec3a90479118e0758cd28877011c4bd441b8846260a119c233291504be0a0812e87cf13acc3d43dd8c6207fa114c24704510f4e2d388ba828f19e42314003828e000a1d8c5ab231d0e363ac8c76852b312c2608c3283eb395c13c90b0836f35bc6a581851be906d68198f8f030e3a72090c5c70db634e4090961c828b16040da409d8aa60cf2006c553013a00340b88144836b153c36d8f810a4e1df20a2c8c70aa615540a2817d128e13e40d68f811efa0f5c7cf4145918e06dc2a9800d0a86249c0da81f5028a265c305800507ce1af405a838114325f34190816f2ebe0f4c145c08f17c107d60db855309ce231c00692a1269e4a7c280828b2d4a)))) (q (q (ReplayFast.packedGroup 6 0x17765ee83931815166e74e83131ce5158618d871f0a2d15265fd92d08667278c19983d888cf1c74672871508ce329c284cbfb0bba4d9cba244678e3a33943ab87550e2a1414bcc8df10a92220c3ed85dd1a3a1d1c0a6965b26cd0fae5fd813c850716445924167ac420e442d485050d66120c3b8867702fa5e0c58e8b1105b258141b588ff11fa23dc431882d111a470428492ff0696059c0b2825d05064a0c36780051a7a2bfc091942c85072a3421e896512c215842cd88a111461ea43e48b6d0e96119c1f583e916764f1c1418aff27de2cf2186cb2f25225dcc26f858114962c441868d010e2254fc58e863f0dee001457f430d962253f49cf816f061a2cf21e3c3c7233920768e08163072e332c40e46c5a382464c1b585893061096e1b5825b118a1b1436489e91581295ea9f83bd0dbe0e141ae4851800a2a822d0c6f53115023e047831189ce339427e428b8ea2489a047c5ad011e21442d685a10b560a2c0be86fd14ae0c445bc872587320e82188ca570a0a1604088871d068e2c5c5e88311087e1c9252bc71d31211c96916890b113e243443486a70dfa0cc42a088db0e4924de33c972890a316b41a38525022216ac5e0811109ce16842d68581068e48b45f08bd1248621449c297e90a410a2e2d683470dde0a2c379871d0b5a0d1c58b86f1068e27ac29048e1acea3bc456d4725967231b439248db81ce03d4249463d85ae0d9c1cc869b064a236c67e8b19108661921dac8e115b507be5dd91b5184630b41da89ef03de137c166893718d62ae20f7cc230e0e30b40f79241121618f43bbc00516e518f616a874d0c02357a1dacbed076a07bc61187070c7a2a94adf96b70cb62a6452b877695332af4484883715312a961da81ef18461c1c61385850eee242441b95bf157a2a6697f8bbc94af160494e463d97da00141dac3b516ea0b348da8a98876b07bc8da8c2d18461c1c9208909106e542455d43a188da150c16b83670de62a94bd141ef873e0e641d083a3175a0e1452b8af11619049e1da87090dee0b541ba83251962467c988875f0c7a48fc58c890b121e049c411882d0f6651ac17a90ff236e08ec0e881ef291a5ae2658c3b50e1223f447b8903105a464c3d9942d2836062c8db4cad877a5fb41c2967281334ec404c80e0994f1c5460a4ca385ae1bdc1b7943f2ccd185ebb596210839099e13386168fa703ac24387d299131444287910091bb16f437c88dc98ef2f7cc1d803498530e74195837505aa0bd4614812725c931b621a92c2920b0dac482457d873215f262cd6e7176130a6381942a95af1c546148c1e818f031c56b48658b06219204cc0990ce1224644887112a15314e2c68a698b1229a2062c0c52ec9209606288248a5303142944afb818a2bea2f7c0c50bdd159e06285668ddb0314376472d818a1cb2144c0c505111fb606287ec8f2703143c941fd818a07f23fac0c50fe910160628404988f03146c34c43818a3312496c0c51259249606289248a67031429949b9818a26e2254c0c5095130fe06291f0987b031493f4c35818a534a610c0c52d31307e06293b898370314aee4c17818a57ea297c0c50a5d3056062937897f70314a6a4bcd818a510a5e1c0c52819028e06280a29743031474348d9818a23621b1c0c506c519c6062867096df0dac5b74985886608e44c242e58d660b925cdc13d027600a403e80da8bb32fac2ec936697330ed4aa54b4b8daa2d2a308ca3b0c2250125a6c39d14752a2e2c685648ebb2a2c5a6430d8dde601447e889f0e961a64309830d0eb92d3637f8b4c96df01ec677419f873a067a5a6c6992fd52bce195816e948f031416d955127991ede3db818503163d6a49ec44d23760b8449e454186ce2bca275c7190a8112c627593d088db0d9c2584095812a11b2369c6b10da528b63588a468acb15e492192810d8610f43678a2d0ac90cbe381832e91bb1c3c46e4b4b8e165ba25a3c07109a92acea278ab328c92c9e127863492531adc49446e580e2136a144c2890dc929069df94ea85570aac5204311943205ba0a7c14f06222c9a52ac2411db9293e10f828d045a48cc104497b92f6293c1958a5483132d1c0c981891fa92d1e7b581831eb1291608191e2861f43241878fae8a3b14749ea4a43801a007a519ca35148a28cc0888a4296731bf4a8e87268ba3174464345ddab5217744b8421584720852594c0e91bf92c9e18a90ba88db11b4b884b13853e2c4a591d81b07852c6e244945c80070124001451d818a1472294c5292611123624696f88aaf155c0414b19873e1c2496693c2962f05bc5cb8b5902222da2589c2a51d312a8e1cc979e807700ec5514b0bab5248444b84b059a7a1e8a580cba102dd2bf603f8cf895f70554a6b4825aa36093c345882495f3169ca4c8cfb0f452bde2d78af59066580a579c6fd06620b5c1cc951f25692ba63058ae8864f1bcc1934aed87fa46a414282868beb19d42fa4ad185822b42498c70f12612ba69238800958f160494846a38d46101c43488b7092a311c2b842bf8b061d3c35182be95174db4b9946d384d21b4a400c801194d0886389862f04425782523c2230c5e5be2285c3930a15241609b8b0e8e471bbc39145ef82ae535a237c6990c265ce42f7820f080211ba285c6ef0a150afe20385bf09be49b44828a8b112602e412a88b7148e) (ReplayFast.packedGroup 6 0x53fc0b7404380862f740b385af2eee1c4438b86fb077e1acc52b8bb302de2f6c3a891b508de19ec555404382ce010c58a82c1236a2ab20b3c5af0c42044c64c859b0226302c089859b051234245ee8c752d8e0dac90d929b1206059c465942f190e30b424c8ade82cf5b1c2bc8c2d0d661d542218167190d0a260898b3e82cf1a2c1fe91a9051211fa089c5af0d661d542d186bb06d60c3416287670c22475c2e68c6516222cec59a81670dea1b5c0898b2f09922a32308c6110b5e1c92308c7670b461aec162817d0c211d9e2d78621a9320efc419430d8b5e0c341df80d71a6e01bc92d97ae861b0b142d186bb06d618842d786b30eaa31942e3816796422cd429a8167123648741864621858a1aec2d1817d15ee0e44308cb1102de0b641b586770dde142c18e93831056239cb5586210c211c961c88af48b8f110c00284990b8d1aee2d787250d761c44bb08b428d771c942d787a329322d0a199c6bb108a239c1ec8333064e0b3c16885452c791c9614c82c516851a6637986f1000a2e72309cc7f05910a1e05a82868b9b013c02a835326961b922e3d247104a46a22d1c0050b36303c2cd85af0b8e168cc338c088b47166c5d985c70b4605ba2e3c5af0e225d841628b1c8b47184c5b49737305d11be06b846f04aa0aea237c5bf0d32184c23788b3116a0cfc46a84372441166e1de8af68aeb5c14a1945498d3a10e4260849288cf119c69e451db11a623a278d88d175513262d58693088613c43388b050266099a24cc0b507fa0a1a236d7730af22a5220ac83b121a517a204c43f06d6058c40e839711ee241cc45883d0d8e171a1f2d6b52cea0ffa0f1c1e300164f5217fc6f306e64eda0dfd0550f0e41e2011d3d505fe154c20a82ff004616dc1f285530a461024006838b02de149c2a181bf0d1e1a443b385a30932294c53e846d14bd106e22c8c2c881358543d092a1253e59f44e643e580c60bfe9ea82ff0aaa00b6016817687b703fc0e642ff8e3206fc27382ff0f0e4f541c5934f25421d4c3c240998132101406d42ff8e3228dc3cb8767037e008cb5b833d05fe2f7457983a11fde029c605816318e90e861ce839314bd0bfe52193d4837f06fc1c297c1236506fe1c2806393a65eca011c4e70ea646ac945949f0aea167c22980230a3a0ab4af981bf05c60b8403141bf9aca139c2ba84510ea6114c8d5928b293e167c01184fd0f86147463f98970a4e198c4e9866f236a0f140df81712c2a596415d82ff2f260e842078fef1f26064474f43a1878a25ec5198e2704f242320dfc3c502ea06fc1adc2af014d008e5a38022869b035c2d583b90ffe0d6c1f284130dcd0bc637e872484fb3e8c0bf904a84f74f2ca2582158e322fea103c5490a5a4f72101c6fd0741066e2a9801e82cb167c00f40a7840629e40cd8a5d14ea0014528836f05ae029c33b902b11fe23f447b8869114a208c8c991c1040e29b410a834d02ca296419290510c520bd210ac19b14ba0e4c52c40ad81aa026e056809a840f066c52e84e9251615d4a4f8a63089a1604533983112aa5ca453d84010c16167cbb88a6b080e29ca0cdc19b14f2080e8da820283371d6c101919d033629d2101c80514e9066e53c80a7000a29441c88375033629ec1dd82c51495066eada8a58814f1bdc0028a50813f066c59440199cc6006402884b300323a44079809e80330064758859b1d52015476080531d3a0144739807102e2398c7008ecb1d0205042648ecf23a605f40d58a9900a239cca4a8e62813f014473981430072166c75480551d82014c74e80511ce601cc03a833b06860b9c509886d0fbe144410a8ec90e7e3b4200cc09f06d6006405396d1134d029e04f8377003224cc9af826b066a253204fc01930b2027c13a80a713664d7c1358a90814f0da404fc3d51d22027c73180511ce600641738a130fbe214c3ec885730b2015476080531d3a009c43389511d2e080c05a83ff1d760f6c20d40199cc6166c75480531d3a014473980730032219c65d8e968033027c73183650b363aa40398071004a01d413a893500323a5c96d82f106ee261a04fce010b363aa40298e9d00a239cc0398e6304fa3a5c04f8cbb00a239cc0298e9d1cc609f474b8025004e01d41738a130fbe1f2413d820707fe09d422b80ef014d09ee73180511ce60b9c50987df00a63a7413e8e9702820154760805d0bbe3b4411c842919bd027e70083d51d221024173827b013d10260288e7300a63a7413e8e970b9a3dc204fcebb00a239cc7008a130fb21f7c42b87c9013e0f6e02a8ec107b6108c0288e73028204242cd8ea900a63a7403994c508ae57d424184092b9a27a4768427d84fa219a2e6cebb00a239cc0a0810900aa3b042e68ab79cfe046a552c4252c792a6618a8eb68b37014c028859b132527460d589d093d314142888ec90e7e156a3dcc43102a61ee24f1c0f52c1117dea68945c895717dc255841e918f055cb0944c981121ba223bc0e7118e11da07cc14901f1117622e84c92eae046a4eec49b2711257607b8b1a88373b2c75d841b1d8d027e55b895d156e027a022c0451d4a44242439100808b011475084851d450116244804492cb32247cc496193ba39ba462c2e326c12286132838124e50046008935c91072d7c5ad8b61194a2d72153c2a72abe1d1a38fc6b50f1d04ae08783150255)) (q (ReplayFast.packedGroup 6 0xa8e00c8be4850b006464e4273803231aa138c01904e1097e00c84f6843b0064ae441d58032524a0dbc01918e106d600c8c54830f006458f408d803215da041c019189901d600c8bf480e700645f8407180320d8a02ac01917bd014e00c844480a300645d24035803200d2027c0190105009e00c925f283e105c15882250e7214dc27986e6804b19d4bac401987620062010c0230b6900665038019004e25fc4c986f706ea0e7cada89f8803300840128051003201c426c86b7009d014600c86e5070e49ca012c021265e023401389a713261c2416c896728e20dac0124021811a009c3b8866500420e1c1308aa307860094028898f06d61e7c8914051804e1c2404682550cca008413080250ee20f0c551805100a6269c1b582d92a5251c4350896c80a7015402993f880a301cc029805100ea1e741a1830e804b2a8c02a8053136625d44ce811105b21c249348a2728e2242c416802527f20ed2012c3d11a5d00860468027004200941398187136625444ce811106d25fe451386a10565061e0468027030e269c4a0865f13e5061e0108025011a09cc332838305ee112a046d35f04d6259c16d936105822502027c335129a0b044b940279416009c00c807300e2013c02884d90b9a1e1c2d784d1039a0abc48a82c51245009e505922b0eaa00640388075004e061c35992ef09b64a8450d8a1f13b2007c2e3808d1421061e03884d90031009e00c8071004e4bbc26c4027803201c401384d882871c443a04027939e48ac4f9875500aa013c03a86b30eca277c01392df13f2171c00f89ed011b18d43068474804f273c013801f13f1009e02a80510fd100660da8a0b00aa013c0c3808d0602271c0468027036a27e40a1854d016a013c02a81870602115c162801902a20a8c2db817d036d02360c383e50286009c4fc805500a6013c15a892923c2606c1c886550ed61aa4046867706a61c1493286c7138e46f44ef408d804e0f940c38053009e606c32a876b00aa24a44e1808d1395061e1f089f882874a2c4dd89f9058a0154027808d138e1134b4a8966811b115c1f28275004e27e433c82c5009e0064039805500a601d40a884c9069e10e426085811bd6459c04697290286182c2f6896d0c0e256c389831306b5023634d874d11a6234419f9193011a0754b7397b5252e08741cc881304bd050e0138055009e05442c089f909820d3c264845707ca09d433c82c50032014c16882b507222744bda818726f624341f1814307aa2294151912f2e520a1430a90aa87cb009c4fc82c5009e0064038805500a6008405b8335059a24a415a893902a20a8c4e8818707c50d4e02a804f137a27842b292590b0212d44e442b385ee286a151c055009e195c72641b5804e06d41a9807300e2013c028817d039a12ca0dac027056606d402a804f0032061c0a889d107c906d601381b505660154027801907ca015402781512456142450b89ad124616b41df82a313a9142605382c5077e259a23ac05500a601448b890d90a2211d2151c973106226620dac1b50546259c91589f3036a264c159805327c906d64c9922b077a0eec2848a1712e6084c491807300e2014c0278051036914261dd83e085670acc284839b1331142628483910546467419a42b3872214244b382a385660a8c61e45098a12259c1ca89a686a7271c05385af06a514261c884d180a6013c15a44c9809e006402a80512ade3ef21f2d14b090e45021daca1b12ea084c4ce41b5839a06d21a7c04f0032015402990cf090e43520c3c04f00aa4dec00c8051069e061c2438fbc86b70d0c88684872209009e1da875b0f3e009c0398071009e01443c383e50b4e07341ad444b82de273c4d3850b13250f96013878707ca01cc03881cd009e01441ad43e5804e0ed42d68993245627cc4ef89cf09be1d2c4fc800512fe40ac37b82d52e3d0ed650383b193f246d42a64027809e015425a89c7004e0ec402a804f00a2277c50489cf1a12029c2c889610252264a1d8c02700aa01441d88583076a273a1d8c027245601544f992f9139e101c1d89163137613044fc43b58e32572a1d8d22b13e6013c02a805112c210fc2038ebf0762553444988b711f6182c1da924713d90ed691589f32ef627e21d8d22b13e606440538641077a0efc4c989a71062259a013c0270f3d0bde3898bee804f009c17b83b112fd009e8da8025004e0e2c4f583e510e251b21d8c99305ce01cc02a804f00ea0c9419d804485ef013c02a84b5138d0856a9b9367042a0f1211bc6ed2c0106e62cf93a50e321d5c2a988d90a1234f20c6d3a109d2002c27e418b8b2a162c64140cfa75e08dc0c5817f1fe5006ea0f925f04961c6c3578b3709ce0bdc0ac8083003612d4b6e80cf1161006e27382f702b2507c38d86af166e497c125808309a2006ca7181b90896113c10382c917f6184c01a82e1076101be237806f02ce1a3c2d7818d29fe0ed41b2816f0086413456f8c0b0bba2e4497f930710723204643446f94ae059a1dac06f2d6a059a037d7ab0b5e0efc06b806f30a65f92186cad1166106360c68289aebe5eaa0c6c18d2ed60efcbd5418d85121accbd583bf1ad2035c2d7818c85130a2438c801f29350a2616685af2b8a0e440b397770d6614fc144875500861a3c221867104aa41341628a851502341c41c85c7113e0ed2144c5af02ce) (q (ReplayFast.packedGroup 6 0x36d2040c0011b7236f4218880b114e003c6868cbd0102141456498112a6e3664120824503e237246e28d730e5a523a040cdbd1a1a56c46a0400f801e370c0d281b10102354a007c0011b72003c6de843102fa03dc0308cbd028a36d41ef80f9034606846d78ced054a122423187d10fae221443984cd0d7e152c6e28505083a17e457d40f99a8200046dc8d53010206b467680f91a1905160008db9001e36f421880610b820d02007cd411a1a042c0078d5302fa00043348db8801f05f40008db90b8617042df81a3034a06846a08daf1b8633b40a282a5008e022c6da8463135e1f3c08382ef0f4d000665e80011b7a071c6a98c9504623504103817d034606846d78ced054a03a404580c10fa22024409800f1b0a09241238d99098635ca0e3c0011b7a32f41038d0d01e601840be81c70ffa1f6c09dd5df1a8100062648d5300020bdc0ab813a85ef013c080817285df00e468642a187be59eca5e962f0bfa077c99b8670801f170c2df82a0800313246a9800f00023714128813a8543085c14f82a11b5e06b46764001846210d40008d85049204ee1eb8d98800305f40798061000233b40d68081879e36ba000c04b0b8616fc15082170f82204c3d587d100020302007c231010201fc2648d530b86170409a813b1a8200a408385051a1a0bbc01c8d9905ee2e346e28d85086a012c268800f19da136604587a4899301842e185c102aa325408182311a821324a2593cb0a0a00a40838d0d00720bbc6cc82f7171a37146c284350096134467680e9011646ba268c5c312ee27d46da42ef9a1a00a42df85bd09a237141278d4d1ae636141778d5905320a8406c8cec89a334346a08245117e1f6ca3d44c99a8208c40aa85c30b7e068c0d08daf19da03a415286370fa2204c42d82171b0a09246a68d99048a3712261c1f11a1912ce030854a881b170c2e081390276041c0be87a525d507c62e185bd05de07c21f9c5c10b7a33a2122c5bf0b7a1c8412284350c4d0a5e2e085bd07e1047e2958db5009a018408f84292c81047e2e085bf0a0a14ac6da8429081901ae2e085bd07e625ac22b967d1b7101860308d5302923432030c0611b32052c6864069891617da030cd411a1a0504694814d1b7a042c030805b197a170c2e0806905ce081c0d08ced01161e943ec811e80d3350468681411a5205346de810b00c2016c03485c30b82132466780ff00d622f43e087a5011633b40d084b309863612035d49d1b8a01ac03485bf0b7a0a5a264cd411a1a05346de949d1b8a042c030805b00d601a42e185c10b7e16f404487a7117e0a5e14b86268987170c2df82170532036401492d0896703ec5b1448f8a664c82246c2c5188911d634d869d18b502fe05f81290b22101c5a5446da53e4d3c3488ada88d31bcc1cc833111e5117e1cc825906d21a1a226c6b3187d112e28e84f0865f0434085856a802f005cac743278b0e618a0c7c18f1d590c1e1f593dd29350b7627682e305910afe2c680a680230044149cc0f04bf302c8da82cd156100463aa82bf17f25d7c38c80a704be2ecc14986ef09ce00446018a7711fa20b444f94050a8614ec0918c1505a62d32149c2bf06222fe212fc2bf17f25d7c05387190eb6115c2c085a90b3e2fcc601829309ce097c6728c0b05ba1bdc18342dda68a23fc43186cd07d213fa12fc6830dde4d14aa088fd0d9e227c12f845f0e4d097e377934511ee22342b488fd113e20b447f88690d06550436a86cf17f2139c4d089a5176610e4195839d2d56097c18c832f0986261215fc75b057e05bc0088c0305ba4c9c2c1816717e50afe15f80a718160c9c0088c02864f1d6c23680052f390afe60587110d061d6c35a8457077e33ec0b3976118060a4c5f98581057e28ac5538c08860f00145b442dd8dde2b9c0534281a7ba2b2427e425fa80a2d342a18123032214f4200848e8023115c12f828105ba303c2cf801107162d02008c59f00221dfc3aa84e9059223d468483eb1aa20cf427484fd1482007ca5a8a5f17ba2bcc06d975c8023167c47a84e91a121ad43aa934f09fa14046d294b7296a14e4b4397710f12004216ec4e90eaa115c38882dd0f2e61649a7878529d50b7612f8c0e85031ad414093530f2e303a140d29d0cb623d42748c0f0ed25adc27e818d312e134c69d8bdd19222bcc884425f9a121d54225832729d6081c053816f1766097c2cf8bf90ab604a40af8bb308be0e745698f9e84bf13a4a75929d04be0a0415982dd03f61c64b158306864f0c9c68480a6864f112c226875b02de2da43778bb32f3a466c47e8823105a227c193982f086a30a2226c44b02de2da41e88bb288971a0c3ad88f51a1206e45fc80a70a9e5e745b486f70ebe23f44169433176511163779535233d07be0f78c3286a72c245c9408386a6020a0dac3bb03690fbe07e879280eb0b6c03a935e840318c410085e487cb174c41543e18f2e1db21e8c37528664c348cd437b86f62b821c4c6ef0712101c459875d0f5e0f44c4543b58f2e250a1a6c3652cc9006e20b801a803300641a642678032099a1d8c01918ed0e0e00c8ad685cb0064172436380321aaa1adc01909190d4e00c8556869f00644c0433f803225ba19cc01911e10cd600c8338860300641f742eb80320baa17bc01908d102be00c80ae856b00644b442b38032340a157c019193d) (ReplayFast.packedGroup 6 0x4a1c3ef8ffd29463c9a07cc09701db039c0d28dcd0a65039e82780ed01ce3c9c99c8ffd0216158cad240ed9ffa3c9c29391310a6244ac21385052b61039e07a80ed01ce44bc718956b1d61036e2188081291244ba05bc1851ff9025e12090ea8113013402e95a3225502160be81a722463ff418a812b102a2642040c427085a44ac1ef912680d71b84a51406182be0cd42ad40478d160ff4aaa9247088611fc94681010c72013c2ac8502807b14b460a400f848603cc48e40019a1a00f46de8047010201ac6a98001199e047c6a04001807a36f4686800f010201ac6a981030112011c0008d2902120bbc02480610b8617042df8497002e1f64042808710ae33b44bb809701b502260be8081800234a46868109007a36f402387d50fce00046948b491a1900f601e808119da26ac007403d801e0204676803d1b6a02dc66780011a52343408482ef0092170c2e085bf090612846e18513082221643d380891a81020601e8db5016e333c0008d291a1a0424177800f0092170c2e085bf01ca021c3d687a7102e21640408483022a104407c840b00d604a46e2806d1aa608640ae81031a9a3612040c5c10b8600046948d0d02120bbc02480b7199e021c3d387e70f9e1e9401e8db500c2043c09d88cf2b2a28342018299087608c41088d85044e00ac040413b801e000469482ef1a1a042405b8ccf009217042e180870f521f1c0358d5303ee57d2087c0011a52343408482ef009202dc667808701ca003c08a806b028900f605b8ccf000234a4686810905de003c01e8db30092170c2e083df2bde370c08784190a0a04ec6768087033a4ae209dc16d007a36cc1ef80b7199e003caf78dc3021e106428280011a5203f426a8457027606546a0416d816e333c007803d1b660f7caf78dc3021e03b40a2d2a71aa504ee68680011a52233c3f387c52c4a3502087c0011a52343408482ef001e0124241849f19da0394043819d022903e62e085bf0852102a05bc00f007a147c6d940478a0a003c01e8db3000234a428785111b8627746da400f85de003c6a98db9000234a46a0810f02fe011c676808b01f1011e0078d53000234a46a0817f1b7203d401e8db300c2191c327813b010a02dc3f98dbf2c362aa4ad985050ff6203c0238db52b464e246e184830abe1664a94816c808f36e40078d5300c203d40238dbd000234a40248081154904ee0008d29021e01242e185c10f4e02de3fe800f1aa60004694817f1b720184554400f800234a402480610b8617046a0810f001e333c01b80890f4a1f64a518d0c801f343401e8db3008e36f46df81d501fe00046948d41021e012403085c30b8200e408d80170fb21f8c042808b108233b408f8505001e370c289857b1b6a115c95180b709ae07fa007c00f2c29047e0008d29009201842e1810f0072170400b808b19da046c3ec8857010a16fc7bc95a702fa370cbec9643012f120c2088db4808f36e40238d411a1a10c4ad84047812e0004694804719da06446a040979b72025c6864047800234a428780471b8503e6075803d1b660004694804900c2170c2e087a7022a1f9c2418487025a36d42829388812f00f46d980011a52012401c8109012e370c07c85050a22011c6da8ced271203ac24181150116350208ac5c30b82325a07cc0011a5210c446787ef111612ca04bc0011a520424218850f0bc5011e01e8db3000234a428285112b4636d201ec0471b7a16f42e0803d19d1011e01e85c10b7a0fc404b8db901f2354c0ae8103009e08c4686842f0846011c6e28db510220d8c8ec88071b3207c46b940f980d634340008d2901f236640af8f810e7a372207ccd0d007a000469485c10b7a0fc44c494951ef210bc6da83130a0a37149008d84812f00f42e085bd12d5020665e8241046a090c11d8d991b0a37146b9949d03b2330417e8051059101ae0008d2902fe3502023c0011a5216fc216842b085e108c6de8db91b8a36d40ae81031a9a0d8c8ec8d851b3208cc6b9403d90aa1f8c0008d29092e3432007c0011a5201242e185c103523504676810f09b10006686800f1a8200046d9803d0b8617040858081034233b4023808b0f4a21340354081801e350408580011b6601842df944b0a0a020442c80971b6a14ac6de94a907e5020600780011b66206c035400f9a8200046d9800f1b7a10b46a98d0d052e51f4aef400f801e354c0008db3007a01840ac80811a8203e46e181af19da011c073808b081903e60ac80811a82354c6868139020e00c4007817d000236cc03080f91b6a4694241847719da06b406b8daf19ee185cbc940f980c216f455b4081800236cc2e085bf0b7a14142958db50846571a007cd53001e36f44e08d411b860614053400f9a1a00046d9842d052e21543f1813a8003003c0008db90b7e16f4040815528964f2c08a80f9114e202c08f8dc5048610cc35f8624823f00a401780311a1a32f408f8d9905d609040f896931ae503e6007808127960454014802f0062512c0aa8d411a1a32f43ef80f91b8a047c6cc82eb2d2656ec6b9411f89e61bb411b9521182e1c6cb1840f9910e003c040944b0a0a343401c80011b7203dc03082430866047c2a58dbc810335040078d0d197a354c04087df0c1e0f5c1738d991b924d9c4dc833c8103003c0008db90b82217404093dd138214142958dc32c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4132944d29925b441b082e302160ef40d1810f236a02ac07f8109020e1e7c0ae86eb0dbe27c42e284ce81ff5324132836105c602a4055810b236a51341de83b9034e02d40d1827101fe4084b40879f09b612e42e2835502a2123429a410f84ca49dc1b0410b84ca0d84085815d24ed042e1ed80a88213056c65d4107849e0752054c0a9020e03e48da879f04ca0a34b68855929920d8465d8a4f049e27c2083c2652a5e0a3408480a901f209948da879f0e8a0d82082c579076d02a613281072a5e0a3410f810b279a4834a98863301f246d4082879b01520052082c28d2a5e087c08593cd241a54c407c91b510020414078c37501e1042e132952f051a0426af38360820f1b7c1b0410586a62c0207cc21f04ca0a34a9780f906c20ef416d94b32cb205ca07cd7b7277903d62de86f905aa30ba078c799002903b61fe868b24f2178423f40ebaab6038a073c443248e46a457688250d5e011a072c38f15660052071c4190c11036e026804b219d030e2c584088183120418640b78246259204fc759148d022e1d48cfc80cf1c2403340898de246fa042c75b2f3902063aa827a80db1d6416e401ba83e497c125841700361abc25e82b1044e1c6c912807d2b5901ae44e82e880d300cc3f6406787521ca202ec157124901262ac804e8063053c187401580620054079904e802b003c89880151f4e012454385112256019c758964300b9019e0079131002a3e9c024851122562a1c01880eb148a44ba02ec03101de38c2018c0310093003c89880151f4e3c9c08481411b9a4b9408d8f79086210b421a842701021f640be912f224e44e489594bd0fca59ec09782a121820c54189912321d60fbc1b188468063003c89880151f4e3c9c08481410092141454385112256046c3ef805d2b9e5684018912e80bb00547d38f270212050408d87e31116003c898851122562a1c282806d0aa201748278067292a00547d38d8b1d6206447fe40678e3a08c419693d321d5017600a8fa71e4e042404495a4801f003c89b80151f4e3ff40ca80a7002a3e9c00791371ffa065402e912f1e4e04240a08067209e057408d8f790fb21f7c28292c50fca156c03490eb11f2448c0d3895d1d61019e0be89e2801f017489780151f4e3c9c0848ffd001e413c07a817f2b49003e7fe800f00ba44bc0358ffd002a3e9c79381090282046ca4a87d9258a1fc405381a903563ac4891808b00ce0e940b4406b802a3e9c7938109028201240be819103263ac4891958d1be6288c71884ad21d603c4895824130c1019e075959e801f0a6479380151f4e01ac0368067010a413c7fe817f292a0ca4875873f001e44e204bc1052bbd021604280151f4e3c9c08481412c523ac405b817d1ffa0fb4acf406780d6021402e912f002a3e9c7938141013e057495e912b2c523ac424380b702fa019c7fe8097057902de79380151f4e564c07f82c719b238c204fc06b209e3c9c00a8fa701123de4a4a8505012f0ca4b1590ea811300547d3817f1ff901ae042805d225e00547d38f2702120504024806b0f7a1094215912b224e148cad193bf108e5694827408580ba44bc07a8089209d01ae035808900ba00547d38f270212050402480850f79022602e912f01c603acac981a91d6102162a9815d225e1094219842b225644e489384ab271247246c5873f0c5e33342fe82b9043a52ec3f0406b8e3a01748978f27002a3e9c024904f01ea1f2cb0484250856211c672912b2b46449a034c0151f4e3c9c0a0803900921cfc89c80f7086617ea033c0151f4e3c9c08481410a0a148c096912b0fd610943e9405d82ee53c40ae91351ffa00547d38f27028205f47c080672246069c0d58eb1226e022c2af86e9307244ac282805c80cf040c0ae80151f4e3c9c0a08067171a0cd465d90c12132027c0428eb080cf0f2c875405d82ba4efc081804f0c3e36944c5849d04420d6c5168cf28063277489340159e4e0054827803102fa3ff408586291e4d00c600a904f006244dc05b80a6806f2f4460183a918f5005600a8ffd006244dc0538199156a3ac200acffd002a00c489b81a11d623c9c0859131029a022c0be811b0fb21fc402e4015806e019c00a813329e100560338c951ffa00dc295850502aa00c489b81350342068c758912300d63c9c758808b02fa44ac15280e9018200543e884290fba44e41b1824f21d656ec84c401580723ac40458231009a030c03487d1002a1eec0a590eb04a2092489c8b130ef64302033cffd006e14ac8958505006244dc8978425090a019c0be81a11d621f4c45185972269019e6e68206806f055409c93dd1ffa019c7188f271b9a05f40d08eb101ca01aca2e87d1006e43acb15873715f501ae01891370906122c8d2912a80cf045c7fe8155006244dc2e481a319ee448c89a85730abe15f42ad93fb18f501760b5855f226900de3ee81070296046a018c0e7034a270407381a501da43ac0188ffd1e4e042c793805900ce260c07b8eb1225e08fc25097d8806344c40188e311ffa3c9c08580ed21d6054c01b912b009a109c12087bc806f3ff408580e701fe03b4875815302aa590c06d805d0f7a08c4595403181da43ac89881531ffa039c0aa81a5006e44ac29880db2cbe00c40838f27291244bc035845b224e022404b87bc806f03b4875913102a6109c01b804d01f2) (ReplayFast.packedGroup 6 0x5b637c88268217453c1e790828027176c1eb8012812b16ac1d8406996ca01145ff402184e605b43b8874d012a00848da877525161f0ca4f961703de0d941c58581086e01a4bff818907321054a39810b04b25c4a085cadf15422b3c5558ac511761c1c94c810b15b906268da827315620b34605416d812a34248da8ae502d70b3464d410b8cc61c4c3be8957041e20bc97e40ff816e00ea04ad28b236a042c04a8cb31721025604a8273236a008407f8adf185a326c605845f188903fe8da809501fe05661668ae481ff0b3413991b5014e2ac431e8aaa812b042c07f809502de01145c8409581fe09cc0858095029f05bc0228b68812b0b3407f91b502160252088d1770f0e451204ac16f012a2a8207fc273236a042c07f87972fa6044409cc01f29d504be5f68ab105820512088cc0b0f2e4d3c56f8b91021b1c443cb8079190d042e085838b2f61042e08598910042042c4e985b88217042c3cb98588217041c4f5838b236a59649e98304820f0e2c0bb40ff84e60ebc1c880ff0f2e1c4451b40ff8f860e2c0538273072e0e745a98045176d03ae1d08bdc819f05644e240c58e0e4e6a05bc04502dd008647a85a5004101a60b7806916f22e5c5b48b7308be2a82022c069008a32b412f809580d2011405b82750512011438e80691a120cc405b836d05ae1d4404a92a1018a033c0c482cd01d5033e8d4924707fa22bc28140c5812a0b9c0228069016e09d403786ad0e2e0264067409585ce011438e80691a120cc405b827500de0db416b86f30ea603143568717019e1a240f4862d0c160abc9e08bcb0e02549c473882105e6079c0ba83e72eda306c621809501c652d433881df069d033e022871d00d2342419880b706da0b5c3a88189019e03ae3798c63190e1c0426f93da819f0b3405b40c580d2011405b827500de0b9c38e841f1a120cc412c8751068e0b0406283bf067a0b346478c4518c6177420390ec818b2cd45928b3f165e2c844328b3c816f01a4022817d236a342449d893f15aa2b7c1628a8d2ebe2b3c0a78aaa813346a41fc80ea80d301140be86f301321bf4198806905ae0d9c2a083992a3e5e8c40f82f5021a18a2034d1b500d2062c088809880d31c7494480690132031425b80b706e62ecc29088c30d124ffa062c09905822c741988069008a05f40628bb32d760b541cf8505056a302435092611632242c7bc882305fd031604c86fd0de62ecc16a839f27d2230c48582cb058e208c416889f05fe28ec6829526816f02641608b1d066201a40228c0329e6302406282b5133602dc5d940c5813201a46018bb32f2e02de1b985ff1291026638e92890a4901a6022871d25121dd42d2949f0b0201a450c83310e3a0114bd98365251246d40be86f30132269460889a115622fe4353922d1672243c16582c70a8e15143d9963d07b1026638e928904061492034cc4b05e22fca022c069008a0082034c0690e3a01143d0406980d20d9402280a70e3a0b9c8da9289269e062404c8c8d15ca1b440b64099814e223c1d18c0702d6302a034d411008b1c7417391b5008a5dbc56f837300d20e144f7876f2d6a50d46438655185a19fc647833d0e2e61bc8454069808a46d456f8373014e302c16b8397260e253c64388390d1232045ee40458e3a0b9c0348045032602649ea81390f0e041a04cd1b50ea653ac9ea84fd0b6613b435984e1020e1a243c380b7018a026425440b7af560aec04cc26901fd0116173871d00d2033c4a5875303c60a040859659236a26fc0c68193081e13f428184ed025e138434489ef2f561ad43ca804505621fd404c84a7016e0b34567412f89fa13b42818281129659648da89bf01f613840978689008b1ad439796ed0da60b949c480b7008a30da085c1932935033e38e81e3014e1d4c06740698e3a0b9c0cc81e3014e1d4c03480cf867a103c18380ce80d31c74173819903c6064c3a99659137e13f428186dd09da0ff4623863b03261a3c8da87532f561ad4034810b069d01a6173840f0d1e1d4c0348abf016e0a6c5678c6126022f2a0ccd6b503264a84a7591b50ea606543c187870b66171c09c965902e2112431d849b09425dc49ae97aa8273029c3a9833d081e0c1c09c419589ce13f40c9ca4300161db207fc7530d1222541fd80ff0069062e38e9288831331cc0b791b515aa1b4463a41418e9e05020b6c16f18320e5c5d38aef19524c1c60c416b859a247c56d827f0de2186417c816b074628a4924952d11d6243448482d1059e0cc49798837152e24ac2ea87b9101a23340f681d3069505ae51884691469026e068809a82d305a40c58c4118a6316a0b4ca6f14d229fa0afc1631499056e16c839d09be161c0b188e30ff2067a0aacbe71971054e31987172a61000e1b586ef05b20e4c19587030a16613418e882b108a239c18d83d92d5603cc1218435000505461128050829f1bcc1b3870306560e4c26f8332829b439c3c390e0828b004458e414185b20e9c26f864d064e137cb8d413b8d6a48d205bc0b71f323e6c2868f94827306247f796f1206d04be06382ab0182161c7f98ea503223e6a096d40511de2852095c8c70379047e36587aa823705bc088caab02222ac208bc81915c904569ce80b501b9043e4368fae8217014c136867080430084a4f4107a69e4a8427040ff84da101461082ba8153)) (q (ReplayFast.packedGroup 6 0x1c5c37d86df017e077c5ed832b088a4d8456e40bf817e0a0c47a82068507031c388816f06521bec377828302520cac1ce82c1280a2394414831f042623d4bc08b86850723d45e840bf8e2205bc19480bf03ca2f041c48bdc817f02fc141832c817f0ca406381290e2205bc37d8207035e164405f8407147e069c28c82450d6a0eec135887b270e1a8c21c81c68507031c1ce871102de0cac19481290df61bbc39388e5105221d418f8a3b04261b5428b973b05050cb637d83290e2205bc06382c106561b7c0f1844526c22a82160c5752331031e38b86df014e0f4cbb1942905820cb406342c1967a0b0456e432d8652137c3a787170e2205bc36f80a707a611bcbb183bd2476095419997670b7e0cb45018b78865b1c6438880a72ece103c19e846f06521c5c203841f065a4412199c1e517b62f445e08aab0d0a1ed45074331a48e2f62196c711048d0ca638c8329159e5d8c36f832d0f02509a196c71102de1c645e5832b06522b3c053839d06f60eec59782c518c50ca6194871905822cba194c6df28510b7e1dc8759125a0cf208cc2df023102fe10986a5017d0c563a381070e810c4e16a973e861f34ac00f8304861b3c3433092d68613092c00a43078bd60dcc6a1430598ea27ec63143038cb219b414742ff8d3a4bcc45285d50d82079c25f811485fb06b409a42f9990e2b7c1bc821084fb1edc13e8ffa82ab15bc159407980f22ac41bb829280f30dac03c4021804205520b4c02102d103c601080f085ef008423a42f180421a62177c0210895044e010811285d7008444142e980422b0a172c02115f10b860108af685bb008457441cf8042073a168c0212fa90b2e0108ab2858f0084bce409180420242161c0210a690af601092e2855700842f842a58042111a106c02104190a860108d48853700845324297804261a2144c02118bd09fe010979a84f700845d4427380424cb2136c021263509a6010932884cb0084991425f80424b3a128c021257d092e010879c848f00843d142458042322a121c02113cd090601089e4847f00845dc423780422f5a119c021179d08960108b0684430084599421f8042275a10ec02117ed086e0108c38843300845bd421180423262103c02118f1080e0108a0483ff008450041f7804230020f8c02116d507be01089b083db008460241e9804231f20f2c02117c1078e0108b9483bf008464941d9804232820eac0211789074e0108c66838f008461841af804231220d3c021168506960108b2c834700845a8419f804231ba0cec02118ad06660108c5a832b008465c4193804231020c6c021071d062e0108b5e831300845d5416d80422e0a0b5c0211715059e0108ba282c30084566415f80422b8a0a7c0210d2904c60108c4e825f00845f68c3116e60aa461940f39976584c0f240b781e602dc8e3406d91b201b4170830080e701cc137833f2476114422982e3006904363ab84f50261041e39e94ea81ff4a2cb0b95f30cb61792072c0210f3d02de21984350e5502060d591d280f30084bc8406f834654dc03789d3067901be0d1837d01020f12034c3650545018e002804580420392016c02102cd008e5488021804600848da8ade804700b4022816f13a6008a016d1b500422142011c06f004246d45674021804205ac0378023005a139c38c8063209a001403c96b713d6307c60989d3055a2ed433983e925464e0419582c280c701bc011802d025e05bc0228195172100b6097806300d200b40c98385030e13f2031c00507162ff41f082db30fe041a011c06f00c6008c05b904d13d6041c9df84e0816f02dc5bf402d82de01145c0402389ce008c826838b2d6e27ac27e82ad0caa4a8c2aa802d09d605da011c06f00c603fc011806f00c605bc02281e3172103fe8da975f01fd018e38e807913a61c443cb8a3707224d3c166810d17010086166877100de00841c5806318c500863b88021029e274c631414fa512053a010c369073200840538b91008a217c0b78839105a318c0478d3d17ba048c08ec70928590086010821a818b16f4062407987160f840b7406f80420624037838b000a0f8463a8c9b0b0a2f744618909106e062a037c189236a00840c6806f00f204745728ab115aa2b7c3a68707070a491426f930b11c2197448594310c01047603c818900de06340108373059a31d46058c9b0e9e137c1c289ef0e0e0004643816d17b90316387816c80f30624037811d031201bc0c691b5004201e456f8c75193654242c280c480f306240c6806f059a0b5c1b38505236a00842f58ae515aa24fc49d8aab082a1c1c34d886f2a3e5e8426f815f06a219aca94832500ce21a4546884310f2029c12a8651059e0b441078d7d0a0e58f40b08ac508061252037c18d236a1c443cb83e125424a7c9a78a3706ca1954339839126a616040978199014e01bc1da8079190e064c2704079a36a00842de8079158a2a3456a8adf155610fc34e828a83331c443cb8a3707220f841b2934f236a00840cc846d15aa2374555412f87c20e143cb92a1236a04ba0ccc02104b201e4639883f185506360c68b9083130624002816f008a06368da8cb2831305bc380804500422e4463a838b2d6e27ac3a784df2f6619cc64381891072062e8da8adf06fe302c97f8bdc831305bc37885bd236a237c1698309060647fc305971d1329) (q (ReplayFast.packedGroup 6 0x445a010c3b904de1ffc180401da622258c5cf400f801e00f4081802102ba013c39b873d00c209341188b8d06c6007495384db05c25ebc54e97ab1316467491880b52f2619b48a88e371e5a45042f780ef085201ba01ec00f00421cf41b1895280430a8403093bf003a5e2401e8021067900f6030815d001e040c5c6801d254e5ebc9df833d2f1214140be82e727da0becbc98dd91e5a00f40874061a9e2003e03082a1001e0074b0a93dd0242029a037c91d1f5d01860ae800f039a154c5f5400f8542003c030806f12a5018619e82a1001e0074bc4806100430c2400e93ed000a05bc00c802080c300749f682a1001e5e2400681b4801f58ac03a801d001e01846118c2d000a06ec8ce812e80c3003c39b82a100de057403981cb055e01841268045297e01e41468303015614e4438850100a2098c0794079854201140b880790a72196433681b680e7007415080750e6e02043ac817d02ba072c157919d00f22e34067807301465eac1ab97250a0e06a46958fd1229e3d4c6b694948103467457897aa80f305c422c400f801e0a8400e815d039600141578b8d049a0454bbe804515e207ac0b89482801f1cdc945800f055e093451681152f55003e03a8c8f05420074191815d038201e422182110032003c0b8808101ae5c9435b8d7b165647241ac40818102065c5a740818e0a13e459f4079991e0a84037841f1a5616c46fa847322de212c03c80150032067c203819c80f305c40fc40758542007c03a82110032003a03ac1cb054201d439b878d0cca195400e871f00f24674bd5407982e20cd40db818c80eb52dc9e9406f8e7e076a00ec01d14460c8c04e80750e7a1cdc007806f2bee23642a981cb0b660c3c05880a680df01d400e873d001e154c0378171013a288c0ae808100f20cec126949f061e3b3c7e88f5303ea395c04380e91bc501e619b804880eb58ac03a809d02ba2fac19e93d3010226d40e6824d02fa1dd403c95cb0dbe1c64c3f91d504960e1c06e8f811fa23e140528e1081bb3d4c7858e09014b09e408b407587ea057438d8beb067a2e3403a971d1101027604e80a5277e0fd4a0f40a5813a0074511815d0e7a1cdc39f8a9d001e507c5c6817115fa230408195f711b203740d5837d061a16d405285670f9a054206ec6af0cc212e42b3844f01ba014436997aa813b0074511815d013a1cf439b800f0aa605c40848195039a0a14124898b2d1e57c40db85072f55065608195f7096a19849a14109813a1cf400e800f0aa605c439b8a2302ba06ac04094ef061a16d4afb819b03f2028c20d409d803a0e4419181c1013a1dc418493bf001a5f0c647409d803a0e44191854303820a84007809d02120034b15410982de323c0ca86ef0dfe0f64b808726813b4bbc9df401d8542007203cd2110559007603c809d003a0cd40ae81cd021200140dac4bb02dd01e603c8365013a0074040815d039a526403092530caa0cd49e9824d051e5eaa03cc15d003a0734040866500f2257c9a9962a80f3027403c82612da501e604e801d02ba073403c8109a4125b44bd5401d83960d9400e409db12e2bf4511815d010226d40e6833d0e6e027411a81092c2606d211ac36501520ef413881092c260c1c7a98fd121ba42c413b8866836b0d9416596810f1a2c8a0c8c15704920d0a0c2c66f301905362528b6c825b006400a411b836a4eea082c019262103de00c988a819303948bd40b19d9e405c0c88d0e810b02c4053808515ca006406480f706120df408d40f789ce1c542a98c1f29d62ac44478ad481932b945508127155502c604289d30e32091c058925d2f5502c612385cb0089020e56a80832f561d5400c80a7010a13bc2cf8719269a5ee493e935115560e445588abb05b21a0cb3482b31542063419286f708d64e0c0e0818504fa08540a64085814e2b3c55580850b962a82042d43310561ebc8158ade8107342456a401986ea02c400c832916e500661bb80830b960062041c0852da200663418083065a02c4160808506ea0d945c980950dde4d1447b9193172e2e1c37e864310925e9cb718b7f16f22bfc00c80a681630214450831f01620212041c329010a020c058c8a104fd02565b98579170d020e04183290661020e19482c106ea2e1c041832906ea0afc5b985651721020e194832d01ca02141ba80b104fe0d94a6488c5233a0f5404181ab0151020e38a89a915fa251c83c97cd19860254c07808281630d940428af106520cb407282c106ea5eac9b082d30dbe0784082868d07ba4cac09685df055e0f741b283d52a5e02c40649067206641e4027804b046a03dc215813f151e3bfa082c105057a0b6a198c375065a2e5a082cb87145e2dcc5ac810515fd0cb6042837506ca0ca45c882c5196a2bfa088c11122f10ca604296d1063f0ddc2e542db970a31ec5cf847b16c10b060348085810a0dac6054085800a0212141c2db06fa5b44b96401395f6004a0c7c2790ccd04b634696ca818f44cc824958d031d02fe1de82470f21022636e9275017e031c388816f06521bec04481e502520cac1ce8a15025a21fc364978a81130ca406385870e2205bc38b86fb0dde4c9c0968bdb17760a0c39180890c160cc2141c3290e2205bc0638587264e1bbc0968bbb0e2e2f6c26f86fb11ce23943d78875141e14545558407089a2f0205fc71102de) (ReplayFast.packedGroup 6 0x61ca026cc630076011c64384df04221d2c02688a115be0a0c5c880c517b901361088047190e1bd401d8c9b0b0a016c108847d0032173a01dcc7525160134605805d18c62f7401d816f0a160842026c04d18ea13a401d816f00ba2f7410880a718c630b40298c9b0112307c1e88b9080a701340538c751922016c01d816f17ba084403488a8809b016c63a803b02de084468485a5293e326c25d82a3188a1604353834c807731d4029806d007605f4030403b814e014c63a83d3042200646488bdd01ca0054010804d118624243d7837d0702016437b803a80db1c44036405398160174631806f0e2231d402984e90566585a029cb9100a6029c5ee870f02520c941088bdd05b2014c07583e5063501be029806198ea0174301405380de012463a875700ba084427485a529d64a2ca4f96171a1201842a185010b02196c337866302aa0e1c15286fb0e261ccc39b8c9b27e60804029877301fe0c2c1579547121607ec0ba86c710f20c048fc81190572048c28b80c080df31d45ee8d091936302c1088d1917210186684805f81ca005202ecc7517ba017402f82472fa5017e02e877511ea06e202ec2110032326c02d8c91118624243d795c10621016e108867d0e6a011c643405984221d7c51e8057808e4fca029c6a70d423142027c2e30e2a13bc2ce8a9b23760e3449e404d87022d3a024c0190421011e0579247009e46a412783fd009a011c331850311920124059847901fa1cbcbd54047808e03b2026c047009a013c029866301d9014e1fe88030131011e02791a9248e093c1fe868b0886011c02b927908fe4e143578d9d0dc62e82027d1a903f6491c12783fd0d164e1428186e309da0144029927908fe04040498049009e23248f6892680af1264076404d87fa0ab2021c62b271a5bec51c93892ab6179a017c3810151004e214811e8013004c0048c6300260024388871f058a2cba00dc93117b5004e952801b191e0b1400940298c1a091200dc0090e221e3c35992a5083e004c388878f0d661234004871100524a949fd8581003653acbf1817d0e16004c38f840711f622e443e84fd09ba146c79e949504261d2486740298036004c00487110f1e1acc38f92a5003e3114203914122e20a7c47490ce8037004c00487110f1e1acc952860b0052101c20f914100361d0c00f87550e221acc20f8655053e433c4258229014617a485285d122ad00ae00c87628053182c622801f0285004e0048013003e1c4438f878f0caa198c0d392a5167a1acc592801b11f622cc45593fb0b02101c45c886b12aa2c8434b8677116a235436084bf005203b459d40298dea5bfca74401b8c16050a009c7110e3e2cfa004d3fb0b5a029c00493fb0b5a1c443c786b30e3e1154a24812080134fec2d68755091d001e00d8009000e032c00993670bb254dc463802b01be00bc01483830eaa0ac41d78dd280270024003801b01be0024003801b01960ac400981bc805724b42ec401b8012032c0d081ad0056032c0de810b118e064439880cb02ae01341e783d5227a374c00d911e8057002406581ad034201348358d6720b606f408583c9118e06440ab904b0e62006e17d852f1389002600380cb0012006c0d094488037012c065902f003606b41e790c48037012c817800700120384014804b013a032a004c04b019600240d690c5034201e2004c00701960024009c06f2fb1002602580810096001c6c880cb003640bc00483d7216e0b7c2ec833700b90026025801b00ae40ba003c04b009a120c004801321963fac24f90d10056035c00390c50086015e0258d9101960f5c10a90b68087012c009801b205d001e025800703de245c0c1902f0086006485e400780960d2485e8397008640bc788800700b25692021c00700b2016c02f804b02e23c4486d845d1c4500ae0258013019600ac039902e8057012c009802b218a3fac004818300ae0e4c03083950086244a02bc183163a245c030839b008500ae06581ad00120f02009c0cb00560ac4009402b8056033402b80cb034206f202bc0cb049201da015c009009a00ac89e80572c420eba02bc04d019654dca258057220100ae065802b2a6e512c0de402b894e127c9d3802b005e557c00d81bc8057032c9e5936703790026065800901ae0354135802b056209bc91d82e3302200d42098e1e8057002413586b701aa035c065804b009a432c24f802b04de48ec17183b1302100ae004826b0096006c817935f0196012c16f808680372ad40654009819601d40098ab50011004e0d6801301b200ac014844f045e006c09e401380fe01f4113802f05f900260658075035a56340098759009601348658e23095e129c052807f00fa01740258feb0196002485b8135005e3c44058818f210d02c63ac81fd15b20812052c04b205e032c0d680d9005202769b3808787ae42da03ac0cb009601cc03a8081a18a01e61e7902e80eb032c9f6812a80e703ec0d080d900df00a49e54057879a41aa009c04b009a5324009849f0946432c894806f00ae0d7436f86bc80af013402590cb019606b4ac695071c7e3ce402b90a280df0ac4657401381962ad40258013195e0ac481783d52179004e06580132b1a05ca009d4c90eb206b40698cf706ba0d7c36f8665076217bc009406192b201844c683ad133d01864ac83b3074a26da01ecd2b0b62)))) (q (q (ReplayFast.packedGroup 6 0xac0f28677005e1acc3aa80a717662f441cb8b6f02c601dc00285c716b228bc9c5405197762f2c9ad8bd0805300a40ef403f8b0e058c26f870105b2050409483a711c620ac43b8560806b029c0b18011053500ce38b80e2801f01d40074031870204b2007c02b070200bc00780f1005e0764007816f0dfa1a6c8ce8391247e242c44f9527118a0e043058619048a27f4a6083fb006a02aca97400f83c60e04123812c801700c404c809506ca024c33a8061015e02d4349800b04c228b43588291041252cc0f3803f00662afc302860b001e0fa43fb85d7113a23540288755134624840c44051994e2f32007c0b5050e028465380e2801700c404c809506ca018404980af016a1a4c005803f001e08ac143847f0142555c3048a1d03ba14a498e400f83ce0fa43fb82c50449002e45080b5109e17cc35c8115128a0fdc336826700a20b2427e82ab001658dc00780690c5e094a018c099012a0d944508061015e02d404e884f0be61ae44a283f70cda0984133805117f60b244e984fd055648e400f800b2f260f0c007803105d5002e00580e4813b02540f3836500c2024c04e819b0a060fa43fb81e2813b018404c80af164e027c04e80e50ca5027e59384fd013b15640728cbb0e85026636e93bb2936018438a87111a86228407287130dba1b6404a80930e6e1ccc04c8aeb1a8630d44ed409981ca02bc05a850113160fdc04c803f01b6295404e8c35254e16c436d409d81ca5e4c1e18e3721ea4014796915101de052c30d81ce813302d42f9811504c2099cc1f82532c6d025605a8178812702bc5c74061815e2e3c450806101265dfc5c98247002a0bbc551891e80c319d45c98619015e018405a809526de17541f481e7109d02561b286750c32227497988fd11da1d7cb55818a81272e4c0578061016a024c04a84bf045a4e7204acb930c3219d40f385d5113a235490685f5004a1a5c34f81532efe5c745814093816a0a32048c6f9048902260728062810341e47638fc720221914271407f880e296c2b8407d97622d5c1548bc880e305ac192823680db1bbc105405b80b2467404a40598056001402c839100b60d941c0802b00460b3454089ff1555016e01780e5025a069a02cc02f0056068c02b82cd152500be02c8081005e016c03e4059805e01b4044802b07761ad4a1d927d03d601c48ce826f048e041c0b2814f14420a9a017c081005e49f41dd8091005e50ec12383bb00fe0e040158a4324fa01b402c86b503d609ac0448759095212b40a7938d04de0a9a03bcbbb17a215e40f2402f8102029c049838100fe01dc03682c30102026400a878701f200bc063409981260e0403b806d05860f5404c8581005e05da04cc38100fe0e444628077010201b483e80a912964f2c3c381111f9a0dc458881290b5204b4110409380fa020604097632f5502061de806d02fa11bca1d8081048d01b604983bb00da1ffc137802b00fe290c04d833880db024c1dd806d012650a417183bb24fa046c2d9802b00fe290c04c4087840e07940e9808703c5026613780ad0671025601582cd1519024e01588a12ef9024603685b2810302041e980a68103024403b87590126083416186b504d61ffc137942900b20344040409380da01dc0158093012a013447b888d164a30ec60e8c37158e49f204ac1af012701b4048802b059a057c0158ad5009a23dc4468a2b159d01b6036809100560b34042815e80db58840364091870201fa043c8dd0489020601a802b03364bec1fd8339054901fe65a944d2f5501f6015802300f30b340424077858a00aa03ac005005500ee1b3803a80e70064931406f812a078a034c6df03c1018637782f080bb0064048405b87020a8a02cc3bb0275014e00c85a0809b006448d4049a8765e32003c0071221011e1b3974c802f00e400b403b873e19aa013c715004d00ae0268c0b005601241be8015048e061c04f402b805600ec1ce8bdc80772e44024804d04221bdc02c88fd1046016c02989030f6623dc446889f11fe218c015803b181627dc5ee832505aa51ac18991b70386071411d8047185a10f419787bd144a50141884047808e228417c405b84221bdc01d8579185a302c02388a117ba50d4a3540598092084402d875e80a7084437b80490076302c5ee805300b2228453b8c2c80a700ac47e882d2866318a026c03b0056058c1a3804902fa08445ee80eb27be4a6c02d890316de01342bc8047185901361088105190d00b63a591a70f7e23da015c0a700a600b4622802b014e014c016806d00c201a4026803b00ba0842036c5ad2f0602fc3568b0a80d35d7c59f40618056029c029975f167e029c0299763014e014c0168c0b0076084402d825b1889017612d8c0a80a7029c02e805302de018464d82110dde00ec5c88069234e29dc25d8adf114230b2034c03b11ee464c65584bb17ba31149349237167d0176029805d036901860b786fd196e2fa202ec37d04220064184405787020394096405393a600ae01580a6809b084402b81f2805700ec1088c6300b6137c0268c2d0af2014c64d858525061ec4480802a80a7084401d804d185a15e463184df0aba00b418292830f622404108803b0af2016c015404d98c608440238c870dea01340298c0b17ba00ec36b821080a7011c643803b09be08443a588a12ece2f7456f8b911262) (ReplayFast.packedGroup 6 0x464cb738bb2807f016c58e401b8002006402f80e50cee0d1c00d8005059a011401f9793009204dcc05404995fe2d1468c8b10807f05f414c80d7004a00c42bc802d805a05c4765901520fe025c7a7402d9d960f8c7294025853202d45658c34803700145bc801912c60b5c47b91c1053a2c9400c896311ee470416b800101ca0d1c02282cd04c2006ca1b8025064a2f02012c01912c6240c3d988fd104623fc43186f705ea0bcc1ec81e7029248c4018814d0af25cf414a93b514e1006e1cc8393178d00060108019005e044c002800100362de45f986f712c60b5c47b91c1053a2c94baf8c370dae2f0200dc11318750006002802f00420064000806b004a23f447b801b1046470401880b50d262e1c60186f705ae0a7459a8261008e2f42012d02b170d006e01788fd105a0b140a28b87166a1ad41df975f04c22f4415b8c5d072600fa000c005000240ac02680530af200c45c780af1965000621f869d000a00bc00c86770e9623fc00d818d000222b4012802d04b60964546402d963a095c55840258cee10fc34e874b115a00bcbaf802515622da45fc86f709be00b45d9402584b22b3c55084df0dee18fc555401b91fe009401880b50035009613a88a510d2218c21f869d0cee05f426082c5126e15e423084650c160fa41f18493092216042009771004a1ad41df80772931009659e802513fa2cea00dc00500161a4c47b91c111fa208c01780190cee006cbaf80488037001400586f70d2623f4411802f0cee006c5fc825b165e09840238bca8037007c002800b0d2623dc8e088fd104610fc01780190cee137c2c1801b00930124588825b1765006e05788ff11fa1d2c35a83bf04c2026c351808100363212040c3bf2e960d3a03bd357048d00860028019004201dc017838100bd01de9458d0900ee00c426085a50eea0c8414a97cd055230da03bcd0925160b1407285a5293e585c269866f0cc601b48a583cf2f26028483c406d8aba06cc0d881ab010100862ae8021008a0394035c2cd01050086162802100b5012637b82c5163a5c84023403f8e1e5aba013c1d90023009c684829303ca00440e980270126029c094803f09a606bc2c8804900d601d43c3953903a501ae0f281d3014e04a426981af0b2201241d3944b037e2e6c0f281d3014e04a40d7859100920e9c0358fff0f0e4042035c0a70eaa24643c483ea8093029c7e1944b1736403483a81811d8500fe47a8026806b01d47e187871f8d009e1038011004e074c2c38583014e044c0d740278022074c0f28031058a05140138011048e0b6438784df006210f40d38393006a04a40b1832702b6238c44b882b181900d61c986b5040607fc388801f0062029c08983bf2ec20b4426981af1b9e1a74557800502be098415b80a105da584c0df873b027e45246c480b6804f07940188027052600d40538113034e0efc1c980a2806b00c401380a702260b4426982930d3e10f433c8deb000a0b1c1454027887a0a4c1d3870f025200fc0a0816f11220c9a008c011058a069a00bc439087a064a008c00500da5d7c00b82970b5246acb10839125de009c05380310022097c0f181df00a2081ca86870d00d620e200bd75f002e167c0248467048d005e01880112ebe07940d78203014e01b410380a5006a001416c8393087201dc163950d103a20ec41c883d103e21a441687b10a9215b422080bd0d8e1b3c272888906260c6c18c81d1024a005a052c58b040d01b60f283250139010619e910c8063071c02080311865000e381832b0dde006416c8393063a000c285984d10562114473831907b25aac11c81c51b250106015806d005e2fb4020805105b2029c1cb8005293e2dcc2cf83250ba6308c415942480db0104053802f17da01b40618c2480db00bc5f6804100a20b6405383970cee006460e806d02c602ac9c1406d80da1bdc47a80a480db00bc5f68041184a46acba18c2309ba01b2020c0a9015a03dc47b91c1005e2fb4002804111ae2c82056c6f7000a0102054c0a901571bdc3bb40a9aebe308c172802f17da309436b8bba80eb0e9c0948fa8806300ac0e380750ee2039401881ba814b00145b8407597762fb40e380751a322dca051c4d305a2452a050c1a903560aea04fc7550d6a2f0a049c0932f1e04e4015409391ea00ac04980052f99024e68480a700560b4433b802f06420b9c1b7809302de018447e88f7120620b48e087b32e5e0142049c02b033653aa036c63f00a101ae416950f1a790186036875e80a3018412381e500c201d4036809325de00643a58755014e05bc5ac8bcb11ea1c0400a8bd10b0e137c02880e717b24c4447e806b0055027600281e2812700ac04e8093014e07945e080c317a101de03b81e2813b4a2c030824700ea05bc269809d067a55dc886409d94e200aa049c02f17650186053802b005e079403a806117662d641cb86770dee4e2c0b18bd080ef2e1c0618b7880d312fc9e297cc80c300ac03a81e50032018438880a700d2007c03b809317b20c54305862b02f60b345558b59113212fc9e28bba81331bdc5ac409380a6024c25f8bbb278a02561668aaa812700bc47b91c1012623fc45286770e221b0430583148127192c34e8baf16aa0e5c6834077803e00bc00c871108ae01dc08683ff272901de53083150c1618ac0bd889916b101a60dc806191ea)) (q (ReplayFast.packedGroup 6 0x5ac11b863d03da003c16a8009121620b41d180e519a10046006809d0002029c0018009121620b400383a30ee21d6400780e503ca0b54668937503bd003600280030002029c163888f05250026b7381e4800f0b340af800100f1000e0028001014e0024028839d001a0b6400386770032000c37b902b0756174c1929051059a4e2cb6788fd1056328c0e181c502fe021412a864b04ba208c01c8317285a2224167804b0e1a079c30a8217246222643e08031098e1eaa001c001002219dc02880a712fa25e40018b93002a01bc5b78b86802b029c47a80930372134c5bc828116fe164409480348023002c03c40078012003400380270002014405381e3058a4a2c103950d1072208c0d382cd02be1a4c05a8261015e0244023400d8012001c149800100a200340188b6900321bdc81582c5059a23f458e808510460984ba7400d858a0512004c1d9000e000400486030a4a0c42004c0070002039402282ef014e31ec00480af0016007447b8c1123825432004c2bd0cee1d8c47b807b1821001e000802f000e006402f82cd07020212003c02f03b100060088001035e001c0088005000200240f181d903be00541b3805f001a09940e9801b125d00560008293004200fc1668da902bd00260088008800f004400384370002585c00b8031003e00540cc82cd02c2027c16281a4802b00040088005043210dcb0b8017006209b400d821d1142005200fc0010022001c21b9617087e081a00dc6490ca20b5c1b3839908420d2a00ac2cd02c1004601b811301ca16940028001003636a41308011004e0a4c00a816b06ce01c40298236802b000408980e5003600446d4802705260e6434d8261000a00542c08779121620b4283820f03c643fc0f24015800200446d4802707321a6c13a80d70532044c072817d03c60b1c00a802d00461de400f890b097e20b40f2927b21fe083c0c240238abe022c0f2401f84ea0a64072817d01923b3c1f18e57128e05c4992401ba46e018a008c27501ae044c0be80e50049001e00880370012001400080e50036001c16884d304f60102003c0e50002115c94585b11a56461401180c90052007c11894b7044646040038431035e07fc0e9857f02de131444d85470f7500a68c2817d027e0724841878b1551007e0728005003d008e072800520ae249c00fc345081e00f200dc00900220014000801b25164e8c13481af03c6074c0ec8207048a492c26f890b1262079200dc00901ca00dc51682af0e26004435882c5000a000416884d31bde006c00f8da904d65b940219317054a019497d401f89a6000416880e5004e099412880c9014601b42d8401b80020b442698996802300040028009006e00443ba850505ee078c0ec81e504da5b9c166890b02be20b46d48293058e006c04540118a0a0bdc0be821903aa0664b7382d5064a0e7c166890b16320584411882d1ef236a469782e900ba083c1898d7f0df204c2004c2c5000200a400487172cee069a004c029058a008c00081a7003e00040178011000a0efcb3b800909f60b7413d833d083e0ff4b439118805300040178011058a008c00f8247096234241398005006e1ad41df829303ca078c0e9820707260c9438784df00524e8c0198245041e03d2014c2c703a606bc123841f03be101c88d90ed031a1cec0578029227d00de1628001034d008e000975f034d008614c800100b6008a00dc39906ce10544348709007650b446d961a8003001400d80190092622c02c805b11ee464c03396e70002008433b80372f265f244828c58806f016400c80493116006c47b919300ce5b9c02d80370d8a2eca01bc05900e600c400c8049311623fc33b801b11ee464c03396e7015e2f6417f860b0c320084000805b006e316403e8bd530321c6c047806b1a7901ce010801b0092019c00c988b11ee464cb73925917a101ae09988c703ad00de00c988b11ee464cb73803718121b145e940378032622c47b91930cee4a5c0398589006d019e033804900b200840008c7b0032622c47e8823058a01ac2bc8031114202d43498b45182209840238be280d700840008c7b00360064024988b11ee2234515805f18d2003600693d480cf00045cb405980320124c4588f723260164b73809480b300040ac404980020164044801b0092000400286f700ce002c0184067a4b22e5a02cc05900b736a4162805a80b3001400d80490dee1bd40008067006201646af4067a4b2615a02cc0052352491c54484cb04de5b94162805880931bdc00d8001004205f463d800500922d9c03382cd153d019e000805680931bd437b80051712292436486c30d3a006433b861d0d020e6441a951f153e4904328886111a2002c346890d006221a4260814707c6124c24885810b1e10044b88b7c803700040108019003631ec34d805f00921b0c37b8005059a2a7c1c0800b16ce01bc3b0404980020064010801b18f6622c47b91932dce01241628b0e80930084000801b18f60064c4588f723265b9c03380490002008400d8c7b0afa36a404a40498032622c47b91932dce49043838049056a2f22033c0210002006c63d801900ce622c47b91932dce2efa033c6f7000a2dda029d6c300cd012600c86772b6a01cc5e9401b800a006c00082c5007e006416680491b522a845728a83155501260008019003630445b4896311ee) (q (ReplayFast.packedGroup 4 0x40018009000a029c14981e30c7a0792004c00d0002029c0018009121620b44868869000a001c1d187710702003c450936100620234072858103c607943849433285a074c091804f05a2134c0d7862301721522006c001014e000c004890b105a24344528869000a001c1d1869b0ee200440b480150a0a003411b816b048609040c9870921fe50b431e812503da228401882c5017624dc4aa82cf0025003600a80030ee200040088007001a228400785b708cd005600080a7000600244848837121620b40028015002e006c00e818b047a07c200ed4332a1a08fa00dc16d2a1a07da00bc00100061dc400885bb000a029c004890b105a00540b4890d114a21a400383a30d362314450813d0062032c00b816d0466087c10d90ff064a0b5438482c5017624dc4aa831b059e10a436581250f55005e1d1800f0012242c43c882d121a22dc38384df26c20b4c0438a3903ca50cca12821900fe059a008c001014e000c0048909106e242c4168005000e1dc43a68011002a005c0c582332a1a1c1c26f823f070223149b094c9078e0b4c02a86b70c0248cc5ec4017800a00440f18001014e000c004890b105a50cc0e94015814e0e8c11b8289023a05aa008c0030012242c4168005002208dc0b590ff041e497c0f480030ee2001c00080a7000a) (ReplayFast.packedGroup 3 0x2b0006002400080070ee2015a000c00b001a00040538003000a16542c98bc123562f2a002c005001a002400c8001014e000c1d1809908e1002e002800d001200640038001014e000c1d1800f001611c42c68bd080171bdc005400f801a000c0048001014e00c45458bd0801b00240038001014e000c0938b9912121ebc026800d000a002c037400d800a000405380030012049c003800b0012000c33b8001014e2e6448487af003201844e980030002029c004800d0ee20f1409380070502134c0348b6900ea2dfa006c0090002029c001801907461dc41e28127000e46ac072805f070e0a04c208b7e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35689 : (runProg 6 (evenMask 217) (s35689,get4 s35689 0) p35689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h24 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h110 h112 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35689 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z7367 u77 77),(R u1 Z4 1)⟩,⟨Z905,(R (R Z4665 u48 48) u112 112),Z905,Z905⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨Z2659,(R Z6730 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z171 68),Z3725,Z7486,(R u68 Z171 68)⟩,⟨Z1108,Z5057,Z1108,Z1108⟩,⟨(R Z1976 u110 110),(R Z5834 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2760 53),(R (R Z6931 u64 64) u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,Z7715,(R u68 Z373 68)⟩,⟨Z1325,Z5202,Z1325,Z1325⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R Z6106 u74 74) u77 77),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z3002 57),(R Z7084 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z707,(R Z4298 u120 120),(R Z7847 u64 64),Z707⟩,⟨(R u78 Z1534 78),(R Z5386 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2401,(R Z6400 u64 64),Z2401,Z2401⟩,⟨Z3244,Z7212,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3564,Z7402,(R u65 Z24 65)⟩,⟨Z947,(R Z4718 u120 120),Z947,Z947⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨Z2683,Z6804,Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3753,(R Z7545 u64 64),(R Z250 u14 14)⟩,⟨(R u24 Z1135 24),(R (R Z5081 u48 48) u112 112),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2012,(R (R Z5852 u48 48) u112 112),Z2012,Z2012⟩,⟨(R u53 Z2817 53),Z6985,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4107 u120 120),Z7739,(R (R Z466 u14 14) u42 42)⟩,⟨Z1367,(R (R Z5251 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2219,(R Z6164 u74 74),Z2219,Z2219⟩,⟨Z3072,(R Z7128 u74 74),Z3072,Z3072⟩⟩,⟨⟨Z736,(R (R Z4393 u48 48) u112 112),Z736,Z736⟩,⟨(R u32 Z1562 32),(R Z5408 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2440,Z6512,Z2440,Z2440⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7251,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,Z7442,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 (R u4 Z987 4) 24),(R Z4917 u120 120),(R u24 (R u4 Z987 4) 24),(R u24 (R u4 Z987 4) 24)⟩,⟨(R u53 Z1888 53),Z5730,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2723 53),Z6867,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z302,Z3795,(R Z7596 u64 64),Z302⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5136,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2033,(R Z5958 u74 74),Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R Z7021 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4164 u48 48) u112 112),(R Z7781 u64 64),(R u4 Z548 4)⟩,⟨(R Z1444 u91 91),(R (R Z5295 u48 48) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2241,(R Z6253 u77 77),Z2241,Z2241⟩,⟨(R Z3099 u122 122),(R (R Z7159 u74 74) u110 110),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z758,(R Z4499 u120 120),Z758,Z758⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5457 u48 48) u91 91) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6554 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R Z7279 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3671,Z7461,(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),Z4978,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R (R Z5796 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u117 Z2743 117),(R Z6899 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z333,Z3841,Z7688,Z333⟩,⟨(R u121 Z1279 121),(R (R Z5175 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z6034,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2939 121),(R (R Z7052 u64 64) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z612,(R (R Z4225 u48 48) u112 112),Z7818,Z612⟩,⟨(R Z1498 u77 77),(R Z5326 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2308,Z6330,Z2308,Z2308⟩,⟨(R Z3181 u64 64),(R Z7181 u77 77),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4632,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6646,Z2605,Z2605⟩,⟨Z3418,(R Z7305 u77 77),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R Z7380 u77 77),(R u1 Z10 1)⟩,⟨Z914,(R (R Z4670 u48 48) u112 112),Z914,Z914⟩,⟨Z1787,(R (R Z5567 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2665,(R (R Z6747 u64 64) u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3730,Z7499,(R u1 Z180 1)⟩,⟨Z1121,Z5064,Z1121,Z1121⟩,⟨Z1986,(R (R Z5840 u48 48) u112 112),Z1986,Z1986⟩,⟨(R u117 Z2784 117),Z6938,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,Z7720,(R u1 Z389 1)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5207,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2191,(R Z6118 u74 74),Z2191,Z2191⟩,⟨(R u57 Z3012 57),(R Z7093 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z711,Z4310,(R Z7852 u64 64),Z711⟩,⟨Z1544,Z5391,Z1544,Z1544⟩,⟨Z2415,Z6414,Z2415,Z2415⟩,⟨Z3256,Z7221,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7412,(R u65 Z28 65)⟩,⟨Z966,Z4727,Z966,Z966⟩,⟨(R u4 Z1828 4),Z5685,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z6833,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z256 78),Z3775,Z7555,(R u78 Z256 78)⟩,⟨Z1155,Z5087,Z1155,Z1155⟩,⟨Z2018,(R Z5859 u120 120),Z2018,Z2018⟩,⟨(R u53 Z2821 53),(R Z6991 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z512,Z4125,Z7751,Z512⟩,⟨(R u32 Z1399 32),Z5263,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2223,Z6193,Z2223,Z2223⟩,⟨(R Z3077 u64 64),(R Z7139 u74 74),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z740,(R Z4406 u120 120),Z740,Z740⟩,⟨Z1566,Z5415,Z1566,Z1566⟩,⟨Z2444,(R Z6529 u64 64),Z2444,Z2444⟩,⟨Z3321,Z7259,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,(R Z7449 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4923,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R (R Z5736 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z6871,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,Z3803,(R Z7604 u64 64),Z310⟩,⟨(R u24 Z1195 24),Z5143,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2052 u48 48),Z5974,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7030 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4174 u120 120),Z7785,(R u4 Z557 4)⟩,⟨Z1450,Z5302,Z1450,Z1450⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6288 u77 77),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3104 u122 122),(R Z7165 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u78 Z785 78),Z4536,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 (R u24 Z1608 24) 32),(R Z5473 u91 91),(R u32 (R u24 Z1608 24) 32),(R u32 (R u24 Z1608 24) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6565 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,Z7285,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3684,Z7468,(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z5010,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,(R (R Z5801 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u24 (R u4 Z340 4) 24),Z3860,Z7695,(R u24 (R u4 Z340 4) 24)⟩,⟨Z1290,Z5184,Z1290,Z1290⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6050,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2943 121),(R (R (R Z7067 u64 64) u74 74) u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4230,Z7825,(R Z620 u14 14)⟩,⟨(R u32 Z1502 32),(R (R Z5333 u48 48) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2319,Z6342,Z2319,Z2319⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7187 u64 64) u77 77),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z873,(R (R Z4650 u48 48) u112 112),Z873,Z873⟩,⟨Z1712,(R (R Z5505 u91 91) u120 120),Z1712,Z1712⟩,⟨(R Z2611 u122 122),Z6666,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3425,(R (R Z7319 u64 64) u77 77),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R (R Z7387 u64 64) u77 77),(R u1 Z14 1)⟩,⟨Z922,Z4688,Z922,Z922⟩,⟨Z1791,(R (R Z5571 u48 48) u112 112),Z1791,Z1791⟩,⟨Z2670,(R Z6763 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z202 65),Z3737,Z7520,(R u65 Z202 65)⟩,⟨(R Z1125 u88 88),Z5071,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2000,(R (R Z5844 u48 48) u112 112),Z2000,Z2000⟩,⟨(R u117 Z2788 117),(R Z6945 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3959 u120 120),(R Z7728 u110 110),(R u1 Z402 1)⟩,⟨Z1347,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1347,Z1347⟩,⟨Z2198,(R Z6134 u74 74),Z2198,Z2198⟩,⟨(R u121 Z3026 121),(R Z7104 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z716,(R (R (R Z4342 u48 48) u91 91) u112 112),Z716,Z716⟩,⟨Z1553,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1553,Z1553⟩,⟨Z2419,Z6440,Z2419,Z2419⟩,⟨Z3260,Z7238,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7421,(R u65 Z32 65)⟩,⟨Z970,Z4905,Z970,Z970⟩,⟨(R u4 Z1836 4),(R (R Z5691 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,(R Z6847 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u78 Z268 78),Z3784,(R Z7565 u64 64),(R u78 Z268 78)⟩,⟨Z1172,(R (R Z5108 u48 48) u112 112),Z1172,Z1172⟩,⟨Z2023,Z5866,Z2023,Z2023⟩,⟨(R u117 Z2845 117),(R Z7000 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z518,Z4135,(R Z7762 u64 64),Z518⟩,⟨(R u32 Z1407 32),(R Z5281 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2233,Z6222,Z2233,Z2233⟩,⟨Z3085,(R Z7150 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z750,Z4415,Z750,Z750⟩,⟨Z1570,(R Z5423 u91 91),Z1570,Z1570⟩,⟨(R Z2448 u112 112),Z6534,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,Z7453,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4945 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z5743 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),(R Z6879 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z321,Z3826,Z7620,Z321⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5161 u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2060,Z6002,Z2060,Z2060⟩,⟨(R u57 Z2922 57),(R Z7036 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4184,(R Z7796 u64 64),(R u4 Z564 4)⟩,⟨Z1473,Z5312,Z1473,Z1473⟩,⟨(R (R Z2268 u42 42) u48 48),Z6306,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7170 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4606 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2576,Z6578,Z2576,Z2576⟩,⟨Z3385,(R Z7291 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,Z7474,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z5036 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R Z5813 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z6915,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3864,Z7702,(R u4 Z347 4)⟩,⟨Z1305,Z5192,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z6066,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z7073 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4239 u120 120),(R Z7832 u64 64),(R u78 Z692 78)⟩,⟨Z1509,Z5355,Z1509,Z1509⟩,⟨(R Z2342 u110 110),Z6358,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3211,Z7194,Z3211,Z3211⟩⟩,⟨⟨Z888,(R (R Z4655 u48 48) u112 112),Z888,Z888⟩,⟨(R Z1736 u42 42),Z5534,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z6680,Z2635,Z2635⟩,⟨Z3441,(R Z7347 u77 77),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7397 u64 64) u77 77),(R u65 Z20 65)⟩,⟨Z941,Z4699,Z941,Z941⟩,⟨(R Z1813 u100 100),(R Z5583 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2677,Z6787,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3743,(R Z7530 u64 64),(R u65 Z214 65)⟩,⟨Z1129,Z5076,Z1129,Z1129⟩,⟨Z2007,(R (R (R Z5848 u48 48) u112 112) u120 120),Z2007,Z2007⟩,⟨(R u53 Z2807 53),Z6961,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z4080,(R Z7732 u64 64),(R (R Z436 u74 74) u77 77)⟩,⟨Z1363,(R Z5220 u91 91),Z1363,Z1363⟩,⟨Z2214,(R (R Z6154 u74 74) u110 110),Z2214,Z2214⟩,⟨(R u121 Z3037 121),(R Z7120 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z720,(R (R Z4356 u91 91) u120 120),Z720,Z720⟩,⟨(R u32 Z1557 32),Z5403,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2425 u48 48),Z6493,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7243,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7436,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z4910,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z5723,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6857,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨Z281,Z3791,Z7586,Z281⟩,⟨(R Z1178 u88 88),Z5130,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2027,(R Z5871 u120 120),Z2027,Z2027⟩,⟨(R u24 Z2866 24),Z7010,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z543 u91 91),Z4148,(R Z7768 u64 64),(R Z543 u91 91)⟩,⟨Z1436,Z5290,Z1436,Z1436⟩,⟨Z2237,(R Z6234 u77 77),Z2237,Z2237⟩,⟨Z3095,(R Z7155 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4486 u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1593,(R Z5429 u91 91),Z1593,Z1593⟩,⟨(R Z2452 u112 112),Z6545,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,(R Z7457 u110 110),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z5750,Z1935,Z1935⟩,⟨(R u117 Z2739 117),(R Z6883 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z328,Z3830,(R Z7626 u64 64),Z328⟩,⟨(R u57 Z1248 57),Z5171,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6024,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2935 121),(R Z7047 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4195 u91 91),Z7806,(R u68 Z581 68)⟩,⟨Z1484,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1484,Z1484⟩,⟨(R u106 Z2284 106),Z6316,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7177 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R (R Z5488 u48 48) u91 91) u112 112),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2585,(R Z6600 u64 64),Z2585,Z2585⟩,⟨Z3412,(R Z7298 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R Z7478 u64 64),(R u68 Z165 68)⟩,⟨(R u24 Z1088 24),(R (R Z5040 u48 48) u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z1972 u110 110),(R (R Z5821 u48 48) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2756 53),(R Z6924 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,Z7710,(R u68 Z361 68)⟩,⟨Z1313,Z5197,Z1313,Z1313⟩,⟨(R u106 Z2164 106),Z6090,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),(R (R Z7078 u74 74) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),(R (R Z4285 u48 48) u112 112),(R (R Z7839 u64 64) u110 110),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110)⟩,⟨Z1518,(R (R Z5366 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2356,Z6378,Z2356,Z2356⟩,⟨(R Z3235 u64 64),Z7199,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z897,(R (R (R Z4660 u48 48) u112 112) u120 120),Z897,Z897⟩,⟨Z1744,(R (R Z5552 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2647,(R Z6712 u64 64),Z2647,Z2647⟩,⟨Z3462,(R Z7356 u77 77),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R Z7368 u77 77),(R u1 Z5 1)⟩,⟨Z908,(R (R Z4666 u48 48) u112 112),Z908,Z908⟩,⟨Z1770,(R (R Z5559 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2660,(R Z6733 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3726,(R Z7487 u64 64),(R (R u68 Z174 68) u100 100)⟩,⟨Z1110,(R Z5058 u91 91),Z1110,Z1110⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6933,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3879,Z7716,(R u68 Z378 68)⟩,⟨(R Z1336 u122 122),Z5203,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z6110 u74 74),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z3003 57),(R Z7087 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z708,(R Z4300 u120 120),(R Z7848 u64 64),Z708⟩,⟨Z1535,Z5388,Z1535,Z1535⟩,⟨Z2412,Z6406,Z2412,Z2412⟩,⟨Z3245,Z7213,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,Z7405,(R u65 Z25 65)⟩,⟨Z950,(R Z4719 u120 120),Z950,Z950⟩,⟨(R u4 Z1822 4),(R (R Z5673 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z6815,Z2684,Z2684⟩⟩,⟨⟨Z251,Z3754,Z7549,Z251⟩,⟨(R u24 Z1136 24),(R Z5084 u120 120),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2013,Z5855,Z2013,Z2013⟩,⟨(R u53 Z2818 53),Z6986,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,(R Z4108 u120 120),(R Z7740 u64 64),Z493⟩,⟨Z1394,(R Z5254 u120 120),Z1394,Z1394⟩,⟨Z2220,(R (R Z6166 u64 64) u74 74),Z2220,Z2220⟩,⟨(R Z3073 u64 64),(R Z7131 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4394 u48 48) u112 112),Z737,Z737⟩,⟨(R u32 Z1563 32),Z5410,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2441,Z6522,Z2441,Z2441⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7254,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,(R Z7443 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 (R u4 Z989 4) 24),Z4918,(R u24 (R u4 Z989 4) 24),(R u24 (R u4 Z989 4) 24)⟩,⟨(R u117 Z1900 117),Z5731,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),(R Z6868 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z303,Z3797,Z7599,Z303⟩,⟨(R u24 Z1186 24),Z5140,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2034,Z5962,Z2034,Z2034⟩,⟨(R u57 Z2914 57),Z7024,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4165,Z7782,(R u4 Z551 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5296 u48 48) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2242,(R Z6254 u77 77),Z2242,Z2242⟩,⟨(R Z3100 u122 122),(R Z7160 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u32 Z764 32),Z4508,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5459 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6557,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,Z7280,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,Z7462,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z4995 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1947,Z1947⟩,⟨(R u117 Z2744 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3854,Z7689,Z334⟩,⟨(R u121 Z1280 121),(R (R Z5176 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R Z6038 u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R (R Z7053 u74 74) u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z615,(R (R Z4226 u48 48) u112 112),Z7820,Z615⟩,⟨(R Z1499 u77 77),Z5329,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2310,(R Z6334 u110 110),Z2310,Z2310⟩,⟨(R Z3182 u64 64),(R Z7182 u77 77),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4634 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),(R Z6650 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3420,(R (R Z7306 u64 64) u77 77),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R (R Z7384 u77 77) u110 110),(R u1 Z11 1)⟩,⟨Z915,(R (R Z4672 u48 48) u112 112),Z915,Z915⟩,⟨Z1788,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1788,Z1788⟩,⟨Z2666,Z6758,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),Z3732,Z7512,(R u1 Z186 1)⟩,⟨Z1122,Z5065,Z1122,Z1122⟩,⟨Z1995,(R (R Z5841 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2785 117),Z6940,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,Z7721,(R u1 Z392 1)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5208 u91 91),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2193,(R Z6126 u74 74),Z2193,Z2193⟩,⟨(R u57 Z3013 57),(R (R Z7094 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z712,Z4311,Z712,Z712⟩,⟨(R u78 Z1545 78),Z5395,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2416,Z6422,Z2416,Z2416⟩,⟨Z3257,Z7224,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7414,(R u65 Z29 65)⟩,⟨(R Z967 u91 91),Z4730,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),(R (R Z5687 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z6837,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z262 78),Z3776,(R Z7556 u64 64),(R u78 Z262 78)⟩,⟨Z1166,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1166,Z1166⟩,⟨Z2020,Z5860,Z2020,Z2020⟩,⟨(R u53 Z2822 53),Z6995,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z514,Z4127,(R Z7753 u64 64),Z514⟩,⟨(R u32 Z1401 32),(R Z5264 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨(R Z3078 u64 64),(R Z7143 u74 74),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z741,(R Z4407 u120 120),Z741,Z741⟩,⟨Z1567,Z5417,Z1567,Z1567⟩,⟨Z2445,(R Z6530 u64 64),Z2445,Z2445⟩,⟨Z3323,Z7262,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7450,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4930 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R (R Z5737 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),Z6872,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z315,Z3806,Z7615,Z315⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5145,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2053,Z5978,Z2053,Z2053⟩,⟨(R u57 Z2919 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4175 u120 120),(R Z7786 u64 64),(R u4 Z560 4)⟩,⟨Z1469,Z5305,Z1469,Z1469⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6292 u64 64) u77 77),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7166 u64 64) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4548,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 (R u24 Z1611 24) 32),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R Z7286 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3686,Z7471,(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R Z5022 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z5806,Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z6908,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R Z7696 u64 64),(R u4 Z341 4)⟩,⟨Z1299,Z5186,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6058,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),(R Z7068 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4232,(R Z7826 u64 64),(R Z621 u14 14)⟩,⟨(R u32 Z1504 32),Z5338,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2320,Z6344,Z2320,Z2320⟩,⟨(R Z3206 u122 122),Z7191,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z882,(R (R Z4651 u48 48) u112 112),Z882,Z882⟩,⟨Z1718,(R Z5506 u91 91),Z1718,Z1718⟩,⟨Z2613,(R Z6669 u64 64),Z2613,Z2613⟩,⟨Z3427,(R Z7329 u77 77),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R Z7390 u77 77),(R u1 Z15 1)⟩,⟨Z935,(R Z4694 u120 120),Z935,Z935⟩,⟨Z1802,(R Z5573 u120 120),Z1802,Z1802⟩,⟨Z2671,(R Z6773 u77 77),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3738,(R Z7521 u64 64),(R u65 Z207 65)⟩,⟨(R Z1126 u88 88),Z5072,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2001,(R (R Z5845 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2789 117),Z6956,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4055,(R (R Z7729 u64 64) u110 110),(R u1 Z405 1)⟩,⟨Z1349,(R Z5216 u91 91),Z1349,Z1349⟩,⟨Z2207,(R Z6142 u74 74),Z2207,Z2207⟩,⟨(R u121 Z3027 121),(R Z7105 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z717,(R (R (R Z4344 u48 48) u91 91) u112 112),Z717,Z717⟩,⟨(R u32 Z1554 32),(R (R Z5400 u48 48) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2420,Z6442,Z2420,Z2420⟩,⟨Z3261,Z7239,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R Z7422 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4906 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z5692 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6850,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z269 78),Z3786,(R Z7566 u64 64),(R u78 Z269 78)⟩,⟨Z1174,Z5113,Z1174,Z1174⟩,⟨Z2024,Z5868,Z2024,Z2024⟩,⟨(R u117 Z2846 117),Z7003,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z532,Z4136,(R Z7763 u110 110),Z532⟩,⟨(R u32 Z1413 32),Z5283,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2234,Z6224,Z2234,Z2234⟩,⟨Z3086,(R (R Z7151 u64 64) u74 74),Z3086,Z3086⟩⟩,⟨⟨Z751,Z4416,Z751,Z751⟩,⟨Z1571,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1571,Z1571⟩,⟨(R Z2449 u112 112),Z6537,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,Z7454,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1018 u88 88),(R Z4948 u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u117 Z1917 117),Z5744,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z322,Z3827,Z7621,Z322⟩,⟨Z1235,Z5164,Z1235,Z1235⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6006,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2927 57),(R (R Z7037 u74 74) u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4187,Z7797,(R u4 Z566 4)⟩,⟨Z1474,(R Z5313 u91 91),Z1474,Z1474⟩,⟨(R u106 Z2271 106),Z6309,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7171 u64 64) u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4607 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1618 32),(R Z5483 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2581,Z6592,Z2581,Z2581⟩,⟨Z3386,(R Z7292 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,(R Z7475 u110 110),(R u68 Z161 68)⟩,⟨Z1070,(R (R Z5037 u48 48) u112 112),Z1070,Z1070⟩,⟨Z1966,(R (R Z5817 u48 48) u112 112),Z1966,Z1966⟩,⟨Z2753,(R Z6916 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u24 (R u4 Z351 4) 24),Z3866,Z7703,(R u24 (R u4 Z351 4) 24)⟩,⟨Z1310,(R Z5193 u91 91),Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R Z7074 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R Z4240 u120 120),Z7835,(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨(R u32 Z1511 32),(R (R Z5356 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6361,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨(R Z3232 u64 64),Z7195,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z890,(R (R Z4656 u48 48) u112 112),Z890,Z890⟩,⟨(R Z1737 u42 42),(R (R Z5535 u48 48) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2639,Z6702,Z2639,Z2639⟩,⟨Z3443,(R Z7350 u77 77),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7398,(R u65 Z21 65)⟩,⟨Z942,Z4704,Z942,Z942⟩,⟨(R Z1814 u100 100),Z5586,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,(R Z6792 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R Z225 u77 77),Z3745,Z7533,(R Z225 u77 77)⟩,⟨(R u24 Z1130 24),Z5077,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2008,(R (R (R Z5849 u48 48) u112 112) u120 120),Z2008,Z2008⟩,⟨(R u53 Z2808 53),Z6968,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4092,Z7734,(R (R Z462 u14 14) u42 42)⟩,⟨Z1364,(R Z5221 u91 91),Z1364,Z1364⟩,⟨Z2215,(R Z6158 u74 74),Z2215,Z2215⟩,⟨(R u121 Z3039 121),(R Z7122 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z722,(R Z4359 u91 91),Z722,Z722⟩,⟨(R u32 Z1558 32),(R Z5404 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2426 u48 48),Z6494,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7245,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z7437,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u24 (R u4 Z982 4) 24),Z4912,(R u24 (R u4 Z982 4) 24),(R u24 (R u4 Z982 4) 24)⟩,⟨(R u53 Z1877 53),(R (R Z5725 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2718 u100 100) u120 120),(R Z6862 u64 64),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨Z290,Z3792,(R Z7587 u64 64),Z290⟩,⟨(R Z1179 u88 88),(R (R Z5131 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2028,Z5903,Z2028,Z2028⟩,⟨(R u24 Z2869 24),(R Z7015 u64 64),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4161 u48 48) u112 112),Z7776,(R Z544 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5292 u48 48) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2238,(R Z6238 u77 77),Z2238,Z2238⟩,⟨Z3096,(R Z7156 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R Z755 u77 77),(R (R Z4488 u48 48) u112 112),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1594,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1594,Z1594⟩,⟨Z2453,Z6546,Z2453,Z2453⟩,⟨Z3353,Z7276,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3645,Z7458,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4963 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R Z6885 u74 74) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z329,Z3833,(R Z7627 u110 110),Z329⟩,⟨(R u121 Z1268 121),(R (R Z5172 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6026 u64 64),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2936 121),(R Z7048 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4196 u91 91),(R Z7807 u64 64),(R u68 Z589 68)⟩,⟨Z1495,(R Z5321 u91 91),Z1495,Z1495⟩,⟨(R (R Z2293 u100 100) u112 112),Z6322,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3158,(R Z7178 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),Z4617,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6630,Z2598,Z2598⟩,⟨Z3413,(R Z7299 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z7481,(R u68 Z166 68)⟩,⟨(R u24 Z1090 24),(R (R Z5041 u48 48) u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z1973,(R (R Z5822 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u53 Z2757 53),(R Z6925 u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R Z7711 u64 64),(R u68 Z365 68)⟩,⟨Z1315,Z5199,Z1315,Z1315⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6094,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z2999,(R Z7079 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4286 u48 48) u112 112),(R Z7841 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1531,Z5371,Z1531,Z1531⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6386 u110 110),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3237,Z7200,Z3237,Z3237⟩⟩,⟨⟨Z899,(R (R Z4662 u48 48) u112 112),Z899,Z899⟩,⟨(R u106 Z1746 106),Z5554,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2648,Z6716,Z2648,Z2648⟩,⟨Z3469,(R Z7359 u77 77),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R (R Z7369 u64 64) u77 77),(R u1 Z8 1)⟩,⟨Z911,(R (R Z4667 u48 48) u112 112),Z911,Z911⟩,⟨Z1773,Z5564,Z1773,Z1773⟩,⟨Z2661,(R Z6742 u74 74),Z2661,Z2661⟩⟩,⟨⟨Z175,Z3727,(R Z7488 u64 64),Z175⟩,⟨Z1119,Z5059,Z1119,Z1119⟩,⟨Z1982,(R (R Z5838 u48 48) u112 112),Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z6935,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z384 u88 88),Z3880,(R Z7717 u64 64),(R Z384 u88 88)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5204 u120 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2189,(R Z6112 u74 74),Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z7089 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z709,Z4303,(R (R Z7850 u64 64) u110 110),Z709⟩,⟨(R u78 Z1536 78),Z5389,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2413,Z6409,Z2413,Z2413⟩,⟨Z3246,(R Z7214 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3568,Z7409,(R u65 Z26 65)⟩,⟨Z956,(R Z4720 u120 120),Z956,Z956⟩,⟨(R u4 Z1825 4),(R (R Z5680 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,Z6816,Z2689,Z2689⟩⟩,⟨⟨(R Z253 u14 14),Z3756,(R Z7551 u64 64),(R Z253 u14 14)⟩,⟨(R u24 Z1137 24),Z5085,(R u24 Z1137 24),(R u24 Z1137 24)⟩,⟨Z2014,Z5856,Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z6989,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z499,Z4122,Z7742,Z499⟩,⟨(R u32 Z1395 32),(R (R Z5261 u48 48) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2221,(R (R Z6168 u64 64) u74 74),Z2221,Z2221⟩,⟨(R Z3074 u64 64),(R Z7135 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z738,(R (R Z4395 u48 48) u112 112),Z738,Z738⟩,⟨Z1564,Z5411,Z1564,Z1564⟩,⟨Z2442,Z6526,Z2442,Z2442⟩,⟨Z3317,Z7255,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7444,Z88⟩,⟨(R u4 Z990 4),Z4920,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z6869,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,Z3799,Z7602,Z304⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5141 u48 48) u112 112),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2040,(R Z5966 u77 77),Z2040,Z2040⟩,⟨(R u57 Z2916 57),Z7025,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4167,(R Z7783 u110 110),(R u4 Z554 4)⟩,⟨(R Z1446 u96 96),(R (R Z5297 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2250,(R Z6266 u77 77),Z2250,Z2250⟩,⟨(R Z3101 u122 122),(R Z7161 u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u32 Z766 32),Z4524,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5462 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6561,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z7281,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3682,Z7466,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z5000,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R (R Z5799 u48 48) u112 112),Z1948,Z1948⟩,⟨(R u117 Z2745 117),(R Z6901 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,Z7691,(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),(R (R Z5177 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2102 57),Z6042,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R (R Z7062 u74 74) u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,(R (R Z4227 u48 48) u112 112),Z7821,Z618⟩,⟨Z1500,Z5331,Z1500,Z1500⟩,⟨Z2316,Z6338,Z2316,Z2316⟩,⟨Z3183,(R Z7185 u77 77),Z3183,Z3183⟩⟩,⟨⟨Z859,Z4641,Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5497 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),Z6654,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3422,(R Z7314 u77 77),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7385 u77 77),(R u1 Z12 1)⟩,⟨Z916,(R Z4678 u120 120),Z916,Z916⟩,⟨Z1789,(R (R Z5569 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2667,Z6761,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z187 1),Z3733,Z7513,(R u1 Z187 1)⟩,⟨(R Z1123 u88 88),(R (R Z5066 u48 48) u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1998,(R (R Z5842 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2786 117),Z6943,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3884,(R Z7722 u64 64),(R u1 Z396 1)⟩,⟨Z1343,(R Z5210 u91 91),Z1343,Z1343⟩,⟨Z2194,(R Z6129 u74 74),Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z7097 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z713,(R Z4315 u91 91),Z713,Z713⟩,⟨(R u78 Z1546 78),Z5396,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2417,Z6426,Z2417,Z2417⟩,⟨Z3258,Z7225,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7417,(R u65 Z30 65)⟩,⟨(R Z968 u91 91),Z4732,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2696,(R Z6838 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u78 Z263 78),Z3778,(R Z7560 u64 64),(R u78 Z263 78)⟩,⟨Z1167,(R (R Z5098 u91 91) u120 120),Z1167,Z1167⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨(R u117 Z2843 117),(R Z6997 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,Z4128,Z7757,Z515⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨Z3083,(R (R Z7144 u64 64) u74 74),Z3083,Z3083⟩⟩,⟨⟨Z748,(R Z4408 u120 120),Z748,Z748⟩,⟨Z1568,(R Z5419 u91 91),Z1568,Z1568⟩,⟨Z2446,(R Z6532 u64 64),Z2446,Z2446⟩,⟨Z3325,Z7263,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,Z7451,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4933 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),Z5740,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2731 53),(R Z6873 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z316,Z3809,Z7616,Z316⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5146,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2055 u48 48),Z5986,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2920 57),Z7034,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4176 u120 120),(R (R Z7793 u64 64) u110 110),(R u4 Z561 4)⟩,⟨Z1470,(R Z5308 u120 120),Z1470,Z1470⟩,⟨(R (R Z2265 u42 42) u48 48),Z6294,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7168 u74 74) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4594 u48 48) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1612 32),(R Z5476 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,(R Z6568 u64 64),Z2560,Z2560⟩,⟨Z3382,(R (R Z7289 u64 64) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,Z7472,(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z5029 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z6909,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3862,Z7698,(R u4 Z345 4)⟩,⟨Z1300,(R Z5188 u120 120),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6061,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7071 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z622 u14 14),Z4236,(R (R Z7829 u64 64) u110 110),(R Z622 u14 14)⟩,⟨Z1505,Z5339,Z1505,Z1505⟩,⟨Z2321,(R Z6346 u64 64),Z2321,Z2321⟩,⟨(R (R Z3207 u110 110) u122 122),Z7192,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z885,(R (R Z4652 u48 48) u112 112),Z885,Z885⟩,⟨Z1724,(R (R Z5525 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2623,(R Z6670 u64 64),Z2623,Z2623⟩,⟨Z3428,(R Z7330 u77 77),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,(R (R (R Z7394 u64 64) u77 77) u110 110),(R u1 Z17 1)⟩,⟨Z938,(R Z4695 u120 120),Z938,Z938⟩,⟨Z1805,Z5576,Z1805,Z1805⟩,⟨Z2672,(R Z6777 u77 77),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3739,Z7525,(R u65 Z208 65)⟩,⟨Z1127,(R Z5073 u91 91),Z1127,Z1127⟩,⟨Z2003,(R (R Z5846 u48 48) u112 112),Z2003,Z2003⟩,⟨(R Z2805 u120 120),Z6957,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4056,Z7730,(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5218 u91 91) u120 120),Z1358,Z1358⟩,⟨Z2210,(R Z6146 u74 74),Z2210,Z2210⟩,⟨(R u121 Z3028 121),(R (R Z7106 u64 64) u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z718,(R (R Z4354 u91 91) u120 120),Z718,Z718⟩,⟨(R u32 Z1555 32),(R (R Z5401 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2421,(R Z6446 u64 64),Z2421,Z2421⟩,⟨Z3263,Z7241,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7434,(R u65 Z34 65)⟩,⟨(R u24 (R u4 Z976 4) 24),Z4907,(R u24 (R u4 Z976 4) 24),(R u24 (R u4 Z976 4) 24)⟩,⟨(R u4 Z1838 4),Z5696,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6854,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z274 78),Z3787,Z7582,(R u78 Z274 78)⟩,⟨(R Z1176 u88 88),Z5114,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2025,(R Z5869 u120 120),Z2025,Z2025⟩,⟨(R u117 Z2847 117),Z7007,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4143,(R (R Z7765 u64 64) u110 110),(R Z540 u91 91)⟩,⟨Z1418,(R (R Z5285 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2235,Z6226,Z2235,Z2235⟩,⟨Z3087,(R Z7152 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R Z752 u77 77),Z4418,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1572,(R (R Z5427 u91 91) u120 120),Z1572,Z1572⟩,⟨(R Z2450 u112 112),Z6541,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3341,(R Z7271 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,Z7455,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4949,Z1023,Z1023⟩,⟨Z1919,Z5745,Z1919,Z1919⟩,⟨(R u117 Z2737 117),Z6881,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,Z3828,(R Z7622 u64 64),Z323⟩,⟨(R u57 Z1239 57),(R (R Z5165 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6018,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2928 57),(R Z7038 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4192,Z7801,(R u68 Z577 68)⟩,⟨Z1475,(R Z5316 u91 91),Z1475,Z1475⟩,⟨(R u106 Z2272 106),Z6310,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7172 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4608 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z5485 u91 91),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨Z2582,Z6594,Z2582,Z2582⟩,⟨Z3388,(R Z7296 u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3716,Z7476,(R u68 Z162 68)⟩,⟨Z1076,(R (R (R Z5038 u48 48) u112 112) u120 120),Z1076,Z1076⟩,⟨Z1969,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1969,Z1969⟩,⟨(R u53 Z2754 53),(R Z6917 u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R Z7704 u64 64),(R u4 Z352 4)⟩,⟨Z1311,Z5194,Z1311,Z1311⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R Z7075 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),Z4248,(R Z7836 u64 64),(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110)⟩,⟨(R u32 Z1513 32),(R Z5359 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6362,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨(R Z3233 u64 64),Z7196,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z891,(R (R (R Z4658 u48 48) u112 112) u120 120),Z891,Z891⟩,⟨(R Z1738 u42 42),Z5536,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2644,(R Z6708 u64 64),Z2644,Z2644⟩,⟨Z3445,(R Z7351 u77 77),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7400,(R u65 Z22 65)⟩,⟨Z943,(R Z4714 u120 120),Z943,Z943⟩,⟨(R Z1815 u100 100),(R (R Z5656 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2679,Z6798,Z2679,Z2679⟩⟩,⟨⟨Z228,Z3749,Z7537,Z228⟩,⟨(R u24 Z1132 24),Z5079,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2009,(R (R Z5850 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u53 Z2809 53),(R Z6970 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4094 u48 48) u112 112),Z7735,(R Z464 u42 42)⟩,⟨Z1365,(R (R Z5228 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2216,(R Z6160 u74 74),Z2216,Z2216⟩,⟨Z3052,(R Z7126 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z723,(R Z4364 u91 91),Z723,Z723⟩,⟨(R u32 Z1559 32),Z5406,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2438,Z6498,Z2438,Z2438⟩,⟨(R (R Z3313 u96 96) u112 112),Z7246,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7438,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4914 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5726,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z6863,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z296,Z3793,Z7594,Z296⟩,⟨(R Z1180 u88 88),(R Z5134 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2029,Z5914,Z2029,Z2029⟩,⟨(R u24 Z2875 24),Z7016,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4162 u48 48) u112 112),Z7779,(R Z545 u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5293 u48 48) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2239,(R Z6242 u77 77),Z2239,Z2239⟩,⟨Z3097,(R (R Z7157 u64 64) u74 74),Z3097,Z3097⟩⟩,⟨⟨Z756,Z4496,Z756,Z756⟩,⟨Z1595,(R (R Z5450 u91 91) u120 120),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6549,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z7277 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3647,Z7459,(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),(R (R Z4972 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1939,(R (R Z5789 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R Z6886 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z330,Z3835,(R Z7631 u64 64),Z330⟩,⟨(R u121 Z1270 121),(R (R Z5173 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z7050 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4198,(R (R Z7814 u64 64) u110 110),(R u68 Z590 68)⟩,⟨(R Z1496 u77 77),(R Z5322 u91 91),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2295,Z6326,Z2295,Z2295⟩,⟨(R Z3179 u64 64),(R Z7179 u77 77),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4622 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2599,Z6634,Z2599,Z2599⟩,⟨Z3415,(R Z7301 u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3722,(R Z7483 u110 110),(R u68 Z168 68)⟩,⟨Z1093,(R Z5053 u120 120),Z1093,Z1093⟩,⟨(R Z1974 u110 110),Z5830,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2758 53),(R Z6926 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3876,Z7712,(R u68 Z367 68)⟩,⟨Z1316,Z5200,Z1316,Z1316⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z6098 u64 64),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z3000 57),(R Z7080 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z705,(R (R Z4287 u48 48) u112 112),(R Z7842 u64 64),Z705⟩,⟨(R u78 Z1532 78),Z5382,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6390,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3242,(R Z7201 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z901,(R (R Z4663 u48 48) u112 112),Z901,Z901⟩,⟨(R u106 Z1755 106),(R Z5555 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,Z6725,Z2649,Z2649⟩,⟨Z3470,(R (R Z7361 u64 64) u77 77),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7371 u77 77),(R u1 Z9 1)⟩,⟨Z913,(R (R Z4668 u48 48) u112 112),Z913,Z913⟩,⟨Z1782,(R (R Z5566 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2663,(R Z6746 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3729,Z7498,(R u1 Z176 1)⟩,⟨Z1120,Z5061,Z1120,Z1120⟩,⟨Z1984,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z6937,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3881,(R Z7719 u110 110),Z387⟩,⟨(R (R Z1338 u74 74) u122 122),Z5206,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2190,(R Z6114 u74 74),Z2190,Z2190⟩,⟨(R u57 Z3011 57),(R Z7092 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,Z4308,(R (R Z7851 u64 64) u110 110),Z710⟩,⟨(R u78 Z1543 78),(R (R Z5390 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2414,Z6410,Z2414,Z2414⟩,⟨Z3247,Z7220,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R Z7410 u64 64),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),Z4724,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5683 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,Z6830,Z2690,Z2690⟩⟩,⟨⟨(R Z254 u14 14),Z3763,Z7552,(R Z254 u14 14)⟩,⟨(R u24 Z1139 24),Z5086,(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2016,(R Z5858 u120 120),Z2016,Z2016⟩,⟨(R u53 Z2820 53),Z6990,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z505,Z4124,(R Z7747 u64 64),Z505⟩,⟨Z1398,Z5262,Z1398,Z1398⟩,⟨Z2222,Z6174,Z2222,Z2222⟩,⟨(R Z3075 u64 64),(R (R Z7136 u64 64) u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z739,(R (R Z4396 u48 48) u112 112),Z739,Z739⟩,⟨Z1565,(R Z5414 u120 120),Z1565,Z1565⟩,⟨Z2443,Z6528,Z2443,Z2443⟩,⟨Z3319,(R Z7256 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3616,Z7447,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4922 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R (R Z5735 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),(R Z6870 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z306,Z3801,Z7603,Z306⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5142,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2042,Z5970,Z2042,Z2042⟩,⟨(R u57 Z2917 57),(R Z7026 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4171,Z7784,(R u4 Z555 4)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2252,(R Z6286 u77 77),Z2252,Z2252⟩,⟨(R Z3102 u122 122),(R (R Z7162 u64 64) u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4528 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5463 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6562,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7282 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3683,(R Z7467 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5005 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R (R Z5800 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6902,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,Z7694,(R u4 Z339 4)⟩,⟨Z1288,Z5182,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6046,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2942 121),(R (R Z7066 u74 74) u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,(R (R Z4228 u48 48) u112 112),(R Z7822 u64 64),Z619⟩,⟨(R u32 Z1501 32),Z5332,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨Z3199,(R Z7186 u77 77),Z3199,Z3199⟩⟩,⟨⟨Z864,Z4643,Z864,Z864⟩,⟨Z1706,(R (R Z5504 u91 91) u120 120),Z1706,Z1706⟩,⟨(R Z2610 u122 122),Z6662,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3424,(R Z7318 u77 77),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7386 u77 77),(R u1 Z13 1)⟩,⟨Z917,(R Z4679 u120 120),Z917,Z917⟩,⟨Z1790,(R (R Z5570 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2668,Z6762,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z192 1),Z3735,Z7516,(R u1 Z192 1)⟩,⟨(R Z1124 u88 88),Z5070,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1999,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1999,Z1999⟩,⟨(R u117 Z2787 117),Z6944,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7724,(R u1 Z398 1)⟩,⟨Z1346,(R Z5214 u91 91),Z1346,Z1346⟩,⟨Z2196,(R Z6130 u74 74),Z2196,Z2196⟩,⟨(R u57 Z3015 57),(R Z7101 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z714,(R Z4316 u91 91),Z714,Z714⟩,⟨(R Z1548 u96 96),(R (R Z5397 u48 48) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2418,Z6438,Z2418,Z2418⟩,⟨Z3259,(R Z7226 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,Z7420,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),Z4904,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5690 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2701,Z6846,Z2701,Z2701⟩⟩,⟨⟨Z264,Z3780,(R Z7561 u110 110),Z264⟩,⟨Z1169,(R Z5099 u91 91),Z1169,Z1169⟩,⟨Z2022,(R Z5864 u120 120),Z2022,Z2022⟩,⟨(R u117 Z2844 117),Z6999,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z517,Z4133,(R Z7758 u64 64),Z517⟩,⟨Z1404,(R (R Z5278 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨Z3084,(R Z7146 u74 74),Z3084,Z3084⟩⟩,⟨⟨Z749,Z4411,Z749,Z749⟩,⟨Z1569,(R Z5420 u91 91),Z1569,Z1569⟩,⟨Z2447,Z6533,Z2447,Z2447⟩,⟨Z3331,(R Z7264 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R Z7452 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4937 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z5741,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6876,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z317,Z3823,(R Z7617 u64 64),Z317⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5158 u48 48) u112 112),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2056 u48 48),Z5989,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7035 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4179,(R Z7795 u64 64),(R u4 Z563 4)⟩,⟨Z1471,(R Z5309 u120 120),Z1471,Z1471⟩,⟨(R Z2266 u42 42),Z6298,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z811,(R (R Z4596 u48 48) u112 112),Z811,Z811⟩,⟨(R u32 (R u24 Z1614 24) 32),(R Z5479 u91 91),(R u32 (R u24 Z1614 24) 32),(R u32 (R u24 Z1614 24) 32)⟩,⟨Z2575,Z6577,Z2575,Z2575⟩,⟨Z3384,Z7290,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R Z7473 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5034,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R Z5812 u120 120),Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z6914,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u24 (R u4 Z346 4) 24),Z3863,Z7699,(R u24 (R u4 Z346 4) 24)⟩,⟨Z1302,(R Z5189 u120 120),Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6062,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7072 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4238 u120 120),(R Z7831 u64 64),(R Z623 u14 14)⟩,⟨Z1507,Z5352,Z1507,Z1507⟩,⟨Z2332,(R Z6348 u64 64),Z2332,Z2332⟩,⟨(R (R Z3209 u110 110) u122 122),Z7193,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z887,(R (R Z4654 u48 48) u112 112),Z887,Z887⟩,⟨(R Z1734 u42 42),Z5530,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,(R Z6672 u64 64),Z2634,Z2634⟩,⟨Z3430,(R Z7344 u77 77),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z7396 u64 64) u77 77),(R u1 Z18 1)⟩,⟨Z940,(R Z4696 u120 120),Z940,Z940⟩,⟨Z1808,(R Z5582 u120 120),Z1808,Z1808⟩,⟨Z2674,Z6784,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),Z3741,Z7529,(R u65 Z213 65)⟩,⟨(R Z1128 u88 88),Z5074,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2004,(R (R (R Z5847 u48 48) u112 112) u120 120),Z2004,Z2004⟩,⟨Z2806,(R Z6958 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z4067,(R Z7731 u64 64),(R u65 Z428 65)⟩,⟨Z1362,(R Z5219 u91 91),Z1362,Z1362⟩,⟨Z2212,(R Z6148 u74 74),Z2212,Z2212⟩,⟨(R u121 Z3036 121),(R Z7118 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z719,(R (R Z4355 u91 91) u120 120),Z719,Z719⟩,⟨(R u32 Z1556 32),(R (R Z5402 u48 48) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2423 u48 48),(R Z6448 u64 64),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3291,Z7242,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z7435,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4909,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R (R Z5718 u48 48) u112 112),Z1871,Z1871⟩,⟨(R Z2716 u100 100),(R Z6855 u64 64),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z277,Z3789,Z7585,Z277⟩,⟨(R Z1177 u88 88),Z5127,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2026,(R Z5870 u120 120),Z2026,Z2026⟩,⟨(R u117 Z2848 117),(R Z7008 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z541,Z4144,(R Z7767 u64 64),Z541⟩,⟨Z1435,(R Z5288 u120 120),Z1435,Z1435⟩,⟨Z2236,(R Z6230 u64 64),Z2236,Z2236⟩,⟨Z3088,(R Z7153 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R Z753 u77 77),Z4419,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1573,(R Z5428 u91 91),Z1573,Z1573⟩,⟨(R Z2451 u112 112),Z6542,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3351,Z7272,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3642,Z7456,(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),(R Z4954 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z5748 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z6882 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z327,Z3829,Z7625,Z327⟩,⟨(R u57 Z1242 57),(R Z5168 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6022,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2929 57),(R Z7042 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4194 u91 91),(R Z7802 u64 64),(R u68 Z580 68)⟩,⟨Z1478,(R Z5319 u91 91),Z1478,Z1478⟩,⟨Z2278,Z6314,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7173 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4613,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5486 u91 91),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2583,Z6596,Z2583,Z2583⟩,⟨Z3390,(R Z7297 u77 77),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,Z7477,(R u68 Z164 68)⟩,⟨(R u24 Z1087 24),(R (R Z5039 u48 48) u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z1971 u110 110),(R (R Z5820 u48 48) u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2755 53),(R Z6923 u77 77),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u24 (R u4 Z353 4) 24),Z3873,Z7706,(R u24 (R u4 Z353 4) 24)⟩,⟨Z1312,Z5196,Z1312,Z1312⟩,⟨(R u121 Z2128 121),(R Z6086 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),(R Z7076 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),Z4251,(R Z7837 u110 110),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110)⟩,⟨(R u32 Z1515 32),Z5365,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2347 u77 77),Z6374,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3234 u64 64),Z7197,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z895,(R (R (R Z4659 u48 48) u112 112) u120 120),Z895,Z895⟩,⟨(R u106 Z1743 106),Z5540,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2645,(R Z6710 u64 64),Z2645,Z2645⟩,⟨Z3446,(R (R Z7352 u64 64) u77 77),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7401,(R u65 Z23 65)⟩,⟨Z944,(R Z4716 u120 120),Z944,Z944⟩,⟨(R Z1816 u100 100),Z5660,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2680,Z6803,Z2680,Z2680⟩⟩,⟨⟨(R Z249 u14 14),Z3750,Z7543,(R Z249 u14 14)⟩,⟨(R u24 Z1134 24),Z5080,(R u24 Z1134 24),(R u24 Z1134 24)⟩,⟨Z2010,(R (R Z5851 u48 48) u112 112),Z2010,Z2010⟩,⟨(R u53 Z2810 53),Z6983,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4096 u48 48) u112 112),Z7738,(R (R Z465 u14 14) u42 42)⟩,⟨Z1366,Z5234,Z1366,Z1366⟩,⟨Z2217,(R Z6162 u74 74),Z2217,Z2217⟩,⟨Z3068,(R (R Z7127 u64 64) u74 74),Z3068,Z3068⟩⟩,⟨⟨Z728,(R Z4367 u91 91),Z728,Z728⟩,⟨(R u32 Z1560 32),Z5407,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2439,Z6510,Z2439,Z2439⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7247 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7441,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4916,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5729,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6866,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z301,Z3794,Z7595,Z301⟩,⟨Z1181,Z5135,Z1181,Z1181⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u24 Z2878 24),Z7019,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z546,(R (R Z4163 u48 48) u112 112),Z7780,Z546⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5294 u48 48) u112 112) u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2240,(R Z6250 u77 77),Z2240,Z2240⟩,⟨Z3098,(R Z7158 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R Z757 u77 77),(R Z4498 u120 120),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1599,(R Z5456 u91 91),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6553 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3651,(R Z7460 u64 64),(R u4 Z147 4)⟩,⟨Z1044,(R Z4975 u120 120),Z1044,Z1044⟩,⟨Z1942,Z5794,Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z6895 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z332,Z3837,(R Z7632 u64 64),Z332⟩,⟨(R u121 Z1271 121),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6030 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7051 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4199,(R Z7816 u64 64),(R u68 Z592 68)⟩,⟨(R Z1497 u77 77),(R Z5325 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2299,Z6328,Z2299,Z2299⟩,⟨(R Z3180 u64 64),(R Z7180 u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4624 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6642,Z2602,Z2602⟩,⟨Z3417,(R Z7304 u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3724,(R (R Z7485 u64 64) u110 110),(R u68 Z169 68)⟩,⟨Z1107,Z5056,Z1107,Z1107⟩,⟨(R Z1975 u110 110),Z5831,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2759 53),(R Z6929 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3877,Z7713,(R u68 Z371 68)⟩,⟨Z1319,(R (R Z5201 u48 48) u112 112),Z1319,Z1319⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6100 u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z3001 57),(R (R Z7081 u64 64) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z706,(R (R Z4288 u48 48) u112 112),(R (R Z7845 u64 64) u110 110),Z706⟩,⟨Z1533,(R (R Z5383 u48 48) u112 112),Z1533,Z1533⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6398 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3243,Z7209,Z3243,Z3243⟩⟩,⟨⟨Z903,(R (R Z4664 u48 48) u112 112),Z903,Z903⟩,⟨(R Z1761 u100 100),Z5556,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z6729,Z2658,Z2658⟩,⟨Z3471,(R Z7364 u77 77),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35689 ok35689)
