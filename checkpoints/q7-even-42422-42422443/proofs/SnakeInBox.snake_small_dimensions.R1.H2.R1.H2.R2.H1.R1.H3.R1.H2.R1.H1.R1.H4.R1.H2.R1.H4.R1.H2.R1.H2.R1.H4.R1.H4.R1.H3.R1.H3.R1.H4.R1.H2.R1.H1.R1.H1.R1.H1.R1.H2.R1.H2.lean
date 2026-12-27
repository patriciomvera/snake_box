import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36114 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 8117540260117842952228) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8043591158634331406380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575921) (lf 76972458213388) (lf 4362575921) (lf 4362575921)) (node (lf 6376054863) (lf 8191048001141289992206) (lf 6376054863) (lf 6376054863))) (node (node (lf 1006739467) (lf 3178821) (lf 7969930293024530235454) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 9371981913024715604014) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 1022407285701640218) (lf 5167996995) (lf 5167996995)) (node (lf 135805324288199) (lf 6493974571253223391252) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (node (lf 106114751766673) (lf 1035944469373550646) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 1022435875017654328) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 8117360108436166410262) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627467) (lf 12885426183) (lf 12550627467) (lf 12550627467)) (node (lf 105565532881048) (lf 1135026961187029068) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798002144061472918) (lf 8117261023746805940236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041811574325428) (lf 8191093047033168429088) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1204359) (lf 3490079) (lf 7969849215037097885734) (lf 1204359)) (node (lf 56628540153895) (lf 9298023798844391161900) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115221553312) (lf 1022418280012775438) (lf 106115221553312) (lf 106115221553312)) (node (lf 778329) (lf 8191093037137563779086) (lf 778329) (lf 778329))) (node (node (lf 42334217707533) (lf 3490125) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 87967574491168) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608659625) (lf 792714902304587796) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12147925139) (lf 3473789) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 9298023806540972556346) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510599237843) (lf 122052435230780) (lf 121510599237843) (lf 121510599237843)) (node (lf 15906709681) (lf 7674701301061115166742) (lf 15906709681) (lf 15906709681))) (node (node (lf 990879889287708812) (lf 14228168788) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1126004372998013082) (lf 139651802185806) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608357357961242) (lf 792710504258076684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072827) (lf 7969822190140798730272) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1220741) (lf 3506479) (lf 1044931877553012784) (lf 1220741)) (node (lf 3825541159) (lf 126455380754476) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 1022408384810631188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 855761998687207438) (lf 827491) (lf 827491))) (node (node (lf 783705509597364358) (lf 3539287) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510375) (lf 9298086853637220974644) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945543) (lf 1022431475628900388) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958125) (lf 6493947550754970746902) (lf 1958125) (lf 1958125))) (node (node (lf 117657945956486) (lf 1144008872278605868) (lf 117657945956486) (lf 117657945956486)) (node (lf 134702591025317) (lf 125356808634426) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1022435875957178438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811059) (lf 6789122479731647971354) (lf 811059) (lf 811059))) (node (node (lf 4228079639) (lf 1035953267681312868) (lf 4228079639) (lf 4228079639)) (node (lf 11658900736126696718380) (lf 8486529212276024311894) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6241869909) (lf 5534689832924518449166) (lf 6241869909) (lf 6241869909)) (node (lf 8523604031) (lf 8560172043696106668064) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598033) (lf 3227961) (lf 8560262128882793775160) (lf 598033)) (node (lf 15637815465) (lf 1144009971319881774) (lf 15637815465) (lf 15637815465)) (node (lf 963883583311200390) (lf 1022407285433204758) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 134705812644037) (lf 8117540248023215046670) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 82209907429036952849072140) (lf 3457381) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8781442908838841073806) (lf 9372080995515052818484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 96763667513392) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 7674566193072293806102) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877015) (lf 125353251864630) (lf 14563877015) (lf 14563877015)) (node (lf 65424633159703) (lf 125357211287616) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 5903597691702104670220) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 8117396139432208695322) (lf 1859763) (lf 1859763))) (node (node (lf 12953329817) (lf 1144052852743716988) (lf 12953329817) (lf 12953329817)) (node (lf 8523341879) (lf 139653278580836) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 7231799294908138962958) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 8560081973902582349860) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8117360117232259432486) (lf 155659)) (node (lf 125906229436579) (lf 837764092583657516) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543137) (lf 1022425976460066828) (lf 4362543137) (lf 4362543137)) (node (lf 140202699612375) (lf 720654009731645454) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812062219) (lf 3293509) (lf 8117459212916736180292) (lf 1812062219)) (node (lf 26941055082509) (lf 837768490630168628) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 124804905009178) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394310) (lf 7674566191972782178324) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 1026940568519524406) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 124807320944700) (lf 14698569875) (lf 14698569875)) (node (lf 1958095) (lf 7010591492808599076886) (lf 1958095) (lf 1958095))) (node (node (lf 981886983751221386) (lf 116557292929100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 16912449612) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 7674566187574735667212) (lf 5973401673) (lf 5973401673)) (node (lf 8523800631) (lf 8191102054232423186464) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335435) (lf 3260709) (lf 8117540261217354580006) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 11543347244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713411) (lf 1022425976594284558) (lf 13624713411) (lf 13624713411)) (node (lf 778273) (lf 6789194530728616263694) (lf 778273) (lf 778273))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 7896071253637961613364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1022425977802244128) (lf 1695823) (lf 1695823)) (node (lf 909421) (lf 936830091722719252) (lf 909421) (lf 909421))) (node (node (lf 14295441557) (lf 3383707) (lf 14295441557) (lf 14295441557)) (node (lf 33538930286629) (lf 1135009369000869946) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785941) (lf 1022424880303865918) (lf 121510330785941) (lf 121510330785941)) (node (lf 130857723297968) (lf 7969876227838769135638) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 120957017686156) (lf 1026938371845161046) (lf 120957017686156) (lf 120957017686156)) (node (lf 35738222026797) (lf 119860995244116) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610379350227) (lf 8117360102938608271372) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072701) (lf 891800691847692320) (lf 2072701) (lf 2072701)))) (node (node (node (lf 122887) (lf 3309873) (lf 8117540266714912718896) (lf 122887)) (node (lf 7046766629) (lf 9372080991117006307372) (lf 7046766629) (lf 7046766629)) (node (lf 125357547602052) (lf 124804502355988) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876195) (lf 990869989521588238) (lf 1876195) (lf 1876195))) (node (node (lf 927837190347636870) (lf 3359067) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524477583) (lf 9371900851529957670964) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1044959919126413348) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941675) (lf 7231817313704694988822) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 11677319175) (lf 2214797335) (lf 2214797335)) (node (lf 1098979476296319140) (lf 138550948364346) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7674566195271317061658) (lf 2056437) (lf 2056437))) (node (node (lf 6375858203) (lf 15435874309) (lf 6375858203) (lf 6375858203)) (node (lf 4362592315) (lf 139652339056726) (lf 4362592315) (lf 4362592315)) (node (lf 68725718605909) (lf 666610814203101198) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443678910) (lf 8191291205416773091360) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 990899676335603772) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 9298023799943902789678) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 82470016352278) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 5682272796012252938260) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14026940559) (lf 3457383) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 12885426230) (lf 1450033) (lf 1450033)) (node (lf 14027440272) (lf 1022424879364341808) (lf 14027440272) (lf 14027440272)) (node (lf 8389500973) (lf 6789140491931134230550) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416458905) (lf 1089590) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 639588116927201292) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 990876586591354906) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422871587) (lf 783720898263105580) (lf 3422871587) (lf 3422871587)) (node (lf 140200686117039) (lf 9372081023002843512934) (lf 140200686117039) (lf 140200686117039)) (node (lf 6376054863) (lf 8117243010447808053262) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 7969822192339821985828) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 855775192826740774) (lf 548883)) (node (lf 125906229502117) (lf 7084387488397454164012) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389089) (lf 1022439170599796748) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610177982670) (lf 7674566188674247294990) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 13624254603) (lf 3227975) (lf 8560262136579375169606) (lf 13624254603)) (node (lf 59926403915789) (lf 1026919677798301748) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 1022431474957811738) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 738671706776043540) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1035953265466703926) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 124807857881148) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911023) (lf 8191183113528157863958) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094669) (lf 1089612) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 9298113889528636407886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564376788) (lf 738667308729532428) (lf 14564376788) (lf 14564376788)) (node (lf 17114783975) (lf 7674638256163890004000) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597603) (lf 3260711) (lf 8560118009296671146032) (lf 1597603)) (node (lf 783718705347707014) (lf 7896161321232462676012) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161633475) (lf 1022435872199081998) (lf 14161633475) (lf 14161633475)) (node (lf 761937) (lf 8191147080333092323342) (lf 761937) (lf 761937))) (node (node (lf 774698310208405636) (lf 3391829) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 1022439171941974048) (lf 52232104501263) (lf 52232104501263)) (node (lf 909411) (lf 7231979442191768993812) (lf 909411) (lf 909411))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 116560715481146) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 1022439173955239998) (lf 134704738771141) (lf 134704738771141)) (node (lf 129757943038128) (lf 7969930271034297679894) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 6375612443) (lf 14362402902) (lf 6375612443) (lf 6375612443)) (node (lf 68723570860077) (lf 9298185950421209350228) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 855760899175579660) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389369917) (lf 999887084515196960) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1171591) (lf 3522869) (lf 936849882932019256) (lf 1171591)) (node (lf 11342766245) (lf 9297969756748374245422) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 1022431474555158548) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 7969849201842958352398) (lf 1876069) (lf 1876069))) (node (node (lf 3288473615) (lf 3490139) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904807) (lf 8486529193584326639668) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 1022421580158320678) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958059) (lf 8191048005539336503318) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 98964972421172) (lf 3825410069) (lf 3825410069)) (node (lf 1098979476296204436) (lf 981890277923455040) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641372183) (lf 990910671921840216) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 6789140494130157486106) (lf 2056439) (lf 2056439))) (node (node (lf 6375858191) (lf 1144040758115811430) (lf 6375858191) (lf 6375858191)) (node (lf 34638576148527) (lf 9371981937213971415130) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369933) (lf 5682272792713718054926) (lf 8389369933) (lf 8389369933)) (node (lf 1040509) (lf 8560280130087163756576) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1187973) (lf 3522875) (lf 990906273405468732) (lf 1187973)) (node (lf 11611234467) (lf 1135002771931103278) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 1022425977131155478) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 6789077440436839301140) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879587985) (lf 3211625) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 622646) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107619411) (lf 1022438073504071728) (lf 6107619411) (lf 6107619411)) (node (lf 1941677) (lf 8191093041535610290198) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 927843786880041018) (lf 1269787) (lf 1269787)) (node (lf 94298575369917379513745432) (lf 13825065036) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804653068487) (lf 666609714691473420) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 8191210137324945391642) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476983971) (lf 9371729710346070769708) (lf 11476983971) (lf 11476983971)) (node (lf 139650863194286) (lf 1022398488668962828) (lf 139650863194286) (lf 139650863194286)) (node (lf 778319) (lf 6493947546356924235790) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 855774093315112996) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 990883183661121574) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8043645201829859950636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624272048) (lf 1022405085873045518) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376104017) (lf 6493992582353198022670) (lf 6376104017) (lf 6376104017))) (node (node (lf 11476885643) (lf 3375437) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 7084387492795500675124) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1022407286104293408) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 8191093040436098662420) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182836929063844724740) (lf 3375485) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 16912449590) (lf 12148170915) (lf 12148170915)) (node (lf 64327135043605) (lf 124809065988156) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040927441) (lf 972859988790181910) (lf 16040927441) (lf 16040927441))) (node (node (lf 14832378005) (lf 13825515598) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276699) (lf 9371927887421373104206) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564360344) (lf 7969732107153134878732) (lf 14564360344) (lf 14564360344)) (node (lf 1024123) (lf 8560081971703559094304) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3457325) (lf 936845484885508144) (lf 172037)) (node (lf 1035923583015338118) (lf 117659287601196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042054213) (lf 1022399588717477908) (lf 55531042054213) (lf 55531042054213)) (node (lf 5973352481) (lf 7674674275065304383502) (lf 5973352481) (lf 5973352481))) (node (node (lf 5301985295) (lf 3408215) (lf 5301985295) (lf 5301985295)) (node (lf 34637770711055) (lf 12080218164) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 90166597746724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811083) (lf 8191345242015231868948) (lf 811083) (lf 811083))) (node (node (lf 118207768879251) (lf 810742494416699399) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 9371909862027747311674) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1022435875822960708) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 8560280124589605617686) (lf 974947) (lf 974947))) (node (node (lf 4228128783) (lf 14630838362) (lf 4228128783) (lf 4228128783)) (node (lf 68723570810925) (lf 9372081013107238862932) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 999876089398919180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105000128732) (lf 8117423164328507850784) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 204807) (lf 3506487) (lf 8117423177522647384120) (lf 204807)) (node (lf 11879653541) (lf 981880382318624814) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768226848774) (lf 1044959918052671508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 7969876223440722624526) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957261) (lf 3473761) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 126455917625396) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 1022435873809694758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056363) (lf 6789122477532624715798) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 12080701492) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 1022439175968505948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 8191147086930162090010) (lf 2056419) (lf 2056419))) (node (node (lf 10551960982613441822734) (lf 16912449543) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 69823216705583) (lf 126459138850916) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353243) (lf 6493929531958414721038) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384593) (lf 3350935) (lf 999920069864292412) (lf 1384593)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 1022438071759241238) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 8191029990041315360788) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 1135020364117164086) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 1022421581366280248) (lf 14430150867) (lf 14430150867)) (node (lf 8523735143) (lf 8117315072439892623382) (lf 8523735143) (lf 8523735143))) (node (node (lf 6107389979) (lf 1144016568389681157) (lf 6107389979) (lf 6107389979)) (node (lf 106115288703145) (lf 1135023662652096588) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571270) (lf 675616913946230796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 8191345245313766752282) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 810742496027377708) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 1022407284762116108) (lf 4362592305) (lf 4362592305)) (node (lf 6376087639) (lf 7231817309306648477710) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 990882084149493796) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3408145) (lf 8191345250811324891172) (lf 286725)) (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575905) (lf 124803965485068) (lf 4362575905) (lf 4362575905)) (node (lf 8523604055) (lf 6125039686479826386958) (lf 8523604055) (lf 8523604055))) (node (node (lf 1812045835) (lf 3195205) (lf 8117540274411494113342) (lf 1812045835)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1022408385213284378) (lf 6107537483) (lf 6107537483)) (node (lf 135805324288167) (lf 6789122476433113088020) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 14227767350) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 1022438074040942648) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 8191147084731138834454) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111115) (lf 12886007872) (lf 14698111115) (lf 14698111115)) (node (lf 101716906541208) (lf 1144034160575987788) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798001593970114710) (lf 6493974566855176880140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6494001599448057430048) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335431) (lf 3522847) (lf 8117423167627042734118) (lf 1335431)) (node (lf 56628540203047) (lf 9371810775139363586092) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 78071969841166) (lf 4765294659) (lf 4765294659)) (node (lf 6376071201) (lf 747675607495917582) (lf 6376071201) (lf 6376071201))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 9371783757939645825076) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 124805307662368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257833) (lf 8117360107336654782484) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295408787) (lf 3506557) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 9371810782835944980538) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 124809468690492) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906513073) (lf 7969849206241004863510) (lf 15906513073) (lf 15906513073))) (node (node (lf 120957017735316) (lf 14228185172) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126002723126591642) (lf 117661971955796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608357357895706) (lf 7010555458514021908492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 8117396142730743578656) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3522863) (lf 8117423173124600873008) (lf 1351813)) (node (lf 7046766631) (lf 9371981911925203976236) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115943860034904068) (lf 1022413882368851988) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 882783596854083598) (lf 843875) (lf 843875))) (node (node (lf 927820697673220230) (lf 3211609) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015240155307) (lf 8412670159695316156468) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 1022435873675477028) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941731) (lf 6789095455934860443670) (lf 1941731) (lf 1941731))) (node (node (lf 117657878806662) (lf 1144008872412823596) (lf 117657878806662) (lf 117657878806662)) (node (lf 134702591025301) (lf 9298185936127558189114) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1022438074980466758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 720660606801412122) (lf 679987) (lf 679987))) (node (node (lf 6375563287) (lf 15301910628) (lf 6375563287) (lf 6375563287)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 5682263785514463297550) (lf 6241869901) (lf 6241869901)) (node (lf 115457101795695841518534718) (lf 8560181050895361425440) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335897) (lf 3277113) (lf 8191345261806441168952) (lf 335897)) (node (lf 15637881001) (lf 102266258800686) (lf 15637881001) (lf 15637881001)) (node (lf 1035941177349128326) (lf 1022408384944848918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 134705812644005) (lf 8191327224318187470862) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9731956877) (lf 3506533) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 12482723894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 124806381404208) (lf 5436465229) (lf 5436465229)) (node (lf 7315693645) (lf 7969714098252183502870) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780629) (lf 126452763508790) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 126456722931776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 6051171644292049518604) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 8191183115727181119514) (lf 1728691) (lf 1728691))) (node (node (lf 12953329809) (lf 1144052852877934716) (lf 12953329809) (lf 12953329809)) (node (lf 8523341871) (lf 9372081021903331885156) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 7305586271203111387150) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 828752495416639524) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 8560081975002093977638) (lf 286731)) (node (lf 99517413531813) (lf 981879282806997036) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362477601) (lf 1022431474018287628) (lf 4362477601) (lf 4362477601)) (node (lf 140202699612367) (lf 7010483402019495477262) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9597722763) (lf 3342661) (lf 8117540277710028996676) (lf 9597722763)) (node (lf 33538393350157) (lf 98961147215924) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 1022421579353014298) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 14630469686) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8043744303020015894674) (lf 107758783856700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1958063) (lf 7674674279463350894614) (lf 1958063) (lf 1958063))) (node (node (lf 10805797013) (lf 117656804573260) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399003) (lf 17046683724) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401625) (lf 8117288045344570212364) (lf 5973401625) (lf 5973401625)) (node (lf 7986798679) (lf 6789194540624220913696) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 3309861) (lf 8191327237512327004198) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1135001672419475500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161584323) (lf 936826794463068174) (lf 14161584323) (lf 14161584323)) (node (lf 6241853521) (lf 792711603769704462) (lf 6241853521) (lf 6241853521))) (node (node (lf 9887797121270329483268) (lf 3490127) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1062946280693907596) (lf 8043645206227906461748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232238784583) (lf 1022431475360464928) (lf 52232238784583) (lf 52232238784583)) (node (lf 893027) (lf 972858889278554132) (lf 893027) (lf 893027))) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286613) (lf 1144016568389828666) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510599237829) (lf 1022431477373730878) (lf 121510599237829) (lf 121510599237829)) (node (lf 1071986469257216176) (lf 8117450180428713984022) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 2214813719) (lf 1035945571099918422) (lf 2214813719) (lf 2214813719)) (node (lf 68723839311931) (lf 9298140914424935563348) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610379350219) (lf 8191147079233580695564) (lf 122610379350219) (lf 122610379350219)) (node (lf 8389566557) (lf 936836688792485920) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 188423) (lf 3375413) (lf 8560280138883256778800) (lf 188423)) (node (lf 3825606697) (lf 810743594062610478) (lf 3825606697) (lf 3825606697)) (node (lf 1026937276495052932) (lf 1022421578950361108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892579) (lf 999877188910546958) (lf 1892579) (lf 1892579))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 117659824472116) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439695047) (lf 1022418281623388198) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958115) (lf 7674539171474529533974) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 11678048302) (lf 3825410071) (lf 3825410071)) (node (lf 1098979476296319124) (lf 139650460008506) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775721031) (lf 1022438075651555408) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 7969714100451206758426) (lf 2007267) (lf 2007267))) (node (node (lf 4228046863) (lf 15436128358) (lf 4228046863) (lf 4228046863)) (node (lf 35738356211759) (lf 125358956118106) (lf 35738356211759) (lf 35738356211759)) (node (lf 68725718605901) (lf 7010429358823966933006) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443547838) (lf 8117540257918819696672) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1187975) (lf 3440955) (lf 972886377069330492) (lf 1187975)) (node (lf 3959791659) (lf 9371810776238875213870) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 124804636573718) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 5903633724897170210836) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715085) (lf 3506535) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 1135012667535654966) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 738672806287671318) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942553) (lf 1105974) (lf 14563942553) (lf 14563942553)) (node (lf 35737953558581) (lf 139650862661696) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 8117206980551277395980) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 999883785980313626) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 8043564137036567134252) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 139654889193596) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523604055) (lf 8191029986742780477454) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 8117396144929766834212) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 882796790993616934) (lf 548899)) (node (lf 6641602578041397330052) (lf 102266124582956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 1044959917515800588) (lf 106115691323553) (lf 106115691323553)) (node (lf 139652943790294) (lf 7969714093854136991758) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 10403045515) (lf 3260743) (lf 8117540284307098763344) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 12080037940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 1022438072027676698) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 15301640246) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 114355853721660) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718415) (lf 855766396733718550) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832328853) (lf 1105996) (lf 14832328853) (lf 14832328853)) (node (lf 94905178115550791936065562) (lf 117661569302606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374647448) (lf 7010501415318493364236) (lf 119311374647448) (lf 119311374647448)) (node (lf 17114783959) (lf 7969786161343779700768) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 855780690384879664) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 8043735273822407524396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 1022438071222370318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241787937) (lf 8560081961807954444302) (lf 6241787937) (lf 6241787937))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 9298023803242437673012) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 1044959918857977888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007727) (lf 7969849205141493235732) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 9298113878533520130106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 1044959920871243838) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 8117540252421261557782) (lf 958563) (lf 958563))) (node (node (lf 2214780943) (lf 1144031962157006934) (lf 2214780943) (lf 2214780943)) (node (lf 35738221977645) (lf 126458065109076) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245001371) (lf 936825693676208140) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852565098911132447113276) (lf 1044923081459990560) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1237127) (lf 3408183) (lf 972878680487854136) (lf 1237127)) (node (lf 11879653543) (lf 9371756733043346669614) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 1022435872601735188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 8117423154432903200782) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5435957263) (lf 3539291) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 125356405981236) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 1022424878693253158) (lf 131406606491791) (lf 131406606491791)) (node (lf 1859787) (lf 6051252714582900473878) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 12885524544) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 1022438076188426328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8117315074638915878938) (lf 2023651) (lf 2023651))) (node (node (lf 10551960982613844508694) (lf 1144040758250029158) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4228341815) (lf 138553095848026) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556749) (lf 5903633721598635327502) (lf 68725718556749) (lf 68725718556749)) (node (lf 1040449) (lf 747687702123823140) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1253509) (lf 3195197) (lf 999913472794427452) (lf 1253509)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 1022431474689376278) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 675621311992741908) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027071633) (lf 3309929) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132547092496) (lf 138546787221558) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5839151171) (lf 1022439173015715888) (lf 5839151171) (lf 5839151171)) (node (lf 16980484325) (lf 747680005542428694) (lf 16980484325) (lf 16980484325))) (node (node (lf 6107127827) (lf 12483338298) (lf 6107127827) (lf 6107127827)) (node (lf 11511025036863824265240) (lf 963886874261880908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 7231790286609372577804) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 7969876230037792391194) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013854883) (lf 810742494550982700) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 1022399588180606988) (lf 139650796044462) (lf 139650796044462)) (node (lf 1040479) (lf 6789095451536813932558) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 882795691481989156) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 999890383050080294) (lf 1335429)) (node (lf 8412526040113757855876) (lf 8412580083304722071596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624272032) (lf 1022407284896333838) (lf 106115624272032) (lf 106115624272032)) (node (lf 778333) (lf 6789140487533087719438) (lf 778333) (lf 778333))) (node (node (lf 13624369291) (lf 3391821) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 837768491838160948) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 1022408385615937568) (lf 51132727140365) (lf 51132727140365)) (node (lf 1621353597059530792) (lf 747678906030800916) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 17046683702) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 138003205521468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040927409) (lf 990874387568099350) (lf 16040927409) (lf 16040927409))) (node (node (lf 14832377997) (lf 13825531982) (lf 14832377997) (lf 14832377997)) (node (lf 105015911211163) (lf 125358150811726) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8191093036038052151308) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 828750296393383968) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3408175) (lf 972874282441343024) (lf 303109)) (node (lf 1384489) (lf 119858310889516) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 1022401787740766228) (lf 55531042086981) (lf 55531042086981)) (node (lf 729121) (lf 7969822180245194080270) (lf 729121) (lf 729121))) (node (node (lf 81605370723237347941498886) (lf 3424599) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1135006070465986612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 124805576097828) (lf 114912858300615) (lf 114912858300615)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051))) (node (node (lf 83573018345606) (lf 810742499986800684) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973740181) (lf 119859250413626) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 1022438074846249028) (lf 134705007206549) (lf 134705007206549)) (node (lf 974931) (lf 6051252716781923729434) (lf 974931) (lf 974931))) (node (node (lf 6375612431) (lf 1135026961925505114) (lf 6375612431) (lf 6375612431)) (node (lf 11658630518499585720364) (lf 119861129461846) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9224362949183415074970) (lf 7969876222341210996748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105000063196) (lf 8191210140623480274976) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 204805) (lf 3522871) (lf 7969876246530466807864) (lf 204805)) (node (lf 12416524453) (lf 1026916379263418414) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768159698950) (lf 1022401787874983958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 8560172033800502018062) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 131404458745999) (lf 9371981916323250487348) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 1022438072832983078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1663147) (lf 720658407778156566) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 1144013270325116980) (lf 10268893333) (lf 10268893333)) (node (lf 65424767508519) (lf 117660629778496) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110882003) (lf 1044959922884509788) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 828746997858500634) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9298194966416557129828) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 6789077437138304417806) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 7969786163542802956324) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384601) (lf 3506497) (lf 7969876249829001691198) (lf 1384601)) (node (lf 11745452171) (lf 9298140893534214635566) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 1022439171270885398) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 5903651739295679725588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1543675923) (lf 3457387) (lf 1543675923) (lf 1543675923)) (node (lf 11879702673) (lf 1144027563506122806) (lf 11879702673) (lf 11879702673)) (node (lf 14698586323) (lf 1022424879901212728) (lf 14698586323) (lf 14698586323)) (node (lf 7449927759) (lf 8191102048734865047574) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404369013426299748362) (lf 1144016568389681159) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115288703129) (lf 1144030862041055308) (lf 106115288703129) (lf 106115288703129)) (node (lf 8191327264458147414166) (lf 8117243009348296425484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 6789140497428692369440) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894308389) (lf 7600869300864496861228) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 1022408384273760268) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825364451407) (lf 7674539167076483022862) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 999889283538452516) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 6789194543922755797030) (lf 548869)) (node (lf 99517413499043) (lf 9297969755648862617644) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 1022421578413490188) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523604047) (lf 6493974567954688507918) (lf 8523604047) (lf 8523604047))) (node (node (lf 2885787659) (lf 3227973) (lf 8191327250706466537534) (lf 2885787659)) (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 1022418280818081818) (lf 5167996939) (lf 5167996939)) (node (lf 128108608413863) (lf 720657308266528788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1135023662652096566) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1044959920468590648) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 8560081966206000955414) (lf 1958119) (lf 1958119))) (node (node (lf 14698373275) (lf 1144019867394883648) (lf 14698373275) (lf 14698373275)) (node (lf 105565532782744) (lf 15301640268) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777753) (lf 6789122472035066576908) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 747685503100567584) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597575) (lf 3178789) (lf 8117450189224807006246) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 954857684640301100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97322144410151951708749891) (lf 124804099702798) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 778321) (lf 7674593210272011567118) (lf 778321) (lf 778321))) (node (node (lf 9887797105876965343236) (lf 3408207) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 864790089602433076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939107644646129676) (lf 1022421579755667488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241449) (lf 7674674278363839266836) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 954865381221695546) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530389) (lf 127550328954940) (lf 119311307530389) (lf 119311307530389)) (node (lf 15638077617) (lf 8117423158830949711894) (lf 15638077617) (lf 15638077617))) (node (node (lf 120957017735308) (lf 1135023663390621780) (lf 120957017735308) (lf 120957017735308)) (node (lf 9224227823600260169882) (lf 9371909876321398472788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584816600607743361050) (lf 7674638245168773726220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 8191183119025716002848) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1613957) (lf 3211569) (lf 7969876242132420296752) (lf 1613957)) (node (lf 3288670245) (lf 138550008840236) (lf 3288670245) (lf 3288670245)) (node (lf 125908377182403) (lf 1022418280415428628) (lf 125908377182403) (lf 125908377182403)) (node (lf 811075) (lf 936826793187835918) (lf 811075) (lf 811075))) (node (node (lf 7600842263877932630150) (lf 3277145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 116560312827956) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 1022438072698765348) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056429) (lf 693636810013884438) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 927837189810274350) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 9371972912422530613306) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1022439174492110918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395718072385586) (lf 7010483408616565243930) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228079631) (lf 15301927012) (lf 4228079631) (lf 4228079631)) (node (lf 35738356244535) (lf 126458199326806) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369947) (lf 5903624714399380570126) (lf 8389369947) (lf 8389369947)) (node (lf 140204310257855) (lf 7969930276531855818784) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598041) (lf 3309881) (lf 990896377800671292) (lf 598041)) (node (lf 8560118009301034123428) (lf 9371783754641110941742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575395639430) (lf 1022413882503069718) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108474179749) (lf 8191345238716696985614) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805715087) (lf 3408231) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 1135009369000722486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 96765278126128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7315693613) (lf 8117288050842128351254) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 126452897726518) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 9298194946625347829824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 6493893502061884063756) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 855768595756974106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105563922038928) (lf 6641611587432091074604) (lf 105563922038928) (lf 105563922038928)) (node (lf 106115691405487) (lf 138553901154406) (lf 106115691405487) (lf 106115691405487)) (node (lf 8523604059) (lf 7674521152677973508110) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 7231952429390097743908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 8117396146029278461990) (lf 548875)) (node (lf 125905692598437) (lf 11543167020) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 1022435872064864268) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202699579599) (lf 7231844330904412749838) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403029131) (lf 3162439) (lf 8191345268403510935620) (lf 10403029131)) (node (lf 59927477755949) (lf 954862082686631988) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698537163) (lf 1022424877887946778) (lf 14698537163) (lf 14698537163)) (node (lf 8781695141208057757862) (lf 6493992585651732906004) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 3506547) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1135026961187029046) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 124807723647036) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 7969822184643240591382) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805797005) (lf 119855827861580) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665770) (lf 1144052852273938508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691760790363645214744) (lf 8191075021639542636556) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798647) (lf 792721499374354464) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335443) (lf 3162407) (lf 828759092486406192) (lf 1335443)) (node (lf 96218610196643) (lf 113261241024556) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624729795) (lf 1022431474152505358) (lf 13624729795) (lf 13624729795)) (node (lf 761945) (lf 7674638246268285353998) (lf 761945) (lf 761945))) (node (node (lf 11610988683) (lf 3178833) (lf 11610988683) (lf 11610988683)) (node (lf 1062944631225090188) (lf 8412580087702768582708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 1022435873407041568) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 990873288056471572) (lf 893003) (lf 893003))) (node (node (lf 14295670933) (lf 3441023) (lf 14295670933) (lf 14295670933)) (node (lf 31339638464533) (lf 113262180548666) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 1022435875420307518) (lf 134705007239381) (lf 134705007239381)) (node (lf 130857723101360) (lf 8191237156723686408214) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 2214813711) (lf 14362001413) (lf 2214813711) (lf 2214813711)) (node (lf 33539064504365) (lf 9371927890719907987540) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350171) (lf 828739301277106188) (lf 122610379350171) (lf 122610379350171)) (node (lf 8389566525) (lf 972865486348320800) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 319495) (lf 3424565) (lf 855785088431390776) (lf 319495)) (node (lf 7046832169) (lf 7084360467899201519662) (lf 7046832169) (lf 7046832169)) (node (lf 125358554259588) (lf 1022424877485293588) (lf 125358554259588) (lf 125358554259588)) (node (lf 1859779) (lf 1044913185855340558) (lf 1859779) (lf 1859779))) (node (node (lf 1140973581) (lf 3440987) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 119858847760436) (lf 131404458762415) (lf 131404458762415)) (node (lf 113813078204559) (lf 91266109374502) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056431) (lf 7969687076654419230742) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 9372080998813587701818) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1022439175163199568) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 8117288053041151606810) (lf 2007251) (lf 2007251))) (node (node (lf 6375530511) (lf 15436144742) (lf 6375530511) (lf 6375530511)) (node (lf 4362592311) (lf 9371972930014716657754) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8117234003248553295886) (lf 6241820749) (lf 6241820749)) (node (lf 1148555359906676926) (lf 8191327234213792120864) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1253511) (lf 3473723) (lf 999907975236206652) (lf 1253511)) (node (lf 3959808043) (lf 981880382318805038) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 1022421579084578838) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 6124994653782087483412) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456909) (lf 3539303) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 116553870311478) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 1022431476434206768) (lf 5839167571) (lf 5839167571)) (node (lf 1941733) (lf 7010501420816051503126) (lf 1941733) (lf 1941733))) (node (node (lf 14564139161) (lf 138546787041285) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 9372081002112122585152) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631495) (lf 8190993956846249820172) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 7674701303260138422298) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476967587) (lf 95669054717996) (lf 11476967587) (lf 11476967587)) (node (lf 105565935583406) (lf 16845135932) (lf 105565935583406) (lf 105565935583406)) (node (lf 778327) (lf 5903651735997144842254) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 8191183121224739258404) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 936839987327369254) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 9297996777246626889772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 1022399588314824718) (lf 106115288670369) (lf 106115288670369)) (node (lf 139652943790286) (lf 8117288046444081840142) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 11476787339) (lf 3293511) (lf 8191327260602071187536) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1135006070465806388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981897982089117834) (lf 1022439171539320858) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 57731273498697) (lf 7674584206371291693076) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 15435874358) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 124808529051708) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 882787994900594710) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832328845) (lf 138547525812300) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124557991190806554) (lf 9371909873022863589454) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311374647448) (lf 7231862344203410636812) (lf 119311374647448) (lf 119311374647448)) (node (lf 16577781975) (lf 8117360113933724549152) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3326247) (lf 882802288551755824) (lf 1089541)) (node (lf 1035920284480454790) (lf 116559775957036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 1022439170734014478) (lf 1613893) (lf 1613893)) (node (lf 761889) (lf 828740400788733966) (lf 761889) (lf 761889))) (node (node (lf 3154255887) (lf 3473749) (lf 3154255887) (lf 3154255887)) (node (lf 26941189316623) (lf 9371810779537410097204) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1022408385884373028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 8117423157731438084116) (lf 909387) (lf 909387))) (node (node (lf 5838921751) (lf 1089543) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 9371900854828492554298) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 1022425980218163268) (lf 134704738771093) (lf 134704738771093)) (node (lf 958547) (lf 8191327228716233981974) (lf 958547) (lf 958547))) (node (node (lf 4228128791) (lf 1035947770123173978) (lf 4228128791) (lf 4228128791)) (node (lf 68723839311925) (lf 138552693194836) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675210) (lf 972854491232043020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 7674701306558673305632) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1368199) (lf 3424567) (lf 990893079265771576) (lf 1368199)) (node (lf 12416524455) (lf 95662612332590) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 1022438071625023508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 8191210130727875624974) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3318163) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 9298185932829023305780) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 1022425978204897318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859755) (lf 6125039690877872898070) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 1035926879268028468) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 1135012667535753280) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 1022439175700070488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 6789194537325686030362) (lf 2023635) (lf 2023635))) (node (node (lf 10551960982613844508686) (lf 16912449541) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103053766869) (lf 6051207674188580175886) (lf 139103053766869) (lf 139103053766869)) (node (lf 1024065) (lf 6789194542823244169252) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1384581) (lf 3244349) (lf 990910671452045372) (lf 1384581)) (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 972859989528608790) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 7010438369321756573716) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3342697) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 139646433067062) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 101161714024504) (lf 6107586627) (lf 6107586627)) (node (lf 15906676909) (lf 7010510428015306260502) (lf 15906676909) (lf 15906676909))) (node (node (lf 3959644171) (lf 12482723847) (lf 3959644171) (lf 3959644171)) (node (lf 11511056563710617518104) (lf 981901273039798348) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804653068439) (lf 5903633720499123699724) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 7969930273233320935450) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013887651) (lf 6862999537914772619308) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 1022401787203895308) (lf 1581121) (lf 1581121)) (node (lf 52232909938767) (lf 693632411967373326) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 936838887815741476) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1044926379994873894) (lf 1597573)) (node (lf 1368103) (lf 8486367059599694495788) (lf 1368103) (lf 1368103)) (node (lf 106115624206496) (lf 1022408384407977998) (lf 106115624206496) (lf 106115624206496)) (node (lf 6376103969) (lf 738668408241160206) (lf 6376103969) (lf 6376103969))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 7600896326860307644468) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 1022413883174158368) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621353596925313064) (lf 8117315071340380995604) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 1144052852273938486) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 120952923586620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040730801) (lf 999881586957058070) (lf 16040730801) (lf 16040730801))) (node (node (lf 14832279693) (lf 1144027564110495822) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998078634) (lf 126457662455886) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52233044189211) (lf 6789149493632830849036) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007707) (lf 7010591498306157215776) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3440943) (lf 990888681219260464) (lf 565253)) (node (lf 2751782949) (lf 9298140892434703007788) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 1022405086275698708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 663585) (lf 8117396132835138928654) (lf 663585) (lf 663585))) (node (node (lf 113811198713999) (lf 3473751) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 1144013269854945332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945547) (lf 1022424878559035428) (lf 122609573945547) (lf 122609573945547)) (node (lf 614443) (lf 6051225692985136201750) (lf 614443) (lf 614443))) (node (node (lf 963853893275631750) (lf 11543814188) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 99517816152213) (lf 9298140900131284402234) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1022439174357893188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974899) (lf 6125039693076896153626) (lf 974899) (lf 974899))) (node (node (lf 6375858209) (lf 1144034161180262490) (lf 6375858209) (lf 6375858209)) (node (lf 11658900736126696767540) (lf 9298140915524447191126) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9224371956382669815962) (lf 8117459182130410602508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 7305793446681575456800) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 204817) (lf 3178809) (lf 7969930289725995352120) (lf 204817)) (node (lf 15637749925) (lf 11677384750) (lf 15637749925) (lf 15637749925)) (node (lf 118211393151171) (lf 720658410395402262) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 8560181040999756775438) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 138550545711156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 1044959919260631078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023323630321834) (lf 7010483406417541988374) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780631) (lf 1144013270459334708) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 1044959923018727518) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 7010591495007622332442) (lf 2056371) (lf 2056371))) (node (node (lf 270361) (lf 17046741118) (lf 270361) (lf 270361)) (node (lf 4228309039) (lf 9371981942711529554020) (lf 4228309039) (lf 4228309039)) (node (lf 138553297944788) (lf 675618013457858574) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293443) (lf 8117360116132747804708) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756688309946728580) (lf 3547567) (lf 8117450202418946539582) (lf 756688309946728580)) (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1044959918186889238) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 693635710502256660) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812111379) (lf 3506539) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 981901273039798326) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916739) (lf 1022425979412856888) (lf 14295916739) (lf 14295916739)) (node (lf 7449927727) (lf 6789194535126662774806) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627475) (lf 1144016568994218042) (lf 12550627475) (lf 12550627475)) (node (lf 864792845361676440) (lf 14362001484) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076798002144061571222) (lf 8191029985643268849676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 738678303845810208) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894341157) (lf 7822230229749414133804) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575929) (lf 1022413881831981068) (lf 4362575929) (lf 4362575929)) (node (lf 6376087631) (lf 7969687072256372719630) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 8117423166527531106340) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 792724797909237798) (lf 155655)) (node (lf 125905692565667) (lf 9371756731943835041836) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362543153) (lf 1022424876948422668) (lf 4362543153) (lf 4362543153)) (node (lf 122610245099727) (lf 6789122473134578204686) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5033271307) (lf 3260741) (lf 8560280146579838173246) (lf 5033271307)) (node (lf 33538393350181) (lf 9372080992216517935150) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 84669039607834) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 7010483405318030360596) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (node (lf 12953460905) (lf 14362001462) (lf 12953460905) (lf 12953460905)) (node (lf 14698569923) (lf 104460248924220) (lf 14698569923) (lf 14698569923)) (node (lf 2089199) (lf 828744798835245078) (lf 2089199) (lf 2089199))) (node (node (lf 120409073868939) (lf 1144019867529101376) (lf 120409073868939) (lf 120409073868939)) (node (lf 864792845361676440) (lf 15435874380) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973401685) (lf 720652910220017676) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 7010510433512864399392) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204363) (lf 3195173) (lf 7969885243834116915238) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 981879282807177260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 1022424877082640398) (lf 13356277955) (lf 13356277955)) (node (lf 6376005665) (lf 8117315068041846112270) (lf 6376005665) (lf 6376005665))) (node (node (lf 81000834017446539126980612) (lf 3440975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 7822284277342989189172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114897932) (lf 1022424878290599968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542568) (lf 8117396136133673811988) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12147957909) (lf 3359103) (lf 12147957909) (lf 12147957909)) (node (lf 29140480991253) (lf 12482871354) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 127558583386172) (lf 121510330785989) (lf 121510330785989)) (node (lf 130857723298000) (lf 8191210135125922136086) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 120956615032972) (lf 1144030862645379156) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738222026805) (lf 8412697198885266473044) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825607806998102042) (lf 7969786150348663422988) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 855771894291857440) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1105927) (lf 3244337) (lf 8117450194722365145136) (lf 1105927)) (node (lf 3825541157) (lf 139649520484396) (lf 3825541157) (lf 3825541157)) (node (lf 116561454579844) (lf 81370504724500) (lf 116561454579844) (lf 116561454579844)) (node (lf 811043) (lf 972855590743670798) (lf 811043) (lf 811043))) (node (node (lf 927837190414786694) (lf 3342681) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015240155303) (lf 9298113875234985246772) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 1022439172210409508) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941707) (lf 7010456384819777716246) (lf 1941707) (lf 1941707))) (node (node (lf 1677910037) (lf 11678031918) (lf 1677910037) (lf 1677910037)) (node (lf 828761849185206420) (lf 126456320278586) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834291348) (lf 1044959921408114758) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023669) (lf 7231844337501482516506) (lf 2023669) (lf 2023669))) (node (node (lf 6375563279) (lf 1144039658738401380) (lf 6375563279) (lf 6375563279)) (node (lf 35738356244527) (lf 138552827412566) (lf 35738356244527) (lf 35738356244527)) (node (lf 51133398294605) (lf 6789068429939049660430) (lf 51133398294605) (lf 51133398294605)) (node (lf 1148555360443678942) (lf 8117504229121800667168) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598057) (lf 3359035) (lf 999903577189630012) (lf 598057)) (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 1035945575865442438) (lf 1022418280549646358) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307497435301) (lf 8560280120191559106574) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456911) (lf 3424615) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 963875879145439286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448465) (lf 138000520937520) (lf 14027448465) (lf 14027448465)) (node (lf 8389501005) (lf 8191075027137100775446) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 442373) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 9371981922920320254016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 6789041407241773760524) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 882790193923850266) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 7084333445201925619756) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117051) (lf 139653412798566) (lf 140200686117051) (lf 140200686117051)) (node (lf 778331) (lf 7969669057857863204878) (lf 778331) (lf 778331)) (node (lf 3383707) (lf 7674674287159932289060) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 8560118003799113007142) (lf 286739)) (node (lf 125906229469349) (lf 1135001672419295276) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691389105) (lf 1022438071088152588) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144036915530088654) (lf 7305631307199385174030) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11476770955) (lf 3211591) (lf 8191327255104513048646) (lf 11476770955)) (node (lf 33538124849165) (lf 981883680853508148) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1022425977399590938) (lf 13893197963) (lf 13893197963)) (node (lf 9076843046387410583718) (lf 6789140490831622602772) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1144034160575987766) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 108858295500860) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911055) (lf 8117396137233185439766) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832378011) (lf 126452897726540) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124558541550665754) (lf 116562057658446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764505) (lf 6789140486433576091660) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986667575) (lf 7305703374689027883040) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8117396151526836600880) (lf 1597587)) (node (lf 127005338427555) (lf 9298086849239174463532) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 972855591482097678) (lf 14161600707) (lf 14161600707)) (node (lf 6241853473) (lf 8117360104038119899150) (lf 6241853473) (lf 6241853473))) (node (node (lf 11611021453) (lf 3375445) (lf 11611021453) (lf 11611021453)) (node (lf 1062946280693858444) (lf 8486367063997741006900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 43435743043599) (lf 1022438072430329888) (lf 43435743043599) (lf 43435743043599)) (node (lf 892971) (lf 999880487445430292) (lf 892971) (lf 892971))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 9298086856935755857978) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 1022438074443595838) (lf 121510599237781) (lf 121510599237781)) (node (lf 130857454665904) (lf 7969885235038023893014) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 4228128795) (lf 14362386518) (lf 4228128795) (lf 4228128795)) (node (lf 68723570860085) (lf 125358553464916) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733373595) (lf 7969822179145682452492) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389500989) (lf 990879885126238240) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 581639) (lf 3473717) (lf 882806686598266936) (lf 581639)) (node (lf 7046897705) (lf 98967723868206) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 1022425976996937748) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 7674701296663068655630) (lf 1859747) (lf 1859747))) (node (node (lf 2214731791) (lf 3473755) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 9371927873127721943092) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439694991) (lf 124805710315558) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958091) (lf 8117261029244364079126) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 1144009971924451374) (lf 2214797333) (lf 2214797333)) (node (lf 1098977826827436180) (lf 927847081589702720) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 8191075029336124031002) (lf 2007219) (lf 2007219))) (node (node (lf 6375858199) (lf 1135033558995271782) (lf 6375858199) (lf 6375858199)) (node (lf 4362592303) (lf 126458467762266) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 8191020979543525720078) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 8191345248612301635616) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1384583) (lf 3506491) (lf 972891874627551292) (lf 1384583)) (node (lf 11745468587) (lf 11677564974) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 1022424877619511318) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 6493929535256949604372) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14026940557) (lf 3178857) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 119852807847990) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 1022435874480783408) (lf 6107603027) (lf 6107603027)) (node (lf 2072813) (lf 8117306065240637866006) (lf 2072813) (lf 2072813))) (node (node (lf 7969822190145161576596) (lf 139647037456438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813337) (lf 954876376337989708) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 5534689831825006821388) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 7969849208440028119066) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013838499) (lf 9297942734051098345516) (lf 12013838499) (lf 12013838499)) (node (lf 139650863194298) (lf 1022395190134030348) (lf 139650863194298) (lf 139650863194298)) (node (lf 8523604047) (lf 6125012664882062114830) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 8560118002699601379364) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 972868784883204134) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9371783753541599313964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194036617376) (lf 1022401787338113038) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139652943757518) (lf 8191075022739054264334) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 13624270987) (lf 3342663) (lf 8191345279398627213400) (lf 13624270987)) (node (lf 97318390292645) (lf 1144013269854765108) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 1044959918455324698) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282128667113555558440) (lf 8117306064141126238228) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 1135033558256894006) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 118753900298300) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040714415) (lf 891795194289553430) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805747853) (lf 139647037456460) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276715) (lf 119860592590926) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564376728) (lf 7674584201973245181964) (lf 14564376728) (lf 14564376728)) (node (lf 139654554501334) (lf 8191147090228696973344) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 106501) (lf 3440941) (lf 891809487940714544) (lf 106501)) (node (lf 1035923583082487942) (lf 9298113870836938735660) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55530505183301) (lf 1044959917650018318) (lf 55530505183301) (lf 55530505183301)) (node (lf 729169) (lf 7010591488410552565774) (lf 729169) (lf 729169))) (node (node (lf 5301739535) (lf 3490133) (lf 5301739535) (lf 5301739535)) (node (lf 34637904994319) (lf 981883680853688372) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 1022418281489170468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909355) (lf 7969930269934786052116) (lf 909355) (lf 909355))) (node (node (lf 84023517546404981246148614) (lf 810742499852582956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 117660227125306) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 1022431477776384068) (lf 134705007206597) (lf 134705007206597)) (node (lf 958515) (lf 8191345243114743496726) (lf 958515) (lf 958515))) (node (node (lf 6375612439) (lf 14630821978) (lf 6375612439) (lf 6375612439)) (node (lf 68723839311917) (lf 139652204838996) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 990868890009960460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105000128748) (lf 7969849211738563002400) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1630343) (lf 3473719) (lf 999900278654730296) (lf 1630343)) (node (lf 15637749927) (lf 954858784151748654) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 1022439171136667668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 7305793436785970806798) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473613) (lf 3440993) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 9371972909123995729972) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 1022431475763118118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056395) (lf 6493974572352735019030) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 12080685108) (lf 5972959257) (lf 5972959257)) (node (lf 65425170178103) (lf 113262583201856) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038939215052822) (lf 1044959922616074328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 792718200839471130) (lf 2023603) (lf 2023603))) (node (node (lf 10551960982613844475918) (lf 16912523388) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 6124994650483552600078) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 792723698397610020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3309885) (lf 999917870841004092) (lf 1253521)) (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 1022435872735952918) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 7969669061156398088212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7674638256168252850316) (lf 3359083) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 13825065014) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 124806918275128) (lf 6107586579) (lf 6107586579)) (node (lf 16980484269) (lf 7305658333195195957270) (lf 16980484269) (lf 16980484269))) (node (node (lf 6107127819) (lf 12483354682) (lf 6107127819) (lf 6107127819)) (node (lf 11511056563710483300376) (lf 14227767372) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 135804116066455) (lf 6051207673089068548108) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549845) (lf 8117540254620284813338) (lf 16980549845) (lf 16980549845))) (node (node (lf 8338730055520019054755) (lf 7084360466799689891884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356228129) (lf 1022405085738827788) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451415) (lf 7010456380421731205134) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 972867685371576356) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 7674701309857208188966) (lf 1138823)) (node (lf 30239724216359) (lf 105564659515436) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194036617376) (lf 1022413881966198798) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376071249) (lf 7010501416418004992014) (lf 6376071249) (lf 6376071249))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 102266661453876) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1022418281220735008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257893) (lf 6789194534027151147028) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182981059645284720644) (lf 3441021) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824083) (lf 105565599039546) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 124809334456380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906709713) (lf 1044917583901851670) (lf 15906709713) (lf 15906709713))) (node (node (lf 87971266199692) (lf 963886877550231636) (lf 87971266199692) (lf 87971266199692)) (node (lf 1126004372998078618) (lf 138552290541646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357961290) (lf 8117315066942334484492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 7674674284960909033504) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3457327) (lf 999895880608219184) (lf 1155205)) (node (lf 3288670247) (lf 125355869110316) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 1022407285298987028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986931216839938277408) (lf 8191183109130111352846) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 113811198697611) (lf 3490135) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943849737030778894) (lf 113261777895476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 1022425978070679588) (lf 114912858300559) (lf 114912858300559)) (node (lf 109412288176133264657432618) (lf 6125012669280108625942) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 11543830572) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973625493) (lf 9371927876426256826426) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 1044959921273897028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 811091) (lf 6493974574551758274586) (lf 811091) (lf 811091))) (node (node (lf 1812127759) (lf 1035953267547095140) (lf 1812127759) (lf 1812127759)) (node (lf 11658900734477227950124) (lf 9371927891819419615318) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1810525) (lf 8560280119092047478796) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 7969876233336327274528) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335889) (lf 3211577) (lf 8117540271112959230008) (lf 335889)) (node (lf 12416589993) (lf 1135002771930923054) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 1022405086409916438) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 8117504219226196017166) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 1022418282294476848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 7231844335302459260950) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 113258757996598) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 9298140903429819285568) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 5682236762817187397644) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 7969822186842263846938) (lf 1859795) (lf 1859795))) (node (node (lf 532513) (lf 17046757502) (lf 532513) (lf 532513)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 7010438366023221690382) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8191147092427720228900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 3424579) (lf 7969885257028256448574) (lf 1138699)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1022405086678351898) (lf 5302231115) (lf 5302231115)) (node (lf 131407277777063) (lf 6051252713483388846100) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 1026937269984591926) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 1022431476971077688) (lf 14295916691) (lf 14295916691)) (node (lf 8523735119) (lf 792716001816215574) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 12885991488) (lf 14698111123) (lf 14698111123)) (node (lf 105565532881064) (lf 14630469708) (lf 105565532881064) (lf 105565532881064)) (node (lf 9076770979996205891734) (lf 6493947545257412608012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 7010501426313609642016) (lf 16443416757) (lf 16443416757))) (node (node (lf 88253503491431971867082756) (lf 7896017206044386557996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221944865) (lf 1022418279878557708) (lf 35738221944865) (lf 35738221944865)) (node (lf 8523604059) (lf 8117261024846317568014) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 8117459195324550135844) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p36114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed28cec0f103c9466e48988ba90cf219c54f858115be1b2436286c10dde2b743ea8ab107ce461e8c387c8a13b13ec84e519991b622aa433c8670dde2b728cbc0f500f9465643e887090cf219c3788a02a3270bd416f519185ea0b8a8c7c85711d3240c47448678f3e0ec4433892912321b7c3768ab915a61da42e887b290cf219c1d8826b152646363cf831307a60e3289bd0d112310f163cf83c5226d455e27885e10b3d44f63cf81790bce168a47cc7a711f1228e49488a2a15f190c89e50a981ce030a47bc6d30ebe16ea3efc13506cd19e622886788b031f842c08a4f04f21e9c3ef839d07ca23da3efc6ef0f4e1f7a47cc39d0fbf1d3c3db47bd8dde1eda2c0c7bd0b021ef40b887010f36455c3d390af0fa22b748c987df119623e48c785a1232242a42778ac4a15f42bc56e85cb157142be3d38ab90b8e45bc56247bd8f4e46542df919715ba1eec8ca85bf232e2b743de918d159a1c0415887bf22ae1bdc3798ab914062b4c24190af07e1465e8c68acd0b8a46563f09195231a2b343cd9157231e232c3ef91939256464a8cac7a70fa22b743dd87b90d921d3c1d151938e02455c86b8a92a3231b7c37b86f31572280c569848304d2190435f518fa31e13bc2ed8ac4a31f167c2418ab8a31b1f844ab89590bb242963d390a10746429418e831f2291206648a88188fdf1fbc03450a18f4e1b6c13e827f214121864888860a31723e448e88a490cb2354432518989e215528c3c7570739461609a8f1ca3071c2c39648fb91f61afa8c0c7070f8d45fe3789161891a45828bec70b05bd451e3d38763063a0c7c8a385bc92371f7c48d517b8f4e09e41f283a0a2f309e436e515fa2be22ea8bbc74f0ec615028bac7a704f20fac38a839d0eae1f3a464c929119145ce38090d6a2e31e9c13f8187074545be3bb85db0f711ef63d387bca2db1f54558516b8e0e1f328b4c70922094496034912506ed459e0858142a2cb161c2aa516389fa13fc0195159826a0f741118ef4a2af458c8ab91591599455e8ab85f91595458e8ab8acb22c617e456651638bbe1e9c8b181850b79458e8b185f315be177c3d387550f8d458e8ab8acb0be62b7c3898601157d455e2f98adf22c61c4c8ab51638be62b7c3c985df0f4e1f1a2c0c185159915ee2c087550af5458638486dca2bf244c496515d891e122c019467d8c8619f28adc64b0e1e117c3ca8690a2b312348abc5f1157d45563c987c6a2a70fac3e4515184ae0944336514f8c96193c11948f78fa62ac23f3c7e711ee1afa8a6c6bf057623e448e883aa15f1b94320879b07ca293c5498269215e435a468c8d1214e435a3f1c7e311a1452e48e88caa293124c8a3c4910065433e86788caa28b026c2188113006545068a0892ca28719343278032913f240c44f486989de171c2cf48438c921dd4379866c8fc31f4456e44af8c8621a443687df0fc220ec47288fb057e19f425786be8fcb1f9442151419226239a89fc26d05750e061c086bea27b114433e513b8f8644ac15d51398d7e233c48188faa26f0c4c1c6513584da0c4c1ca51338eee17543da51318b3e128c897c8c912522262896c8c91252246241fc903107d44ae41f8903125d04f606480c7004e01dc09e512984621c4411a5127820604ba892c8630fdf24043f75123884e118a1a8c04304a207ac10b4347868e1d3c1a8512180aa094c1638230a23f14042db41078212041c3b2511d862e0e7288dc7570ec615e288cc55b0ac61d9288bc04102ca01f288ac1eb042a084c889c77d069544460f58214a21f0d2c1a3877d04ba1a9a886c34b0efe1984225510b897a13a2884c6490c9a11227e1d1050dba1e940c44fc184a609441534fbd9f7a3f0c2348fc09f7b11bc23a8fbca20f132c2168460a20b1e9c13986dca20705b487f5101807e0a8c05850ff80aa095403e50fd87da1c541f750fb8b661b722b8c917108915b62b8856d0ec943e602b807ca1ef192c3d187910ec943d60c5834ea1e7065c1a74827922e209a873c05521cd43b612890eca1e305a40f290ef8822105481950ed80aa07ac11a50eb858e4392874c05504aa439e11a801b00f9439602a8253046d223648a888ca1c70e540ec8869123a206a870c79921be168c1c788c90e6e1f9c48c87b2a1bf1e64433886f0fce1f8c48c88d10b42168c39a86ad0f65437638a83e90f9107561eb80b903a9436e13982ad032a0e8a86cc7a10de61dd43db50d78f361e241f087c28d571aac3d989190fce219c482838d0d761d12355c6ab0d5e1d141c690d59212244c43550d391421afc3f188fca16314043d290b10b7a124423150d19252219a867c7df12554336271847f0945427e84f85bca1671e9c85950cb8dee0aaa85ac6410ee21b9485a50c9862e0d3a863c8c909de10ec3f388af0a3519ae324866a8f7b0e7c1d0874f0d921ef2862c2e90525430e0bc8394a18304d40e950bf8f4a1404303848d0b6942f63d285010c0e12342de50bb925642e648e8868a16f0c441c650b583fa196a834c43b20d142ce13983a0a163123428085bca15f1afc4958381923a23e21bfc38100f60dfa856c79d09de17242cf50ab8f3a05e41c849279252249a854c7770f79429e3f18930a14b16ec3b183a2a147173428d50a18b76427e2838509006542762ea85b4a13717a423f845109654266136826b13d9) (ReplayFast.packedGroup 6 0x4f6029813c91630f4489a48698f3a21a21c8c79f0721195e3208656823300e408c420180760802101c03b040507fe01d81fe887f00f421f443d807a10f2220c03d0881029e01b80a6815300dc05440a3806e028a052c037014902ae01b80aa826f012c09b411d8072047205dc0490175089e0268226845301341144225809a089208fc039023d110e01e844284570134115411b8072046a22ac04f08a9115e027845688a7013c229445b809e116a22cc04f08b1226e48e889a9127247445847f392521fca00ac9010029221e4808886906324044184829920220a23fdc9010ff522464808892910b2444442487d9222224242dc87d10b5214643e8850904721f441148bf91b622fa45bc8db116d228646d88a09043236c41048df920623ea212c91308492136489884c9167244c459488b9226237a43cc879111523ce43c88f4918f21e4463489790f2225a46ac8d511e521de46a887690932354424483391aa20ca415c8d510551f6648b87d89107245c4414873922e21ca3ebc9150fad20b648a882c8e8b243c3a2487f921a1d12401c90b0e891fce48287448d7f23fc35f47f191fa1afa212c87f0849038640180e080d31fcc03447eb8fe201a23f4c7eb00d11f6e3f48068802b1f6c00a47dd8fba00523ecc7d90029486e21d86e30ede129404f82ad03f2196a465c91d1196169a1c6c79f07190e563cf8394871f1e7c1c743938f3e0e4a3d9c7990f651f0e3cd87c28b471e742d145a78f3a169a2cfc79d0b3d16863ce85a08b4b1e742d246598c82196232dc6410cb547f602891fc9e8f1bc47a351c580a647128e7c7a3239d42a602890a8a39b192c8e651a584de46928b5c7a322d51ef63d087bca3031e8c8c051558f464552894c055225145be3d0916ea2a319248a851278082449a891c0572245459e0299166a23f1e9488f511d8f4e4472883c057220d44461289110a20303bc88050dd8f464372118c055046108ce02a8232846b015411a423980aa08e2232c05708c9118e02b846288c3015c230446780ae119a3e5c7a30f951f263d187c88f9b1e8c3e647c78f461f1a3e7c7a30f9d08de02a8236842b010c10a45b98f4a16e22dbc7a50b6d0e963d383a48b7b1e942de45b58f4a16d22ddc7a50b7542763d2909c8f731e843dc41f78c9e07da219c64d0865031602880c48193014406446918c961a4209fc053027d050e02981428283014c0a040c780a2031a060c0510181030e02880c2816300fc058412f808204ba09dc053027519b6324866c8ce31924338468f8c961a3a346c64b0d191a2e325868a8d13192c34442138086084a10dc0430435085e02182168433010c10c4449808a1122223c045088d112e022844a889b0114226439d8f4e0e721cfc7a7073d0e863d383a087471e9c1d1466f8c9219ba339c6490ce51eee3d087ba8f6f1e843db47b58f421ed28ffc05123fd47de3cc91f68047010c01151dd8de2477247bc7a511ed453e02a914ea213011488452198762485a8c5d18b0d7d485e0bc90df21551f5e3eb8014a42b030404a9213812e1b72908c06902321fdc3f5520f88ca19342178764a41b1d9408a9204a4171b5413f827d0eca482628185050065481e9038fab0c6e3eb2903c63d0c7641ba902c6d50da602748a15203a00e40b41ac8efea40348047cd84071f194806204840b2059429e0d481a3011a02c2455c79b0dfe12d43e190a7115547fe07484bf23fb025c06151fb80a2015417051f98dca07f414951f78f3a1e6c5eb51f58c9e1b5410b82a8a38711fc27184b49e8f0c148f9448f8056123c8e14edf89f2150a011c06f0046085a706ce0d1dbe06fc7a34f4d9e9a3b940df8e14a3e71c24273872c8cf7190c37e878d044619ea8f8c303055d47be3b486e10c821e6446e884b1232196c19b85170f653f4e7f18eeb06b23f4a427c84f1073240c41c51ed890e42b28f5c07300e207928f4c0410086312465d832d19ed479e3848728a16f09b485b51e585d20aea8f1c7050e5122a648188a88abb15743b251e186421d928efc79f04da0f441c643c584d60ea41e251dd807e010c17b826f055120de46f8913106d476e368872ca3b33ed431b8fb6a3af20fc43650d5a1aa1d128eac1fd1975474e11e8cdc97032e0403451d1858a0b2c1d251cf8e0e1f228e6c7050d15472e38582f90e51239e4738913114d238648188e08fdb24443f68068a393057c03e51b7858e08ca407c915101d2a660b491b6920f247448387449423201c50883af13ed201e1d883b915311fde48b88068ae31fdc2b882f2a38f281c1d78a16975701a40518b81a3761faa5bccb810b82170c5bc4b81970217345d551c582c204ea8e1c46509bd47063c2878d163921564898854a37f1dc4484c91312121d12400c915100146f6474886ca377245c3fb51b982d646de078807ca36b03cc03e51b3815e0aaa8d8d0b910a546be074807ca35b05b403e51ab85f2107a8d4c309060e01f28d3c26b07620e428d2c2f723471c2c17145478722207c2d3453f8a7e1d342a3515391ee16ec36e85090a0e09d4138803291771e8c38a915290e31e7418981792186168440fc87110fa234a40ec81f096e18dc31e855703ae22ec489881c903f229c4548913120622ec40f85570c76075a8d0c7a30f221c343e447df8f1e1f7a899c7a52265467e3d087770bb6)) (q (ReplayFast.packedGroup 6 0x4e6604580e301854e5e1399255062e0c7415582ad272b096410b53938efe04b41a5834f2723096c10a538f861e0dac199538d81e24dd29c5c1e7040608a432893898cea1a9a9c3c04500f900463f780691026225c09b801108a52a863d387a1100e2a849c2cab314420eb45904aa18f4e1e849c28a0595420ea450253858f4e1e8450ac3b3074e28529c1c08b01614e067508e91051235c29bfc587175d4df63b7877115894dee50f83b1163d4de606880cf1f214dde06e80d31c094dd60b481e4a6e705941a753719a82336433b8d56a6df144c08d469d8fd6235434e536d82be0e129b5d36b148a0eac509536b876e0ea45a45369a41215f215ec26d057928460f381fe93eb0a7410a48079422201c1d583b513e94d9e139933d0e9e0e8a9b2c47f22191476276851ca6c705740a0536181ca031a9afc70f0db94d761f1935b8e021f0a9acc1bf1c154ace2c384ed026a1e3c2aa92b30a350d961e68364a5cf0c3c97348a39146226297ac76b25e94d5e1f5827911761d5c1d2535587ce4d5291fc76b247d4d561cf83a10eae1b443e453538dc64c829a8c311074e0e3a9a7c27907494d3624184a486cb04d43c78364a5630fac958534b821604fa1b2c36b061e0d929a4c3cf04d24b629a3c13506c94d1613690aaa68718dc24f534183f210d4339533f8efe1d9299ec6f70f6d42de38090b6a6771c3c3ca845f0d114ce60fe87710cb14cde1878908a66b1af41ca5333875e240a95bc3e7256b4ad495b87b6a6631de43db532f87ae09b4486532d84de0aaa995c26f05c54ca613786dca64f05e41c9532583fa0cca991c4ef0b414c8621d865aa63f08441a7531d825a4a9a48dc8a512361eca936c1d724da4c6e243870309714c663868690a62f120c89e531584461f7a989d15d0db91d1642d8744a62302e423f82bf261f1f9435f530d908e21864308376a4871df4921530b912624aa984d20b07454c1e3ca8764a60b1ae42cf52e98eda1ba497453038d2619ea959c89311711f361f387cb0f9a1d5c9595301811600ca97fc6f925ce24b486b52fd87ca4b7297dc2f508394be6187876d25cd4bde37f90d6a5eb1b9c3d952f38dce44b2978c15b027523460bc88710b421adc46852ef842219b2976c223057545068a0867aa5d71e54345518f8f1a088c33d918f06c54ba61dc87b2a5cf190c3c68908a5cb0c5c1cf510d8e064432971c77f025a150a96fd2df24694b8613f83a0a5bf493c2aa52dd84f2447296dc26b0762463296cc0b90e060af296bc1ab035e3c8a96ac3130fbd4b4e03d8598a5a305c42d152cf81721c0c8e14557889e155a966d2710aa94b2e09a878f22cb13b48b252c98db60aaa8c4c1350f1e161c8c452c7826a1e3c8c452c5890e02e438184b4a5870c4c1c752c1a1be0e3a95fc16102814af627892bb84da21c2428c8510e894ae612a8236a56f1b043648910a56b1d1c3a787c925671b441ce52b18e2a09e448852af82d61662956c77f025a1502955c5410a7e4aa63bd8448a54f1dfc1a552a582d20e12951c31706954a8679a81b31cc54a7e0ae813aa53b084494dc6f50ce54a6603b8598a52f1bdc3da529582d6165a949c27307394a4618b8764a51f05c48bd528d812a0322945c27322394a2613e928784fe458a899c205054d427684e86c722654a162158446a5071e4438687c6a5030f94926527b8ee624228afd15f0aa9454601483208e2306141d1468f8d121a3c360871122a249ec118527f89f614f293ec185214949ee0f5866ca4f3109c23052778dc6161c3b784ed0b9a49d621d851b093e227c45a52738ed21b8446788e10cb207e41a35271917e21fa937c4f90a7949b622781310afd49ae0ca80f6a4d3095c11852678de649963ba87b4a4c7247426c52618fc621fa2eac7770ba947c621d91f0a4bf024c060525d8216496e0af813aa4b305b42cb525782da166292ac2730745494e17182e504ee08d2928c553249f466c466524d84f20e72925d12d0b454926188838ea48f024c06452458fd6212417851878dc6461a8f8c5c723e221a2921c21106914906495914b10d144b689687b2a47f1ba43d9523d80560302851c43b0b0e13b43b790a2a47704dc40787daa473024c06152378de6467a91ac5c3090623d2919c4fb0b6948c62e1921ca45f0fa438a87cca45b0c441ca45d58baa1ee2915c6572453146c45b88e29217138c485522781d2031a90cc487243242b2912c8a9119d488e3899154a44315842cb521f89e2172c90ec4830b3d486646788a90969485612c821aa3eb13bc180c4870b3d0bf618082fd00f947c628d88b311994746085813aa36f120c2d151a78fd6212417951878876195a8abc6e10f65454e2c28556a27709b41ca51358e261f1a898c8a72336154a88ac0e7018d443613488de89af1b3c26b50e3884e119286dc7d70fb521a62418868903b17c440e44af8e0612ba861c7a522a5151e3cf8546a16f1e6c89d50b18f3a44c284fc0452219426e3d390da95331e7c87146ab8f321aaa494c26b243124760289214922f19248fa448f803e123a438c3d310e124563d2909e9227010c88a46798f1619e2488c7a3230d243e02b90b0921b1e7c861490b8df6426a403c3b7100d24163d391d092071e7c85b49018de247c247fc055236d23f612f8a9891f71e7c8d348f58f3a455a46dc15f06f9) (q (ReplayFast.packedGroup 6 0x1d929dcd1bb2771545e24e80a4aa2b01dc2cb84f90b31544e07984e8aa2312f4a36550f88521122a86c4c10ac21182a85c339042d542613186a6867704bc19d83430ec9541e07794ff005610a4058829b27d554160a793aeaa07023c04886dcaa031594a7b54ff8cca1122a2bc25128ad53f603c80b10056111a9f7c03927dd53ee01c815308ee4fbaa7cc4230cee1152053c0810932029aa7bc161269553d627c8582a9e700fc075807ca9e312fc26486dca9df11a42118453087a53b6441888ea4471c4c3e743c7874e0f1c4814b798c1a488a5bad4ed16f2173c2e88b74a9db17145bc42cfa1b21772162c2c5059e1b72a75c0fd0a2e4f5aa74c0ef012202c2a73c0fd065a0462a72c66306a1538e0b08565027d53864198228a9bf133c8fe54dd821647121fbc24707ee0d541b854db89a21182a6cc23d03ce080aa6bc26304b619b2a6ac4d12471001644887ef000a114aa69c03d08e61fbaa68c7790eea085aa67c6f7299b1d2c3db54cb8126450aa61c6d52985532669886231a59531ea568cb719ee0cc462254c5819e30b2a61c2ad272a0aaaa60cc3d02a632b2a55c115228552a6a548d3f08e2353a8e9d4ab23a63322a5fc3311421314e0ab814f18a552f6404811aa977038ca5cc08b018152de021803f055952d604180a2a72b19243279394a967059c2978598a9630cc456154af86b22a32a56d4ad18920ca461f54ad86560cb465d537386fe4dcc1c254ab8492090c65a54a988f211d469b54a5a94a1fa2a53c0d501ba302a9dcc7f7277152963fb811ea94700e401e8c4ca9430cfc6a240c5811603126a6cd4d195a32c430f8caa9a9b52846a486231a99528631c86271aa9527e627854f1871527603c8077070d526e62585151a5152665538aad08762a92a4bc46b0fd13516324864f1a89212e868884aa92b131423154938caa329aa48c8871025523e06d91a6a91b18ec659547f8ea61d7c325864d0afe15f42608462a8ef51dca3f548b8d7a1692a44c6490c9e097410b522b8dc610ec9155487994e14546565485898e4e62a41c5e109e21682a40c63d1a6d245e038807901de03d448b547f995618dc656547d91aa1faaa3dc64b0c9a15842325479856a0bbaa3bc63b0c7a3522a3ac2ff04c61ca2a39c35918bd51a60209468a8e3332462c832d1a0951be65b865519f510166578d03080a33c2a36c0ef09d1351612d821699bf337c64f84071939337e204840b19bd31ee6a28d550a9e31eaa35c2f70e5151a6082808d2285519e3a587b4871f234c8ca838ea8cb060c0bf8032a5df1df497754638d821b2417148c588da108c28a84570b1a224446253b582c24ed2a30c7f70239517e0b085690b295176213844a8aef123426d456f8ade15dc3b2545b8fee0462a2cc2550469449e0ad9126a8af07ac10954558572401aa29c31d04fa0e72a28c69124d21a22a27c67304ba19aa0c3c18725c1513607980f5083936e66dc8ffb051240faa25c0e524bd5126391871d0db9451e3b19146a88f1b6c13e827f1229511621d8656a887096c10d54418c961e5499f543f8dde4cc299fc4f9267d4bce90f85cb25e51cc60fe88508e5f1cc4360872e8cf3190c33c543d88be4ceca1985830d22471412b802d046150ee30487cea87304d4773543782be05028a3c5bd0926451aa1ac5010af150ce22f87950af150c62d890a4a73b09c413a939ca85f0964185542d81ae0bb405191bb108950ae24f84e10e4d50a634f87050e4d4e3e383915490a34e3c1878850a84f238446746578cae127ca12c8a111c5508e12e821aa683227c41c849f26820a4aa10c26b07194a1e3b19405250e0e8aa0fc491089150763ab8348a83719942a1541984221bd415354178a7e151427c8596a82b03cc0f25413863604841a55411855e0aac102827500654ab627d85d725594bbe37a92eea81f19ec11188ed10b60d9a519d40f1466171451b540f8b82173c51e540d85720892a05c32d03fd5026087810d0ec921f606980a50ff221f42568452a80f145407d811ca80b0c7413e83a2a80704641b8886510154f5e234842302364f5c21e54018cee089a9ffc6f50cd94ff60af825507054fee1af8677045120d633b822708b2225c41a53f9905a089415880c0a7ef00dc06c87daa7eb12fc36e865d08914fce340856708c94fc606a8037009603ec9f7d3a90fd14fb60b480e5270d4fae38f87190db94fa637686a6a7cf1df433953e5912e205a9f1c515084610f226ec117065a14542a1834d1585135e26b84dc90931c343e742ef8fd6212417753c5a78a20923ffc8790ffd4f8603d8596a7bf01dc2cb53dda7ae046a9edc7470eaa15029ecca350b0e28e29ebc87910194f5623787eca7a71b1c36d82a6a7a30de420b53cf8ef21ed29e6c15301f6153c09b45238a4614c43b253cb898a03129e4c8e910054f1e18d8382a78b20b4113538381c64e0a9e1c66508954f060888764a77f03ec08d53bd8ad2165a1a2c25d005a041c1a293bb8cc6085a415c25104611ff6032806100ce07fc415880b0ffa4ee608c800901454ede9d281fea76b15a409f53b38d021a9a9d8c40706ed4ebe07e811aa75b13042b98460a7571a7c22453a98fee046a9d3c69f08c54e96415880aa7470d640f38228a7432d4c2e88b68a73f01dc274539d863600ca05dc08101754e6e33085310895) (ReplayFast.packedGroup 6 0x108c9c4903b0b221524a2d84568cff088433f831b254d19fe0108019005a009c8b18ea1044240b41279041048e3f5c12090070476085c9dd86650a8608d4110902d048e3f5c12790410cca40d43288021003200b401391630a1a0904803806719c6339c33a86850d0640dc3b28423022211047ab888110f2223440684572a0a152494a8f8c868700b41378230867f19fc3858232844308ec1109529005a0d0c82082491fae08ec110821704261bd41219007046209bc155816d015e5462110c23b005a0d0c8208243200e08d41248fd700420064013833f22c6143403180f919c6339c191831b0efe049419c944121ee3a84343811d206e2014110951f207508869f68eff00ce018c11084a90be2185c81f4343804200640168027067e458c11d802f19c6339c0918ea1068640dcab79007047a3f5cab0877f06721a049f9941b0d4d5586ab982172776506a1a1c343064655821a1c117067e14349f68eff00ce018c11d80f9004e338c673811d100a0d0c81a93c72076088425485f1207e55a41c1807702d2030c7c69575aab238aaab4c021003200b4013916306361dfc08a834f0a821d9433285ad0d4e1e5430853c7805e339c0b69259273655cc9e3834f2882546e33286a6868703e4031833f0a1a0474404888727da3bfc033823b19ce108c9c48441207619440b692592ae61a9c9e39440867f4fb477f802f2ad240dcab0832306360cfc1a18ea12aea0d3c9e190352a364e26211806700c64e24a0385150ca220244438440aaeb0d0c750833f2ac20c8cab4903727da3bfc017877d089640d49c4951ba4ae40ea1a1c33f2ac20c6c11d802d19c6339c08483432a361d9480395718d0608d29c4c54f00c6501c402888d27110cfe01695692ae208ec8208243200e08d43ca86752ac24fb41248fd7067e3a8481b8eff2aea40d4abb8591207555de03188c58a9e2312abac02f088d54a6a94903aaae705b41c15561847655841c154ed88ae53b42205571847641041219007225308d48948688aac305b40b49560aadf1a1411a5569a4ae40ec11d80192ad23e340b490f901e618dc81c5569a4ae55a2ab6c4c108c154a61c181692a5155ae31c9038aad318ec81d5567a9aa38aaab2c11b1d414e26033823b08464e2422b556389a2030aa72c16d0b294fb611d94e5205a057c9f653a9804200648da48c38b1a4ea446154e5a9ca05840ae9561a07654a631d8f8ca9cb093c820823b005a090480382350d0a40dc01782471fae338c6738683281253943bf93c3206a108c191867502063a84033806301f254a481d8515023a201444684572ab715240a05529805e091c7eb824f2082338c673823b005a090480382350d065024a72877f278640d42ca823b0a9254a481693eda7da0e0aa94c1031d42019c031823b01f200b46718ce70482091c12790071fae410411a86850d0619d481b94090846539422b832328b7516c447552387ea07929f6c15f2a52043c6718ce727da401c11e955b1fad4fb60858f57047600b411893ed1f1a55640d79461aa4638aa9f6c23b02be040cab090412a520e1434290370cea0c8c750806700c603e40138021003243bcab180e501864fb40a09103095240d42a4903b08b21454a30888eaac7042c7ab81c51c555586a94810f19c6339c124824f1fae40b40af955b86721e540a05529847600b4a9490410486556aa94c23b19c6339ca9494090efa1a9aaafc0c31c5554a6081810b1eae043411d802100321d1c1a5815f070a01f4a9481e31f1954a60af81b12a5215d481f555d821e00b4a0483392775088611d880f111a03e4016854f026e116433a82212ab708d48035559836606b477f810b1ead555e28695558a2a554e2239034aaa3109c223554faa3e164aaa6c08101123684aa5c18d1ead550638a91a128b20b7aa9fc0d90932029230cc6190a92547c81d854f26c63bfa30cc637207654fca8f8eff0aca40fc25595410c3240f2aa4c49b0149551e04180a48c5718ac81e55418a1a14ac0cd90351b4254c4a77553f8a1a54fc81e9547206a14cc75080fb09c25502aa3c46b0846125caa3843d095212b44428e2b0ff20394061939900fe368406c80a4aa7f14340cc852b03363a8481a8da101f654faaa3c49729dd55163c9860d2445550e2358452aa8340e4a9d90392a3e14343128631207e40f42b08565033214ac0cd90371dfe3a8481a8da12a7f051ca9893d6aa7b098c03e553b8c7a3e32a9cc14b02620da41fa841905ae401c9018241026e20544328374aa6f175ca9ac4fb0b7554ce06383e90c2d54c624d8499207a14ac81a552b898a38aaa8fd2952a3d548e16b9032aa3f3e34a8f903f2a463a84297812329c63bfc0d98e2b2a5640e4a97c4c72a5b03a4274552b8c6640f2a91cf8d2a3e40fc08b9523207a06a40d195011dfe06cc7159399098e18cc81c55239f1a547c81f95230a1a14ac29685d7206a1844309952d1eae5404a958eff207206cc2638e2aaa5b547c81f8ce319ce06ac0d78eff20661f140b09409027d54ae0ca95011b423bfc24c81b301f64f5c71584d1206d54a60d581411dfd549e0b68384aa470514a91552584ba43e2a8fc1b1036e547aa91c14f02923a8477f9521820604faa8fceff29ee3d5aa8ec4fb0b6d546e120823d205a0cfc7eb53d5809e4f52a8cc019004201f219cc3410672)))) (q (q (ReplayFast.packedGroup 6 0x1194231856f0ada131477f903f039a38aa295cea1014e3f5c6d08345001a19fc07c822127de00bc81d8685206a111ca98852b2072198c0d44685805e338c673846908e240dc81c93f30cc650247c686851dfd10de328843715cf112481a400d8cfe03e411093ef0236202441487fb004200640178ce319ce0294005800d010602047ab8e2b0216044c0888eff0eca2b9c81d93f3206e4f5c2359035207203a403e816d205a0cb4101865108912b9e07c8221023600e401794fb055e40e481b84c50d02118a1a2cea1005e14341a2955520750d1628680a71fae0d1475044ab8a2e554a1a2c3451dfe05842cc4345828e00e407c92af1f1a03541a28119065a495c81643458096088401788090fde1664343903708d2554a157c46d06890a9615286c9055d02de25484ad2abd029e75080a71dfe12ac7c680b702ba00bc28693c315ce40d205bcea1014e3bfc887867f09563e340ae80b7044203e4010801927de032c03e5389833640f2887cce319ce054c0a8903b205a5574880c56b24b119fe0169388895700bc33f8ea1014e3bfc0a780b7044203e40138021003200b46718ce7221e12ac81c807d02c240ec28a938927de03540678da11c56440406080c323fe1c5c36e829b01614e26027804d206e55bc80344ab814e3bfc06e86392076058425552659c56558c81f510f9d4202dc03b80cb24ca40e42558639207512ae75080a71dfe053c05b822101f212ac28693ef0b2e013c2b490368957029c77f8ce319ce02dc0868ea100720884016945f0b2a40dc2a4856b0aca013ca04955d207e1f6c9dd910f0956223433a8458a4cb032c03b814f044203e40748e2b00924fbc2868ae78a2a0d062cc903a816f029c77f8ce319ce2b9c81b8341206a11cc81d81612779029e0178ce319ce02dc81b8341206a029c2398471207640e4a869113a07e198c0db8f8c8cc705ac9d440a799ce338c05b9037068240d47508147009600e41108021005a00bc33193f324ca01dc06587ed0ff24e243428f8d29e603cc0728da1207238ac05382830426085418d9112a713009c0108019005a338c673925924120ce41c15265803243e4343c16b1f1a1a1601781b7207e1584a6d95748cc7339c67180b7206e0d0481a8ea1028e012c098822101f2009c00c802d2076145434286510cbe198c1098687271243e40b7811b27de20249d38887031a066c221903d0a7e49945ba84970a1240e42dd95110b6d4e9e6d082ab01b203341379039279638aa9c4c515028e012c11080f901964fba343c1470096088407c868727dd427e03b94f301e6368424c90388d0f006401780cb21f205a47c680dd019e40e471584c5274d198e34286631d42339c67180b7206e0d0481a8147009600e4110802700320c8c18d8211280e0d2c40487ef019643e405881691b4203547c6468599ce338c05b9037068240d47508147009604c401c822101f200b410b83230636501c4028809101e20b43f780cb0d0e443c1a586750d0a1d348039203022a04dc115854d016a559c81f46878032032c87c802d042e00bc6718ce702d23e3435380dd019e1a0481c8e2b0672131428284608683009c0108019005a00bc9e1866522c6085c18d877f27661d9205bcea1005e2b9c1a0903b016e19fea7f9034816f153c0a3804b00720884013802d084614541a294070646085c32884411102220c44680b70fd10d162a7804b0442009c4028809111a1fbc05bc453019612a405b955e86832b9c1a28ea1028e012c01c8221005a338c673867f206a108c9e387db2712223410b868706360d048878675213e115a9e3c1310042006401680cb00fa05b40b5902d24063e341aa8231019e51829c4c6510846051c0258039044200b40348879088214342cc813102da480c34f823495cf11b4234903b0cfe40d21a2cea1028e012c01c8221068a40ec33f903508464f945738551207e4f1c034887927121944220850d0b214e260169389042d4f1e01380210032032c03e816b1f1a037406790391c56131c0614ae7a7ca4f1c025822101f2008400c813710261fbc065807d02d610849008ae6a7cb108c025822101f2008400c8549026e204c44887ef08a6032c254807d02d63e3406a80dd1b4251b481c53c78096088407c816d2a324964065854924754e2618d8ea1068a40ec33f90350846051c07c8ce319ce1a1c1a0910f0cea231484fc5490b21231609b93e508ad0d0618d80270042006401694e506821a9c90493068d0f0c6c673877f06964964a2086a68cff00b401793c30cca085c18d93c7213d0d160a380f9005a00bc9e688110fee0d1481a93c30cca143410b832302390d169e688110fee051c34394070ca20c8c10b4221844240b41279041048e3f5c1209007047600b46718ce70cfe55c41a2467f844240b41209007047600b433f82348d0f145421193cd2922110233fc02f044240b41238fd7049e410433f93c3206a3a84120900727da3bfc03186750d0a40dc34388c520751a1e110902d049e410433f8241200e1a1c3418591044240b41279041048e3f5c016823b042e197c9dd82130482401c9f68eff004e008400c8ce319ce48241a18765055604447ab81ab1f1a4a9e0b594f28d0f00bc110902d048e3f5c12790410cfe4f0c81a8ea10482401c9f68eff00ce018c07c83230636443c33a8685206e) (q (ReplayFast.packedGroup 6 0x224441884a901a638ac030800d00f2088401381c101760304819903705620b5c19f9543200e004c11244ab85a63e3407c802f1012204c21e80d91b42066c08d903d0a1a12aa21ec0f9026e12a401c865d1eae044c088843c8cbb012c00680790442009c0df80bb1c5640dc060846b06860cfa21ec0f9026e045c01c82d31f1a012c0988221005e045421e87ed0fb61fe4446865d1c56198e0c7903d031a368424d80810149197625482d31f1a04c40068079004e030419f903709a240fc0e7903305ae43c4901433f8262116433a833f200e480c33b826320810cfe03d807921d20b5c19f42d3809604c40068079044203e4013802f029206ac7ab811302220414750803905a640e406e843d0fde1f6c409888d026e06dc0da9559207e40cc715925f05ae030ca6a9007240612a481b82630cba1162330c00d00f213a232ec677208118ae26384e8868b00f423887ee801b003408281031eae3bfc1a281ab1f1914ae2a4859689eb00bc091844689e7059c2cb443d88f211ac820903719c6339c2388477206a10f481d4345801a058c1a29518887b4e6c9f98764868b04147ab81031dfe0394062c1bf1c5502ee0e181bf24c9003675080bb207610941a284f302ba10f40069041017640ec23d80c51d42088407c802100324fbc0248e2b01ca01f2279c0bb20763e34ab583450216067c21e800d208202ec81d847b018a3a8411080f9005e555c9f7804f009251b4a959036887b02ec81d8ea1005e555c21e448181ba033c06a90391c5652146d0443d887a40dc0658345001a410405d903b08f6031475080f90042006403e815d1f1a037406780d5118640e47158da10a96521481f443d81960d1421e81398272546221ec0bb207600bc21e8f8d0c72033c81c8e2b098a118221ec34501960574a8c43f789a24e621a2ceff001a410405d903b08f6031475083f706891096017955687ef012c11080f9005e15242a6854f207e40dc0bd858727dd0d160069041017640ec0628ea108f603e4017955711850d0e44b8068867f40cc1aa902c82f7118426094db2072034c715410f81d205ea05dc0bb1f1a043c81c833f1dfe0584a8c80e92ae90cfe05d8f8d021e40e4169c027036e556481f8e2b0523131c07480c2821f54ec05dc0c5001a41041108021003205ac331903908f2043c77f804b052240dca79807d1b42032c07293f71c56200425680bb037e0ac47ab81cb2066078c0be83ec8523043c77f816b0042006403e80e51c560a440e6903e852305ac910410f82d60b4c00690410cc640e423c816b018a3a8411080f900420064017804f014e40d403e80cb27de143422340a7809e042c7ab8479007208840538da1010603645c0953e814f042c7ab80a729d64e22062c00d20823a84016814500ca053c0a3815302a23e3477f903b205a042c0878f57018a3684041833f206a4ef481b84230522198c81c433f821a00bc6718ce7067e5024291844b0efa0e0a19fc56b0b2d0a466718ce7093254fc3fc8885087e10f432886550a1a3f5c10b83390ad61642062cea1029e3e340a2802129e5029e24b9388801b3a84010800d014e053c0a98f8d254e40ea053c00d014e3f5c75080210032031481d92a71f1a0a4403e80e32ae90abe2868598852300849538f8d044203e4016816102da3bfc816832d02322014404880b105a20a443283f720660a4411882d72ae90a46803920327150316750867f001a00bcaab80f90442031481c94fb01ba3e340cd862a818b029c0068ea10cfe00bcaab82af004e02c49e980f90236202441485850442008400c802d2a320a4481a94d306861c7c15386d104de0cfc3db8345033606547c680cf1c56031426389150bb90d1601380b10042006481e8345031a430c5ba433f884a0cfc1a244258e9e1d340ae818d02290d167c681a3019e497c715433f804e066c7c680cf067d0d0e01380b119c6339c29f819b1f1a4fac067826f067f03047154291805e1124328865d05210abe11080f9019603bca7d903885233f5c1108283054e08041a181e7200d0036750867f1b420d1400682af2076054c07c811b101208840178425067e546481d815301aa03640668f8d20720a44715442581f2054c08d88090cfe088401780cb067f534c81a866108910abe33f822101f2008400c802f273640d41578eff028e0cfc03e859701964fbc2348471206e40e42b09112867f051c110816b0d0e3e3481b846927e10abe33f822101f2008400c816100fa032c15793ef08d20b4e9de9036855f042c7ab8083003200840b0807d00ca053c0a88f8d205a198c84f80e524b240e471585490ad240dc211887c801b3a846718ce7001a051c0a981511dfe40ec8169101281100366d083451d4203e401080190236003406580d501b203347c690391c56198c03e903b052305740b482af052240da157ceff100a203c01c8027005a00bc6718ce7279a0abc90184230186030419f82d327ea40d2148c02702f71314061400d9b420d1407c8ea1023620243fd88051032203c33f80a71fae00e4110802700420064016802f19c2338c67393ef001a14ac2c294fb08e611b481c9035206e111c22491630a8219742df868528121d9477f81111eae55bc04190070146079c1488285002a120424f9341113a21b421284f309ea04dc8c6817a8d0b338c67387570d02) (ReplayFast.packedGroup 6 0xc441e3884b066910f637384830b96127a21bc15d23691096189836723620e321adc793239d0d063d39290867f4954882832f830205f48a142e5858a039c48e42dd88fe127a169c2e50da20b72110c20703ed07a6072923881c3140430485b481770be48d140a99cc64254256908e814f1c143444013828e4efa006c01301763bfc006807b2ab5004e053903b01763bfc0818ea1005e555c053903b002640dc05482d301763bfc08180e11d410476376866c81c303e446140b7865a2b2a053c013014e40da054c0bb1dfe003403d80a9208211ec9de903a815300bc05d8eff00c20b4c0818ea102163d5c0068079044203e4013825704ba098c8038fd7205a0cb4053903b084a047440487fb10522844a6c8283086e551c0588da0814f02ec77f800d00f64ef2009c0bb1dfe003403d802f19c6339c009846d08d211bc81d903520824e6c2cb856b2811004e05d8eff02063a8400680a7200e095481682511fae0cb4169810b1eae043403d8221005e338c67394e7100a2024406888d1052231c054903f016e114c0098423040640d4328844b0a1a16340a0903b0ad6148a05bc00d00f2009c25484b12abd02a605d8eff02063a84169800d014e401c1288fd704aa40b40858f5729ce02ec77f81031d4200e4110804f05a620243f784811f1a202c432800d014e401c12a902d04a23f5c196807b00f21972053c00d00f2088401380b71c56030c25480a71fae0974820867708b2225446a869a814f02dc715804f001a01e401380c3014e131c81c843d205a12a416980bb1dfe040c750822101f200bc1968119100a20244468829000a0cfca6c8481206a19447c686190895029e21e902d05a602ec77f81031d42042c7ab800d014e09747eb94e7001a029c12e8fd701763bfc0818ea1087a40b419680b71c5601e401380c3095200bc4028809111a20a422994d90846194457340a7a07e10f481680b71c56003403c8027009e030c06082b10952087416980bb1dfe040c7508039044203e4016904104ca19dc41a8459001607a44478895111a46ec3fb883311aa1f6c115835b06820464191832f0d32194405382830431029e7c682d301763bfc0818ea101f200bc6728ce10236143422390350a1e10ec48380a9014e038221ec0b71c56009c006807901820ac406184a90442096c1318fd72082079c41a434181763bfc08581b11ead02de0068079004e0d0425480b70cc240e21a0c0bb1dfe0b4c0818ea1001a01ec07c843d0026114c44787f7023614342128340887b013c16980bb1dfe040c750803902163d5c0068221087a116433b904104ba098c7eb902d065a12ac3f7880929cd12ae16980bb1dfe040c750800d00f2088407c8027019a3684058811905064eda21ec0bb1dfe042c7ab8089009e0b4c0818ea1007203e4017888f0fee1f642119035088e143408d42d381763bfc0818ea102163d5c006807b00f20884013806502a6054481d902d04aa4ef412d8263200e40dc7eb904103ce165c2a48565207e03140e38e2a818b030c06084a9056220d205dc00d00f602ec2a480c5029a0b4a062c0bb0a92003403d80c505a7553c81d417b82264f02062c0bb0a92012c110802f0a9e153481b903f08c205eca6d84c11c5640e423b80c51eae041475080390fda1fe4aac86631f19029604080a4818b02ec2a6903f0a9e40dc017854929b6031205dc00d05a63e3405d84ab20590d160668da0817702ec1a28ea1020a3d5c0df81c3087a38ac263903e868b0d1481d814d01f2109408d8805101e13d41b48345207605341698f8d0262003403d8079044203e409b920304a23f5c196865daa460dda27ac369068a40ec0a682d31f1a04c400680f910ba217c40787f7026e480c1288fd70c5a40f40cc818f1d42539c7ab4345844203e432e902d029619fc1fa86851c5613d41bb885f0fee04640df834489eb0034098865d0d0e480c1288fd700f640b419684f48d0f1974816814b001a01ec07c813710221fdc2cc850d02465592342c67f0cba40b4006807901f2009ca9c80c08cff0b4c7c6800d0ceb01ec03c81e4814b0334052465d85a63e3400684ab80f212ac87844f59d42048c2cc44ab801a0954803825b1fae079c131904101760884017835f09562054419822927f6503433a9037292a38aa255c0f9026e051c0e083459d4204147ab40bb85a63e3481c80bb028e052c750902d020a3d5c1a281c121dd0d16090837e817702ec75081051eae0d1421ec00d00f2009c0df955e868b02ec75084a9068a13d481a429b85361b721a2c43d01763a840828f570096088407c803d068a204c32e8136887b02ec75082d31f1a03640cb8da0867f108caa140bb81760cfc06c80d31b424e64715433f817600e4025800d044203e419f843d04aa094412b902d1fae4104196847924210cfe40888130fee0cfa21ec039009604c4006822101f204dc21e92030ff2098c3f6847920810cfe01c8221068a1fbc19f9034887b02ec1698f8d001a01e401380c31c5606fcaa68f57031a063c6d0954920790cfe00680f9005e11e42359041206e097413184631fae40b4350832d0896143408e40bb8072012c006822101f200bc2558829017610f41a287ef102240d423c87f72082095c12e8263200e3f5c81681e7065a080c08e86510a1a112a05dc2d31f1a03646d0954b0956))) (q (ReplayFast.packedGroup 6 0x1b8ca9d921a90571a7c415866aaab30f24aac542b8dc610ec24187070dde46042ef8869119e238444f91870d2650aaad0c7e310d119f6111867cab3f452c98251798e1645e2984c70b261156760c292e4ab371e4c30487caab33182c89a55978786473aacac60922a9564e05c86011cc553e640f93229f73394c79281b31f71530ea6185fd2b2653e446983ff10460752ac9c48702f20f242fe8546ab2305ac0f2558f87d64932ac6c5c123e91a263868688a6531bdca679328a1a7434c16e5529808a010c339541ba83654a2ac5c3eb25b956263c98578ab0f039448e51f189de47c2ac2c47f2a9d560e0b2812eab03061413c949aaaff4e0c0cf557d8e160fc22b7c057241215bc08a557baaa219aaabcc5d30b922e0aabbc6d30ec9559e189876b2acd452618c9148aaeb12b43b2557189da550aab3c4ed2acd55be01f80410341500e2e49402a9370c5c1d153478f1e4d1a696d49b1a59555e21d9556aad706fc73255698e06237aab3c78f0d55559602a80570d2147d62fe91f4aac705c49c5556183d608caaafc7932869557601c803d0a3d556e0bc94c2aa87190caa1555982f2513c9a8c81f26a14786017803123c1555e28f934d022e027c0cf5555a84a4d32aa9c51b116e21faaa7c6430df6237aaa6c5010ec94d362e3934ca9af1df4108931f2486535c15280af222d552e35e8390aa931c5c24686dcaa8f21ac2d286b91211550e3c58908a7370c649cd553f8e1a1e44345553b84ce237aa9cc105025d54c68eb92d88d771e7c46688d31212465435d8394a89f171ca27550b8f3e05e42e384832a154e6e138939aaa471b1c36d82ac9e57192437a8ae71e56548a9f9d3f3031154ae021803f054954a622393e6aa47111c5735521805e0622a8fc17b03114c7e3be931ea853171ca144f959f2a38bc0d98f00aa3701ec03b830aaa3303b40585511868e0d2c12c877d0429542e89c944ea9f73e5c79f81c31dad53e696c94c3229620eaa79c6eb11bd53ae12f830aa9cf3b8c0e68e12a9cb382476d81cd1f6110a62148494a9b7385477281cd1f9d5356a6a8f1d03763772a6ac1b70366392a43ec87d1f4a3b640e68e0690fb21f478881bb1bb5534e7a08fa503863b626bacd8d1ac207346ba54c389de17f424385a6a97f17f4434549583763762a48c07900ee0e12a3acadd06d62c62a30c2790741511ea23914707453ace28b8eb2a8bf1d542de534f87d64d3a19ac6430f1a088c19a54298ede10eca14944f89de513aa2dc8e1113e486aa27c4830b49413e8298515209d50c63f988dca853509c32d435d89de1dbc320843b0b8e0d72812d25b0276049c1a54f2b88521b721b0c25f07090d762418f2b204a16941b0835d24c150860d480ed214d50767248faf03663c6aa0dc2090065503e21484468ce35544338540d82ce04baa05d1390b49501e16f82d30e2e48e2931c6d10daa1b6c931540389de1692a00d4510d9e10ca218c4310a154feea2b86830cd9446e88d93f5a38a160a9f9c02b0a154fc6a23914707494fb6339944f04254f96474867ca7c70c0c9e5c6f10e594f1e136831304460d8c15d93c3907e215a9e0c747283944ce1389132812b491c064809507454efea1b814102b60d2a9dec70305d609a498746598e160bdc3788729054e1a4c0fc8658a7771e24581538985d21cba32cc6e10ed219628a4c763063645242de422d8b7209c418c820503ee0b1c11693d3271216d43a693728b734ecca3285b70b7214249dbc49300654ece28384910b694ea69b98348a74f00c421788c2a73708140fb538b862e49529c4d3890ec616d29c4c5b90b6a1d342838349040a5192987c487261e4b629bcc6f104e60a9a9bbc76917694dbe37791cf26831d1c3db531187660bac13491f8a61309bc37886dca2d31bc42469168a497120c2e5924a944b1b8c3728a24a5ff0c441d69420a5ef1c0c98852cf84c65582448c7a726111b5e36b8890800311b4000433b82ca0cea962c15128054a763cd92fea4171e9c905520f80ae483a858c48321614a463c6940ea4cb16a4a1848d18bfe23428f8c76f23e1244e1288912918f0c4c46348c38e1a230a908c6ef0f7510de0298436a36b0544a7351b188ea53e28d6c23d297d468e3789474a257053c08d511388da4f8a888c2432801443e123940aa20317c4967446782c2119a878c25d2a3543be26392268d0b097434250e984ba4eea867c25b2a15427e0ad9520a11f098cab949178d86245a820c6c3298519e637d8678a00f1bb4a1449f584b227d26d0c0d326f1339e06f937699cb181497b48ff84a623fa458c79f116121263c8884895cf1df494e4a1180864442463c26b07aa0e32461c79128a122460bd809b031121f60d981b71c7d12b618d84ac90bf44ac96c483585ee4cb2418c5fd258920aeaa8868890330f9c4884815a19e1f0a409c25f23592006224802b01611fee12c821288cf15ac09f4335920e214c1b14011874e0cd2002c4c108cd0006027854f002200140008813026d1a860f3820085b309ec16c92128d0f03a426392388d0b199410b467f81fa054c9b746678de21caa331c0e724bd198636086d1054d197602280ef00fa186601284488b1b03bc058452384c2465a27ac09b01321b72258c77b023912b618c80328957199c22444818062085222cc0f509d10f1e0f5882a866b) (q (ReplayFast.packedGroup 6 0x24262779556914f1df4b4087d516c21df4b40968d114e0f9cb4548a7ad1e1df45a096810efe2ebca458bcb0f321d9c3a38b850fa22f84acc90dd0e0e2e6c5898a7d2b2a4f8c05c831322022f0c2c89227114e13b49bf878f185e2422b47c77d16825a043bf8baf147e0ec4b4785cf247d5a3e48c90d125b62c4ab46c77d2d021d1c8e7968aa9171df4b40948b2d171f445f0548bad021dfc3be8baf0b9213bc3b387472d162e6c3898b790f922f0c1e187d516c20f9ca45568bad021dfc3be8baf0e8e46042ef91ed11a64654b4587d516c1522e5898b410f1e522ab45d1cf21ba0f9c5898a7d168205e445856898c165a1e24685bca87b1c3ca1e47218e421b72b42c4e127c5105e0c58416ad071d3c3a6818507461b6c2de56818efa1de45ef567fa44a20c2b3ed51b233959ee07280c0a8fb13b43c38313120d0a1614284a4a4ef138c23f9276a68721a4467889f090610ec371934323e11a6ea3e869aacf321a4a139352acef123430585b4aceb0c0cadc56738a7a06642a151b38de246caa8fc4f52a3d59c609485408cdb17643dd43218ef619b20fac1f506410b0612981f1058208c225cc8a90971421631d90848e630ecc398566f8c3e4142b36c79d246a13c4930566b830a42f2b34c12d0efe4a8a251c6bd0945597e27885f506014e760968ae72cbe4c7c222939caccf03ec9f7566584de0bdca0c56638906237a421c84328ae1a2ab30c3af07562ad28d1c2ff23454f1611e93c494231d8450851798f4e45e2990c76f264155263d29548a6a71dbc9a953298f424ca28c3c76f230d4dde3b79376a6731b9499c50cf83de433a26ec36909b9031612180c4ac8f0de4b23565f8dea04b45738211055a4c7c22280ad0959587e17a961eacbb22f44549100acaf595c917565b8dc658e2af4c3132bd2477ab2cc23b044d595e38390dd07d20be48e591830f225956a9795e4aca70fa417c8418aca31f94460564f920254240cd8420ac9b4664437564b8dde4d048c0564989de1724b1546898f221a22a98c26d2a62477ab23c25d068d57f637495fca1fb0eb452447cb8f8e43f43e54671878e19c2b22c1f10471590e38393e2ac830964210563f87a60e52b1ec31307a606ac1ca55298de654a2b1dc075008601040398385068d58e621d9634ac6f1a7c33750d388fe434ab1ac4e305b958ce2e68b8cac634404b17c47f231558b63f282beac570f4ca4551df8626477ab0bc7952c2d58a637b919eac4f109c2245335a172452c99a546b8de21c2ca3556258e12136251bca2b0b9a28da513c5c50ba2289a989c709262554762eb951ca66b4cd42d347178f421c5aabdc7052af5588e13193e8ac4310d42a2561f84de0a9ab0ec70b05c1586e2f29230a78b079c9e28202ac331384396561788be160a2fdc6ff0bf61f0ab0ac073024e5082b09c26f05c1584636386cf0e51583e03c807707050a7e14b829f0db94486210912108355836082940c8d1b1c14346560b860610829e4c643279219eab04c2f907e5554e320843b2aa54c6e05c931aac0f09cc185541b8dda1df4a0d56058eaa1f1ab01c26d226d1c5e38b9328a60f192c98355cd86260e52aa3c7052b9a1a7c3ca91212399522e189879d02f25774aa3948aa8bf182c246945f2b3158060868142abff1bc43945137a26e0e32afec3b125b644de89b87b2abf71c14ae650d58bf24352afcc5d924f9464638a9190a273190c37e9138a5ef0f7432192f6abef06149aa55f584be445aaf9c45d08654fee3a393faaaf71bb434f957aabe316642bf55ef8f264372983c501260d57b637793312bd70c0c20e841902d20e0c8d1c25b0cc2468aaf4c22310d621541b1557baaf61a32415c6ef0eea20aaa19c5010c0e50cc85e5305923e246448488c92609579ea048142a7cb4f9445e51bd916246f433d55e585a6095c92955cd8dda5732af1d0ed05bd4bde11192f6aabf1824aaf548ba9160e52a79c79f04d611fca7954338f2a117ca1995e1a9ba160aaefc257046d43561e983130f3e13bc0bc95dd0b4e1ae635e86b921aa2432aeec3d3062605e435d55db8dca1fc2aecc5bf24cd575e22f857aabab0c4413581fd0726212c19b43db87b64bfa9c4c69309c24e22845c43b2115460e17c9182a48317fc920935caba72424466859eaba31b8c990918703f21a4c3308728ab9f434446e55cd8d3e1ca23f3c70308fe1f9aad5c3b12b5648faae5c8cf2ad3121cab455c98f921f2c3898610ab8f0c0c20e55c585f20b4aae1c6f506a1570685f818f217956fe36882aa8cd71bb433553b7a7664edc2da55bd8306124c2de55bb833656e637882aaab6f0bd41559399265556d692b857cab670f5c05c8e50ab63434499355a9834606a40468188a68b03940614a118e9619245088348a3f70f5c9a25149830a4952116c5d9242104e637886090a0209bc17b91dd055647ec15380af045a082c1028195033a56a48a495b10272045232cc26f0cb14cf63bc933cab631b6c2488493296e00caad7c609271d56b63c98764ab37566c87e9594ab5744dc47d541baa52506a976c26905d64bb2ad3c5d90f721d343a795a6ab53140430485bc81c303843679594ab4f06142ec83a30db616eaad2c04300820d3aa1dc7932875568e22f87950e1e51429a4c2eb269120ae382882aa29b190c37e8223229954ee44f88e10c82) (ReplayFast.packedGroup 6 0x229c32080b50f321b842e284890c0a22b42fe8852915b122405a85c5114e1d1c0bb918121ba177c24390ad119e22a438386e10f3219049a188ad14c644344189685142522b63cc8a6f0ef309b4ab44605890e2d640bb90dd166229d413695cb227913963ea8b5689131dfc05a85c5114e1d9c24484e50ef222b430281790bce4c8a456c6e1119e1f8c47089230f660ec432c8b7914591de62e28b79171e29cc27785e704da21c457b460596f22e3a272c48909ca2de459644e5891202d43a381770faa2de45ab44898c0a139427785e70efe02d42e2859b114e1b843b3874702f2168446787e311c223a449187b30756473c8c083c30c2212243bc8853a6862d4a3bcc8a7016a1964378874723021c1c3b393e30606130439491332ba21a4ca288af114de19ec5c346bb8faa02d2302c5e70efe02d42e288a70e8e2e8c27886bb146a18140bc85a1119e234c47091950cb2522c53a46bb8e8e565c2f380b50b8a24a4272c5e7016a1dfc3a384e50c0b2cc40bb85a58faa2d62272c8a709ca2cdc2c391f1164d13963a38177016a1f544538b5b0b0e47c45a94489925228d451c90d514190c568f685c92259040635d85a6816b1de40808b69016a214c54186050b4a2fac3bf8bb50e8e077c18a8bc70bda2c643c7813522ca230441181d70172555a18ac779062a2d2405a85a517d610e63049682862b1de44298a8304da1e7c05a85a517d61dfc5da88a70c821d1cacc8b9f0e062e2421d86e30b9a5552080c0b50ef216945f587070efe2ed445386410ece1d1c0bb91812b2a2c645a485df259a2f1a05ac77910a62a0c2d28beb0efe2ed43a38bd3016a2d240bc810116d24aec58c8b9f1162207caad41018ef22f4c05a8b4902f2214c541826d0efe2ed427786050202530c5cf41018ef22f4c3bf8bb5114e04045e385f90b0e0c52080c7790b4a2de45f540b58ef22f4c3bf8bb5114e02d42f38101062b47c45c4417787ce473a080c77917a616945f585e710a62a0c302877f176a229c3be874d0b0a05dc5cf958d0202233c31c88a9106105de5da8bd30b821834ac48b890bba517484641018bce1d343a380b92b1a233c46988a9104649b205ac77910a62a0c30285a517d61dfc5da89d913aa229c3b38747178e473c1f38b69163204d43c785f909de1e7432085c10b0e077c8c491f1117223048cd914b1126241c41188d723ea4c8c47a87f102020c540eb863f02ee122421c87d7016a22b427248538ef21dfc5da88a710a62d24a8593f517a543563c790d4a7eb2c6427785c102f2179c2d088cf0f3e21c435b86bd04d6291437893f4aa171de42d28beb0e8e46043bc8853169216945f5877f176a229c32087670bbe1824b3f48538ef216945f58747117518163bc85a517d61d1cacb45a58ef2214c54185a507be2c622d2c7790ece229c4ea89d90efe2ed42d2860517a617fc34d8b888c0b229c3bc8b890dc61dfc5da843b0c0a2d244298a830e0216943cd86412a162f1c2e695112aaa2e7aa88c6072d05542e3bc88a717121dfc5da843b10a62a0c3b387870c064d7449688b30b9a1fc2a3ec5c1264518163bc860517114c2e353872e8c0b1de445386410b4a214c54187010dc61dfc5da950b17a618145cf843b0ece17cc2e687d316d24e245e387870fe24c2c9ae5389891a1c243a7874b0e92570485f8607217a05fc0c99389068e108418195110cc607b4a248576a7131dfc3a6874706f604ecada47f189da51f2302c6e30e021e6c32080b908fe1f9c30287f1070223748cc883b230e12d49c492d8a5bb13bc21d85c70a3d198637886610e594a76b4587c290a717cc3bc88a70efe2ed42d28b892a7656045cf92dd169227644ea87670d362f4c4298be5253a2c62a3ec5870a354a7637c87850f8624ac85c8313253a0e542768171217a2f1a429c779114e1dfc5da85a5171254ecac08b9f25ba2d243cd86410ece1d1cb4788e1230e1a4c99d961916322f1ca3e8852ad1f1de4453877f176a16945c49581173e4b745a486410ece1e6c58c94330f120c4c5e384ed1005586699d91cd16322f1c10e92d4ab031b8c3cd86410dfe11fc46f892f19ca2c62aaac4e321a554ee3bc92dd26432d241ea8b18a5bb1de42d2877f114e1d9c96e958117a54b765da8b8913b2275440ac5ff0d37120c2e384ef0dc610ec3cd86412cf221a48f888cf119a238444f88df1166461c252849f0df2147c124847901b2054c34d45a58ef21dfc5da82670d6e1af49908bd309de1694522826b04d22d2454192dd29360f0c0b88b190bfe169c3c488148b4b1de42d28a8305ee1bc43bf8bb526422f4c3578267114e0a9c15581f9013e2e2421d955526a516963bc932117a61dfc5da85c10ef209b45a4938b02e21bc43bf8bb526422f4c27786bd0d6e1e6c45385a5119e4fd6a9d8b88a6431de49908b490e9e099c38853218d7a1abc13387790efe2ed4453874b0e9209b41358a83148a1c2c378930905ee2e2421d93d3055607e404f932111c62284b0c84a08af31d343a393f50af14f969f28558ad1b161c5e3508d88764232b45c789163146262f39188ad032eec966c4ed0b0e4b32b3fcbc709da161c58c92cd8f3e0c4c09a878f2599555eacc8b9e953304d454c52bb8e2613bc86e91350f922a0c2ef83e70b822d2495d8b18a97f59fca5f548b91622c0a617c5f9243d))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae64b789d30446253aa43d48718795adea498cb292871b543b086c3074606444a15631ac6233bab4ec6d50ec25a72530ca61079a29aab5accc30c763262ae7d3392b9e4bfab59c6cb0d861ca466f96b184c64acab57c26125655ab636186cb0e4d5aae324864f2bb5126e603849b1a6d5aa664e82871945596e8e3965b15c1471e8e383b907622a8ab53c03f0daa1d84a3483a32d4a02b40909142867f1b2c36987610d862a8c4ae833f140d5a961d583b7142d25364a6894f065d5a8e5fb8c9d051232624a1c2ad1286250419756a198b6305c0d98c7eacc32ad44c286cb0da61d84361966107722c8c19f8a22ad3f01d4038830aad3b0cbc1d1569b80f24acab4cccbb19c60a24601569799e233141448c0e8467192c3278232ad2b10d42a14233860e0be41194cfd999619dc67e56938c9619342b48464ad2332d432a8cd2ad1f173c2e88b7aad170cbc1d256858c76328aa49d49319315a0e0cb818b24095a062e18bd6acff1d8434586d50c921b0c327874b0692504c8699143015a0aaaa66c6c32999596e5f181fd149158e63b0874b06952e0e2e285d1170557a6327864d2bd10cce18883af066558c6621851519d158be361874b03361ed2b0cc257229d57a6a3288f6abb7096410a55d1998a195469d55cb855656d6a0980ad2285532e08594ca9ff30cac1968ff89f8f3f1c31e863b21253f1e7e586371f8d565e36486d10e515606ac095898fa61f545f5558196d255de3e88b6a969f120c2438b4eaaeb03c4a7555698bce168aaadc8e70cf1522e09a8efa91d71234a4548e58e1a1e44ab248bf8e121b1c25e872687031ba41c0455389e22394475914b117e597c3168552aa4b010ca92555784aa08c2aaac05300ae160a88dc75722354c1e28087a50eca4c1caa9c64d08c55536162891caa970d6411452f182064bc2a9dc13b2be154462f385f317a9542e2e6965aa9af1dbc2e69552a7871f7c9e182be95330c4c54c50e1aa96438215dc6fd05754b561e992d49cab06b472a54c389f6175cb3b548b8e26137a8fac8a123e946ae1f491aaa8bb0c443b69136a7eb04d421248c18f162302249c0b50f4a1b4c2499574a77b1e94abb85bca7131e143e152bb8eaa16c43e3527b8f1a57a28ebc4ef24f542ae13692d923ae42aa355c73f0e661ce43a086aaa567192c32486a6a4db1cdc1c951f58c821e7c13595daa3871a44216846085770f448ef822323ae0aea45ec26f1179464e1318382a2cb02d41e3823104aa0d22869c25d0429003600692f1240542be079812703c93e9e7208fa703663c4a856c349211b09549b95035816a0d3c1a5825b2549406677f81b31c552e6671a81b31e0d29ce13482eb2299241e222854491af232449385a30b421ad439d87c291831bec85748198e0e206245ec715232522b60468032914f1e94aa6468f8b0e2f22345c0b5008601041a646718d3e1a3c338868a91331bd4a6b48539c26072c77148359f8208da3bfc79f0efd0f3e1e793bc8fe305e499387430b41169e27881790b4d1dfe2fe8179090e1de443688cf0efe4cba3f3c6410dc658bc8e1477f8e86169a0eac179090e075440d914b2172169c3a1913a811f023c1d147498e0a514228ec6f11069122639384590e510a56118837922410a4e2f88b98850b1c2426a4139852a035c14940b5816a1f4409c8285148e02d43bf8bb70b9e229c37087670e961d243ea8b6b0a3a2e8438493e31716138421d848911c6228445b843d093e1fc45ea847d17924c249c4451d82720a1452380b5114e1b843bf8bb70faa2dac2e7876717161224a129638850b04e41428b8a894f161c28e4285816a04e414287d516d50a163bf8139176e229c21d80b50b9e1b843cc86410ece0a143d983b116964bf45428b1b04d2129c5e4877d17aa4e245d096390fce22623bec5e72685129e2f692b2850b1dfc09c8bb7114e10ec05a85cf0dc21df43b38921123e238444f88b326a6461c3f882850d262f244298a8525fa0be45a5872f07621384253844d051240d2429c1390efe2edc45388e1230e1a4c05a86e10b9e227cb1c8ba126762f9c3cc864105621bf446f848327122f5235dd03d1c920ad480c460594ba0f5453144898de20c0cae842858d7a0a121c0c269070110e634886a682731aec4298ae910a618142f880b50efe2d642e7848908720e2438388a70c821d9c96695fd16b6287ca1d813907d9214e3a390dd0c0a10e445380b50dc21e64320877f10a629d4381826d2c622dda429c4890e0e565430288a710a62c1c93b8af090a702d42e787472302177c86e84890e0e56543028439114e1b843cc86410ece4b34afe8a7714721c0c13693e309c2214c5be44898c0a10e42448707114e02d437087990c821dfc3b3874717522d742e790dd161629e4afe870304da28ec9f18b7f09c2214e21d90d28c0b10e424488a70c821dfc3b387470c0a2ea45cb918116f22c2c2ef96808c0b10e438388a70c821dfc3b3874723025654acc8af70bbe2e4c9668b8e887312243a687470d76214c0bb8b5d087218145ab44398e8e214c0bb86bb09122d7421c874710a61aec0bb877f16b2229c5ad927716a5214e2448707114e02d4370877f0e8e2cec59885cf23025654acc8ae30bbe2cdc596858709da04d43c78555117a227cb1c8b268c0b182c24681850b79122635d87470efe) (ReplayFast.packedGroup 6 0x1b54325890521da0b7c17b96aa920b2414197895d278d241632e87610e960d3458d802307861b2c36a82df05ce01444a08905079a0f4c59149d386be319a4e8c6cb0daa1d843a58a1106925aac16f497d996e33241a9832f1969008e0118b1a92bb192c32782530469256e5218c9e929b317c0df8c1892871b0c39449418082193c3268093020a00ca20bc1790bce1714960435d8d861a4c8e5433f84d644da197c64b0c9e095c11a4023a91a27440118d090cba33dc197833f06ba47a4b4e435d8cba0d7467b832f12b65a721aec76119ee192c3a58bdc867f19743b0874b06ba31ac19f92f106950cfe19f835d18d6105c5298aa3156a0be4671894101b6034406b8ca3184a300c0ae9363273204ec0858c89217a25324a0c65d19ee0cfc529835d18d6105c55a82f919c6092c4a0884705e1250632e8cf714a62ad417c8ce304964bc4624886182a2218220bc3f507dd0d7619f865d19ee1d84325874b06b2333c876834915bd0cfe32e8cf7065e192c327836b06da0cfc667823504720b5c87590ed00f630946718cbb298e0d7463581bf191251a46018289010250b21aec10302750cfe32e8cf706461924327835918d60cfc09d807b02b6085ca56433f8646197467b864b0c9a040c08594ad1912522469386771a22118c23290bd17aa05e45a5432f80a60154b4240238cba1924361832f067e0084036802312ba531c097919f13c60ee41d7894312f90cfe19789d1291a1b2c36a87610c921b0c325864f0c9a0cfca668941296e410420b928105ea0a9c8769489042e0b8403d808b273200cc1ae8ade929b05e4567435d8d861b54a5b86490c9a11241ae894d075e2d2a4a6c64917c62d344a692f102462fa45dc494d8cba1d7c3b08115028242f45eb817918760cac642435d8ebe1924327864d0e9605c40c8819523a251942a291f7129a0ebc5f18b8d17ae0d745dc494d968a2cac59f835d1669105e36a8761150e294c1d7841714c9250636a876107564a0420bc94d07450eae8e38b4d21fa2b8219fc33f299e0eac4c28ab514460eb4b4e8b2287570eac4ad8a0707525a7455143ab87660e9c4a0969d142d0cfe20b833f13c22b841d3969d16990cfe1da83b70756256c19f4417acc22db2197c9d1291a19743b0874b06920cbc4e98b6b017f193c324874b0cba1d841a48a49042a01ec86996ab082e192c3a5865d0ec20d24876834b0d161d4c365875f0daa1934b4e9413025a29948a182e1017e4bc42318adb026a54ec59c4adb98c631f433b8c70882f1d2c32e876106922924b55864b21da0d2c34586cb0daa0e2456d81052286024c17083f3082d2b6e32e87610e960d2c978865d0e961d841a4864f0c9229248698b670cba192c3a58761069243b456d817906961a2c324812d175a2fa45f04bad8d861d2c5dc8bad0bb21ed25f4c65d15b605e4361874b17d21edc5eb4be98c92193422487530ebe1d843a595e9277a5afc0cc85d92d862e340d5843b18dd2d9e1d88a469493197436a86c3060629241554adb9906316c1ac8c8494931d84345874b2b69274e32590ed0d961b54324864f00de01444c3894f042a0bd4170432f8c961d2c32e8761069243b4a4686cb0daa1924327832f00de01444a7821505ee0b82197c65d0ec21d2c1a5948d0daa0cbc1d189d307565a94b53851d14c9274e3b086d5291a0cbc1d183f50c961d2c32e834921da1b2c4e98a65169a533cb5583ef05bd274ea46832f0cba1d843a5834b06921b0c1d489d3299e1ed4b55819919bd274e32e87610d161d2ca0991430c960d24876834b291a1b543618a87149202b490282ab05964bc467c8cd106b231b2197c3f50c961d2c32e8761069243b41a5868b0d961b5436181052286024c4e9832f0712064c3da83ef05ce2a1a197c65d0ec21a2c3a5834b020a450c1fa864b069243b41974a43a8e6326a4e9c65d0ec21a2c3a5834b020a450c1fa864b069243b41d5832f81261b2c36a832f14ca0fbc17349d18daa192c4e989d1299a2fa45218b6715b60eacb6283b5168e0cfc197949a95b7192c5218b670cba1d843a58cf706d62b6c5eec349069643b45ee4a438c9653345f4948d150219743b0874b2b9633dcb648a43069628445eed2f12d09290e3258a430c922f74327821923aa2b6ab64c64b0cba33dc3b09281168e27444e986cb0daa1924361864f0c9a1d2c17a82a7055643b466782e106b24e640458c6b00664bc4085834b1912085c0bc807b17a242f40a055cb8c961d849408b4713a2274c32e86d50d861d2c1d883af14862b6c17a95caad8b192c4e889d307525a745a3548da91a5ad64ef89dd2d395236a468b4aad0b31ac1ac8ccea91b0ac4325948d05620e24325864f04720fcc668565bad624f1e36186cb0e511976b5886cb0d861ca432e965aa6631e3437e83d1278d197632e816d26621d843a595a513be46a2b2dc25f2ae61972a46cbe71636088c542465d8c9e192499896b10d861b2c3948307060608543b086d5081e0e7420a874b0f7a1c9cb5a8a472d0a0a3cb628be12cb60dec32e96b5291a1954a4996c78c7634e2b42d6851a315b165fb863b18195236a468d56ad8732a464d867719655b0623a847b1a715166325864f28b15afe325864d08ca181c2314cbf9a6a195465f56bd9986145461f56bb980e303428a8bf0a6631b0c1bf93312b01)) (q (ReplayFast.packedGroup 6 0x8ac3fb86490c9e0dcc603803f011a27d465e8d0d06620634653814f023203e407d914300a631ba1b9c22b23760dcc42e8c270102028c14196ab197a25f61478d0c90bb2174422822b0fee01440498353194e053c08c80f901f6450c63788db80e604ea1b9c0d506e5218e165925e908b218c653822b237632344228c0711b60d4c67448db81ae0fe4a5a4863991a053c4be4845991a21144314811809a2042422c84519d2236c4becd0d01fa08ac3fb811906460cc46a28cbc91b705a417880ef007e08ac413814718de43fc21b8cd304b632f4686828723592116178803f01fa08ac3fb825f108a04640a3843718dd2116327864913ea2112431cc8d01fa08ac3fb8ca7029e046442ec3231a8a211665e83311a192046a2c8cd285e30bc43e0c6cb0d861cb21fcc6490c9e0a0c144939119790bc6115882728b2334c1ba91bb05e2309c3e08c070102028c14196ab07f232f23e0c64f0c9227d465e825f28b2334c11588270fee045c3b0874b1a1a0d3c19891ad050654640468c8d01fa04640a78147194e31bc20a88da8a5703f44be42f18456209ca2c8cd306ea14ac178469586620462295c05104be08ac8dd86490c9e010c6a2821513ea0c8c1418c07277252d40a38c8d299631ba178c22b104e51646698cbd05e2301c1fccd0d051e46b2178d38305e234321bacd370c92193c06f80d301b233a46138c0713ea4e0c6868cbd05e30a0c8d6422ba8b200e4669804d045631bc0a3837505e21fa41fc86951a6d0fe6669822b18de051c1ba8039009a0bc43f480cb07f2301c06b80d50a551a5606f80dd0a570dcc67443f9807e334c1158c6f028e0dd401c804d10220bc43f481170ea61d7c3b087590c961d2c1fc8d3928fe483c69a93cd06be34a434a8ce901b603446538c2700a2022c0c694aa87f3334c1158c6f028e0dd401c804d10220bc43f4816d0a5605b407d8147026e0d7c694869510c633a2178cc6f0c96193417896b11a7e11bc69a84630982131469e81cd184d0bc6324864b07f108ae1158d290f820bc467447c1845634a40af8cd3009a00e436586d50c961934174823f0f820b844e88845017a03940748463194e34dc69a814f292d21160af822b1a522744669823f009a00e4324864b10ba329c0a7884490bb057c115885d1a512746065886381b6217465347c18f82032c06b80d1180e52e461347c199a608fc1158d2919a6013401c86490c961f04422c7e91492542469f47c18daa053c0a98ca71a721044a6e83ed29360dfa1fcd50929510bc6207886284570f0c11582f107c6008a178c7530d961f22115ccd3108a08ac674823f0f8234dc06f83f905e11f06669822b19d208fc36586d507860b7c42287530f920fe401187c11a7a43bc61380d105e108ae1e187530d9608ac3e4802284570f0c669882f0daa1d84325864d0f8234f44318415194e0e741ba94810e4a4eb41158d3e90c7097c9b6422b9a6a19dc11583d5168d0dd611f824319d234fc392837490bb10440f24695881e1a5461380e70596497c64681ab26ea329a34ac1b3271a329a1bad48106e7329c1a9c169082a0d82112c0f1044a0d641a98c6f1a520dc60ae8374844b0894b57837114460dca1bac41303c90dce69f864b0c9a25a458a86771a6a46a4232846315d22de43e9802286e332f41b487610e96058c626834d065a2a4a112c0f106d2010c12c8a4302c6288c03e400384820134324864f06e2010434a89d114c20dd465380f102c628441b9885d10c620b4112800303ce1fbc65e825913ea301c0668c2700a201f21bac37113a2298434a8241009a1924327840906ea2174431882d044a000c0f387ef197a03544fa8c0694c31b0c3a58155194e066469d87b51a1a1ec458c49d186e20d649788c6e8d2b19243258a6118de0d64b578d3f16261a5458a437186d2290c1b8835918de2744530ca492d5e34fa4e8c36914860dc41a98d2913a2329c5328a61189a32f4196815129460904026912494cb033c06a8c27180e0b2c04580cb018129864e88409194d2926b60846f142f5a4c69a49d186d2290c1b88c4d197a0cb40a88241142e03e408c880b10ca27441bb4a438ec21d2c1a5939486e331340a88241197a079c1968225105a21744e8837094230c8c9ca8a111979288e325805712ca5abc69a86771a7d285e1ac929f18dd28461948d0c940f0b2ca5c49e182ba46724e8c3fd1a192616a508d45189a0c8c4bec14f023125363e080229287286c34a91a6920b033c06d8c1e86bb0104b4142338d961b0c119835d2c321ca232ec7d316c10d76361832f239502fe4a681ab035a3052011c02316365ad44a180bf07861b5436183d307ba2994482835d05ea0a9a1aec023078602fcb5a8b1b07ba0f4c5328905154619244c289430cba285c0fe835d12f926161e98b449287008c1e189d114c2250c58d86d50ec227844c283d32d162c8a4f0c023079a2c6a4a1c6cb0daa014402a82e6920b1b2c36a864b21da4e5416f40bf9636008c1ee80bf120a298401140bf920a192c327823900462c6c4a1835306aa318c02989d1150202fc66749d196360f7401149439286274418196aa93a31b2c36187290c96241432782390cba332cb5c967e928719743b0874b0691241648286cb00460f0c36a82df065e250a482c90500460f0c32e82f513a1241601183c30d96) (q (ReplayFast.packedGroup 6 0x1f3c1d28c8b168e20cc01183d92221250648280cb192a06bc06082cb1a61241606d8941120a037467694850c5233ca4e8cc97186e1a1c6ae49b59a56261616580c090c7039c431497d84c64e1a112c0530449250e82082189283036c06a8bfc9277013c0268cd48817102c6a1493981ba531249bcccb13a633e2071cca519320dcc64d81e701f2022c0718c3d18be0d7c9fc8ca3100a1a5248bccaf0c5a32b246dc263222d22b603792b290c301448d481e490bb1d4c36584130f91211e11f828b056a50b2422c3592589204607581e48ffb05748e8449b828e599a1b8c0f3038a06fc602837117e51216208937480074424001440b9aa6153c63c440987621eca1ffca9d15820ec44fd435d82460d721e0c7b119450dd636586c32d5e1cb2164cc7b0592152c2a68c70859335042a88c76821705749a5400780a6042c1644003800631340038d3906ea066431d8ca686eb000c62683750206056c2048007045601043af874b1a7614f4af4840a86eb31bc00383751a76102411583c107fd08ae3a9875f0157014c02b857e800f001c1158ca6800f001c02a8cd300de1024055856518de0dd469d947b1a6a000c62686d30ebe1b0c325874b031616ec3da84850cee4acc69f4007881202ac2b28c6f06ea34ec0018c4d0d861d2c1e087fd025a048c1158ca7032e0d7460390411a1a1ed4a9780070936203e5138a2a845710240558565045631ba3fec003189a16760b3859887f31b0c3a583f888171b0c09793cf16e910262058003189a427c63783751a7634e420488f7031618bc6534485936a17144e7440b8006313484f8c6f06ea34ec31a9295194d10260018c4d213e31bc1ba8d3b07ff1d7c361874b0a7a0fe63da8b7486eb000c1ba8c4c8783000c62680412bd20dd60cc822b194d0bc602893008457000c62681ab036632340058c26844b040c8a141ff8d86519a055c0ab0d861d2c3da86d3015607fc6038d3d1a760894646859d0ebe16d40018c4d0c92193c5ba812d0456086465e8d0d051e289c51e422b80063134096904103ff34f40558d3b000631340cb81fe844b000c62680ab1a7634f40c581ff8c3a329a055cd3d000631340cc8629194d002e02889408013192c3268464800f0a3c1458cbd2d5633a2001c003001233ec08b824b048e33a45218cbc8007000c69b800919f605440038c6f01f608ac08c8809001620a41ba400b81f6012c69b800919f6054401c864b0c9a2014404880f0fde52a42358d3508ca152409b8359065e334a003c0031a6e002467d81510072014c00582f1101208940038c2700921fa441380ab197a0cb48da8119191a03e400781ff059225f460342c98c9e193401f88ac8157000c69b8225001600240038c27022e1d843a5834b0012045c5218ce9009233ec0a880390c92193c1a8821919a60a0ca3c400785e22024029800919f605440038cbd0086532c64680fd01560462003c2f110120b2467480031a6e08940058053001233ec0a88039065a46d408c8c8d000e003ca6587e9007e209c603828903fd0b26029800919f6054408b8a43197a0cb48da8119191a03e446d94ca844b002467d80cb01be034c06c80dd19d2309c6038ca7044a022c66982c901810bc60018d3710520bc41bac0df01a60dd46748c2719a60dce12982c9229d0bc601c80031a6e002c0048cfb02a21fbc0248c27009e34d4325864d08c65a4c2688d390c3e34f2005c47708d6285c69c400385e2329c0048cfb081200240018c8d01fa33ec0a8822b0232202c432800b06ed0bc60048cfb05e208944ae8cd285e333a40018c8d01fa002467d81510456046440588650016002467d815127610bb604180d7014508ae00480ab19f5000e0048cfb0156000c6538009022e1d7c3b0864f0c9a1d2c1768c07045632f41a68d0d20820a3c49d8937031e519469d8545140227f42e389f884570bb400481170daa1924361864f148608ac155821885db000c0c68ca68007000c06a80cf180e309c01f80510d0e532c69e81b718dd000e0048cfb0812002467d800b000602ae1958d0c8017093c1258d3f0e4a33a2001c00919f60fe4694864b0c9e02ac3fc8875108e0bb400588ff19a6000c1588663184e06ec0d98d3d18de5404b63400b8012045c3b0874b069a32f467d81510ebe33a4178800b180e065469d85451a1a0a1c1e085cf13f9002e01c828901464ee449c800b0ffa1fa2178c6d50d860a9a176c009022e19243278a4319d208ac10c83510506245c66982ed05620ad492f8c268457002408b9638815700244308cfa801308ac8dd87f705e221141b98ce910ba329c4e880ab07ea036c4c28009180e065440843f9837a06e469e8687184d02ae1b98ce910ba329c06d814f108a0bc4270822b237600e436a86490d86102c40885bf032a0ffc60382ab07f2286c05580a327721dc424286e30cad204631a8d3a87ff33a412680db10221b5432486c30c9606546038d0d05560fe41ff894314392846254845293a30dcc674885d194e053c01c884701b618ec3148d391a7a5ac4a3d8d3f1a6a09349ea498581de03a46038c2707f20204051400981b60fe40518009010226146138cbd24be091415882ec90bb0dcc674884505e208ac8dd81170da61d7c361874b031a063c6868c071a7615143da828b01ae028c0408c270d0e16d45ba4373908a) (ReplayFast.packedGroup 6 0x1a2c392837128fe0024003805d00c2017c001844306a632b464d96c31952108c2a78457118a225400794e088870d5400380cb090a317a1aac68b0e4a0dc4a3f80090116033400380cb0c9625741aa844315b62c52221c95d0e4a51fc004864b162a2c1c9b8854f059218ac614435592ba1c94a3f800912b6110c42284dd2d56205c34a835906aa33546678cd10a9e0ff42098b5a902f192c56d8c6b07fa0c0c5b144dd8c92192c26e8c7d15b6205c5ec44dd89ba1a52422c95d126e2096209919c89bb000c21a864906b2335466e96910a9e2f0a221c95d0e4a058ca3f8a430012110c4128003086a1d7c3b086490e9631dc63e8c3918c2319c40b84dc904b1d7c00184350e96150c34a8825026a2e8a412c0030c925af428a8c59293e19545e146959a020d6466c44438ebe000c21a874b0a86192432588252d7a1a549b884431aad20963b0874b069a19243258aff16022a344a094708d2b000c28a949f160d1a2e1b8808b01ae033406c80070196000c21a875f0ec21d2c6558c73185a33b46a4837319ae121467f83590d1607940b1854318a2290c1a6851519820cb4546468b8d861d2c42e87b70046164e3e88b18890b05a44124371811603641b880d719da114e36586c32d5e1c9a221c65516210dc61b895130006110c04580d7019a307c1d28ceb084631941b8816b00c21d4c3af84a9098e160c67985930aa2143422994ef111e12743fb8cf1002614bc621444386e205ac04580cd01961c942428057074a305461b868b1842257460e8359088646a4065959106e1110e00186490086110c4b0468b82d6032c412448586a61214392895d15b61a2c34a8c37185219dc60e468b92ba1d84324804300821a2c422894119fa52b44a948458ec21a2c020804319ba51c4682835912a1121639287610c92192c4ae8353090a1a540218041137e1a2c4b1895528e2205e00184350caa5a44a37835918c11a560b58860890b000c324864b182a30dc60e8c2106b2259458889630caa46e412c8c1a8887195460d43718116035c06680070196000c21a86490c96306464e8051074a1c941b98c9b2d860dc440980432d6e26fa1b8cc5f0c96327c1ac8b14826f12742888b728117022c6048bf3000e2fdc00184350da61d7c3a581370332062c60785bb17ea0fe429e947b0386304209bc08b181200243af8003086a1d2c0458c09026e3044a3d854317e6001c5fb87530ec21b0c3a5837117ea063c60787b516ea42fc9834371819607040df8c0517de0e942688c0b018e037c1658bfc826f022c60487530c9619342ef8463226a02de2f9802281172fcc0458bf101f602dc1b88137039a2fba09bc5510006108c0038bf700ba0184065944b247212a422981cf112e301440b82d7026e2fec1ac848517fd0dc60e18bf4816f022c5f9800717ee02dc5f783711816037c5fe837317f6110c5f88bf3000610d43af87610e9605a40b58a4317fe5aec2a18bf9069a0cb4a57444397e203ec0038bf700be032c0f283f5082a290c5ff94c710890dc6608800717ee02dc5f784c72a2502de0458bf10006108c5f9800717ee018406580d301a2302c5fe87251826110c05b8371181e1a5432a8bf91486209620a81e48d2b000c28b844110f2203400940b797e21d843a5816902d651fc5218bff069a02dc5fc4371800e2fdc0698c0b01a20dc45fe444381a6302c0688bfd000e2fdc00184350ebe1d2c2a4854f181a05ac2c9854506e3063c1b8408b8116302c0038bf7033218c4607408b800e2fdc0458bef01a22ff40c5837186e22fd2045c00717ee2fcc065800b17ea01440b180410382070c6028c11098e07940cc80c707d257a430a400781aa033c00394a717de022c5f9844303562fd2221c687036e3042045c0d5000e2414a5387251826033c5f7837317f60e94604867701160144a6584428117000c324864b0086022c4df4443800e035448280cf17de0dcc5fd94a70e4a304c1d28c090cee1b543b0864b17ea300c1d18b470716301416590ef03623042045c65517f1001e48280dd0196001c49c805101160dcc68a8cd70d2a110c6488985035e34aa221c64f0c9227d4660946918a2110c8d6469581ba001c32789050c9227d4660893906e6335c0f38051007e022c8a180f900ba032c412882910121a54639894d13691a5668a803f044a1a54628494d80be032c1af93f888870a0c0584007920a25740678007088630a400189050e4a30dc327864913ea306c32a864b183a19dc5ec488780c2017c46a86988887033c00387cf0982110c06780070f9e130461a96930c4630c2221cc35036e3052003c007074b13143e740078d8624141d2874b032a1ed4001843500a251a43af85450da61a1c2da800702e200fc045914301f20dcc392864f0c9227d406787530c96160c4a684a913a2221c2218c3918ae30fc6208c4f0caa19dc2a88bc0910f31e40db8d588887017403080030c92145c08d88051012223444389d3174e2ec42e5844293a7000c21a8cbf23625a424e8cc7d036e27424a6c905011642a24a0c003086a32fc33b9690874b022c48283a521511f3e3259552874b022c482872501961d4c36584c712820e944c287cf129a34ca1d2c64f120a19244fa808b0952131c2628941019606c41b980030ea61b2c36a87610c96320c6408c8f2362079c4c28677112a)))) (q (q (ReplayFast.packedGroup 6 0x2554118838312d20c3c01a89c303fa04ec7e940358022275c3cc801d128e01040218045117a1bb44a8866f1342272c349878d04464f24809850f1d3500460088070802f005c31b863b1d11005e75b863d1d150046191807300ea0e0c178801700e6010c022916f0b3200441988fe91fca14544d0401185e201040218e8f002200d2178c01705e20104021804506520cac74986ef0f6e1ddc4e189a10876264200bd16f002e0e1c19688c4870f004402080431d2200d601a897e802f0c8c03980750706005c0218fe3006b0bc44e181fd1299005e4bf8011806a0074039803f0086011403a83f5002e5a7c377943f0e0e533ca9187b7070e44143b387770b3201c44a3897313420e9c422904f00212116a1f884480e350fc4ab4017807e010c15283f5006a0bc43d0801d00e601c40208017003601d437787070e5a24d49b792b30d4e4a0c88586dd05020e6c0f2819e857709b415d49658ee24c9201ac03513b9258ea85912f2b19258611188c0926b1bbc3838728902b1bbc39641a18b8e50aa01ac7d3034225fc4a6899122de258413482f1006a08b43de89b7126a1d9c4e188151341258600e894692b70cc41968dac92ab1db44ab49518dda25424a9c041008602d4864495180860114b1b494d807e010c480893c928317243b586e7225a21a224dc3ad03fa10ec7f941378096126a00ec137003a1ea40d04137826e264249cc3e511f123164d080730082010c0228ff31d2214542cc8ff6826f275c4628939026e24f4a1f843b00e60104021804500ea0e0c4ab81fd1fca3a4c1958ff29273275c17889c2918b23144d04937809648ea462c01d03421ddc46241a18fa2275a00ec01d03422772482c07300820114a0b48c580e6010402288c509f2165c2ed853e918b010402285db0a8922f602180450ef61f3e37686728d2b19048df455589e249c4963435585163f7a0d0c3550d2a4374020804506aa14fc0398071007e006400b81e5034215540c4959b0b2d15563e783558aaa16fc2eb85db256225fc1aa88bc8fe344f435e87f0917b25cc4eb893d136e26440bc826b0dd20ec42f390df24da492a45dc6e7249515561fa963b0aa9225e0e381bf1dcd205e70b81c31ba515569588555102d21867bd83311f3515564b9895712d2176c2df89d70eda57f42aa484592ae0dac4b448178e2a1a543e38041008a14fc1fa91eb256201cc2cb8019002e18240c4956e8f9f22ec34ac041008a18ae3a387550a8914663b1854289bb3d149ac8edc871f17b4a1c435f871e168200ec9dd09ba007438a80730032005c4d0897312d204ec0c495950b2a26bc09a8041008a17b42c38c751cee3ca428c92cc803b13744d080730b3225cc4b4801d12fe0d7c5bc89af0c561f544eb435f803a25fc38a807300e2010400c8017008a0d7c4d795950276079406189b703be05e47068f4b0a2a39ea1afc99912d20d7c1e28555a3ba24f21afc5e90b0e25a43c784ed10d6466c09a8554803b25a403980710032007403a83e9245e43748d0879321ce272c232813f135e22f42768587127a09ac34a899908a2409c797835f20fd1a562ef945f136e1a2e2e088708c570bc44e183130f3e13b43c7858729ae264226ed2b113b91216783904d036a3e6a221c60b01850cfe374833e87831dbc9154371887642d21aac2f52a550bc63ba9528826f09bc37b94b681c7015402886db0d9e0b9a065d10f01174e948da405f8dc65112004c007000610d43af87610c92193c3a5800900be317c0cd8197031a31e461c8545022a31ac28b800f182a03440458c6518fa27d463090f30caa52c2045c05f01a60344639872518c9018626087ce80bf002400380cb00061b543b086c30e96017c0cb8191033a31fc65787b519460e8c030808b1956034c24b8c1907822ca41c58a071949022e003800900be065c030819101c6193c32489f5000610d40cb87252d6e1d840c886d50746328c361874b033a1ed43258373001e0e94b618121168e2b441d78bda80c3002402f8191000e065c3af86d3033a16ec64e80d11832003c091812100c252249e340618d861d2c3da8caf0daa0a9c64c96a91465017e004800700ba018400184350ebe1d2c09b818d032a30f4657854501f6145c08d8805111a017c64e80d101be306465583a50d0e32a4658939908461544508405f800e328c61e8009000610d43b086490c9e1d2c4fa805f19320d3c0458c18826f0024003805d000610d43af87610c92193c08a800f026e30f460c80fb01a603446558c9d13ea1c944ae8c992d6e326c651833102324e94a6c41378ebe1d8408a80090da6066cb1785bb026e0bc40df8c9285e3000c21a874b0ebe15145ba41378ebe1b4c0cd85bb000610d43a585452c5e003c5ba8c3281c702fc63f408b8662034c5618cab0e4a5ada02fc64f001219244fa800700ba017c065875f0ec2003c08a818d24be0b2c071400f807e193c32682f08013001c02e8003086a1d7c36a86c30e96022c06b83710d1651fc004800f19d632746328cef0a9e59cc09b8199188658c415580fb27ae02845184137800604dc678400f8d160dc4a3f80090116033400380cb000610d4324864b0e4a0d54007895d06a6317c60c8cad1966326cb618ca906be153c6528bc10596524c92f94a1033d003e1aa808b019a001c065800f06e6121460c400f86aa) (q (ReplayFast.packedGroup 6 0x1bbc1ca873d11c62e8c5d98ac50f2a21fc17c91cb2bf61a4c5d79339146a09bc32d487f872a17944988a750e024eec3e1482b872a20ac3e98b589057176c34d47858d360e543e987850bb62d623c2c5e512621e1c3e187010d360e543c285db14e91e162f2878709e21a6c377839522de1edc3c2874f25022cc234dc5e512621cf434d87d117c91a6e2df869b0fa21ade58c85e512621e1c3e186b511ea234c41188cd23361f443808a830f7e56043e884f10bca284409a88d10c76074c9478b488d371794498870510b221bc3df87d12b022f1c3ca8b190f121f0c2fd865d8d6e1c045cf8a8308be0be4348821d0cba0c4c1878b4925fa2b7232ec90d06c62d241b483e508310e561ca81790bca24c43e8865d11ae0e540b88b4922f623e232ec7d30bca436432e86ef0f6e02d43b3839502e221fc34d84ef0bca31648bd89488d371794498873d162a2b8c4b3882b0d3521fe27785e50f0a1e2486c8c508f0b1bbc3db876712621e6c3e186b110fe0c44189878491af1efcac048af96822a7c99c8a12872b0e5449885e514fe16fc46b88af09de24e437787b70ece557434d465d8cba28c45a9469b92621a6a62cc9310f361e243e186b10e0221fc1878a4e8d371bbc3db87670e8e43642f2869b0f861e24628cb1314622bc234dc6b70e021a6a49cc7d10bca23e6541870125390e5649883950bca1f442cd89390f121f0c35888f9169225262f290d9168228c459348f98f121f4c277879b129209e4377943f0f6e23e43b383e510fe0c3c55849498a1a166c2ee49398a1a2b8c2ee882b8fa609e4377893915d11a6e286882b129229bc34d8a7c94ff0e542f289310e7a29fc38087c30f122c5253fc5e50e7a2d1c53f82790fa21f4c5f28b630dde24e239ec6f927110e56437873d0d6e0e5418883130a1a166c2ee87858dde1edc05a8a928e7b1794498886f0a1a166c3e187d30e7a1e0c3c28789072a099c1358b150bba2834574865b8dde1edc05a864b18a21c1486c830327c64f4c865835128da12ec34843258c820cc419294310cb5315e128956098a31e8438286ef0db9313ea8180b08deb4e2c1398317263e1bd4108819105591a0e34190ec989b1bb43964c438f3a598a5c0cdbd1b3e19dc6df437d84b60df2301c603026a457c30190d685db509485a422581ae08fc5c082ec802300441124c41802246ba61fc0112d3930f600895e8892700442494c3b80224fc261cc011273930de0089312986b0044a234c31802257e2616c011276d15be008856e984f0044a1045b9802216e221bc011086d12b600884ac902700444094c21802249f260fc01128c9148e0088522983b0044a084c1b80224a2260ac011250d304e008914698170044932489180222242604c01126d1301e0089208980b00449054bfb8022429a5fac01124192fce008920485fb004417e4bf1802245125f7c011237123f600888fc97d300448504be38022430a5eec01123512f6e00890a4978300448ae4bad8022458a5d3c01122852456008891496e7004487f4b6d8022440a5b3c01121f100ce008803280fb004403e4b4580221bc4a084b3f8516469a179c14b261a0bca59cc28b050e358a59ac28b050e365a302c7072af90f7e30283df07b22b8a595c09b09292c463af962100052c063b4915695ff1e8cad64ae18ebe1d543ad874d2bcd2b6e008919695a353f4106844c95330f4c54c46718e0a19c2567c5ed259906863b781a095471e748eb4a8187ba4c5245ec169117900d6188803494cb0ebca2e43818f320e02530c3d7215529263b1911a83ab0f5c0ea477d8b821df23bcc79d0ef128c62e09342862b1dac18a4a238ed659224d0c6d913410cce3b6833288131ba42044a1b8d9e470a50bc76f25b928462fc92c6940f0f4493d4985875a26124fec6e3285127ee05a90f48233051c08c4415882a55d24eec5032be523ae30588ea92e70fa44b949d7816a4a8a1a0c0b50681274e05a9412869302d41a4434f816a0d3a1a5c0b506951e0605a878093a302d487449cb86064de24e1c79d261d26fe13795b6936f02d481240c588de03124dac79d260926be018940093431b2493143cf8f3a0f3a4ccc0b5277d26463ca943c930b1dc4aea4001829a000236bc6d30dad25fe884950692e709bc8c84969802209848dc411981f604624abc70f2ac925560d68de892a701b402b80530e8e1d343bb95f092a31b0436384d8929b1d1c3a6857e928f18d43188fc8927b21a4a13918683cf48d4912890a8197079c065490589a6133c36e434d816a0d32462c565257d22f6a4e81e48a7702d429d9126908b057c09d81410aea50223f5c6a323c5143e14582ec870f0044a9e42ef847e012c0a6847b05dd0bc62118469088101d601b80d90fd501ce299859c80e31e9c18b9440808b0adc15a9022808738bc71382b31ca5010605a831b069d00fe2c38b36803b004402991c880371dac2e4912d2805006605a840f068e0d2c12c81ef0429004600c80b500220c34ad24011808600fc00d801100821da4370801d128e25a413683d1226e0ec44a640438b7e004400c80b5120a173c4d0403f807e25ca020c0190086011402093e71385010637689c2807f254c00c40358eda0ebcb0140198032006e4bf87d5002300444eb4019807e010c4808011003a01cc00c801b00ea255c49e89d70772) (ReplayFast.packedGroup 6 0x13477b4db5809a01246eb4db380aa094c03e4dab9b4a3ba41988f0690c32184195832d1ef93696195832d1dd536860248de89b071d549114d6589e258aa14ac3c71b060a52637c62918dd34ce6b28d329b3f00e4a524d9b9d9a06d47b746cd816a1b0436683390ce5365e0148d95805a06226c1c319069d35f62388440991b01446464d659aca06b40d58dc09acb39ac0df8dc499a3332c66881b9036a3742105c20b06f20d1a30cc5450c3201f206acd6501aa03746d24d659b0603647c840cf819e38140668d829ac304b45fd4d49836606dc7184cf9a7be2fea673cda119ce38b2677ccf919de3702686c12d1a1a4c726a2ce051dae07347cb40cf81aa033c6b24d4193b634fe3e889de9a7b1044ae44d3b989e540c03584ac9a7310049004d379ce23a0c0d98dc69a6b10840b581e300f933f60a78cfc9a67370c73d81b31cd134c613d921305c134ae0688e109a5306cc7654d15992a43b41a74d0d84b60d3a680c0551a0134260248de29a0b034406b8d609a0312b401981eb069d33fe0d98d7c99fb054c0a38ee299f705240ab8e7699f306cc0dc8e7499e7034406b8d6699df06d46e54ced8ae6050a432c15d01ca07921bbc151023e202c432837699d7472c17c94628cbb0de432e4ce98a1a554266fc7d116910a4e2f3829299bb1e8c3d28612867b02d419e87648cd319a429b844c853b0a74a8c4cd98f460fba66bccd719b2093411f900e99b3335c80282432061335e120824f0496402a3c3c4ed0c071e1c3014cd58f2a15fa669ce091e8606fc76d4cd19d8e3d140d98df69997332c0e281af0382374a665c4dd035a06ac6ef4897902e225c0d581b11bd5332616a928c902f332444b8816999337b475d81cd1e9d33066318e2b1aca0a3c70c4cbf82a24fba63ec5c118f932f62e193168973088c3008451097132de27892512cbd32d63c784f10b9658aa42bc3ed23411f7e0b480f3070d0bf6921889906f60bf225cc0b90e061f7c9e188570d7a12e2620c051188132b6049809905c51206332848129fd32a61e4913d02f24d42653c4fb091a32762eb85b4912f06b444b4c9b9be23cfc0d98ec0992f00b40138280906f07f48fc883726a532560f98234992304c47a681ab036637fa463d0bb118d323e7ba863d1e952a2e545831315353236073807c990b32147d086371f3d321631e863b20b9320e3329422990310d4224800323c1107e07280e7083d31f62f3817929f24c9a63dc05504ae01f263bc76f218e513a639d15103110bb6a85843b05d931b613595cc966b2cd46364ad78ede1dcc56b4c719b720d561aa8287051e36aa1aac3551b3531be31e863b212919561478655147d31b67fa82891b6531961448db498c72ce470e82891ad12efe2f985ed0bce2efa525c3e107c6292a630c03d007600dc6ca4c5b98b641cc3148faa98b7189431e8fb098b318cc89e4c518c5218847db4b958be217b45ca46578ee20c4437191870876237432b90d10d7a0e3261dc02b00620a025e8d1d90c7618f48404bcda04218ec7c34bbd9da206cc700469d8caa11d434e4bb385aa47fc36e45a38906170c2d145778e1215da587c5fb0fc6586a4f1c4fb2ce1261e18c821492df140457f49678e0602e440e45538f1e088c22885531181255e06480c7005201e411844938922124a4a7d19b142125263b291090a79156686c8559256e45bc49ccbe117162edc5ea9511146119f637e867c926302e45d047ff9d5e0cb47fd469589de120c21d93532cf21a54471861f1142127a34ac43b24524d4a2d0c79d2815156695b89df1861149e12e826306990bee27382fb017a0e564a8872c814b176cac48395171602941ca8b4b0bae0e5449c85590b421db437389310bb647dc29384eb0e9a16fc18883af0f66247c48c86952a86232491a8bcd11f22f422d0c559072a2dac052893912620e542eb85db23ee149c29487630e9a1b9c5ea8b1b15be2d2c24192350626233c2d08be10c821da4b3645a186960dec1a7825b13be4c7c376866b148e1a7c1358be700fa2f74aa791f3174115661ca85db17d5029649c839509f2176c2eb80a513c62e345eb8b1d0ab248d4466919b0b4102963ea8939072a13e43aa87630bae02940298055137a265c4b789870bc248d44678613250222a409a894f1df64404b5c8957133916863098ae1129115660c78c14814b306c49c8931072a175c290852709f214a43b184eb0b7e184c5708c15073a05c40c7819507862c3c2f089670b422bd446688d3026a466c4118e791e6a35f4796855903b2444c3ff80a4961f2c3c09a838f0bda29fe31d8f3492cf48d4466919b163625261c7863b142124e61ca84f9179124c61ca84f917920e543c78b1a872b1f442eb85db09f213ac4988b8917a648c43f18b1907c20e52498c5eb0bca2ef247cc69f0cd523d637895c706061ca40f083870831235e9be8ad30ee62eba110c2710441234612f825b054921fe37787070e4d21661a4831904611ad61d194050ec20c7c61b46b18d6a1ac4ae9482b830a30ea3e1c5fb0bca56823c2c039029e036c3ed46b7832a42fa34dc3d926b5197620c865b84b20d222fdc65b0fa22c642f289310e7a196c3e88be50d362f1c3ca870510b221bc3df87890f8617ec32e95808d37196c3e88b890b861ada32dd211072b1a6c2ed85e512621a6c415943f0f0a))) (q (ReplayFast.packedGroup 6 0x29d42c38a7695871dac3b4876d158519be7e88e6703663ce2140cc21050102ee13c83e501750a067a682811d4a2e94337946d034919be0d280ef0f4a123438485bb0a122f8c62787230cde10825f1c709091a1bc45f1428185023d327e3cf33036639824c2cb890b9a2ed2140cfc702fe3a945d282811faa19be2738bfb02ca445c1bc812e85033f547e38ea5174a484414089850fa219ba4c2c4e717f6049c5ee84208cdf1a3cb4783ab20e90a067e384e717f6045c2468ba51fae060c0b88ea524221e9421082f90e4651245ee828103da585401884470cde2d245ef8add130a29127ebc72508413f1e5d28fd50f4a123498483f32b8d3a967e38ba51fae1a747a68ea52a6a53a40d24ea5884210743438ea50c2d3f5e5d2830706123f1c613812900f93f5630b869c9d4b139c3848bfb0252236c5b995971d4927e61d783b113f13f3e36482e09f8f2e9418192ad083a3d3421091a31f8e4e7c1c14fc78f4a123498483f29f6b18ec6a94f799ef22d6a7ccc2891ef92e9690895808d1f1a3c5d28587176d3de62c38b589e9b3de47e3469d9e9a1a727abc43b1b8d391e78c81b31c8d1a767ab86210c523f2a124c2490d393e5e13880329f0f18d43168fb69ef318c431a862d1f893d3630d8f4c9eeb1e948bf4f5981de313a7abd0970c763f3a7a6c62d0c6a3f3279fd2350fc617ea732c125025600cc73291329e6f18b431a8fac9e5f41d431d8fae9e5b1e543a448158e122052795c70526153c465db87d117693c167828ba90b862dda782c5c10b9a2dfa781c6cb0d860dd43934e5d8e0e4f2a72bce5708ea11a472e4b519e6e55ac7bc4a7194e217142e88b5094f711bc23a908894db29ec5364ef78e1657943944ec39d8637cc0d98f409daf3b5c0da81b31ca53b5e79281b91bd13b3e38484de9a8f000c23a84691a8d3b262ec8c3c9ccb0bfc182807c9cb71b1c367872c8d3742ec34d42cd8b9e56aa162d1fd05890b0e16182cd0db9382ea6d8e5b1e6e06cc7324db9838e382a5dec42308d2115a44bc88d08ad205e44b8817177a06dc6dc4d4582f23512760c249049e335c1a88fd49d6f30f45ba4eafa9aa539274bd2b91d2d225e0b88896972b17cc5ca4c778b8e31da756c5fd26351ade35b90bc85f71c2c17d49478c36251a11ec23d274507562fe81d4920f13f448342478496091a67dc14f19f5120612e84808d4308f435049dd89162772484c6e3121115be016856e85df00ec1774ea987ba4f0a4e1c70313851fc62f387f094e70f2c5394ea798723caa752c2e107e5396e0db81bb1bd10a4e2f982929caf396c2378e569d3f015c0198bad084e151270cc3df1c320f5c5a54e1987be2a1216fc6c10d920b7a106c20d1c313a5e1e3823906320d22594c3b9075a2ca2746c39907e539fe12c8df89cf33ab475383291d2d37e64c3821a9b5303a492f4d49900e4e12597d04b1bf236a2560cb2f074e2b0269cc4fb0b790ff669c83fc9a8b13bc1af4ccb9a923512067cccb019d393e241801a9a933524a4a8f0287fb0ff49004dc59b8a53ea719d0191f1938467cc8f05036638ca6fcd03d1fba19548234d059a0a37e2706c4ad069d3816b13950f09b1136e3e284da9bf70b5c9234a7b8ba2170c53d4de58b624fca695d3a70a1512e61ee84b89a5307c41184d059cfe3a7c1948e8c817f02fcb504ccb81b634125aacccb1a5525564aa8b55035a34a25aacdfb0356379255bcde51c720d64712424184824072022c0451d9637ec0e58f6c808b2adc0228de4956f07140df8f20947b38ac7ab81bf1dfd0ff620183fd1f1526ee4ca85c3137528ae51585c3147929c655b8b5494db29c42e28a6c85970b2c88a4de180da165a6ecc4cf2a99371e7068dc7035a06ac6f04c9b993638140d681ab1bb1381670281bf1dad3246072959092ab3b8470881bf1e910ae673c8c9112aa3d32022c1c11c9d010e02280430572410a70acee50396385274dcfb51dc207047a44e9589f659da749c48d0bb93a4604680b09d1f16b42ee4e89a07e3e340db8efe9d0b1a4446181f321ed261e1a58987068d0ae615c9008974f1d843af8ba69d0712b41a54e7f9bf20cc41958fd49cf70d2c1a38761053534260258d088fdb335c67387ec9cf332447674dc59b8a06dc0d58f589ceb09846464045808a010a738c15522490a8636186d505590a6614c82a10db939a636186d5055538c636392c89c5f1b04adf484990921c54af14e2d86d62bda713c0970191241e3bd89069c331dec9ff4dff978213626fccfd7205a0cb47504ab78b862d7a151cabb0b8a2ada14dc2a3053537ae52283af1425378e2e285d116fd21864308e7f1d060ca47424d899bc63624754832d1fe9378e6c4832b06523a526c4cfe71d4a0cc48284d73807200f401b8d7281ab03546c44d09809e34226efc23b046e335a06ac0db01a9362606a80df01ae36226e8c4950daf00aca9044db87321d92049c1890dae024c26d4cd18ac21a42588c74b1621137666884dc853b546414e929a9b2b36541404ba7822a2e9a6e5c64d23c1047e009811e9b6b012c6da4dc79bf206cc7644db983763742673c04b1b71332e06d8ce689bb13746658ded03963aea695cd2b19cd371676081b11e05370e0d581b5036e3dc26dfcf1103623b0a08fcdab023d34ae06f8d2a848f091c1278fe09b7b0a1c51f4db9809e) (q (ReplayFast.packedGroup 6 0xa9c00184350c92347c6788d5b198a57446de4bf7850e0a2c5fc4a158c9e19342ee8c1f033d24ee0a7815518890dce614837312750896001803d1a3232248558c031976338c6678473051201341124a058542000c3248bf6922f245c31a8fb4935318ec68c499f8ae605024c5c0030c92262c4cf843b1351201e6a48807142a2812855cca302ae3462614c04f009230a2629cc53298142a60018435290d429e12e834897ef32646518bf70caa32ca852d60907dd42862c88280935719dc4d55095a22a1372848c6cb0d86327e274872c98cf181c84f4c5f98ce327c0a58c5e98cf05240aa8c669def518c77b50898e0e4172843d29520613b66803905c85cb1c1c1724721899e1c2426382e585ca1cb238dc71b0e4131363838c4c99bb337476c50818b2205bc5ee47eb8dda11222c9c593163507c636481f10fd541fe16883f2a01f403c5c9507b8f4a43ea713c6dd120a389a76cc61322c2185a761c7090dba12f43964ddb9d86376c70381bf1db1376e0d681ab1bb53c863e88b9e991f3c8464750738052007c0138275186d2e665cc8f9aa0db161c583506b8a5a1e026facec5036637d2694c2571a51417639793e90e5936667208f13037e3d925f1c7050d4d05660ac8d9917c63e82821c24b048a3f8a812c64b0f4a12349af4ffd8c220d6c30a4fefa7c255ca7c8c7471fdd3c9622f8cd485ab0b5448242b385664092729cf930c6e3e42535ca690fa229aa177c0432086408c7fe90871e4a394c84180d105dd415e7f985e31c594146a3a8b68a09f283450989ed057629023f5c7eb0461406e36491da9cd739ac5414f9989d2396a735c7d115091fae3f582388483093c120457d8afa39ac3b188909f1b1e24574490f8a0215ec2be8795121d0ade27c857e85670acc15b4e8ba02240cc15a8e4099fb05948c94cfb99f633f2604c57b00ae3022735c7470e9a15f22b3d01b158915762b3855c9c5b2afc7168b5699fb33f4745814d1cd5388e23b84711f7d05660ab81589b0f361c7cc8f8c856f0adc711504ba07e414a823c25d0425406e80d8b58a07f3aac1968ff6a06313ec2a05027a0ee153c78e5025a8aa38aa54dc4e3153540760a98e72a0370dac5815019a0ae59bc829501786d62c1a809c37f20a5403e2c38b8e936b13c42f089b49de33bc45e447e18fc22b7a2a5c54b0aa23c6238bc71728a62f02805c64320131bf46214ff39fe62d721e5c3cb0dfa4bb2802c6e922193fee56f876d17d53fd6241826922993fce566836b16153fbe3aa85429fcf0ba4aff4fe5903e22c278bd06d20d6153478b45a189061682551c42d165519ae3bd866a918324b4495959f154519e617c88c10cf2087434982df239525263a989489e5709e4b0349039e561cb219ac36b061e0f2c19a469b8e160bdc9e543d987b21a6c48147ff8ffe415a7a1c6c70d9e1c9a760c8bf2c49091e1238ec11fde09148184d8d9e86070c76d49a5934a36347dd4ebb9dba3d140e78eba9a2b095468a83829fc3555c89048478102211a745ccfb19fa3a2a0f6c1ed13a13f7e18195fe9f9339a43ea8f789f8b104445e4fb78e961d7cb4a80029d8309347604f6d84fe0272734d68d176937960898de49bf337e419c821a867b39a419e82a492931d2c3b0875f12913b5eb13820d16cd3b2e12d82129b2335c42e889849ae33b5c5be495b9ae2256c6c84d958132365274dcecb1d352c9659285d11665306663f81c518313c8e5628587159535566aa8f4b1f6e07047714e5193ae1b5c7414df19be23db479181bf1ca13db60e081c51bcd31be6378fc49e4318ec7904c6f98de3db27e2cc6f1f9a18947e24fb984ba37e27b8ca470fa2291259fc24b167d3dbe06b824b0a1d3cbe352807c9dcf07b4aed4cb199623edc6588f4b038a384a6fed405072e09fc08a80329be337f47b781cb1d991c768ff87230e3a0b926bfc63b1e5d143e14585710a1d357e6af80d1019a35fa6afcdf101ae357a768c0f326e93a963dc9580934b363477349959bc62f4c2e18b88931326244d289890b9a26524c4c5cf0ba22622748ce912105214e75288529cab40fc72582b5203538be23a84692121380670081af1ca938067b881b91c0136366c68e2e8cc70be43314e2f9b863b440de8ec68ccf38bc3334f6d8c6e18847e44edd8386072476e4ee18c6e3b827a4c6211c2d3cbe3108f4e9e4318dc7a44ed78b0e2dda765cecb035e06ac7904ecb9eda06d47654d9b8e3a3cba6c6c1af03563c9a6acc1ad0356377214cc0ed0532313a6aad2d71b3532c66588f6f035a3942658c1af037237f2140c2811b1a2efc3098d59196218bc6aa4d8d987a0a026b6c2732ce933fe6c68cff1ad9369ea878da69c2b3b5c70a8fb89d673acc83d4fdb9e5206cc72c4e7f853e39fa0acc14d02b13e06215844882b3056476c4d9982aa05247864c659b323fdc632903a9dcf3d3c0e08ee69e5f1c8c1818f589de31f445e34e2189ce445a515ce211de206cc7c04a27944e28aa6dbc37b00f914f63aa853c85030a04309869c91a30c0c37889010556234413882169b4f589c76748df9e6e3cba043c2891b6d0216043808511bd36666cc8da7051e3f6a7ead053202e0d6478c4d9985160a1c6cc4fd187e61072752c1b50372379a748ce6103723f2a5c0c037170227225dcd68f2c662ee2733c0ef1d212f8e0a58ee2974b) (ReplayFast.packedGroup 6 0x2e003861d035e0044092800f162204b40918c3d0d2602fc32486c30c9e1d2c3da8c3f034a410451382a30016086456a8b2929c630940d98c6a835f02fc0078007024a2c440d784f30a92193c3268123006604b461e850d0d861d2ca3680ad09521ed461f8a2704560a8c1128b290c3a328a115c5d10b862f4a112c74b001e1b0c3da800329de0a8c5948d1128f6348a0d7c0110d265ab2092c225035d004600380110c6a32ca008c0bf001e0494588822b09e6001cb57969b09d207fcb5990bf002229c2115c00f024a2c4400380030daa1b0c327864d045632cc65596af2566125c12e8c99187a048c01982352d460aa45144235801e1b0c3a580ad0f6a5aa4407422b86ea18cc6a74125800e02fc007859125324b4c9598cb30c66353c27490bf07f1001e00780bf04562c440b382350c92193c32684f3024a001c091812d006630a40568218824b003c36586c30e962f742448b791d49001e0078c0f000602fc1158b1102ce08d46ad8475195e001c01e8cf104925284681840502aa04941288cdb009a2cfc68f4125801e2c4432486c30c9e193410b8215024a3072124c00f000610d4ae88c32846b003c65780070c92192cb57969b2566542463d823b04ba340c20281550466003c001846908e2350c6a5947b074a5a4c7054233801e336c0268cf1000600f48d3924505065a5c9c18ba68457003c6578007017e164494c92d30a9201f4001800f2566356c23a803d0c96193c0a2816702da058462a8d0318f203ec127893706b208d466d42259d923c120d7c00f1d6d02fe007891680c308ac456805700aa014c007864b1ab6336c6a1840b13550046b588fd6801f5334008800f115a01b43a986cb0d8635043e488250e510046a66800f00da00442cb806b1e0613a45bc8d408023003c02880530022064c05f4011a8ee003c0088fb700c23a3c0cf4061801e0044a3685dd0c163502008c05700a61d4c3af95551bc20b244d8400f8d861d2c3db800f002206640ce8061035e52cc39287530d961b543e38225049106be0088199035d0896b5596752b010186a668011033201849e341af8ec21d2c3af800f0ea600440c993bd0bba14bc6a6406180c21b5436180110556193c32490d3187e064c3b0965b08420d2419794b3044901860ce80118d861d2c3db80610022003c47e8a43298e1d841a587530d961f1c3f040618d861d2c3db93c70ec21b5436180610556193c32490d3069e003c3a986cb0f8e596c0d7406183360046361874b0f6e003c0088c3f0ea61b2c3b087c700c2290c1a581afa98e1f82030c6cb0ea61f1cb5786c32b02103c17c87271c32204ca648ca48023003c3a986cb0d861f1c3e087290d861d2c3db96b11fae5602007cbf508a6003c0cc819b06a6290c15094c70ec20d3461f86c30e961edc008885d0fc10046361874b0f6e01841b980f50e4a000c01e89e103ca201c00481450465003e5fa8453002206bc00794b3033a064c29546b7898e1842295c72504924e54b5589d305ea43bc5f94249800619241508a05135218ec6ab8c0d0caa330a007c01117ea290c0d7963907ea114c39280611a8e0dcc361864b0c9e1d2c61f94c70f6e106c47f800f208228140038add153e280c1d8895c801f1c94361874b0f6e1b2c0ca800f290a3f7ca8c802729c63edc35b85dc835f00445fa84530e4a1d84361874b035e52cc0ce8193187e1edc12496ab0692281440389a8849341044e98bf305ee43ba0d7c01117ea290c3b0834d08a601841b98725000600f4361874b187e1edc0d782a1140a201c003893b046732ec1248d26835f00445fa86c30e961edc229872500c2351c1b981950a56231452186c30e961edca638761069a000c3248fb729321f54563401197ea114c12f8a15081e06bc0ce819305f2388484a86d30daa00420d7c75317ea2854365840f0f92114c61f88130e4a01846a38373035e067c2d6861324ba51fa0d7cfb70d961c94324864f13ea06547ef82332706474c0d78c7f194642a4652838b166128565fa94cd142a528460c4a1597ea114c4098fb7142a2fd4324864f13ea306208ac0272a31003e3af8761022a003c05f445388a62fd2409c0f51025306612f87610e964dca5fad4cd17ea06645fa94b317ea30fc9e386d50d86067415581930ec2192432790d30f825ac41978fd7069208964038224982f3de46324011802243bc04e4c11898e54ca5fad4cd18221d4c365875f0ec21d64361874b182e063c0cd88c517e9305e9e38c110c92192c959950900f24f84210909116f256025facbf52a5e1cb235bc0bf0276050c35b939e835f314c001803d086a001c3f481af0fee312c6458d2d2a09304636586c30e521b0c3a587b71f6e1b2c3b0872d2cb64acc1a5807904ba531c3a985dd09d256643f041af983206bc0dc8c1693771f445c4498d937617142e8898c867f0ec419f498b8456015c029898b1312102a065cd1f19e2340c66d8cc518aa324c14380ca95ab304469143fb9a3e340c1fd8cf0958f000c3248ac7157610ec56a4c499aa6311631b8d4a9823000c3248d5d182219546634c338daa192436182a92d2e28fa5d3ccf119b60ad4619495d99ee0904622452b987e290ca638761069a000c01e800918be2e9c4ae80ad23a6201c3f78ca318923224404852a988b000c01e8ca31ce233da614c6d50d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c06084d1005251424d4c3e712ee103c1f48413078625ac47289cd129609b4189878d04461bf44c7883d1076215485c836722760154028963d037e380a4d2cfb31c9a06cc78f49998f3240124c7c41b08420f0c8f2498d8bea050a427c3b32622213c4b2498b87ba404249bc3f121650fe6b23825d032e0a92023c04707f1234618193e3084251b446845f78d3e4734a2b811c812705ec0494123824645bc5bb412395e22df449b85f70a1a1e6ca1f90d91572235c5c2830f0b0e19040914937845a2dfa42fc3e925f51fc61f0885f19c902ee05d918323fe19da2a3c5c50fe1025e9468097019113de2fe84870e0602e48fd826d07ae05e453081d510da21bc2a380db107e22a441084f7057e3ab441881d9047e11ac0a4893692df06940d194bb25e20ae24aec26b06220eb463e48438e0a1a7c42149358dca07f443686931072431449a494984da1e2c11193f490b30f1c42c494384ea3e5a49dc255280d247620d88630841245e3b495fc8493493c50841bd934a06f4124400788a2001a484c27324aa0654adc490596fe3d5c5e548ff816a4ea2287c6f10a1d0ede47f8aab076e280247fc3b9076a286247ec3b925e523de3a7851d05ee1c2c37893990122584c1a88fc111f23252463c69b118319348ff91a4915b0cec0cf401b82f21dac18883af0f66006c48c86bd2b61108e3c78422812f025c26c48a7a1aa2ba239ec8c70e79152e78b854b204d225e09a8ae885b7489c16d86dc90bb41fcb094003800641ea172c00305c90b5600182d48e43000c3904845800641ca38dc0030e3520960018cdc901f000c71347db8006561a3e0c0031d851576001855c8533000c14c4765800637e238ec0030e391d860018d9a8ebf000c7ac475980063dd23a9c0031cfd0b0e00182c28e97000c6ec429b80060a6a366c0030d991d160018d3a8e87000c69846dd80062eca36ac00312dd1b4e0018c4e8d97000c42246c38006241214fc003053d1ad60018afe8d67000c45346b18006547a34ac003186d19de00191788adf000c2b744f5800613d2327c0032a91193600193088c97000c8b442d980060b621a0c0030681192600194f082f7000c0bd433980060ce219dc003067518ce00194488c3b000c99f45f5800650222b6c00327d51556001891c820f000c0834553800615b2295c0032231143e001910489b7000c7e144d980061b72229c0030ec9108e3218745150104f6658813d1aa9102e05c826d15311016211845687f71dac5db43f99182435a1bac0030e121b2436d8374874b050c0a0802700ee030a1c5c44504290dd639084d880231d0c008432f865e2f4a1b9c0030f46136a1aec6f104e6026a1acc30f097104ae095816e865f2d245e38b19257a2a0a192cd0127350b1688a800301ce0b12164c3cd21810b0616094e7037606dc6f342c1a5423f32155c95505963a6a154cd8d036206dc7624249934a092475d8dc31d8d06f60de8eba838b0aa40e281c9037a07446f641c5855238047a781c51c2d0aa615482ab1b723d12155c1b1037637da154ce011f750a8e80b8aca85433b0426b42979dae5542011c5c100450946b00899883e30b040f8424983623b7211ac3132c7d08ce2f692ca845757bcacd4091812210a2112c4731c5d07fe14b8ee6835f1dbc4844125854a2cba091c78f0aa9032e3b88324817f1b1c24440b78bd2154a04dc7a70d69011e35986b080471dbc34a40118f164f92007c09b1ba100260888c72800f17d465b40038e961b0c0078007002201b401185991622000c0c587b511ee2632001c00f002201b40118599162237842a488ad00ae351c029800900aa011c001803d086a19243258c7919b6350c6ad8243084619dc4e084572ba22234a5087db0296340a011c00f0d861d2c3da80110eb2003c4a4898a8023003c0088007004605ac3a986490c9e02fc2cc8b1106ba04b40cb9041043254bc56a9181016d02feb568011800e008c0b58011001e000c324864b2d5e4acc2cc950904ba2c440968197208202fc24e8bff17f22ff46018bf70652280a05fc00f0d86008c003816b0b322c440cb8c3f0e961ed40969041187a4acc12e96af00220a8c4078b292d31008e0078c3d0eb225241fc80118022008c003816b0d961b0c393872917ba5052011c00702d6003c324864b2d5e166467895091622340c0c581971a3e0fec6498f6f181d004600780070d861d2c00880bf0316058c3da8d1f187e324c00780070ea61b2c3618729104a34bc3e4838b19be008a05fc011001e354c0018c550a2a1d644a480070d961b0c0ff87291e222ed442e85a48023003c6a980070022062c0cb8c93181e31140078d1f0e4a5ac49598cf107f608ec030c0d70a1d00460078d530006315428a815300c2303c001800f1aa611cc3ac894900222dda030c007031a018400787252d624acc197825d019501860078c48802312646a587252d624acc1978cf11a0608ec12e80d7080e08ca003c00f000610d4324864b0c9e001c037805500ae22b40088caf2d8632cc4e09493042a533c4e785d1131d004631a800700c200442a48de0802322b402b8d4700a6002402a8047001e000c01e8c7919b6350c6ad81490486108c33b800b912e1f6a003c007001e192432780110d260494588812d035e002c4a18a048017003c61e80070d861d2c00587b50455) (ReplayFast.packedGroup 6 0x75c04f817100c2067c978812d18ba4cdc54f406182e603341fa85c526c6078c0f08bdd00fa08ec03093ef1e020664737440f843a088c8ad8be48817174c97a432f90d2233445996790662285a15ec6e715861eca155c997134e26f449e89c683ff3e2431d902a81c318f477140198bba2dd415c400983fe20dc18983e905d20f0c070800916f20064155916f0e0e45542ef8303242250fc2df82bd159a27ac1d68a3a857b09b40bc932f10da21bc41f87e325b232f49918b6e85570fa40ff80e100320af4155858522de0af486c8a7514f229bc63b8a7c857b05e453c42ab8032002407083e907ce104c5bc82ab191e03d45bc84e885571e8c00782ab10fe18cc1818d9485570c0c6ca871a8033102c1e183e903fe20dc070800915060ba45bc8bd3062609b44a3932e80130384205800900322f4a08ac7910d21006600480e1081607fc41b83e907ce0f0c5e38179062604d42fc84f1266a206c45c81d3142218bc1974009a422104c1f482ab07ce103c0ff80e1057a45bc86c883706260f0c2df811502e224746cb81931fc200640048ba51ae244ec43787e3197a23ec5dd40098012459c0b887a31faa0b043e28de508a61d9c38989c116fa32f44699195116229da389cbbb159a04d4786832b1ced006686c933d0031045638992f106060452389c71302f22eec09a85ed10b223ee2c38ba890b33cd477181ad0c7a379c2638f308e270c4c3898ecd1e9604d40db8bbb16fa2e8c5188bc28e27323c2268ba51afe35c489d90ef10de1f8c65e890517510af68b7859085570fa40ff88370816038430892830626592c47d40e1845a0fa40ff883708161c4c304860b05d20f0c0708bc7173e2a0c5da80b90e0608ccb2882bc81c30fa40ff883708161c4c30584130786175c42c826d06261e8c17480e1055605c44a3913a855706944b786310ec20aaa4a3c86d107e4b645cf485987d2102c54147138e260fa4431945f22291c4e8c087470f7a56bc184840b0826216438948fb95062e7c5f284b9178d2166ad7830308264bc408a47138e26175ca618e0b09d2251a389c5911cd20b02355c71328be4aecb3b440b882623ec20592f1060656bc08a40e1a5e203844e7440b8d5623ec0ff840f07d2104c20589c328be247442c49c3a22a216675783af07620c0c501440b8d5623ec41b81ff07d20f9c20983c30c12182c88a85df05d20c0c184885902e216b4205941d0c6a18c42748faa88171ea41d783b1131e0ffc20589fe90b321641d783b11405216642c8135172654c453b48599d8a356476d46ab8e0e0fa4209840f11f6270c88a8859106e07fc1f382e90786565412883030612274c3558d610b2228041d893d90f623ccc502c13514712806a0e85911e6d1aae189879f0b7e175c2c8909913ea3f541c6904f0d5635c45d2900f10da1ba49b249f5a1321e7c1d887af145228b44f692f71481270eacc945f0eae1d541a581932ced23ee0ff88fb13860ec41818a3a938723ec41b81ff07d20ba41e189c316f227ae53c9531172d270e47d883703fe0fa420982e90606270c4358855233629e415d870717762f3c3c7813525aa4a0c3c8821d0bbe54fc3488725089e454c90349c3a5b6477c4f549c18f1e35924c7c3af0762279247dc1ff106e0c4c1e18417075e179c2e2892907d20f9c3d187070606280c84c887109de13c451a8a390f26263a41bc1ff078620dc47d8303161617142f38929141926ae2fa91c491f723ec4d4840f082626ac5bc959928be12343aa91670b6a329c0c99080935723ec41b81ff07d244544d595af082609441818a0d07623aba4d5c3e911f620dc0ff8413078626acad7911527be13a44a38591257e175c70549ab8d3a16fc1818a0d21322a4c3748a6491f7182c57b83e914ba0fa40ff88370c16445418184130c120ba41e1826d01724b6441d90b92666283454983b111f609446ac8e08906f20dc1168b1891974b6424388cb107520de1f481ff06060f9c17483c3163243643de9211287e1d1c3bb85bf135629645848afd14162a3c577826d075a20da4d5d1810bbe270446991951356296c52a81a114ad27060bc8cbd26462bb24d5c26d02f24cbc9168a8b15220684546498f86120c0c20980b5025a006437686b10da6067a47ec7e715e107fe1f381ff15c51586941870d19a104568b38115028507fe20783e907ce104c3d183c313821c1c1818309060e263c5a392830f2226ac47e953f0d221c9434f8b670ac2274c883860b0e3607fc6ca89c313ea280464b81429403255454f863d10c127d6978816712aa18dc5098a9f07723f524e1c127130d158618383090f221c1c3488b67250626ac18182e916f256bc2b9856102de049c4e148fd8f221c1c94189ab06060ba410e885911fa2de4ad789c394c6284c59689c3153e02e41dc8c2291fb4a0c2ef830313ea182c5098b37153e2cec593876d11f927d65318a13166e2cb454f82690e0602e41878ea893a71e4438387a32a7e1a4450d846118761c6a4c7c6430606270420783e907ce104c17483c3131e2de4ad789c394c6284c5968b3b04d21ba44e1498f94c6284c59b82230dfa09a44c7883d10aa466c5408233061a0c3c598931d153d2166129885893830f9c4e087470f7a2d224e7d1670345045608a819e93830f9c5a490d9168245bc5988b27045a068459d49aba22a)) (q (ReplayFast.packedGroup 6 0x6cc6f740458e0e136200fc01f22de014a00fc9a3003e0114527805500a217ac4dc87d113b64844167812323e2271202ac01f0f7e08b46a040519362011600f804500a1014e00f80518f7e3502022c9530f79008670181bf1e79007e010804500a2161403588e500aa014c8b78621003e25ac4ed89b1139a26a44c8894b044604d41ee8efb0f8a3bd200fd16f0b0a1884316870700ae166c47287a3003e460403684bd0152018437684d913b6264c4e6826713521b9c91a8991119e402c4a5406191ca1c1c3e483c322de01ac03789db1326271435389a90ed23f7c0bb893f12520182054c06b136101b68c0861100d71e4c0554045804201148b78d4100af007c03584e9298626e2028d16f1a8101164c98021003e01ac274916f1a822de44d89235119a253c4b540218042277a012c6e312b1008600f806b00ae01442748b7911d600842ee90d9134626e44c9877d13890086036859900a6009493389891346290c0108f32804b0094223806d0b32268c52189c513261734845402192d604d44d8401f80ae014415580a9016e0a8469f835b22d60b9c00f80e30cd9007e185860b00da165c010801f0312014402980450c6e37c2185c95f128a0f444b842e7a39e1d5c03788e50e0e41748b587a300ae4a4c1858a5512220dd44af83dd12890a8605482ab05420d6c47287b705ce27344a5896b0446183a3dbc05700a21b6c336d6251335183e02a901f1bc218dc81042a19a7e02de05489db00ae0144377899b05421c244d340a9816e276c254916f0dde19b43db90d90f7a254c05440b7855634fc307835b11ca26c44d4896b14aa27344dc80b712950c2e035806f1e560b9c185460f91ca01bc84482e90e0e26a452a93e312d657dc25489cd12ee252c4fa82ba855701bc30782ab11ca422400489a88c1f183c43f89df0fa6260a43fc9db0f6f436443f460f80de2674155c2ab095201b402b80531a8245bc377866d21b216643db894d0153183c054899689af24bc1cac26920150aae26b805700a2266c15096250d2612344a8839522de436443f82aa872b0e544ed89a98faa260a1cac05100ae1c241ca89a91a81254602880570e12254415087bf1a82269e02b805500de436435393410d2121fe03788e50d4e21fa26bc05700a2177c26b899a933b26a44729088932f26744d989a7132e49dc4e34a578b5a3852055c4f90155295602a80512b890b9e02a80510e160b9a054c05700a601b42cc857b00a217bc0548a4f9346290e2c389b0943718548ad861293231c1c472805100de0be41f492528eb712342da818f2d0d1c3e0c2951c8603178c180467d8f1a19f226ac1a52c1a06a2117d4d31b7e06dc0d58f62817b4cec8ad82570f2a1c3cab2822f2c2e058403e84d509ae02f44c844d5845e585c0b0933b0f2a1c3cab2915b04ae139c03e422f89f21664282875b22b61e54387956500ee05b40b58a1b09aa135c3638bc1045e155250dc74d26761e54387871f0f8e3f5c3db958091f70c4c99888fb231d28565c48bc7246a2f4a505c7d51505280e34f953e86d70dac08a4a01a46a1e742418269227127fe3c88e8493e700fc59849eb8faa2ba2256c0b5095a114a4dac5c513690a8e1518b5a93a74f84a9349c18ee655c24dfc9bf13820e9c4b98adc938325cc5b449bf969225ce3ea8115075e2c7a433c6f105ee584c0f582a68f7727cc1d88a94822b219c2c08a9f022a2b744b98ad3233e2b144248adf0f7617645668ab902f231dc4b18f2316f22afa3ddc11515ba219c3dd4849822a2b7443388490cda2b324b9c11521b22b724acc4ef090649d208ad16d12b22b343d488670fc21c1c5498115149e0fa4917918323960be48d09654822b565456585ed0b022a7c1e981350f1e0c4c136897302e2517c55f8703017212e4754881d15b20874227811492e7160454f826d07a60c4c54c913b017221ac55f88552b322a043c88ad892b31ea42c08a9f12b22b2c2e287e10faa2de43c98ab1157e43742438a4f152605e47f2913c92b31ea44ac87e086bf05e4278835e92b325642c08a9f02f213c42e28a9306bf0c4c1e989c10f5a0d7a4acc5fd0bf22afc5bc8aca8b032564527858125622b7a4acc95912e626fc5668c31030a4d543f049bf92e60ac44248adf0ab24d541f38add2342514c54985c515b208e41ee82232046063c1ad841b1fde2f32424c7bf10921f84433919f137d25ce55889730fa62b7a4dfcac50f862ae24b9c86712b225cc618919f159a43643db8ac515722b4c3a381a092e72ac43ea8adc90930f8454942f58f461c541f4897304de0bd44df86c310920a9a0e4c1c903863c4a4e1c179197a207c63649bd903e32f24d5cf5d1e1206fc71b40478ee613bc3c4830f008d25d678e81ab1f61251e3d086ef0d29247694f93630f2617d2482c9ab0ad64afa47dc6931fcd23469f184e903c6234242cc6e71c9d211620c944d1b6d157e03b910b0ad9119e081813f08ce157a29ec7470a7920de384946c8a77069429d819e900300a4aa045258a4a114a2afc55f06751d9e26092788e371b4c37688008e2752ec8ff864d27051486378884486e714b429083728ba702b49cb4413863e05f492a41d78bae3082030c5e7166e13c4571878f026a487c466919b1422162c2c491891662234c41186e712ea25dc2e2879d25e618dc31d90b103a6) (q (ReplayFast.packedGroup 6 0x7e404f890086672e2c01284ef0b8e0ed400b8023169a0e34434843b0ee2194428f851b093e227444f888b12420ccc9a9449f8b8e10ec37184830c3e127a1c6c43b0ee2194446788cd0fc62384459892326a6147c199c3310579008e5db802500be008c1da83330ee20d5e2e3817a8667005c5bd86530b360d5a011c025076a166c19986af00462dec00b8357971a55e400d402386661abc0114015802a52f2199c33309de2eda199c02506221dc4320879d06ae0ccc3f94357876a009446e835726a62eda1abcb7b06ae005c5c6435786220ebc8f74333804a0c441da87710b3643442528b7b002e2e341d786e12af20e343d98af5123e0d5c4268332894b1b8c011c023176d0ed65c583b5176d10f60fe86e3004505ee0bd8625146106be0fe85c706e227f44718171114222dc0d743b58b4e291a0fdc5c708761b8c2418771076a1ecc42c8921123e238444f88b326a6129421e85d503f6020c23c80d91755169e371802503fa008a1e0c5f90b4d017e5db8b8b09de00943b884830b8e24f41e0861f00bd175627785c70876285c0a9851a804b2b242ea8abd0ca22b5c2e391f10c4a00922eac621159228c455e459f8bce17b45dd4581931a4afc97893da8ab34e7c63742e1a87e0b8226bc6eb09ad0b86170824916b21f4c5db42e18492005c86c8b590ace4ac42c08b03061e28d45d7884f14e90b56187884e8493092416a90d90dde02eca1f80170ab24adc4248b7f2a2228ec5e58a7906e21c0446e892721ae2c2a16ad0d9242216fc37780bb287e15642f2884905aa1f0c51883e314f90b562ac804715e109262ac916f1752005c2f28b770b861ef486c874f25022ebc53a8a350c82289438082691886233c497921d0e764d72023c5ff008d08ae1cb8122807f00fc1158ae316920b5459682e1245e1f2c3a385d51676120c3dc85f909e215242df85db0b3e27cc12445d58bb21aaa170c60b167648d4466919b231245bc59842d585c212a42ea803f169208ac44982d50bb22cc493390a316810b8625485d515c608ac45c823305aa2cc201fc2a704561ea401f85f5165a0fa48d082e1168d17d6305922f054d17565968b3b045615240f384cd968e1844941403f96922cec153822b0a922b8c61788cd2336284401f8b31119e227c24185cb07d243743aa87470b0a1b9c31b849f05f210d4b39841c84572cdc5bc822b099a2d248b78579a1b22cec5968b3112c62d02266cb372bde0a9a24ad09f257e050c57085410a7e00bc95442d585aa17545a442e18cf2239c48542d5a9860b5415383e905f2595c8d08ef70d8e54dc0f492392c1e46aa16ac7152b2a4ab494a859702da46ac153c7d5163d085e0158027015a183a0bdca310c420092083c10702f6067a0f6d39f2829024e31d82c080fb098c00e40178dee1e8400b87bf00fa0c0c3de92112bda1d3c48482a680fb005c3df96290dee1e840f6870b04de4ca428e80932b4e104c4d3821705c2026c03e8195031a219c94b898305aa13342bc42e1ab4e0bdc385932927a6147413788f727322424170926706a1085e17b870b26524f4c137871711ee4932049c51d015e0bdc385932927a609bc37b87a107de45f4460932b1f8243b40f5872b2732537ca689025128e1a0c04992970bea066c0de41ed802e58a490885d90fa63e345a98b5d16b249045334017ac521bdc3d089a913624dbc383933d045a48443de90d92c961f143a785df03da0dfc46883ed26ce143c84d89090302063c0c981f905fe085c018849516f212f42c88017190a481c5b08b5906563fccb3c8aa491a309bc17b851d0d361f0405784e883db1c1c17a83031fbe4f8c46884c10f8209c40f687492c9d26c637b87a116d60c0c3de95ed0ab20a9e1f9870b04de472c8c182a713a21b7443349a9845a0fd4b1486f713524dbc383933d24221ef486c964b06fe1d3c4d883ed26ce143c84d89090302063c0c982ff0b02085c018849516f212f42c88017190a0cac90349b185ee14740cd83fc93534364b148938934f09cc37b911d279e0c5c1f882f71211268e95788bd20bd26760ae94149337406c3ef9596932f1c1c28740bd88be02f24c9c6d10d9203a42aa494b82c2252a4c8c3ad07b112b60839582803f007c2564845803e21120ebc01f03ad251e00f89469287007c4a1435d803e0d72409c01f10251f7e00f87de9313007c6ff4983803e42822bec01f0af91c5e00f871692fb007c6fe4977803e3cba4b8c01f1ca125ae00f95f492d3007c710495f803e3992140c01f0501256600f8e8292a7007c70642fd803e0bf24a8c01f1a6920ae00f882a8137007c04d48f5803e23d24a7c01f12f9252e00f8ada928b007c5a2493f803e4a9a494c01f12d10e1e00f838691b7007c46d4493803e124a48ac01f18711a5600f869491cb007ca0d4899803e30d2448c01f185921fe00f88988f6f007c75345b9803e16e23bec01f184119b600f8c1e8a47007c291460f803e30722f5c01f18350dd600f8c148617007c60942e7803e302a167c01f270d0aae00f88908543007c6034123803e3012071c01f17e1038600f8bee816f007c5f440ab803e2f72054c01f17b501f600f8bc080df007c5d6406d803e2452035c01f222d00ce00f803280c3007c03e40579fb63efa02ac0550c763b8202ac0e11e61014e00f8263254a236c0d440519d7e) (ReplayFast.packedGroup 6 0x20cc0098ca100b6019c239847108ea11a468b8d131a4a343c0348c4700ca03a40d98c2280d3002c634804b0c8e191407d87d7036601fc0878c2280cb002c63486470c86059c46d8c7b19ea552c666405b8026328443c803d00b5017667a8b6d1999016e0058c69009601640d581b3036a321c6118d0710c6338406d8069047e09341228ccd1a4a32e40f582d724d101263178d1c8027220401e801300b6345c28a8049188d016e0b582af0025013e0058c690c8611cc238847508d2345c6898d251a1e05ac0798c7b0fbe54946668cf5047a32e2009c879101a002c634804f0026311a027c881007a01260058c690096191c322819703163004643808301fe1f5a017c1991a39002e06e802f0ffa321c07e800b1a16016432193630a9201244478bbd1a1e15a468b851527ba0552024c02f0ffa321c07e800b1a1600f432386451106055468b856900b6343c28b804f1a3a1f64041819b180100be65092f1188e002c6858643005e345c23986230a2a052c690888110f2223440695052256321c07c916719da15242028d0e805f2314026400b8016344c0178ca10c72189c1018d16805f017464392f1188e01246708bed02ba4d8c94f802f005a009c0328d250116034c67a895910521a1440480c480cb4d8c2a4815d25e2311c01c804919c2002c68980df0c8a190c320824d08f2019434b8d1711de187c4468d2108ae267c68740d3804e00b40178c4717da022c67a89590496054c3428cb8818b46d465c408b8a0a464c02083390f2a43c202ec00b1a261ff4a6e80d31941002e0058d1717da4714482802f0a62111a026c6291a41002e0248ce100b2022c650804d018a4bc462380e102be33d402e824b01b6013c236800b0fde15244048587028603e4895400b8c8a190c236800a81c34bc403091d101de067a062c039006e311c600815b00eb03bc030405d9a1e109c9d686231a41013611d807b00f2022c650804919c2191c32291d1027605049788c87004e03e40868549188e017401c8cf5129e2dcc6928ccd08f6013403a8785184602243eb408b8092338402c86470c8a057421b87fd01e608ec6439363253e4bc42a4802701f20434623803900ba33d44a78b731a4a333423d804d00ea308c068808921b501d6323810f018a343a02ecc47004e08ec321864100ba349412e8c7b1972333419693c505620ad40608c2280bb311c0138549190e2fb4322864308f6053c47788f1111a1fdc41384570cfe054c6878d1d197219a42b74049809201d467a808b1942057421b8523047609646928cb900ba345c0a788f1104e054c06ed2f1188d017602e92948117012403a8cf501ba427c623863b1a2e252ca7b823b04b2321c0458cb881bb012402e863b1a2d01760b0894b0a4608ec12c8d2500ba32e203ac25f02ad012603a8ca11a260124069c6391a2d012603a8ca1029233d468980590c8e19140b080d31a4a098473a82cf184603b40248c01006e020406e813f213e03e462380150a1a165206ec56503763482069c16101ba01643238645049e11e40698cb904b2018464680ed18463004024803727ee020403287d701f204fa069c24f00760194a7b909f190e311c045c08b02a501d60a48cf500ea345c49480e102063494120825919724afc02ec03b0c86190402e8065110e225203ac0f102ba052467a8d1300b2191c32184771b660184666823b04c209640268d251972053c01d88ef11e62354034882d00ea034c1138c0118460ac4a5c414984be007468980f11942094c0a48d1684a7189c101c8c51a41055e07a801c82ab11cc0a541538c8e1904196820282a318bc650414f8c861904127847b0d31052e32286410a2a11020a4cd1301e218e4650410384a60382032c5691a1e013c02c805d08de0d0a031c63d1a25017632286430a9215a4687846f08ad016e32082f11a1e15a494a405980b232840a48c69029e311c081815519ea055c68b8065028a2fb432286430c82427c23393b50a9214342998d0f29da342a02cc0590ffa31a40a3818b188d016602c8cf502a2052c62392f118d10166643805d188e051c63481531a2e2fb402c80b512090166643805d188e051c63481531a2e03f402d805900c6191c3228509180203ac28d88ef105a1f5c0448c23071a0ed4666451ba11e349403280630c86190434b4509990e017462381531a2e423c69280fd00b6016403280630c8e1914321864101061f64478869680bb017402d80590c8e19140cc81971a3a300404192f118d2053407f8d170fae1fd4a8b807380e6342a252c1971801127e0c58c86876b191c32182270562030401391c4871b03945b64333a0ce3c4c0e68e40857b33bc74342ad89f2118c2c141fb88c6557a008c4b9026a180422880108203144c00940cb8a1200ca02fc3d7090e17f40bc877f0e7e1ccc39c87410201006e2e4801a804b1bc415640239716258c1da801717d6008c5f380251716171c277805f0d260e345d0933b185e2f22011c4ef1716171c012877108760ed401183330a3e09cc00b86e309061e7424f80cb03f61dc432886411242200c15e830f1639127e1da8023002e2e2c2e384ef004a47043c6838d15f6513c0b8835c866709cc2e38483116a07ee378945a80470ed400b8b8b08761b8c011828300be00944bc897b169a07ec5918333116a238444f9353269a)))) (q (q (ReplayFast.packedGroup 6 0x61444c42af9d720cac8314297a81a14d429242619f22177212cc2732b7105960b2953884a73dc43f083ad01a509165c19681171909060b380aa847b00241ad40458f460112114c58f0155089e004916a840726ec5c54201a0ca3c6c0e58e4883eb06fc7a9404b80963682001c17f030a07d400141eb87aa1cf20e8c7970681073e89e881f264d072613583b10bce05e486f854707261f8c39b89230811070e230869080db16a403641c19af606cc0d58d6b0d0e3602078c07901e603c4481419d9f7a395c31a81b314f63ce20b0c0c70e12155206bc0d701a20d1206bce2b01ae35a20abd01520720ad472241558be6435a0a9c31304da1bf4111867b237a4a4447681bf2c59054623f879f04da4404381918a829f11fc8808703070222920a5c1ab0c6e384a011c50d0045052638689fe827f0f4c4e1411b87ba252208cc0e91821039e26980e6821f1e4c2b0410d8f462472081c08b13c1040636c899281ff1c1c7ef40fd8116467207dc4190116106a07cc6f112bd03b61cd897c81cf039c3a540e18eba1d1205fc6cf017d037e0be83f281bb037431a86311f5503767d7863d20e1036e0cf8e8f03510366ad38248818b3c845d040c381860312069cb490fa22d2a061c7a901860ee41d78a08818b283c57283ad1529030e3dd8a8880e71ff4039408b860e03c4044c1e100c1020e1e983dd14c501fe3a7851880e70e7c18f929e80d32d9c524406780ce3c747b581c120cd019e0e48f65039e3b12032c1cf03a2377202ec13b0282141408686b480b7132436e89930c91016677790010a9e3ffa027c6cb016a1d1c12a925b133e464c0169128809b197c869404986f259041a440378ad61872017c16300c10056018838a802703bc41b871a801700bc0278c470026345c024805b1942013468e8513001630040c68089190d002e0098d17009e311c0268d1d0a2600bc02d8ca101e601240058c6901f600dc02580590c8e19143218101002a201403f8081111a308c087806901850136017805b194203cc27484a90026345c024800b18d2013c62380fb006e012c32386450c86066c600804d1a1e116c44787d90106063c643404d805e13040328d208027004c02e8c232a5a00ba009c02f00ba308c07480131a1e0134600800b18d2013c62380fb006e012c32386450c8612a42638d210aa2116c44788950fb220cc04181b7190e073c6508da91a0e05ac15882d700c25964666405d8026343c0268c01001631a40278c4701f600dc017804b0c8e191432180810fba1f64419888f00ba12a422d808b08aa016c09a8d2500ce3284114816b01e631ec666405d805e016ca898ca08027002c634802f0026342c213950d1a4201740098d0b084e00bca868d212a5a01960058c69005e131402ec1cd184501360058c69009e311c07d80131a1600bc02c8bed01de019428680730a9251b441b84a90e3602b4378811b00ba2014692888d0116343cb13804d0641022e322864308de1152039c0650a1a00bc07780131a16002c634804f188e03ec02c8bed0c8a190ca36883709521c6c056811b00ba201402d888d1942116c0b582971a1d0196017805b255e328202ec02f0026342c2c6828301de013c623800b18d22fb44bf8cb900ba20a44048119065a33d4031c16d070d01760278c470c8e1904350910f00b9013e027801300e5013e0058c691a2e013c68e8199194206ac045404f82a2127c017800b18d2070c0df8d212a5e308a024c54900910136077842724f212ac26184bb05361b4a024c02f0026342c005806318d100de01780131a1600e401d8037188e32e460081971942013468b804f0a720122031c54d0a9e34843b38d0e809f004c685802f0072311c01d8cb9006e30040268d170c8627240058c692aa24a146878cd50a9e26b2026c0ef02ce14cc5688060805f00bc0318ca0805f004c685802f1a2e344c0058c6900960164323864502d6013464380ff009e300401b80d901061f643eb8805018a308c0728061047601943f48c4708d64ebc6748d0e818b002c0df8c6880cb1914323800b18d2013464380ff009e300401b804b01061f644178d1301b200bc68b805900f208ec3f4806508f23492027c04f032e311a027c02f1a2e0134643804f0a1a02242a493e1127d02260058c690096016432380ff0072191400a80891846046c402888d00fe190c0e18d21268a0fdc034c4a908b6343a027c02f255e345a026c18f1a2618c468e402f8c6e344a009c6450c82004c0178d1708e6055421f8c4700d200bc68b86410c8a004c23984410a2234740aa8c470332016c650402f8026191432080c5194205ac069804d1a260314650816b01e6018411d802f188e11d4234804f1a4a343c41787df2a4a209c67a8153197103160268d1300b7002c02d8c68809b00bc62380130c8a19042388d7d087e145c24c8d1d1802066c31e8ca0805f00bc65086450c82004c0268d2508ea10fc0628440805f19043228013009a349423a843f032e300424e802e809b059c00986450c820134069c2af088103160058c690b9a06ac68e808b8326321a034cd130932125c600819d1a3901360b386470c82019c23884691a26343c2918ce1009a328402780f3105e54944138cb904020a24252405b835606cc0db8c8718461a1c690404d82ce48840264013807a002c63488891102) (q (ReplayFast.packedGroup 6 0x143098251062e00641d1881701e6022c208959713ae0d2412e802e80334bf402080050c2602d43de8037062e00642088281014e17740ca834f052a35b405292e303a249e4240868c80330104002803713ae062c0c98280800b0c5c00283e7002b03ec32e944d06f60182002c005030a014a002c04b00321e443aa8317016a1ef4020803700a600540828101014e1f14002911d28a61b6c13f84192b2e00cc0968433089a12041c54101a5161f14053c2590d39005618b958f00a636a4020801904a2012c38380b50f7a00dc00a86f52516143c3e2950f1f2209845ba8e0a802b006418b834b29220d3cac780530f221d5402094eb002a1f14002911d28a61b6c13f959721e210cc0be8032802b006418b834b2922563c0298da90082012c3c88707006e13a4247831706960d3c12d80b50f7a05f45fd85dd04c2369c00a82090065014e020801904a2012c18b958f073e0e8c3e28101102d012e18b90af2069006618b8037016a1e9c229804b00320dd42f584fd2302048c02287eb00a6062c0c7853e80a701043d380b5062e114c00c84fd00960dd42f5911d0e0e03d4ac791812ada048c2b680a7008a1b7c1e187bd00a604240898b6916a62ba450f8a6716c62d743cc8ff4824712f45954113816a114c27e91812ada05c427582e902261c7c2b687c11655044e17487070e52029c36f86ed16a6287c5b08a6716c62d7413486410dfa1682084c0b50f7a29c2029c7a7016a0c5c229801906ea1c1c07a958f00a61ef408482eb141504263ea8a4480a701043d380b5062e114c00c84fd230255b418b958f0f4e02d4229801906ea17ac6d4804104a2342401b870701ea014c733850d0646044c1a78109071a048c0678cfb1b3d048e09184031f1e11b47c94123a06e11b481d4113825a0062084c34f071a3a842018e8080a746046d4823b11fe0f1c1c683fd070a157c708824303be3e0a00cc7a7016a0c5c229801900970b9c8c040198f4e02d418b8453250a563c3de8041006e0c8c1c485dd00321b2437886ed0e461c7c1d191811b52044c73382510a1634ac018842f1d2e339c029820f009605640678b7507fa19bc5c08a7b283a1fb443a83bb02120a2c7ca41098382362a029c21511fd012e02082511cce0c5cac78da9016a1ef401b823b04b6083c6308b7511be04947e4819d08023f2c63281dd291d00668c08019008202d43de85dd0e0e184427384bd008a143c13f84190b1a1c1c029872880331e9c05a831708a61c1c3de804113ae0d24084850b086200ac022850f0832163400c82590e0e012c9cf941503490066ac78101213e1c1c273804b0e52097403081630031012e1cd87c8808300dc18b80b500821ef438386b50daa0e043c985030bba048c155817701ea081413e89d725e2012c0228b2b097618342bd404b862e02d402086b50a0614141c0879305561c1c36a8177024603d4102818111ca1ef45ba85dd2b1e36a4733827d13ae4bc401b818b02b20e34067804b078e4a1419187a707121c7c8c088df07fa54fc3378cd70aa62e0453d87e910e60ef43d68b5916a62d840bd8b5c84fb524412d92a500d62fea102c317016a0d2484683f081eb0c5c05a850f01c60814856939a8083010418b83a304fa03cc273943f01ea03a407783d523a2109c30a8404884f0c5c020871087e307dc0c082a084fb50fcac0831700820e8c13e820f009109f61ea806080830f5418b804101ea0ed40304041862e09e41ea804107e209f40798411086e018213ec31707aa09cc13e80b50246010413c87bd073604043ca827f05421b6c01b87a7084e01842c684e7034a067c12c92f10242243c01985530866565c8788c9b1cd63dc406280b918c5109e18b8279008201241f8404187aa02d497291d104f2040413e827f054200dc020818502fa00cc03080f309ce18542bd842725c61ef45ba85dd1c29010697283170082083e0c5843f13f5010613f827d062e4b94020803300f20f5405a86c927a256043da8d0d0326083c1a74041820a010421fc25b069510de36886c9069209743944419862e03d41da8f2a87ef50fcac0420f80c213a4107844d13b90f56a1f83d506f656020adc317074649740ad89d687ab049c4eb4259825a177201bc31707ee0d2c0b6834f04b6018427380ef01e6310440980b50f4e1664a8a85970a5600dc2ae83d504b21ef420286db04fe09f420c80ed006605f49724419802a10ca202c259062e0e8c0c282931d5e332c67f828b1ee10fde0b3812d0b310f561c08598876b097c32d438d81ea50ba0afd46104f2501a027c15f009d0e2e35288fe870313e435a437d89da242c228858722610d1613d874305b20b8a1a1c0b914cd0c864988a8485af1b047e742af80f224ea14dcff91fd60cc482a40eb9d463a7415a8dcc80d34de412c80eb00d20c849c58273074622640cb801703360b5c18f829b149207940b5917716ea0abc7e489a2855f3fcc2f382ae85af05a41be429b84b201a4139832107460b5c3d39405063e02b4019842d0c0a0a6a190c18d04b10b5e16b825880d301a412c80eb04e60364209818d015a066c0cb929f22f60e841d18899018245dc1f3875716ea15f45df8b50855f41e4157811480d309640b580eb04e6104c0c680ad0336065ca0283a306424b4c034859086431d3c74f8a4925290b5e0c690b2859f) (ReplayFast.packedGroup 6 0x77434981ae83e70f44189826d0fca216c15f913f06c60d9c068824b05e5077647d8a1e835f11f438387a305620e241b483ed239e045450f93c1053e57fa0a9c1530fa206bc2e88b8a82a707741b483d707120ac41f987d10f5208142c981f304122f9c1118a0702a64cc41d887b10d260ba452390232b2e56ec20e420983e61ea4102859307ae0e2415883f30fa209b43cc870504123bc412881350bda3c4c79383b10c2e291c10dcf4711e90826382915b25d62e8434f8b8b0e0602e42f887e717c107ce3d482050b2607741bd8379016a0f5c1c482b107e61f44136821d03e24ae41e382310e0a00c4014802d03e6254c09d82090f2a1acc03580ab0436513439686c50c39086e338893884131ea43e88ef1026a07042f6878f084a3c9c5ea83b10c2e1d6452342058faa55da0eec38905620fcc3ea87d101f62daa0d7c3d70fa209b43d487e114ca1b9c5c54047804648442ed8b5916a6005c10485d903ba011c2ef8869119e23841b88248808f008cb258b6b22de2d640d785bf0bb207740238ae8835f008cb2582550046592c5b585f3035e45bc5ac8675002e08241918205043607f480185cd16a5098642193fb2af509663ca884284ab1dd475241af804606bc12a8b530b9a42745ac4255804606bc2ec80170412569c58f83ad2766008c84e926716a6112c5ac9069040906be01181dd22de2d6400b820916a606bc124d0d916c1090e91b82e0842b1ddc01185db1d49083e1078b3b03ba1f4c0ee80231fe62f5400b92b507d62f2c51d8a7905aa2c2a107c02316ba083c0118bcb075a0c447f98b0b12ca212c1e2420f802e28ea104c023143d08160118b6083bb008c5ae40718e3a489c0388290839f37149238cca800f1e2c0034159962a05645a341c798ea2b3a0e0c5f902b31e3c3cc835f0f5605620ddc313079a13c42fc8179266a206c16441b181e601820ced09f26c6273a0bdc03f07d9056e01f8a6282b30c4c1e984f10d720f0427895dc82570acc745412783160482092c1251be63d8c0dd8f40824b049470381b11c7d04960d681c71f49048618b9034822704840cf4109a53e496c2104101a846485439440f581e615b424684e8814f041419d408d8f1e4984a414023802e45bc86c822d014e0234a1f811501b21ef43a3844d020203d41d68a29146a28fc0d0832f0bca008a07ac01722de436411680a7287e045404680d9089a04041888f0501ea2ddc51a848304d6073a07ac01722de436411680a7287e045404680d9089a040446b80f512ba28fa07acf05002e05ec07a8a2882032ea45bf8a3b09362f2a046c0a7045a45bc00b808d17522ddc0808a34811b005c86c822d014e023407b943f022a0eb45148a3b0bce0cba07bc0f717090236045822d22de3c1405390d9002e50fc377808d0e121ca408a88150d261f7c27080fb078604240898a3f12ba2f2a089c6572b9e28a2084cbaf2b9e28d2080c13f160503de51f8bcb027e2c4a06cd21528861082053d16f01b22cc486c8b410ede2c9c116835716750236116916f287e0454046801721b203dc0538b97171e28b421e8b9a814f436400b943f022a029c5d48bcb05da28ea053c0170202029c51a4101a1b2258c0538a3e81ef005c0468a2916e2029ea1f8115014e03d65bb895d16fd029ea1f8115075a09ac188847f1e0a073c5d482ed21b22f2a046c2490af22c9a038c70b0689014e1698c7b19d5012e12a80fa80833e642de4037800a014c02080492036056c046812b06f601ec88e920700aa181482e8071009600da046c053062e0014024901b074650fc0468f4c8083014c0028f4d000a014c024901b062e0e8c020943f011b3a3c6374041862e0014024872f01ea0104002872f0dea2f8c9e54041800a014c053831700921cbc07a901b0746396c05a808d021201c41408061032a010407b8113069e12040804113a87e001418b80b50f4e14a42298681050a491c97e958082130014024930a820302942a1408d80a60c5c002804920360e8c3978e5b0dda25dc39691f30cee491c07b808d025a0d2c1a782090cca01bc7c886cc814f0c5c00280490e5e03d480d80a7223903d603c80f50a4d029e18b83e7070a4c72029c0a7025a014a07ac06111b6429a053c05300920c5c002901b07461cbc72d80b50f4e0d2c1a7852702da497403093df0a561574a7a94412a4e0a1487892fd248e49ac3154053862e167492b834a8097077c2008e528093014c025943f062e02d43d380490a564e3cac04049809213cc029c0051e9a0124a1f805304b2064c036c31722e202d43d3839f0746501444c86db00da1f14229405387ee012e02481270155012618b834b00920dec0554049862e0d2c1da8005016a0fdc383958f00920e14a8d86f50de203d439390f70d4d012618b834b076a4e2ca8d8384808316b43094005802a50fc0029580806f225c5ad40198f4e47fc074867702c100560028041006e0c5c00a917100320d2c1a7837b06f20124140818527160e8ca0286db042a01b40e880ab2bf5012604584111336447200cc019002a01040028617059d006600a84e70032049c0304019862e01240cc877c802b02d43de8005008200dc18b801509ce0064045802f13ae0d240c581630746018412e9596805f0dec1bc806080330124140806104b20dec1a54015862e005497e92270082))) (q (ReplayFast.packedGroup 6 0x17845c9401781ee005c5148023008e1e4c07b8017045a45bc0808a3b0342090a080c0f7002e28d2023c0f7002e040451c402381ee005c0118159008e06ea0acc7d302b106eea1f89f682b303dc00b8a4681ef03dc0ac81bb042a2eda0ddd16f01ee04045d180f703762de411682e116622e3ca1f822d1752121c08a83a90f2608b41708ba9002e473c1e1821d2bb232a20ddc04701ee008c8b7943f154d056607b87bf0fa6085413640f7841e50fc07b8159022903de12a8101004603dc0238aa903761e4c0d0827c81ef045412a843d0ee60ecc375848309de1e74286810103f203dc86c8bc316f24ac40058b9b079e29f207bc43d0ee6120c277879d0a1a005c07b823d2ab22b8c1248b4681ef005c11680f71681092637592e714e621ac1e2815a83f31bbc1d9801717c22c6c3ba823d17ce190c973878d14e621ac4288a85078a07e45a582490ced095614f82590ee613bc02383b302022df413f800b170e095437282910fa62e2a148cb7925622dc41e78a6e84ff011c3ce815917164ac4578833514dd09664ae8b2684ab0c8c00b82591709045e91a82b1119d040613f8291041e0a7c08b916f0bc2152400b8101146a4f648f88a28820309fc148820f0f3a13c414f811704aa07f41d982b30a9245bc2c8870706461bbc00b865102022c0c2c38ff68567045c10784f10f3a005c52382551635045e08b90d91709045e00b81170487436451f4117841e0ecc12190d9022d0ac63758b47072a056a08bc5c3246a233445981170a9245bc2c887070dde0c8c3ce801702022ebc46b937f17b2129c4e083271fed045e2a4916f0b221c1c3778323002e008c11e8101175e235c9bf84a7022e40fc8094243841e48d43ce832305622f844699195119a08b458d8be7061e0f144e0824316950ac600b8be122de08f212ac64104a9083e107829fa87e0452107d0d9045a0c8c10742918fa609fa142ce130a9e383a12ac78f04a909fea1f804700462ac213ed0d9155909b60118b5884c31bac1ca42558ee21cc202dc05b05b5092e2f485e317750926a078672847b1dd43798260843b2ebc51a8b312b9e09ac49a92fe83bb2a6c54e41bb8046011c55a41af98a242147dd41598fa6011a0a4cb6917a617842a48a1503be2334469885510460d941649563022904c60ef81ba81e31df48a481850b560c2a01ac03501e2054c3ea826d05620e244f583d123be21b441f88e9026207745ae86fd044619f4acd82bf089e2d6c059896111d62d5a098c0f1029100d6078803502622c2c0a4c5c504da179c1eb9216826300d40a980f10e0e1e64aca8b070bda04c430594c316061644836907682631c1caca8b0704da056458a878b0dfa0f5c1588af70172114440e81310292022c00491151f4d052605c826d02b22c5437e87072b2a2c1c2f6814908a21c1c3768c4d0e521384349955b096d05663839595160e17b43c891a12b32002457b95fb0e0602e40a4c8fd162500d60a980f10e0e09b43cc831307a2477c436886b232a20fc45488552336249401a86e9029205642ef81af2b2a08f412a87c504960924afd827d0e061c1c05c9101057e0874348844f096e18c45808b8484fb2e4c5cd81350f1e4b54580821d0c5a155c348424b90d62154111878d04950956383959510d6215443688a907a20c4c13691cf23421e0c1248223049712bc1b38135172509265ce9101170d08f68ef886d107e0f4413682e900120aec8d092d9173906be0ac8149006a0a0c07881530c2208f40d74159829200d414180f123be465449281530e0e089c941915523021d540d782b12b7a03240ac811525d217445b88b7d06b22e1a0acc2b11d2e395430d8621247e1aec2eb8591171e564c5d14149806a0a0c07891df232a24941e8815305622de40a4811504a205640d795990c16517ca6187550eb605c42c88c5b059a36a45d1821781260e3a0d7d1df232a249443688e907a20c4c0a987071bc62c0407b86ed2bf61ca498181ae82b32de41c482e90012089c15d91a10bbe182c5e781591789082601780fa82930824974403581e2477c43688e902a61c1c1c4814906064f8c07f8693020e19ec08a81f309d200d4104c5bf0d56378a01ad1df232a24941e8803516021b9c5c295fb170d07ceb0780f31fad06be20b8bce829303c48ef886b233621541e8831302a61c1c20b8a3b2b5e28e408d878f026a08cc96a8a41146a08743c886912986113c4b38a2c81e3054c1c487af0f5a0ebc1d887b1035e04540788009020e052450641078e0e4f8c07f82052c160de40178f47015e240410881070f221a9a083c0b50f4646040f98611020e25142838338840b07841fc81b083e71bc410b9133016a1c1c3d18b792b5e0a84274946d0d6203cc19e819e82930f0c05a815303e64604102814914722de4ad78a2d00be28ea0a4c31302a60ac43c78135038228ecacc8a2d0e0612e405c881d1482113c0a442058bbe09b42758871147656bc27d85a9147228d42c893d91aa22b3a0f9c2b10f221f143c98e971482094451c82230bda522a078c7070562473c1ad91a101f61d5c1288e9706d203c452081f3141903c637895c711ea0bf407841f387a2088c47d8a051de906be0d781530faa0ac41c481dd90ae2d8a0d7c3b1075e1ebc0a987070faa09b43cc86430dfa27ac1e882230f1a07cc47686bf0cf6) (q (ReplayFast.packedGroup 6 0x173c2e28ba8841f083c533449d830a0a6a24dc4bb15450cde045967c809b1cbc026872c84eb08141e042118116425207ccae704225064222827501f2254a127c1fd1116213499c90b512ca0cdc1278475197d126643788210fc621ac8cd8a11290618bc0e9448f89de179c3454483937a24320bac91921a2248444f8175231a50b4251447b890655a220fd0bd0391074e09a85ed03a510560eb8612875b3dfc77681b31c3d08161dc83ad065d072621b848f166e072453b80350669072619a847d066a07245d185cf0ed62c1c3d1848f166e0fa446395fd1471072638a820508f62d6c1f4922f05f246846568ef70d0e07248c194c308860b7c0f48415083d081619a847d091e2cdc19a803514ee0fa48d08bc5040a09ac3748b070f32072496d945f10da2e4cac28b7c840b1c1c2478b37066a28e410280ff27c607cc47a83e9006a29da0e4c335177617142478b3703922c1c10283d3062604541d78416892f182c6c19688891f0cd423e848f179205de00b8176891f1f4419a447d8faa2d6a102ca3908fa001459b8303040a0cd223eca3906060cd472e87d11791081621b803501fe29dc102885e88cb1dec2fb4415a5720be420e43cb83822c7a1b3c263254908de16d81a105aa004419c4017802e1f3400b95f7046e005c3ab83e708fa1e443c98367179e4d54940839d22ce0f2c53c4367846e005c3ab848f082a0f9c23e87910f260d9c0d0935525020e748b382d5079759148ac436788fa13c43ce8757091e1e443c185c5022a0c3c3b689b525d229049aa864302e2023211bc0170eae123c20a85df141a08dc08a95f726aa0ee43b68b0b02e222ec5784237802e1d5c2478a0d08fa1e441b395f725020d7c179829103ff1bac5004017802e1c1c23e87910f261d1c24b87c507d60f2c0ff82392bbe08dc8728481006200a403c872f08ca030426f84e887971f5416d81a1068a0b5400883cb067220f441d919b229608cc23394c304d9125e00b87910f2612643ea82db03420d1424d849705aa0f2c41d914b08cd126e24c87910faa068416d916b08fa1d5c30583390022126c16a4499a2d6005c23e87910eae2ba45b184990c162d5c0088a67093706149a74499943e0c2c374879116c6190c23e8b5d092e299c1348b53246a402446744978eae563a00bc75725261c1c287847d0f221e4c3a387c507d612040ff87d505b6068416a80110672192c00b41ff8bda2ba45b18a67026a088c77d810d257e07fa247c3e725251206aef90e52c2111f63c9847d16b61d5cac7875707ce4a4c3c98a390eae0f9c949841509021e443c98115160e2f1453b83b904462064b22898a89031e4c19a441587ce447497e8005203600dc20a80fa88fb1e4c23dc7d5066911e62f3921c88ef120c968420d83c2078c4bb820d00c1004611186fd002111ce3be846088e317140e44075854a19848d1807488df25ac1818bfa88db1c1c004872c88d705b403044698afe262430842a9855225d47b540cb8f4a032c00f4325805200b419241498f324be200bc0170291080e00b820284a7005c12940d3802e034a06dc01701b5030e00b80c2818b005c0624467802e2852230c017137d116e00b8e9288af005c9b5440f802e103a22ac01720a1114600b8ffa889f005c990444b802e41aa223c0170b25110600b8a6a887f005c735443d802e1f8221bc0171de110c600b8adc885f005c7344427802e3f22212c0171329106600b8f708813005c5924405802e3642200c017144d0ffe00b898487f3005c5dc43f7802e201a1f8c0171e210f5600b8a7087a3005c56043cf802e29b2122c01704890f1600b8e8e8783005c6f543bd802e0ffa1d5c01707550ed600b8a368753005c9bb438d802e28ca1c5c01727410e1600b89d486fb005c4ec4375802e25b21b8c01714410d9e00b8b1686cb005c5754363802e2b921afc01716190d6600b8a6886af005c528434f802e2f7a1a2c01714890cf600b8b888673005c5cf4335802e2f1a197c01716910c9e00b8bd2863f005c59e430b802e2da217ec01716c90bce00b8a5e85db005c57c42e1802e2c7216dc01716310b5600b8a8285a7005c5f542cd802e2c82164c017150d0afe00b8bd68577005c5af42b3802e2a5214fc01715650a6e00b85dc8523005c579428f802e2aea142c01713dd09fe00b8a2e84fb005c5a1426d802e2ed212cc0171609095600b8bb08497005c5994249802e2e42121c0170f0108f611e824320fa144c75842438a2a144475a423d9d66420a0a6c31f0065051e0a68f19028e3aaa0a6c14d203908b600b936b16d1020604080cd0ae2028a0e3c22d0f461dac2e78035038e0f0c11e91a122d60f4c52e8b15118e28340e484091616248430588e90cf22bda0e3c5490a1a16442e7876b0486559c1d7811504a2161c09a81c6848708b42f6854904862bdc00b85cf0a1a164483689eb006a29741f4922f2106182c2ee424393d600d452e83e921ba46843c18b1506fa2bc211ec3d313d508b600b876b0a1a15242c885932b02054c2c38135159e39ac63a82f926c650dc210421d853639e2053c1a5035237940534215804e496a107c36b14b907e631881bb8c6e41d20d0c01717c905660ac81a11b460a1c6c941a1851e0a2c7ec41599fe240cc1448db0820306640c585ba81ef005cac04047850a374a011c24b172e) (ReplayFast.packedGroup 6 0x22c20d801d01b61efc17c8309273e11bc14d87a505320c1a06dc0db003a0a6c08e87a30412054a06dc0db05f204f41138a84827b084406d801d05f22e94542801d0b220be4004808b04d203ec88a8229027a49741ca8f871d21047606d82f9087d036e17c8309023a177c11381b9035e1404ade80c10be22e842bb847b01b506be00485df105600742c885df044e0be4004808b1c3206ba120c29b1305047608e821188d6036e15e801d037209043d2800901f60d6c17c808b0ec2084406d8307835e20ac70c4211860e064c4b4800905f24bc410842418f4a002400e835b07f20c0c0458c2702a61c749788e148373002407d801d0612022c0dc415381160c0c61382411e99047608e8153003a022c134898305360c0c184800901f60eb4415802f07550eb6004801d01161644134898305361a3c17c83c5075a036ca5d8cb0875b1a3c2c88c671aa90a6600e8307011625a43b080da84d3007418480090116089c07d860b03730a6c2374153823a007418182f90012022c2c881530f46089c0bb81b904523d34104c761041108a61e2813c8413022c00e822701b6002407d8307061201aa0dcd3d9085e0ec44f94153803a022c347859105f20c240048617018e06bc73181b91f99047608e801d0612022c2c884e9240d047608e800901f60074183808b0b2210bc46f920720ee346c4b483c50ec2067a08ec709003a0c1c004808b01f6164446f92070536116c39189690f4a0a6406d822702a5007618383090012047400e80fa823b0c1c18484b900d6047400482f90116067ca5d84dc823b09a411483c1023a082415ec08b00120be41ad846717a10826045800905f20d6c2608474823b022c0048309060e0be413483c1041208a433184c906b60c0c15b8757023a514c1ce87fb1342106c4b484670012022c7d382bd075a0cc421e411d860609a411483c101160024184830705f20824264857b0c0e2534261835b1b2e1b5c3fd8449023a1c9422b44c9803a106a1e0c08b04d208a422c800906b6082418184d309920f02269c45918dd13260eb8614898749bc0c98ede8973002407d447b8012022c409841a88d70c1c184800908d603ea134c009060e0824134957301f509a61048303060e0c24004808b04d2175c23d87a3239e1c1c0bb80fb0e8e1d5403585430e36067c36b8d9708921fec08e8725091b0814903447b84d2175c30982f90012022c23ac1af08cf111c1ee843e88af38645e8440f9fd2418482d86551b5d0f06129920684d300240458269025202aa134d3db239e0a02104c30900120822024ca75038e0722004c00904d2022c02490a486cf275c1f941b39c723c2c0d98f9e85d30d9c21f415382a6034c0d69511081d09a6134830305f20024174843f087a291c1dc815301a606b40e88bd4837706ec83842e98fa209a6174808b00120f0417c830308ae11d413482530be6103e83b863b1f6109a61e1843f088e1c041a282690be60554207892d125610dc8cd914b0466119c38783f088eb0024169445780120b4c17c800907e60be4004843f0bbe0c0c00483c305d21c0422390d7125a466c2ef834504d2103c21b86130466075c1f844519c8e3eb21e0c58500120f0c17482f9060610fc08a841904d20f0412983b905a60b6c2f98701081e10dc2c8860303ae13c419343c180120be421f830308320f0c1e0822907e20fcc22384512a2217cc0d6445184d20ba420787d1035a2f544a08b8a881f0b4c3f887890672103c85b43c1886e17b41f9859103ae111c95f86132309081610283c0883f3df470e81b31dd50d2618b8348840b081408a43c187820452116c22d08ae4dea1cac85309ba18b452b40bd977e0a4c05e95d686df17b42f98bc8858b0f841ee89f081cf039c1624367806a034a1b0ca5d006a2b8a147cae305b600d452e427b972a329c5df40f981f21a9c333421593f20a3a0b5c06701f503ae35d80eb065638f480682b5205d019e1b080f302d6018412d8b73102609eca0a802f252a0d6c2238075133645f421f83dd00ce094c1d0818d02b21062033c12b1b5243bc060821500cd0d861b0816b01fa1cba1b0c26308d6496413d835b03c603da13dc16b082209ec1b3841106c21cba13dc41101ee544c5bc929481ab377477982b51dfd033e06a8687019d09de88088a32199074616981d108a22e2c37385cb0f6624644648c2f03920b4c0e8845117161b9c2e587b312322324490827702e211ea13bc8a905a61b9c542940522022e841ae95a3148e0e545f341d181ee005600a80370116406ca4d911d031610444eb41ad830a07449c58115171606b407b41d1830a09dc24690bd2a6e07245db8b8b01ee45ec0d68899280a0b9c58d8115046602d418b81d111724594449957b21462f8213bca4701ee2e840c28b8b09c60b4c8bd81ad150a045405c814f062e005404a8c2a835b061416986e70efa45ec0eb85bf150a2edc58d81ad148e192c5d09101114a226c866809f1ad906b616983b925d2002c48f814f23362e84119841e835740f42039054827342d48fc813912ca11d4126836f2489032e34f8a03078e12c2028c27704f6032a010c1ad004206ac02841ad9daa3afc0d68dd6896f3af476981ad1ba90bf650e8aaf07720bf2257ccd31ab237d2253c25d036112960c2806d80da1df2251c29b09a90c1618291b2893f))))) (q (q (q (ReplayFast.packedGroup 6 0x564433a818d004a0f1c04d869501c61844551857e813700c41038b2b117e132c21c403384e61c1c48880910732005c8c0817706fe0234378830504a6011407892b108261e9c1c48283006600c45958b790f8222fc26581431732026c34f931906a231ec012909b028a06440b78d370b22143408f880b10ee09a410e886108060f5204dc2ff0de220d411086a6806709cc383891101220e640c08017230205dc1bf808d0de20c14129804501e24ac420987a70d2a038c0198aa30852114c4d7809b2216397439381b305fe2744353909b0ef63c14056c63d1f45026e09d88c5273e3212048c017230205dc139837f011a1bc41828253008a03c495887071222104c92a940501361d3c308827b1bb604ec978857300f64e7c0cf9451017e39740568091053a1a9a13dc0f10de209cc04d861124aa1d8ca02830508264a7cac881ed08d210b4231814d2a8e174a129c0450f4e05848fe86c322e9091619c91010679085e2df877d0489072e5258a9707ba294a06ccb270b9a102200cc4e701b200bc7688019000a0fb410b946b0395085e76880f723021d5c94180050e4a542443f81cb845a3aba00cc4e701b200bc0e5871f0606006466c41cb89ce036401781cb000a0fb4a35822c8397131427380d9005e00141f78b7913a6152c0dbc47d06690366273870906fe002420881cb0ea21d5c10b830300b61c4c7ef86ed01b2094c1548e8924be0fa420c8c711b0e06dc6bc82891dd5094e3848fdf0012565c273825324be0e8c102425387ca0fa4129421783960dfc20884e70012205c7578217211e236c160827b091612ec2bd8333063a1e5c9d58f908667423c2088eaf0012332c1fa83e925064ae4049c2c1102e188434e8093032a3d246ba88471f1109ee3a880090e123b3c19986810ada09ec1f48b7921c63e44055c9f3015610ba13dc25310ba0fca10bc4111d5e002466588170e123f7c8f383070dda0364107841908223abc1f38204841f0a1c1458c7106ba33020e5c37f082200243849135041e09ec40b8ccb1d5e085c0e58fdf23ce0c1c20c86ed050e0a2c06c8a2b1ac60d760e68d768397423c199869d07e6094c0ca81ca842f44d422384bb2c2253d48478217086d0cce3d3839b0ad909ee107913506fe139c26284bf29ea10447f7828100120d7492f819507ca14742eb827b1b2e3b2c199435d9a72111c21b8bbf071e04d453f420fa26a0dfc20880090e120c74262820f24ae1a72107c41100120a6c3d2830300b61c4c7ef86ed2886090c256819f041e0dbc199cc7108310c7640b8eaf063a065424e83f30396094a18ec9831c1642fc78242d79c7e0cac6e74157a072055c6c48b3513c9072e99682a52b860b5a032c33300ca3c740e58e4a8613007420e43078e5e57fc73343038e3e016a15fc5e7057d0be67838f5b037e38d2162c01d2bf50a8e3e0861484ef09bc34d80f528d5088e95685d7025a4a5467c420f8a025784a1a41d9830a1bc449b80f10ced074e18b80b50daa0e0414d41758ab6164205bc127006d02ce2eb8472811b03dc0468ff3022a02cc23082f901e2265a059c08d1fe609dca61845513d602347f987072b2a0a8c09a87d50f4a09dc71680b3002e4ac48c0820f017206142eb9535016e12541c586c7101e37a2059ce2d08aa27ac0468ff30e0e56541518135022a0db418787d504ee0b9458f803507a6299c2eb819d01662d4c1c586e709c60cfc3d98175143e0bdc78040b387a617b409a924910de20840ec81d30166076c31a941c811b11543ea80f7058a023422a82e516f24ac4716820f0b8a088c5a986e712364402162c08d0b36115416280f716f20d6c82b83c30b8a082458f408d811a0c0c3ea845484ef0c247f980f7060e005c8c085df2562083c2b384550faa09dc5bc8e2d01721c0c90c84e316a509de18482771fe50c2607b83072562083c00b87070ace1154aca82a32b3238b43ea89eb16a659741194307860e03dc383856708aa045400d8ff32b2a071c1514307963e0dac5714277811a0c0a111c0f716a60c1c16287a7011a11542e586e70e0e1bb44f592b116f2045410780971c5a0be427180b904ee265ca5f809f2a4638c42b383c708b2032c712822316c50c1e5b0808d058a194422a85cb0dce166c08a80f705f24ac45bc86f1041e38b482b910104ee229404f914b08ee4e5a181c2a308aa17e408a876d25e62d4a046c4550f5a1ec416287d5054613c42cd879901ee005c95889eb2302083c08a830f0c220be4211835d132e2d8c0b888bf0d3e02343208b6085f311541dc87d5143d0b963b68114858b25cc22a42bd9c0a48f422442af858a28320d3c29b034d0ab6604857f08ba18520a6c31d029906d68328f1b040206d40f48fae85330604970426987761f541df420982f2082212fc25f055d08a62e18478824716cc09142278faa0f42108c01d1899082686f83910d5e43820fdc5fd1195024e0ed809283731e8c1724187830e03ea0d7c52d120906263048793055a53740fd418780121082008c011168d006e0bc801b075e0c4435786ad0726207ca0141539dca18b4771413d993a062208ec4f125bd036e4f980ab806a2e9200ec0ab02a6036c00487a7003a0c0c045829b093a56740c3839f2a321d3c3ab819f095a03ea06dc2f90156007406d8009011603ec1ef925717a102ae055847b0012) (ReplayFast.packedGroup 6 0x740bb943701d202ac26e8071027a1f141f485a9273e0124008833501ea090c22684531b8e433c082813300ea289412a40f5a73e0074376872912ee07cca3681131159004601a80f503920d8459682c500210126531804905a904160bb80f5066a04140998b7704aa09243208150826705dc082834f0c820ea421d8acf05210416593827d0876092a07ac03503922c9c5988b4124ee2cb2055c01d082203c46f882e3015503a6073801d004a182c0749361082203c4400934481d3009430593990006039c00e80510e0e1e8c07a80792c1e03a482e8f4d0f22067c08985a9067503d630586092a661072078c3531335039e0128609286e182c02880030f4652449ba84e90082110c9cc80271e9a16a445687c501a3109c6aa409b9e5239640df8f72808f08fc02380d1056a49142c581331dc501c602a8955191e06fc0a54041804a01443d1804109ba04f42d5809b01e10106012860900a2000c03880250c121e8c3e2898d01ce0102078c3ed0c9a08b4257409b894a0dfc04d40e7804a182c304939f028102ee05d87d514cd02ee01a811e80e3109c6584041816a00943048051286e023464240258e0e5654038945f00e201040288025102e15640a0402580e2010438396050e0e02ec16580250b7902eea1d8497037a0e940e2404180e201042db8755230102ce7868e3b037e3d7a020c071113202cc0389181003a1d54a2f81e3008102ce00180510e0e06643e387570f2640d41bf809788c20234213905280e345ac00180512b5e01c404b8185016616bc3d183ed0c9a06dc2f68427045a41da059c3e9031e31bc6d480ab0581025e02887a3012e460400e87550d3a16d436d8e5b01ea584204bc0970cea4a9404b8185030602cc0c593b300a2256423080e681675054355939e812f014434e4071ab5e459a028c0030e0e56542c8400380e2000c02887c50f221e4c3ab874709f61c1c04b80b30282175c74a85b7246640c493f86c70db60414244889121e204b40fb8dfb017502ce04b85d700061d1c4f1409780e2000c02887c50f221e4c3ab874709f64a5495f93df13a6165c0b385d71d2a16dc919854509d248e47a190f110fa0d34046407180a20fa400e80030f8a1e443c987572986175c2dc92330db6584472d848103ee43c49cf85970a79014602880030f261d5c95692592639014600187930e8e13ec2eb8071012e4a54b39805101e1025e00187930e8e1e8c2eb8581061202cc1bf808d090901c68b580030dda1e4c3a387a30bae1604a6180972cae02ec03880b70371025e37687a329861c1c04b80030f261d1c3d185d70b02530c05d8211289a13a205dc5d701660dfc04680bb05f201460c590868007175c3be80510f4613ec3bd84530006007e2eb84fb09260c640969535120e19b2001d4c300a21bb4383800308c20074108872903e613a2001c7a3230213ec028877b08a61bb438380032a6e02dc36d801f2986175cb00813b003a0844394939f01ea165c09ec2b90c6a0ae431681531c2606fc7a5413b86fe023417c401f8bae530c0288609223e4ecc00f8188817706741bf80ba81bb3e2c6c28e071ef6030e1448080813302647d0862d1f45026631a863b20bd01462eb80c32302182c04c80dd00a2590c07ed46d0351014638380512302182c04c80c301fa05c40c287a30b66037432686f102fe060c26d82670166473c1e1811f072221b4454813b0faa00d4533413b848a0b5208fc2a7065d037602880990186175c07e818303522fec2c6810901660372084d60f030d02b631880ac81fb175c0d140c38e0e030c3e440f1a83e54da061c0990bae4604304929509f6030ca9b84912555030e8c086090216063430581e9030a01447e280990bae4a5407881e303c213a486e801d0a7e590c3978c8318f603f406181090c6208741de81dd09c60852084cab71b120ef405c8a63131e0d5a07ec1f902ad03c62eb81ed0166039e0dd80bf83f218b4837409980a21c1c04c94c301c6565405f40e3803a061cb078cfd01c313a439740bf80a202cc2eb809909e6237a05dc08d173102de36380e70049026e0468dda813313ec0b1818b2d1254dc3638099239e078c274846c813303f4a0a8e5a80a313ec2499537025a014427d80b50a8a16b48c0405189f6124ca9b84fb0e0e56543d1849300a21364378822280a31c1c36480512b321222028d62700a2026404d409d803a041a04dc4fb0f4602d4229831b09260d0409e92ad0c1202469f086a680a31e8c27d80b508a60c64383869111860b448d0401f89f61e4438387a314061bb434f80cb0ef619ac229844501224bbc070801f0926014427a82d90139024634f879128d61192035d01b0745016e2a0853f085612aa01cc7a300b611b2012d1ff1cb500860108015004900ce4b8818b030d009601080b7271500860128273060a1bc420987a701ee0fd400e89cb2cea02ec08483c702c200cc0c3825b2ae6008466580931d5d008601280f71396007413996750066061c12d8383028a55cc182806b082604243d386f1017605841e38db5087e111c1fa8283054620943e09149030a075c173939f0e9e1d5c8678021193634ccabd857f12aa2d5410f80390c7a448c71191a680671bc413987a700d206340cd80a90545009613983050de2104c3d3804502ee1c1c00b92b101e246040488033253e)) (q (ReplayFast.packedGroup 6 0x1e43b2840f048e18ec06e4077a3a2459c03b860d09d1021e1fb808d06fe0fac1cc817d0302005c550808703520a5c04c4087a976163464280ad29ba06ca039c031064901963e88b8a8097495c0c3400d87ca012a004c04b082201cc1a48065004200241f2817701124bc40c59405113206640cb843d0832111c63880bd018608e43e883b9042e3f4c043800c8113012c208807306920194010800902ee022444c843d0832022ca8887ff050e3fb41958e988113012c208807306920194010800907ca05dc3fe944b031a10f420c808b18e2330410781cd1b564e02039c015009601cc0c594050042411c0f18009011101ce02583e5078e01940108411001205dc3d38367087e10f405480b7280a086482381e30dda01cc0b082931caa0b5c05c80c4816f012c1f283c702ee10441b380a90012512c0c780b681530b3c032c04b082200241f2817700ca512c0c2818f03160d9c05483c7016f10fc21e842501d502a621e842504390196032804b280a008400481e3002a411c044c72f09d201ce00a91e70dda0862032c04b280a177c1f2817700e649a403281d71436075c349804b08220d2401083e502ee1064223843d087e02245ea82d307720742044c7d122e645040d040658096104404481e103c60f94a02807324d200240bb83f50b3225dc03281990336090c1a4940500421e9c20c843d18ca18dc6c483030e3e1c648858f6d09b20a841cb822b0aa615d4226843301d9022e682843c80cb0d2401080a91e0a01947ee902f207a0ca421e40659e0a106421e843f043a4bc40cb812f004e59ec6318065056a07d2044c177082a4a540258021001205dc30980a9033610641f884370b0e3192039c04b001201cc39780f3011101ce0259405082200241f2807904ca08e4acb872f074613a43ab84c10e9101a673e8e73037e3722032cd7b1e3637a44238ef88097007420e81e302d601a4010818d0ffa012ca2980fb00ca05a488e839d030a063c0c58ecb070645dc5b9815904be098c1c6925f05dd01a61d0806581f60074078841c8097012c1e1830880970f0c07d83c30096022c0bb80671336514c1d0839d24ba1d5c3b18299030a0534156861280970f0c03983c301f60f0c045804b02ee266c034911d0742512c0e580b7055e0ee4032404b803a0f0c20e81e302be012c0f092fd070603ea061c5f3057d02fe16983e105b502de05b82e107ba0b2205bc3e307c20bca055d09f0326066440b40a7867202e416a40758faa0b6a02bcf51117a3cea028c8312c9a4cba026c179093208d2021cf5500833bf40df8e28804b3c3c71e81bf1ec1004678d8f69037e3922005c6a300c1000e0018041004a004430491670b5a182c02880430016237c0f4806d009a080483a83e91ae210bc80793d9029e2e92026d513017d010e001804102ee009400885ad0c16182402887a300861f14026818700ae3d32026c04d004a010c020801d002216b4305818b082201b4a8982110e5e3ee41a3821d022901b6a899642809b0104021801d004a182c026901b00da078c274406d80820074021804d20360044012860b0f8a000c30481770b5a1e8c0c38057a8da029a026c011004a182c02083e9248e000c304916702ee16cc0288045080a1b7c37686f1089a013402b81050091013600e844d080a0fa40bb818d009204143d890451b760a2c1da40438006010401280110c1205dc00e85ad0b66182c028870701f6468420e816901e2062c0f48d15008a0b8c376844d0086101406c80490f6256cc1eb823d0491010e00e8043009101060368025009a0d4c00886090216062c02085ad0c16014438380750f921d5c81a8461011a06d4316905280eb01b4012804d06a60044304810b031601042d685b30b6201443d187c500ea11841a9867507da09dc16382c30dda1c8c3b281bb01860e2a03ac7070f460d1c1f687530dda0b0a026c06d002200940c5860b0e0e02dc055834b068e1d5c18c91cf00ea07b402640ab80821184012801100da02dc05585ad00a206ac3169053080e40ea061c62d0faa412c7ea82b2816f52449ba40ab804a000c020860901360c2a04bce35205a36b47f19043018501d60368011031a147402083ec80db0094008860922ce009400880510b5a000c7a686870c12109c03686351f8d01b6008800300a2009430485ad0082026c0a98335026a0b6a020c1850023009404b806d002201d4305860900a2000c958808d015601049b18427016502ae9b090ef1909025e0128609002201d402880030e0e1e8c05587c90eae1d540649363012e109c6f84097816e040481a80968193000c00880250c1618240288041074a0342055c011004a182400180ab0137047c3ea809a8157000c00880250c161824028842f067a03240ef80ab06720ffc2718fcb03da424a064c011061502ae01285ab0b7e0044001833d0c1210bc30585df0e0e1e8c0ef81c9067202ac27186ed0c7e136446c8cc91152010448581ed200e0682055c33d067209b493b834e81372d6c0e38b588023000c00e8075004a182c30480510e0e026c00886ed04221ca49cf86a50362061a04dc07501f50046121801d0e0e1e8c3e283e9131a0044a99811912ae032403c802b03864222008c3e9089a05dc0248011085e0cd404d8133020a2ddc371825480eb0094305860900a2000c38387a301ce) (q (ReplayFast.packedGroup 6 0xc30890dd00361a9c03d814104ba08ec04895090f461f04a978177000a1ac47eb805f2ce63204096964680bf0074383872d000610940bb80050a1a1e8c3b184ff09fa4c744a18115040a1d7c04b801101ae14a4028d04b00d2162409b8da48093007438387290e5a1e44a8486a700f213a402487c501f5012600e87070e521e44048800522d600e46d38f91015614f2019c01d27c249644a84023a86e006200dc7910f46130425e8689263234a42b64007803a0844a84872e800b0014003802100460c2c0018327003601d4098832e8047006c0038003000a0c9c2f08549085e164437887a3003a590c17a802309ce0b5414d8f0502c241247309097056a01ac0f890288037001c136801b000a000c01086f1000e1c1c3d18075079a0c9c19785c10bce05e4189848f28fa351413386bd119e01dc3db88e1113e0d3c90d805680370014378800700060b6c010832706160724197964305ea2de418984e105aa014419c4005800e000c0028177064e00cc2a48b7906b657bc1e182d500920cbc0bc8313003622c4124886f090e075402887e318b10126506837504b20bb41b1805f04d613dc2778179051a07ea019c007000600140bb83270bce1c1c3d18591085e0cd4011805705363c1491a88cd23362844506825906c647c40bc895d16263ddc08a82110dda13d4273802f0065008e0038003066a18449179283046d0016003800500ea0d92002c00700060c9c003826d000e0c2c2e085e70046001c1a28049108221ec044958b00ae0b544349349119a0ce48cd800504660722044c007068a0f340ef808d0026103417592b105a901262f387e310d2015a011c00700060c9c197826d00370d14135848e800f000c003801b16f205dc02b80490112008c01f81c9038e2ea42388a3481131c1c10d4049800e006c02b8b79000605dc2cf83e900920d840e48035026a1e3c4f9811d1675008e00d802305ca001c5bc800302ee167c02b80490392081401a92f31675008e001800700360a6c5bc859102ee127c12880db1e660d8409a81c88037001c5bc87d516b2008c00d80210ed62d6c4538b1e8047000c04c401b8006006c2cf800301321f54011805712822d62011c7d50046000c5ae40238046005c009801b0faa3de41a084eb00ae08a4466919b039228444f540238136006e5bc8006800b02d4aa2860d0f260fac0028341062e074c28282ab136e049c0c08e0b1e9a4a6406040078006127c00381770036008cac5831700ae0a6c04a800509c6397c3ea83428047006c00381770b4a05dc0018021002617c404c83150faa1ba450f401b800e05dc27240078006001c00d8b97171e2cb457b87d508e2288c5ab87830111006e0038023022a2e3c00d8b2c8047001c0018b96800f001c3c980230006022c04780998faa2d72047c00321ba00d453c408b800e1e4c01187d501162d6486e803514e9022e00180070f26008c00d81150faa11c40448a1f093e121c89e88cf11c202ecb32865916c1022600e90dd020e42642478a0c8047000c59d8b310bc647b446788a9023e4374531910100ad001e001849f0392008c59d89f3000e1332011c003004618443ea85910006127c0448f790536425a044d22f006a0122043cf671e2a06fc721408381062972016c02d001203da016c00902ba19d4081870707d64a7c4cf872f1db200b446186a680ff0f5420082eb079d01de08a83a7065d01963038ca680bf0d7c176836300be0bca02bc33d0faa01945a9805700ee01fc5be8af100ae0704593407f8f262de486e801d164e01dc043964300fe03fa043c471006a27a203fc4e9020e07ca03bc00316fd01ae3788e5d0f8213a202bc20302ee2d4a021c70920b9004e1fb8aa10026010c0c0818f0316015ca2581e9192245d4ac78279099e1b0c26891770ec60534376844d0865015e1fb92b1011a004c19b805700d6279c3ea828480d7004c02188bd0316063c001806b0faa0d12035c9f714320dc42e2821d28ae03aa02bc0130086000c0c688bd066e01ac0c78057010e01dc1ea902e80ef0a2c14382b51b1e515c6ce406b9ace0a2c714405787660452021c01303b60fdc3838003154250149ab837f011a19d419b821300ae00ac021899d021a1d3c03540438faa010c1a2402ba976039401581e502c6069a02bc3f7280a4d5c00986750462084c19b808d06fe076c38380031542021c03b829f05760dc42f3807f008652ec9b08c9100560d543068c168087015c143804280af015c70d81bf1dd101fe978815d10ca34144088b3905160ad46ce4077822a0ee450f402b81ca1f6cb3d8c9103ca1b24376802b02520e8c224807e80270fdc0018aa100ee4d5c1bf808d01124bc40cf81a3297604944628c8500260a6c2c6807f011d02260018ddb045e52ec877819f034a321429784a280ef0fdc00b870700ee1f22043ca4d06b20ee44f3407795420fdc1cc801700ee114c043808d06fe0fac1cd870700061f1c0448c8505360e0427e956d0246022a044c37302e901de0438195000601dc29684a280ef0fdc383801715420dfc04680870f8e0fac1cd8003190a36a403b808916f212f4260808b8c6615b434483fd05fa0c2c1db81c9143e2d4c0ff8a6681130fdc38380170f8e1d3400186110afe0fdc642874d032a064c00b800315420a6c22c849b09d21dec29b83fd0ada) (ReplayFast.packedGroup 6 0x4003800b96f20722003c031001600cc0bb80050006004400b85bf00ae001c0cf81711b2e003c021809d1b2a01143769393061a1d5c8c085df008200a48db88cf11a622a48ca804722024cbc596404793da04fc53140438062002c0c38177003a042427496430e5e018c24640078016005c0188187003a0654003810928da1cbc03e806300e1001e0058017032a00c400881870066000c05a829506f6017440b8611000e51b40384007821e51b40034017806200440c38177003a001438380030f4656a40d481a302220c1c00b816d0b2e423c3c9861c802f51b47a64011800a04b4071400b8062005c5bc806d006207840f1804312ee00cc00b800b2bbe4e3c01e841102ee0074002800300820124a118115040a011c4a885650476480c7e9804d0332062c2128010809b01340c6809712b60cb414480811b91013617c832d00d101260969647130d011e01881e103c6010c4bb801716f200f420881772846045410280470336065c0fc946d1b11011e018803303c2078c00b800b0086577c5bc803d082200743838c9f02ee081408a81e103c625dca118033003a000c38f842503760664825863702ad010e01881e3002e2de400e80e080172de400e800b01c100f6000835b039100ce00e80030f4643741f495ef245e1e4477b8611008e1c8439782df04ae010a018c03116f2005a018c30b00062d745ab805700060f54018889f0dce43342f18033169e001400b84f90f2614344c08b610c821da401e8b1f00420d0450f81150026266405092e91176299c48f817102e64d3c186824e807b00c40198b610c82015c00183d5113e1b9c866809f0ef2299c238851d143d00c602b86e700060f54467892116ae0c0439a87b3006232f458f4033800a005c3bd83810dda19445a780570dce1e6427c879300060f54286889f11522d5c2f184e32c6a433421a88f90f9e2d8c0f786430df612cc04284b505e2033444287f901460a0ca7993ed06822c7a00bc1c90003015c000830b00062d742e29235119e1f8c4708923002e2d845808031045a196405d4031800a0084009812d004b048401b4017800600045ae9235119e0c2c2e285e1004a005c8e7803100062d7400280212562287c53380cb04c22d8a018c3c306162c7c1f6820905ee08b200bc00300022d7491a88cd09e20c2c00280170f222ba458f8b630292045448a8471143d009637680010616000c5ae95fb16c6009400b83cb15d10096000800316ba079c5ab9235119e0c2c37387070f461f1c8e787c10786099c574804d20162c7c9588a668003000c02b8425003a1c1c00086ed0e5200143bd82110a9205dc00187a3004a083448a82f5030e571c084811502c250dc67e84e90a42008c3e087c504e21ac403784af1a664b3c19884b7026a0a3a012c001003a1c1c37687290d4a57ec10881770006010400d802514762cec5e795fd0762046c1728a7907d22112012c00302ee010400d8001003a57ec0e081171425006e0198326800305dc0018057084a0094378804100360004014803100670cbc09f83448063000c0bb8549084a010401484f100ae08a446788e1003a1cbc3498135000a00c45098b41115e0ac409682510f2249cc69e8054806332d42388769147d00a651d83271676245c5e5401b8a9200ca000c031004a1c7c2a4800302ee1bc40208135003a00142868001030e03ecb29936300a618442608119003634246ef8029040a09d40968e97068e016c0c7819b007a37047368e6f108e35ba020cb0b05b628342388ae2807b0ddc059858b0b12367c67980411abd00a600080250e3e0074b2986f10062014c00185490c22006c6ef80fb0232061c9b180050a1a00a4191812d068e016c0c782f906ee01a2014c001004a1c7c00e96530de200c402980030a92184400d8ddf030e078c0f0806101f61f1408c84c126c610940bb80590052315c11c80511b2e066400840299a120014286800304ca08640148d970b1a004451e808701ae066401e8225028e0124034405982ee1e8c3f58f811b95014e2a4818726c605dc00291810eae1d5498e9673040a589c2a540018a920004023916b245e008c913404780061ada000c549286e00c401286f102ee00740028003000207840f18d3d0822014c3aa879122d659cc95c8ffd0fd600ec36b82051b3204ac04140018a9250dc012871f0de2000c2128177003a001420e83e90002081409682950076184404981ce8077139c01740018a920074001941d1d5e38cc4d28451095e1844260824d0c76065406784a91db63ea409a800080630094378854902ee00740018747016a46048e790dd040a184426084c7003600c420894372572510c7198451083e34242c4863b0076011c7c24031800615243a391810c22131c0bb80250de202d41028425030e4d8c018819903160042018c0030a921d1c8c086110982131c0c393631a124374012871f003a006c6ef81770de202d4102874f084a00142868051028e244c10c80310052365c3f5858d147a01a40438d7301ae0894024c13701aa4912012c003084a152400e87070e5a1ca4024918121ba1844260952f00365424353809100f608ec12e814100be02d408a8fd700a206640c5805900220ca40124051822a05dc00e80050a1a08740c7819b054a081404b80d700a1017e2a4801d0e0e1ca439680492302)))) (q (q (ReplayFast.packedGroup 5 0x45202cc00300b201ac02b800f059e0ce42f7806880d70164001800b0bbe015c218801500d30074007879b089e09b419c84e308fe0b6c197878919ca22ac49780a7113e001ca858345069e1bac13595fb2a9e068202cc003003a1c2402c94332b8242f43038069083a497400c872f2c461cb202cc003085e015c1368335003a00fc007878704661be445c81a1112657ec851834e8017000c00785f3003a002c1418323007e0df41c280010f120c3c02c8205009209ac1ed81eb132221b443591950342238441c884d126657ec0aa834f0d5207f409c95ce80b3003c2f9800d001200e40c3917306d224bc49688a910aa09149a3966b0391002e191800b000a008401e80292bd500f6378826f0c9e001a005c00f0be60c8c03587a506e2016423082cd00160f64463803c80d7003c3c482da80d357040c340618a5e55fa015c02b025a0184a8980fc80c304b403980b509f624542a2941f255a16e43d287090c0e496494a8e7b035100ae05a812d09f624542a2941f2a6e060c039817f1d3e1e9432692ad0b720184001801d00d200ac2c78f2d0c3202bc07c40698e12181c9ef82bc80c304b4105800280bf25dc3354001800202fa02ec0010185016e000832080b300040ec4055800206b2029c0010481014600081d0809b000417440498002034a023c00101bd011600080c4808700047e8404180020fea01fc001088d00f600084408073000421f403580020a02019c00107e100c60008e8c805b0004052402b8002185a014c00107e500960008be0803700045ea401780022f9a009c0010c2500460008614801f0004169400b80020fba003c26f0d360c14274400580021062001c0f7000300041fa8007000a000c1b4808d2cd2047a001c005000604b400083f5004a002a001c00f000201d41e681df00ae0fd4003870700061e8c1bf80110de200840bd815b1f3a1f6c71b80b9002641640c7904d1356089caa29362802717442e1831e802300041fa837f03be004c7cd800107ea004c03a837f001e0f34002870700061e8c19b904d205a0fb403f9055031e00ac17c899d035e00b480c400f80ae001c958803e801700041fa811f000f00043ea800100ea001c00183270262002a003c2db0002001c00181c902620c9a003c003064e001c357800100ea0c4c1e4848300ad001e02b800107ea0e241ad83ed271e000c193800100ea0c4c1e483890f4605e465e8483027e233c4698267113e4654961800704fe0bdc182806a800f170c1fa90cd013e14741164001806200f4003803900ae1bb4378803302ee000400181c9008210945bc801b0052011c01a8b2d14262d04320814e800f) (q (ReplayFast.packedGroup 4 0x7420e925d00524bc4abf961c802b061c00784e70076002c00e841d0002015c2e88015003e04540138607217a497400c402780020a6c46f83af0091007e006966b00420a6c4b7816517f50056000801500a5003e005818700023d34637800f0536181c00ac7d10066072402a81c70091003e00e87090e5a1bb439782630d4e1b142eb802d0026456c0278f248017061c00e841d0e1205b42cb800b0e5e1cb4031962308be0becb0780150051002e00e804b030e05b42cb84f9083a1c24000803b09ce55cc1c38b7304b6468cacb872909621b14005800f003e0c1c058802724b612bc015c1150772001200fc16d0b2e007c92e80470032158c0188453052e112c0d4401f834a52cc0cf400fa4be4e0c03081a480170074b0e952f27060064a6e853b12090006005832700160174001800f00ae00042fd8b0f1e7e1f8c8cc873b197a168c0b8801f0092072401c824500425014ad1935d000a135c0d0401f801e17ec3f18cbd001a0122005c00f0fa6003c001801d00b2075c27d85d70016019403480b5025a4ab401583390a8a015c37f843509c611fc00f806706f200bc02181a90e16027c077872d1db21b7c024834f000a47d4250401f8bae00ac096801d263a0d1c0c38757003e3ee4a89872e8017016400581150bae00ac11140698016) (ReplayFast.packedGroup 3 0x92007c0090002003c385804c801f078c005800509d24f8a005c00b0012012400783d3007d003e00580090092000402687d100ae17440078115007e0c4c0098005067e11c4020801b00ca088a009c1e10de251acb0f84a70d35003e00580090092000402687d100ae1b9c2e883af14ca0c441358417000a00f400d400b8016061c00e841d001e005400c80350bae004c0114019802a061c00780010076019400c800d004200ac3e880510035006600a8187001e000401d82e50016007420e80570ba2007c00c84c1097a0adc01487510c9a00fc00295fd0091007e0c3800f09ce00ec00e870927fa01f4acb8fdf030e))) (q (ReplayFast.packedGroup 2 0x5400680370042061cb0780c700b600ac725401580021f440078009001601340248007000a0ec4238801b1f6218ec31a907720f2175c0254013abf6005a007c00b0be20112004c00903c607840058001001e1ba43e8804500920ec401f92db10da465444f892500ae174427182dd08162c0421a803300be) (q (ReplayFast.packedGroup 1 0x9ac1d886e90fa2011400e8799007e4b6c4369195124a015c2e8847f1602553c00980248013002400087d100160154008400980021f4400780090016) (ReplayFast.packedGroup 0 0xc0048049001600040268007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36114 : (runProg 6 (evenMask 217) (s36114,get4 s36114 0) p36114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h48 h60 h64 h78 h79 h91 h94 h100 h102 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36114 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7557,(R u1 Z5 1)⟩,⟨Z887,Z5080,Z887,Z887⟩,⟨(R u64 Z1621 64),(R Z5989 u94 94),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u15 Z2419 15),Z6929,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u1 Z176 1),Z3632,Z7782,(R u1 Z176 1)⟩,⟨Z1070,Z5306,Z1070,Z1070⟩,⟨(R u53 Z1877 53),Z6238,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2647,Z7070,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z404 1),Z3823,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1222,(R Z5468 u91 91),Z1222,Z1222⟩,⟨(R u121 Z2121 121),Z6514,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),Z7234,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4459 u60 60) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1443 u91 91) u124 124),(R Z5685 u102 102),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2240,Z6775,Z2240,Z2240⟩,⟨(R Z2998 u124 124),Z7408,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3465,Z7600,(R u65 Z25 65)⟩,⟨Z926,Z5125,Z926,Z926⟩,⟨(R (R Z1658 u94 94) u128 128),Z6058,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6956,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z244,Z3677,Z244,Z244⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨Z1947,(R Z6309 u94 94),Z1947,Z1947⟩,⟨Z2696,(R Z7108 u94 94),Z2696,Z2696⟩⟩,⟨⟨(R u78 Z472 78),Z3877,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1282 u91 91),Z5519,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2163,(R Z6557 u94 94),Z2163,Z2163⟩,⟨(R u120 Z2898 120),Z7259,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4578 u60 60) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1497 u94 94),(R (R Z5751 u60 60) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2318,(R Z6819 u94 94),Z2318,Z2318⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7439,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3542,(R Z7650 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5184 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6992 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3724,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1156,Z5371,Z1156,Z1156⟩,⟨Z2008,Z6378,Z2008,Z2008⟩,⟨(R u117 Z2737 117),Z7176,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4186,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1329,(R (R Z5574 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2185,Z6634,Z2185,Z2185⟩,⟨(R u57 Z2927 57),Z7296,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4676,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1526 u14 14),Z5802,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u48 Z2349 48),Z6884,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u64 Z3221 64),Z7466,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3583,Z7725,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z5221 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u100 100),Z6178,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2600,Z7027,Z2600,Z2600⟩⟩,⟨⟨Z358,Z3780,Z358,Z358⟩,⟨Z1178,Z5417,Z1178,Z1178⟩,⟨Z2030,(R Z6453 u94 94),Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z7196,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4346 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1361,(R (R Z5640 u60 60) u124 124),Z1361,Z1361⟩,⟨Z2220,Z6716,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z7349,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z796 78),Z4730,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u15 Z1572 15),(R (R Z5861 u60 60) u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u48 Z2402 48),Z6909,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,Z7510,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7574,(R u1 Z12 1)⟩,⟨Z899,(R Z5088 u91 91),Z899,Z899⟩,⟨(R u64 Z1625 64),Z6002,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2439,(R Z6936 u94 94),Z2439,Z2439⟩⟩,⟨⟨(R u1 Z186 1),Z3639,Z7799,(R u1 Z186 1)⟩,⟨Z1088,(R Z5313 u91 91),Z1088,Z1088⟩,⟨(R u53 Z1888 53),(R Z6254 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2660,Z7076,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),(R Z5482 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),(R Z6534 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7239,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4476 u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1447,(R (R (R Z5705 u60 60) u102 102) u124 124),Z1447,Z1447⟩,⟨(R u48 Z2247 48),Z6787,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3012 57),Z7420,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7623,(R u65 Z29 65)⟩,⟨Z941,(R (R (R Z5135 u60 60) u102 102) u124 124),Z941,Z941⟩,⟨(R u65 Z1692 65),Z6074,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6971,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z253 u14 14),Z3684,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1125,Z5343,Z1125,Z1125⟩,⟨Z1977,Z6322,Z1977,Z1977⟩,⟨(R u53 Z2721 53),(R Z7131 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3881,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1299,(R Z5530 u102 102),Z1299,Z1299⟩,⟨Z2169,Z6570,Z2169,Z2169⟩,⟨(R (R u120 Z2907 120) u128 128),Z7267,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4600,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1502,(R (R Z5765 u60 60) u124 124),Z1502,Z1502⟩,⟨Z2322,Z6825,Z2322,Z2322⟩,⟨Z3158,(R Z7446 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,Z7678,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z5192,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6130 u94 94),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6997 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z333 u79 79),Z3733,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1161,Z5381,Z1161,Z1161⟩,⟨Z2013,Z6394,Z2013,Z2013⟩,⟨(R u117 Z2741 117),Z7180,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4243 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1336 u94 94),(R (R Z5584 u60 60) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z7301,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4697 u60 60) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1556 15),(R (R Z5815 u60 60) u124 124),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2354,(R Z6891 u94 94),Z2354,Z2354⟩,⟨(R Z3259 u128 128),Z7476,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,(R Z7744 u94 94),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z5245,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R Z6193 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,Z7037,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z367 68),Z3789,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,(R (R (R Z5440 u60 60) u91 91) u124 124),Z1182,Z1182⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6462,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u53 Z2762 53),Z7204,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5650 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2224,(R Z6721 u94 94),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z7358 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5061 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1588,Z5868,Z1588,Z1588⟩,⟨(R u48 Z2406 48),Z6913,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7517,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R Z7588 u94 94),(R u1 Z16 1)⟩,⟨Z908,Z5102,Z908,Z908⟩,⟨Z1638,Z6018,Z1638,Z1638⟩,⟨(R (R Z2449 u79 79) u112 112),Z6940,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3645,Z7825,(R u65 Z208 65)⟩,⟨Z1095,(R Z5321 u91 91),Z1095,Z1095⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,(R Z7085 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5494 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,(R Z6542 u94 94),Z2147,Z2147⟩,⟨(R u117 Z2845 117),Z7245,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4502 u60 60) u102 102) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1471,Z5715,Z1471,Z1471⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6796 u94 94),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u121 Z3036 121),Z7428,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z7641,(R u65 Z33 65)⟩,⟨(R Z964 u91 91),Z5148,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1703 65),Z6082,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6979,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z277 u102 102),Z3708,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1129,(R (R Z5349 u60 60) u124 124),Z1129,Z1129⟩,⟨Z1995,Z6338,Z1995,Z1995⟩,⟨(R u53 Z2726 53),Z7137,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z493,Z3885,Z493,Z493⟩,⟨Z1305,(R (R Z5548 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2176,Z6590,Z2176,Z2176⟩,⟨(R (R u120 Z2911 120) u128 128),Z7278,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4612 u60 60) u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1509,Z5777,Z1509,Z1509⟩,⟨Z2334,(R Z6839 u94 94),Z2334,Z2334⟩,⟨(R u64 Z3174 64),(R Z7450 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3570,(R Z7691 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z5206,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨Z2560,Z7004,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1166,Z5403,Z1166,Z1166⟩,⟨Z2021,Z6414,Z2021,Z2021⟩,⟨(R u117 Z2745 117),Z7185,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4254 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1340 u94 94),(R Z5590 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2207,Z6673,Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z7309,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4706,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1564,Z5831,Z1564,Z1564⟩,⟨(R u48 Z2362 48),Z6901,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7484,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,(R Z7755 u94 94),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z5256 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z6206,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,Z7042,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z377 68),Z3794,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u56 56),(R (R (R (R Z5451 u60 60) u91 91) u102 102) u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2095 57),Z6478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7212,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨Z1415,(R (R (R Z5660 u60 60) u102 102) u124 124),Z1415,Z1415⟩,⟨Z2232,(R Z6738 u94 94),Z2232,Z2232⟩,⟨(R u57 Z2955 57),Z7367,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z849 65),Z5072,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u79 79) u91 91),Z5958,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u48 (R u15 Z2410 15) 48),Z6920,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,⟨Z3357,(R Z7522 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z7593 u94 94),(R u65 Z21 65)⟩,⟨Z915,Z5119,Z915,Z915⟩,⟨(R (R Z1654 u94 94) u128 128),Z6042,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u48 Z2456 48),Z6947,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3671,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1105,Z5327,Z1105,Z1105⟩,⟨Z1937,Z6294,Z1937,Z1937⟩,⟨(R Z2690 u60 60),Z7092,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z461 u14 14),Z3873,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R (R (R Z5506 u60 60) u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2156,(R Z6550 u94 94),Z2156,Z2156⟩,⟨(R u120 Z2891 120),(R Z7252 u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4542 u60 60) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1485,Z5731,Z1485,Z1485⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6801,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7432,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R Z7646 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z5162 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1726,Z6102,Z1726,Z1726⟩,⟨(R u48 Z2472 48),Z6986,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u15 Z301 15),Z3718,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1146,(R (R (R Z5360 u60 60) u102 102) u124 124),Z1146,Z1146⟩,⟨Z2003,(R Z6361 u94 94),Z2003,Z2003⟩,⟨(R u53 Z2731 53),Z7167,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z523,Z4127,Z523,Z523⟩,⟨Z1316,Z5558,Z1316,Z1316⟩,⟨Z2180,Z6610,Z2180,Z2180⟩,⟨(R u57 Z2920 57),Z7288,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4640 u60 60) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1518,Z5788,Z1518,Z1518⟩,⟨Z2345,(R Z6845 u94 94),Z2345,Z2345⟩,⟨(R (R Z3207 u94 94) u128 128),Z7457,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3578,Z7701,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R Z5214 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1790,Z6162,Z1790,Z1790⟩,⟨Z2582,Z7011,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z347 4),Z3761,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,(R (R Z5409 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2026,Z6430,Z2026,Z2026⟩,⟨(R u117 Z2750 117),Z7191,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4304 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R (R Z5614 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2215,Z6690,Z2215,Z2215⟩,⟨(R u121 Z2939 121),Z7340,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4723 u60 60) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1568,(R (R Z5854 u60 60) u124 124),Z1568,Z1568⟩,⟨(R u78 Z2384 78),Z6905,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3319,Z7503,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R Z7763 u94 94),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R (R Z5289 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z6218,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z7050,Z2634,Z2634⟩⟩,⟨⟨Z387,Z3803,Z387,Z387⟩,⟨(R u120 Z1217 120),(R Z5462 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2112 121),Z6498,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2817 53),Z7223,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4417,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1431,(R Z5670 u102 102),Z1431,Z1431⟩,⟨Z2236,(R Z6754 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z7392,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,(R Z5076 u102 102),Z864,Z864⟩,⟨(R u64 Z1615 64),Z5974,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u15 Z2414 15),Z6924,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3375,(R Z7527 u94 94),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3393,Z7561,(R u1 Z6 1)⟩,⟨Z888,(R (R Z5085 u60 60) u124 124),Z888,Z888⟩,⟨(R u64 Z1622 64),(R Z5990 u94 94),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u15 Z2420 15),Z6933,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u1 Z180 1),Z3633,Z7787,(R u1 Z180 1)⟩,⟨Z1076,(R (R Z5310 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6242,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2648,Z7071,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1223 120),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2123 121),Z6518,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),Z7235,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4460 u60 60) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5686 u102 102),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2241,Z6781,Z2241,Z2241⟩,⟨Z2999,Z7411,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3467,Z7601,(R u65 Z26 65)⟩,⟨Z935,Z5126,Z935,Z935⟩,⟨(R u1 Z1663 1),(R Z6061 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2461 48),(R Z6961 u94 94),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3680,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1121,Z5339,Z1121,Z1121⟩,⟨Z1948,(R Z6310 u94 94),Z1948,Z1948⟩,⟨(R u120 Z2699 120),Z7114,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u78 Z473 78),Z3878,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1288,Z5520,Z1288,Z1288⟩,⟨Z2164,(R Z6558 u94 94),Z2164,Z2164⟩,⟨(R u120 Z2901 120),Z7260,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4580 u60 60) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1498 u94 94),(R (R Z5758 u60 60) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2319,Z6820,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7440,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3543,Z7656,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z5186,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1738,Z6122,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6993 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),Z3726,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1157,Z5376,Z1157,Z1157⟩,⟨Z2009,Z6382,Z2009,Z2009⟩,⟨(R u117 Z2738 117),Z7177,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4188,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1330,Z5575,Z1330,Z1330⟩,⟨Z2186,Z6638,Z2186,Z2186⟩,⟨(R u57 Z2928 57),(R Z7297 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4682 u60 60) u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1553,(R (R Z5804 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u48 Z2350 48),Z6885,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3237,Z7472,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3585,Z7727,(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R (R Z5232 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u100 100),Z6182,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2601,Z7028,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z361 68),Z3782,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1179,Z1179⟩,⟨(R u48 Z2032 48),(R Z6454 u94 94),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2759 53),Z7197,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4350 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,(R (R Z5644 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2221,Z6717,Z2221,Z2221⟩,⟨(R u121 Z2944 121),Z7350,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z798 78),Z4732,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u15 Z1573 15),Z5862,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u48 Z2403 48),Z6910,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R Z7512 u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,Z7576,(R u1 Z13 1)⟩,⟨Z901,(R Z5094 u91 91),Z901,Z901⟩,⟨(R u64 Z1626 64),Z6006,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2441,Z6937,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z202 65),Z3641,Z7808,(R u65 Z202 65)⟩,⟨Z1090,(R (R Z5315 u91 91) u102 102),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z6258,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2661,Z7077,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z3839,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1229,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1229,Z1229⟩,⟨Z2131,(R Z6537 u94 94),Z2131,Z2131⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7242,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4480 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1450,(R (R (R Z5706 u60 60) u102 102) u124 124),Z1450,Z1450⟩,⟨(R u48 Z2249 48),Z6789,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3013 57),Z7423,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7624,(R u65 Z30 65)⟩,⟨Z942,(R Z5136 u102 102),Z942,Z942⟩,⟨(R u65 Z1694 65),Z6077,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2465 48),(R Z6972 u94 94),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3686,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1126 u94 94),Z5344,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1982,Z6326,Z1982,Z1982⟩,⟨(R u53 Z2722 53),(R Z7132 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z482,Z3882,Z482,Z482⟩,⟨Z1300,(R Z5531 u102 102),Z1300,Z1300⟩,⟨Z2173,Z6578,Z2173,Z2173⟩,⟨(R u120 Z2908 120),Z7268,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u15 Z706 15),Z4604,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1504,Z5766,Z1504,Z1504⟩,⟨Z2323,Z6826,Z2323,Z2323⟩,⟨(R u64 Z3170 64),(R Z7447 u94 94),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,Z7683,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z5193 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u100 100),Z6134,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6998 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1163,(R (R Z5387 u60 60) u124 124),Z1163,Z1163⟩,⟨Z2014,Z6406,Z2014,Z2014⟩,⟨(R u117 Z2742 117),Z7182,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4244 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1337 u94 94),(R (R Z5585 u60 60) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2194,Z6658,Z2194,Z2194⟩,⟨(R u121 Z2932 121),Z7302,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4698 u60 60) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1558,(R (R Z5825 u60 60) u124 124),Z1558,Z1558⟩,⟨Z2356,Z6892,Z2356,Z2356⟩,⟨(R Z3260 u128 128),Z7479,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,(R Z7749 u94 94),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z5246,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R Z6194 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z7038,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z371 68),Z3791,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1184,(R Z5441 u91 91),Z1184,Z1184⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u53 Z2763 53),(R Z7205 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4360 u60 60) u91 91) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1395,(R (R Z5651 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2225,Z6727,Z2225,Z2225⟩,⟨(R u57 Z2952 57),(R Z7359 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z840 65),Z5065,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,(R (R Z5872 u60 60) u124 124),Z1594,Z1594⟩,⟨(R u48 Z2407 48),Z6914,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R Z7589 u94 94),(R u1 Z17 1)⟩,⟨Z911,(R (R Z5112 u60 60) u124 124),Z911,Z911⟩,⟨Z1640,Z6022,Z1640,Z1640⟩,⟨(R (R Z2450 u79 79) u112 112),Z6941,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3647,Z7833,(R u65 Z212 65)⟩,⟨Z1098,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z6278,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,Z7087,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5496 u60 60) u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,(R Z6545 u94 94),Z2149,Z2149⟩,⟨(R u117 Z2846 117),(R Z7248 u94 94),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4504 u60 60) u102 102) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1472,(R (R Z5722 u60 60) u124 124),Z1472,Z1472⟩,⟨(R (R Z2290 u100 100) u112 112),Z6797,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u121 Z3037 121),Z7429,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7643 u94 94),(R u65 Z34 65)⟩,⟨Z966,Z5149,Z966,Z966⟩,⟨Z1706,Z6086,Z1706,Z1706⟩,⟨(R u48 Z2469 48),Z6980,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z281,Z3710,Z281,Z281⟩,⟨Z1134,Z5350,Z1134,Z1134⟩,⟨Z1998,Z6342,Z1998,Z1998⟩,⟨(R u53 Z2727 53),Z7140,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z500 15),Z3886,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1310,Z5549,Z1310,Z1310⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨(R u57 Z2916 57),Z7283,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4620,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1511,(R (R Z5780 u60 60) u124 124),Z1511,Z1511⟩,⟨Z2336,(R Z6842 u94 94),Z2336,Z2336⟩,⟨Z3183,(R Z7451 u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3574,(R Z7692 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z5207,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,Z6150,Z1787,Z1787⟩,⟨Z2573,Z7005,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,(R (R Z5405 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2023,Z6418,Z2023,Z2023⟩,⟨(R u117 Z2747 117),Z7188,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R (R (R Z5595 u60 60) u102 102) u124 124),Z1346,Z1346⟩,⟨Z2210,Z6674,Z2210,Z2210⟩,⟨(R u121 Z2936 121),Z7328,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u15 Z1565 15),(R (R Z5835 u60 60) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2365,Z6902,Z2365,Z2365⟩,⟨(R u64 (R u48 Z3274 48) 64),(R Z7491 u94 94),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3599,(R Z7756 u94 94),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R Z5265 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z6210,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R Z7043 u94 94),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z378 68),Z3799,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1208 u56 56),(R (R Z5452 u91 91) u102 102),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2097 57),Z6482,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2784 117),(R Z7217 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4410 u60 60) u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1418 u60 60),(R Z5663 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨(R u57 Z2956 57),Z7372,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5073 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5962,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u48 (R u15 Z2411 15) 48),Z6921,(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3359,(R Z7523 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7594 u94 94),(R u65 Z22 65)⟩,⟨Z916,Z5121,Z916,Z916⟩,⟨(R (R Z1655 u94 94) u128 128),Z6046,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6948,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3672,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1108,(R Z5328 u102 102),Z1108,Z1108⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7097 u94 94),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R Z462 u14 14),Z3874,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R (R (R Z5507 u60 60) u91 91) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2157,(R Z6552 u94 94),Z2157,Z2157⟩,⟨(R u120 Z2892 120),(R Z7253 u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4544 u60 60) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1487,(R (R Z5740 u60 60) u124 124),Z1487,Z1487⟩,⟨Z2295,Z6803,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7434 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3538,(R Z7647 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R Z5169 u60 60) u124 124),Z970,Z970⟩,⟨Z1729,Z6106,Z1729,Z1729⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6987,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z304,Z3719,Z304,Z304⟩,⟨Z1151,(R Z5361 u102 102),Z1151,Z1151⟩,⟨Z2004,(R Z6362 u94 94),Z2004,Z2004⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4128,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1317,(R (R Z5563 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2181,Z6614,Z2181,Z2181⟩,⟨(R u57 Z2921 57),Z7293,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4644,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1521 u14 14),(R (R Z5793 u60 60) u124 124),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2346,Z6858,Z2346,Z2346⟩,⟨(R (R Z3208 u94 94) u128 128),Z7458,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3579,Z7707,(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R Z5216 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1791,Z6170,Z1791,Z1791⟩,⟨Z2585,Z7014,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z351 4),Z3763,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1175,Z5411,Z1175,Z1175⟩,⟨Z2027,Z6434,Z2027,Z2027⟩,⟨(R u117 Z2751 117),(R Z7192 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4310,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1350,(R (R Z5622 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2216,Z6694,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z7343 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z758,(R (R Z4724 u60 60) u124 124),Z758,Z758⟩,⟨(R u15 Z1569 15),Z5855,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2393 78),Z6906,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3323,Z7507,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3618,Z7771,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z5290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),Z6222,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,Z7053,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1218 120),(R Z5463 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2115 121),Z6502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2818 53),Z7224,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z624 u14 14),Z4419,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1432,(R Z5671 u102 102),Z1432,Z1432⟩,⟨Z2237,Z6760,Z2237,Z2237⟩,⟨(R u121 Z2980 121),Z7400,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z879,Z5077,Z879,Z879⟩,⟨Z1617,Z5978,Z1617,Z1617⟩,⟨Z2415,Z6926,Z2415,Z2415⟩,⟨Z3376,(R Z7528 u94 94),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,Z7567,(R u1 Z7 1)⟩,⟨Z895,Z5086,Z895,Z895⟩,⟨Z1623,Z5994,Z1623,Z1623⟩,⟨(R u15 Z2421 15),Z6934,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u1 Z181 1),Z3635,Z7788,(R u1 Z181 1)⟩,⟨Z1082,(R (R Z5311 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u53 Z1881 53),Z6250,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2649,(R Z7072 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),(R Z5471 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),Z6526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7236,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z635 78),Z4466,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R (R Z5695 u60 60) u102 102) u124 124),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7413 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z7608,(R u65 Z27 65)⟩,⟨Z938,(R Z5128 u102 102),Z938,Z938⟩,⟨Z1680,(R Z6062 u94 94),Z1680,Z1680⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6965,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R Z250 u14 14),Z3682,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1123 u94 94),(R Z5340 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1949,Z6314,Z1949,Z1949⟩,⟨(R u120 Z2705 120),Z7122,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,⟨Z1294,(R Z5522 u102 102),Z1294,Z1294⟩,⟨Z2166,(R Z6561 u94 94),Z2166,Z2166⟩,⟨(R u120 Z2904 120),Z7261,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4584,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1499,Z5760,Z1499,Z1499⟩,⟨Z2320,Z6823,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7441,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3546,Z7662,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5190 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6995 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z330,Z3729,Z330,Z330⟩,⟨Z1158,(R (R Z5379 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2010,Z6386,Z2010,Z2010⟩,⟨(R u117 Z2739 117),(R Z7178 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z546,Z4212,Z546,Z546⟩,⟨Z1334,Z5576,Z1334,Z1334⟩,⟨Z2187,Z6642,Z2187,Z2187⟩,⟨(R u57 Z2929 57),Z7298,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4684 u60 60) u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1554,(R (R Z5808 u60 60) u124 124),Z1554,Z1554⟩,⟨(R u48 Z2351 48),Z6886,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3256,Z7474,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3586,(R Z7737 u94 94),(R u4 Z156 4)⟩,⟨Z1018,Z5234,Z1018,Z1018⟩,⟨(R Z1815 u100 100),Z6186,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2602,Z7031,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z365 68),Z3786,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R Z5429 u91 91),Z1180,Z1180⟩,⟨(R Z2053 u56 56),(R Z6455 u94 94),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2760 53),Z7198,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4352 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1364,Z5645,Z1364,Z1364⟩,⟨Z2222,Z6719,Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z7353 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),Z5057,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1581,(R (R Z5866 u60 60) u124 124),Z1581,Z1581⟩,⟨(R u48 Z2404 48),Z6911,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7584,(R u1 Z14 1)⟩,⟨Z903,(R (R (R Z5099 u60 60) u91 91) u124 124),Z903,Z903⟩,⟨Z1627,Z6010,Z1627,Z1627⟩,⟨Z2444,Z6938,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z206 65),Z3642,Z7812,(R u65 Z206 65)⟩,⟨Z1091,(R Z5317 u91 91),Z1091,Z1091⟩,⟨(R u117 Z1911 117),Z6262,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2662,Z7083,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),Z3840,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5486 u91 91),Z1235,Z1235⟩,⟨Z2136,(R Z6538 u94 94),Z2136,Z2136⟩,⟨(R u117 Z2843 117),Z7243,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4484 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1469,(R Z5707 u102 102),Z1469,Z1469⟩,⟨(R Z2266 u60 60),Z6790,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3014 57),(R Z7424 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7633 u94 94),(R u65 Z31 65)⟩,⟨Z944,(R (R Z5145 u60 60) u124 124),Z944,Z944⟩,⟨(R u65 Z1698 65),Z6078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6976,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u78 Z262 78),Z3689,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1127 u94 94),Z5346,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨(R u53 Z2724 53),(R Z7133 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3883,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1302,(R (R Z5539 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2174,Z6582,Z2174,Z2174⟩,⟨(R (R u120 Z2909 120) u128 128),Z7269,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4609 u60 60) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1505,Z5767,Z1505,Z1505⟩,⟨Z2325,(R Z6829 u94 94),Z2325,Z2325⟩,⟨(R u64 Z3171 64),(R Z7448 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3566,(R Z7688 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z5195,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6138,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6999 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3737,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,(R (R Z5394 u60 60) u124 124),Z1164,Z1164⟩,⟨Z2016,(R Z6409 u94 94),Z2016,Z2016⟩,⟨(R u117 Z2743 117),Z7183,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,Z5586,Z1338,Z1338⟩,⟨Z2196,Z6662,Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z7303,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4700 u60 60) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1559 15),Z5827,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u48 Z2359 48),Z6897,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3261 u128 128),Z7480,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3594,(R Z7751 u94 94),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5250 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z6198,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z7040,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z372 68),Z3792,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1203,(R (R Z5444 u91 91) u102 102),Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7206,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4361 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,Z5652,Z1396,Z1396⟩,⟨Z2226,Z6728,Z2226,Z2226⟩,⟨(R u57 Z2953 57),Z7364,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5070 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5914 u94 94),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u48 (R u15 Z2408 15) 48),Z6917,(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨Z3353,Z7519,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,(R Z7591 u94 94),(R u1 Z18 1)⟩,⟨Z913,Z5113,Z913,Z913⟩,⟨Z1649,Z6034,Z1649,Z1649⟩,⟨(R (R Z2451 u79 79) u112 112),Z6942,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3649,Z7834,(R u65 Z213 65)⟩,⟨Z1101,(R Z5325 u91 91),Z1101,Z1101⟩,⟨(R Z1919 u102 102),Z6282,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2669,Z7089,Z2669,Z2669⟩⟩,⟨⟨Z436,Z3866,Z436,Z436⟩,⟨(R u57 Z1250 57),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R Z6546 u94 94),Z2151,Z2151⟩,⟨(R u117 Z2847 117),(R Z7249 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4508 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1473,Z5724,Z1473,Z1473⟩,⟨(R (R Z2292 u100 100) u124 124),Z6798,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u121 Z3039 121),Z7430,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7644 u94 94),Z35⟩,⟨(R Z967 u91 91),(R (R Z5154 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z6982 u94 94),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u15 Z289 15),Z3712,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1135,Z5351,Z1135,Z1135⟩,⟨Z2001,Z6350,Z2001,Z2001⟩,⟨(R u53 Z2728 53),Z7141,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z3963 u60 60) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1311,Z5550,Z1311,Z1311⟩,⟨Z2178,Z6602,Z2178,Z2178⟩,⟨(R u57 Z2917 57),Z7284,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4632,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1513,(R (R Z5786 u60 60) u124 124),Z1513,Z1513⟩,⟨Z2342,(R Z6843 u94 94),Z2342,Z2342⟩,⟨(R Z3205 u128 128),Z7455,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,(R Z7693 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5210 u91 91) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z6154,Z1788,Z1788⟩,⟨Z2576,Z7006,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z345 4),Z3756,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,Z5406,Z1169,Z1169⟩,⟨Z2024,Z6422,Z2024,Z2024⟩,⟨(R u117 Z2748 117),Z7189,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4294,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5596 u102 102),Z1347,Z1347⟩,⟨Z2212,Z6678,Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z7332,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4721 u60 60) u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1566,(R (R Z5836 u60 60) u124 124),Z1566,Z1566⟩,⟨Z2380,Z6903,Z2380,Z2380⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7501,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3601,(R Z7759 u94 94),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R (R Z5274 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z6213,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z7044,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z379 68),Z3800,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1210,(R (R Z5453 u91 91) u102 102),Z1210,Z1210⟩,⟨(R u57 Z2100 57),(R Z6493 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2786 117),Z7218,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4411 u60 60) u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1419 u60 60),(R Z5664 u102 102),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2234,Z6749,Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z7383,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z854 65),Z5074,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨Z2412,(R Z6922 u94 94),Z2412,Z2412⟩,⟨Z3372,(R Z7525 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7595 u94 94),(R u65 Z23 65)⟩,⟨Z917,Z5122,Z917,Z917⟩,⟨(R (R Z1656 u94 94) u128 128),Z6050,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u48 Z2458 48),(R Z6949 u94 94),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z225,Z3674,Z225,Z225⟩,⟨Z1114,Z5329,Z1114,Z1114⟩,⟨Z1942,Z6302,Z1942,Z1942⟩,⟨(R (R Z2692 u56 56) u60 60),Z7103,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z464,Z3875,Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z5508 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,(R Z6553 u94 94),Z2159,Z2159⟩,⟨(R u120 Z2895 120),(R Z7254 u94 94),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z696 78),Z4552,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1495 u94 94),(R (R Z5744 u60 60) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2299,Z6807,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7435,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3539,(R Z7648 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z5170,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,Z6110,Z1734,Z1734⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6988,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z317,Z3721,Z317,Z317⟩,⟨Z1153,(R Z5362 u102 102),Z1153,Z1153⟩,⟨Z2005,Z6370,Z2005,Z2005⟩,⟨(R u53 Z2735 53),Z7174,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4178 u60 60) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1322,Z5564,Z1322,Z1322⟩,⟨Z2183,Z6618,Z2183,Z2183⟩,⟨(R u57 Z2922 57),Z7294,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4648,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1523 u14 14),Z5794,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2347,Z6865,Z2347,Z2347⟩,⟨(R Z3209 u94 94),Z7461,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3581,Z7718,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1802,Z6173,Z1802,Z1802⟩,⟨Z2598,Z7020,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z352 4),Z3775,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,(R (R Z5415 u60 60) u124 124),Z1176,Z1176⟩,⟨Z2028,Z6442,Z2028,Z2028⟩,⟨(R u117 Z2752 117),Z7193,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4312,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,(R (R Z5629 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2217,Z6702,Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z7344,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4726 u60 60) u124 124),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u15 Z1570 15),Z5856,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6907 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3325,Z7508,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3620,Z7772,(R (R u68 Z174 68) u100 100)⟩,⟨(R u117 Z1067 117),(R (R Z5300 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨Z2639,(R Z7058 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z392 1),Z3808,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1219,(R Z5465 u91 91),Z1219,Z1219⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2819 53),Z7227,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4420,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u91 91),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2238,Z6761,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R Z7401 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z882,Z5078,Z882,Z882⟩,⟨(R u64 Z1619 64),Z5982,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u15 Z2416 15),Z6927,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3378,Z7535,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7568 u94 94),(R u1 Z9 1)⟩,⟨Z897,Z5087,Z897,Z897⟩,⟨(R u64 Z1624 64),Z5998,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2438,Z6935,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z182 1),Z3637,Z7792,(R u1 Z182 1)⟩,⟨Z1087,Z5312,Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R Z6253 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z7073,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),Z3835,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1226 120),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u121 Z2126 121),(R Z6533 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7238 u94 94),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z645,Z4468,Z645,Z645⟩,⟨(R Z1446 u124 124),(R (R (R Z5699 u60 60) u102 102) u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u48 Z2243 48),(R Z6783 u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z3011 57),Z7414,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7613,(R u65 Z28 65)⟩,⟨Z940,(R Z5130 u102 102),Z940,Z940⟩,⟨(R u65 Z1689 65),Z6070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2463 48),Z6967,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z251,Z3683,Z251,Z251⟩,⟨(R Z1124 u94 94),Z5342,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1950,Z6318,Z1950,Z1950⟩,⟨(R (R Z2716 u100 100) u124 124),Z7124,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u78 Z478 78),Z3880,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1296,(R (R (R Z5529 u60 60) u102 102) u124 124),Z1296,Z1296⟩,⟨Z2167,(R Z6562 u94 94),Z2167,Z2167⟩,⟨(R (R u120 Z2906 120) u128 128),Z7262,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4588,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1501,Z5762,Z1501,Z1501⟩,⟨Z2321,Z6824,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7444 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7663,Z88⟩,⟨(R u4 Z984 4),(R (R Z5191 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6129 u94 94),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6996 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z332 u79 79),Z3732,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1160,Z5380,Z1160,Z1160⟩,⟨Z2012,Z6390,Z2012,Z2012⟩,⟨(R u117 Z2740 117),Z7179,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4242 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1335 u94 94),(R (R Z5578 u60 60) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2188,Z6646,Z2188,Z2188⟩,⟨(R u121 Z2930 121),Z7299,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4692,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1555,(R (R Z5814 u60 60) u124 124),Z1555,Z1555⟩,⟨Z2353,Z6890,Z2353,Z2353⟩,⟨(R Z3258 u128 128),Z7475,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,(R Z7738 u94 94),(R u4 Z157 4)⟩,⟨Z1023,(R (R Z5244 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z1816 u100 100),Z6190,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2605,Z7032,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z366 68),Z3787,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R Z5434 u91 91),Z1181,Z1181⟩,⟨(R u120 Z2066 120),(R Z6456 u94 94),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2761 53),Z7199,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4357 u60 60) u91 91) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1367,Z5646,Z1367,Z1367⟩,⟨Z2223,Z6720,Z2223,Z2223⟩,⟨Z2946,(R Z7354 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z814 1),Z5060,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1583,(R (R Z5867 u60 60) u124 124),Z1583,Z1583⟩,⟨(R u48 (R u15 Z2405 15) 48),Z6912,(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7586,(R u1 Z15 1)⟩,⟨Z905,(R Z5100 u91 91),Z905,Z905⟩,⟨Z1637,Z6014,Z1637,Z1637⟩,⟨(R Z2448 u112 112),Z6939,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3644,Z7824,(R u65 Z207 65)⟩,⟨Z1093,(R Z5319 u91 91),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z6266,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2663,Z7084,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3841,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5487 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z6541 u94 94),Z2145,Z2145⟩,⟨(R u117 Z2844 117),Z7244,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4496 u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1470,(R (R Z5714 u60 60) u124 124),Z1470,Z1470⟩,⟨Z2272,Z6795,Z2272,Z2272⟩,⟨(R u57 Z3015 57),Z7427,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7639,(R u65 Z32 65)⟩,⟨Z956,Z5146,Z956,Z956⟩,⟨(R u65 Z1700 65),Z6081,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2467 48),Z6978,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3707,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1128 u94 94),Z5347,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1990,Z6334,Z1990,Z1990⟩,⟨(R u53 Z2725 53),(R Z7134 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z490,Z3884,Z490,Z490⟩,⟨Z1304,Z5540,Z1304,Z1304⟩,⟨Z2175,Z6586,Z2175,Z2175⟩,⟨(R (R u120 Z2910 120) u128 128),Z7273,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4610 u60 60) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1507,(R (R Z5776 u60 60) u124 124),Z1507,Z1507⟩,⟨Z2330,Z6834,Z2330,Z2330⟩,⟨(R u64 Z3173 64),(R Z7449 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3568,(R Z7689 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5205 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7003,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3738,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,Z5396,Z1165,Z1165⟩,⟨Z2018,(R Z6410 u94 94),Z2018,Z2018⟩,⟨(R u117 Z2744 117),Z7184,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4252,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1339 u94 94),(R Z5587 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z7304,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4704,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1561 15),(R (R Z5829 u60 60) u124 124),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R u48 Z2360 48),Z6898,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3263,Z7483,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3595,(R Z7754 u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5255 u60 60) u102 102) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),Z6202,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,Z7041,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z373 68),Z3793,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1205 u56 56),(R (R Z5446 u91 91) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2089 57),Z6474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7211,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z595,(R Z4368 u91 91),Z595,Z595⟩,⟨Z1397,(R Z5653 u102 102),Z1397,Z1397⟩,⟨Z2230,Z6731,Z2230,Z2230⟩,⟨(R u57 Z2954 57),Z7365,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z845 65),Z5071,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u79 79) u91 91),Z5954,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u48 Z2409 48),Z6919,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3355,Z7520,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,(R Z7592 u94 94),(R u65 Z20 65)⟩,⟨Z914,Z5114,Z914,Z914⟩,⟨(R Z1653 u94 94),Z6038,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6943,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3651,Z7843,(R u65 Z214 65)⟩,⟨Z1103,(R Z5326 u91 91),Z1103,Z1103⟩,⟨Z1935,Z6286,Z1935,Z1935⟩,⟨(R Z2689 u56 56),Z7091,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5501 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,(R Z6549 u94 94),Z2154,Z2154⟩,⟨(R u117 Z2848 117),(R Z7250 u94 94),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4512 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1484,(R (R Z5729 u60 60) u124 124),Z1484,Z1484⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6800,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7431,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R Z7645 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),Z5155,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1724,Z6094,Z1724,Z1724⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6983,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u15 Z290 15),Z3713,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1137,(R Z5355 u102 102),Z1137,Z1137⟩,⟨Z2002,Z6358,Z2002,Z2002⟩,⟨(R u53 Z2729 53),Z7158,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,⟨Z1313,(R (R Z5556 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2179,Z6606,Z2179,Z2179⟩,⟨(R u57 Z2918 57),Z7287,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4638 u60 60) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1515,(R (R Z5787 u60 60) u124 124),Z1515,Z1515⟩,⟨Z2344,(R Z6844 u94 94),Z2344,Z2344⟩,⟨(R (R Z3206 u94 94) u128 128),Z7456,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3577,(R Z7694 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5212 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z6158,Z1789,Z1789⟩,⟨Z2581,Z7009,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z346 4),Z3760,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,Z5407,Z1172,Z1172⟩,⟨Z2025,Z6426,Z2025,Z2025⟩,⟨(R u117 Z2749 117),Z7190,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4302 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1348,(R (R Z5605 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2214,Z6682,Z2214,Z2214⟩,⟨(R u121 Z2938 121),(R Z7333 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4722 u60 60) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u15 Z1567 15),Z5837,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u78 Z2381 78),Z6904,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3317,(R Z7502 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3603,(R Z7760 u94 94),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R (R Z5282 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z6214,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z7048,Z2623,Z2623⟩⟩,⟨⟨Z384,Z3801,Z384,Z384⟩,⟨(R u120 Z1212 120),(R (R (R Z5461 u60 60) u91 91) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2102 57),(R Z6494 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2788 117),Z7220,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4412 u60 60) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1420 u60 60),(R (R (R Z5669 u60 60) u102 102) u124 124),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2235,Z6750,Z2235,Z2235⟩,⟨(R u121 Z2978 121),Z7388,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z859,Z5075,Z859,Z859⟩,⟨Z1612,Z5970,Z1612,Z1612⟩,⟨Z2413,Z6923,Z2413,Z2413⟩,⟨Z3373,(R Z7526 u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7599,(R u65 Z24 65)⟩,⟨Z922,(R (R Z5124 u60 60) u124 124),Z922,Z922⟩,⟨(R Z1657 u128 128),Z6054,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u48 Z2459 48),Z6950,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z228,Z3675,Z228,Z228⟩,⟨Z1115,(R (R Z5337 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1945,Z6306,Z1945,Z1945⟩,⟨(R u120 Z2693 120),Z7107,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z466 u14 14),Z3876,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5518 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,(R Z6554 u94 94),Z2161,Z2161⟩,⟨(R u120 Z2897 120),(R Z7255 u94 94),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4556,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z5750 u60 60) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2316,Z6814,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7438,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,(R Z7649 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5180 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R u48 Z2476 48),Z6989,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z323,Z3722,Z323,Z323⟩,⟨Z1155,(R (R Z5370 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2007,Z6374,Z2007,Z2007⟩,⟨(R u53 Z2736 53),Z7175,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4180 u60 60) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1328,Z5565,Z1328,Z1328⟩,⟨Z2184,Z6622,Z2184,Z2184⟩,⟨(R u57 Z2926 57),Z7295,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4674,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1525 u14 14),Z5795,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2348,Z6879,Z2348,Z2348⟩,⟨Z3211,Z7463,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3582,Z7723,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5220 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z6174,Z1808,Z1808⟩,⟨Z2599,Z7023,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z353 4),Z3778,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,(R (R Z5416 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨Z2753,Z7194,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),(R Z4328 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z5630,Z1358,Z1358⟩,⟨Z2219,Z6715,Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z7348,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4728 u60 60) u124 124),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1571,(R (R Z5860 u60 60) u124 124),Z1571,Z1571⟩,⟨Z2401,Z6908,Z2401,Z2401⟩,⟨Z3331,Z7509,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z175,Z3625,Z7777,Z175⟩,⟨(R u117 Z1069 117),(R (R Z5304 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6234,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2646,Z7068,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3809,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1221 120),(R Z5467 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2119 121),Z6510,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2820 53),(R Z7228 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4458 u60 60) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1442 u91 91) u124 124),(R (R (R Z5684 u60 60) u102 102) u124 124),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨Z2239,Z6767,Z2239,Z2239⟩,⟨(R u121 Z2982 121),Z7402,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z885,Z5079,Z885,Z885⟩,⟨Z1620,Z5986,Z1620,Z1620⟩,⟨(R u15 Z2417 15),Z6928,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3380,Z7548,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36114 ok36114)
