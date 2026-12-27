import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29030 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473789) (lf 140752387293264) (lf 548869)) (node (lf 15100813457) (lf 981886979388424236) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 693632414920163342) (lf 2023669) (lf 2023669))) (node (node (lf 1646761) (lf 1135006070465789957) (lf 1646761) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 1135009369000722478) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609976631447) (lf 1022418280549646358) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711436586065756268) (lf 7231844335302459260950) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7748434236364146507923) (lf 1144037459110920199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298185932829023305780) (lf 1515577) (lf 1515577)) (node (lf 123710025195679) (lf 1022424878693253158) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 990893083829141536) (lf 3326229) (lf 3326229))) (node (node (lf 120407194820755) (lf 1026922980225876026) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 135255434215622) (lf 1022439174357893188) (lf 135255434215622) (lf 135255434215622)) (node (lf 3260743) (lf 990899681972748336) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 125354929856612) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 125351037141036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13557612686) (lf 9371981942711529554020) (lf 13557612686) (lf 13557612686)) (node (lf 8389566565) (lf 140750105985038) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155085) (lf 139647037456438) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1144031961552699438) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348761) (lf 103364428587034) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902398014) (lf 120958896750614) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118207768879251) (lf 1144052852273938439) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 1026932871938015286) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587295) (lf 124809335144496) (lf 17114587295) (lf 17114587295)) (node (lf 3359011) (lf 87967910199328) (lf 3359011) (lf 3359011))) (node (node (lf 12684894357) (lf 126454441230420) (lf 12684894357) (lf 12684894357)) (node (lf 1026932878448541828) (lf 1026932871938080844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909355) (lf 17181728848) (lf 909355) (lf 909355)) (node (lf 3490135) (lf 891817192441036862) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 138547391594540) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 1144037459110920236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698569875) (lf 124809334849548) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 981896878013235276) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1008905279020384308) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002650) (lf 1022421579755667488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105569) (lf 6051252716781923729434) (lf 2105569) (lf 2105569))) (node (node (lf 3825475609) (lf 10603642926) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 1008926169741606966) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890961569) (lf 107764756799556) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408175) (lf 1153018272636338212) (lf 3408175) (lf 3408175))) (node (node (lf 88521357615247) (lf 1144037461258649696) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 5903624713299868942348) (lf 8389501029) (lf 8389501029)) (node (lf 3490145) (lf 120960776110168) (lf 3490145) (lf 3490145)))) (node (node (node (lf 598057) (lf 126450682675205) (lf 598057) (lf 598057)) (node (lf 12416524455) (lf 112155286749230) (lf 12416524455) (lf 12416524455)) (node (lf 52232775720983) (lf 1022407285298987028) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753999134936) (lf 1153018271562596372) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 11879587985) (lf 138546787287045) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1135006070466052148) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053766861) (lf 1022408385884373028) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326217) (lf 882790196339834906) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707979) (lf 1144013272002838580) (lf 50031738707979) (lf 50031738707979)) (node (lf 139650796044446) (lf 8265060181606887161914) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 17181728956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 846777896155938854) (lf 3522875) (lf 3522875))) (node (node (lf 122606218043535) (lf 981883680853491756) (lf 122606218043535) (lf 122606218043535)) (node (lf 6107537483) (lf 1135033558256894036) (lf 6107537483) (lf 6107537483)) (node (lf 2097388) (lf 999902480765272076) (lf 2097388) (lf 2097388)) (node (lf 3457387) (lf 8191327250706466537534) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 140752388325470) (lf 155659)) (node (lf 11208532131) (lf 1135009369000722476) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 9298185953719744233562) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 1153009475066789902) (lf 2007219) (lf 2007219))) (node (node (lf 1812045835) (lf 1144013269854748679) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 981896874993221678) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804653068439) (lf 1022424877619511318) (lf 135804653068439) (lf 135804653068439)) (node (lf 208915598835820) (lf 846766899965755414) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10182836929063844724740) (lf 1144039658604183652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655833) (lf 9372080995515052818484) (lf 3825655833) (lf 3825655833)) (node (lf 17114603743) (lf 124809335062566) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 120958896832544) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868939) (lf 112160789921868) (lf 120409073868939) (lf 120409073868939)) (node (lf 55531042021443) (lf 8412724206189379584058) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 124807857963078) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 96764003221552) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 139648581017726) (lf 1597603) (lf 1597603)) (node (lf 810740302977712260) (lf 1008923970718318636) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12396644407632368042000) (lf 16845865059) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852564533) (lf 78072305549326) (lf 7852564533) (lf 7852564533))) (node (node (lf 9887797105876965343236) (lf 963872580610506757) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 1144034160575987758) (lf 3691421747) (lf 3691421747)) (node (lf 12691760790363645214744) (lf 137999044706330) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310257855) (lf 8191237156723686408214) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7895918115861830975622) (lf 10603642924) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276715) (lf 117653516222518) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 124807187726392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 1153040262600785952) (lf 3195173) (lf 3195173))) (node (node (lf 14832607393) (lf 1008923974879150166) (lf 14832607393) (lf 14832607393)) (node (lf 12027664485213765386246) (lf 8043744298613848326220) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 109412288176133264657432618) (lf 1022439175700070488) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277145) (lf 999903583498125374) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 139647037456428) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 1144040757645852716) (lf 2751782949) (lf 2751782949)) (node (lf 64327403610181) (lf 1022408384407977998) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023655) (lf 846761402273316884) (lf 2023655) (lf 2023655))) (node (node (lf 5435957263) (lf 1026932871938015239) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 8043618184630142189620) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610379350219) (lf 124805307826208) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 846766900234190874) (lf 3227907) (lf 3227907))) (node (node (lf 10805780631) (lf 117658348077102) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 1144034160575987766) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 15235252304) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424565) (lf 1153022670682914852) (lf 3424565) (lf 3424565))) (node (node (lf 105014166282391) (lf 1144052854421438588) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047028807) (lf 1135024762163740756) (lf 7047028807) (lf 7047028807)) (node (lf 8389500973) (lf 5903633720499123699724) (lf 8389500973) (lf 8389500973)) (node (lf 3457381) (lf 122060556173406) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253511) (lf 139647037456430) (lf 1253511) (lf 1253511)) (node (lf 1400875) (lf 123151745204270) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 1130507970007253012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753998905528) (lf 999902481302142996) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 3422724115) (lf 1026938371845161046) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 8412679166894570913844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305037) (lf 1022424878559035428) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 140752253567002) (lf 3260685) (lf 3260685))) (node (node (lf 1270064576834265098) (lf 117658348077110) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228259873) (lf 963872580610719802) (lf 4228259873) (lf 4228259873)) (node (lf 130307497435301) (lf 1130512370872401982) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473729) (lf 1153025969352065062) (lf 3473729) (lf 3473729))) (node (node (lf 8191075032088930599054) (lf 1144013269854748716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13758980291) (lf 8412697199984778100822) (lf 13758980291) (lf 13758980291)) (node (lf 2097328) (lf 882782499758440460) (lf 2097328) (lf 2097328)) (node (lf 3391859) (lf 1153043563148984382) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 981896874993221676) (lf 12013854883) (lf 12013854883)) (node (lf 1062962225558880396) (lf 9372081016405773746266) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 1153012773601722382) (lf 2023603) (lf 2023603))) (node (node (lf 9597722763) (lf 119852807667717) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 117653516222510) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798002144061571222) (lf 1022435872735952918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 846767999477399574) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12147925139) (lf 1135033558861054054) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 981886979388424246) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1022418282294476848) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244315) (lf 855771895499833376) (lf 3244315) (lf 3244315))) (node (node (lf 12684894363) (lf 1026932875830526028) (lf 12684894363) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 8486529196882861523002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353596925313064) (lf 124807858159686) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3260753) (lf 855787295641944120) (lf 3260753) (lf 3260753)))) (node (node (node (lf 172037) (lf 98964972404780) (lf 172037) (lf 172037)) (node (lf 1026919682362613892) (lf 1008926169741606956) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1728595) (lf 1130491476795719692) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 1153040261392826382) (lf 2007221) (lf 2007221))) (node (node (lf 1171471) (lf 1135009369000722437) (lf 1171471) (lf 1171471)) (node (lf 3691405347) (lf 1144037459110920238) (lf 3691405347) (lf 3691405347)) (node (lf 14564384969) (lf 124804905369626) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443547838) (lf 972859988790345750) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1253401) (lf 117658348077100) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 138546787287094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457315872) (lf 124806918438968) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 1153043561135718432) (lf 3162407) (lf 3162407))) (node (node (lf 14832607373) (lf 1008926173902405722) (lf 14832607373) (lf 14832607373)) (node (lf 14430052551) (lf 9298122895628379537484) (lf 14430052551) (lf 14430052551)) (node (lf 1941675) (lf 124809469722718) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 120959433932868) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598023) (lf 9060139054) (lf 598023) (lf 598023)) (node (lf 3288670245) (lf 963869282075574318) (lf 3288670245) (lf 3288670245)) (node (lf 12544308436063486623764) (lf 124804099866638) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 720657309608706068) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 1144026463994478599) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 918833285667848244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 124809335013408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 846773497304055834) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 138549069316142) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148527) (lf 1144037459110920246) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 138003206340696) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 103365099716644) (lf 3408183) (lf 3408183))) (node (node (lf 122608365609119) (lf 117653515911212) (lf 122608365609119) (lf 122608365609119)) (node (lf 5973352521) (lf 1035947767908483156) (lf 5973352521) (lf 5973352521)) (node (lf 1941709) (lf 8191029985643268849676) (lf 1941709) (lf 1941709)) (node (lf 3178857) (lf 17181409384) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1253509) (lf 981883680853491717) (lf 1253509) (lf 1253509)) (node (lf 3959775243) (lf 139646432886830) (lf 3959775243) (lf 3959775243)) (node (lf 119311441748167) (lf 1022435872601735188) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 120956211822612) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 1035947767908483077) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 8412697181293080428596) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 124809335046180) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7969732118148251156512) (lf 3244303) (lf 3244303))) (node (node (lf 12550660251) (lf 126454441230390) (lf 12550660251) (lf 12550660251)) (node (lf 175926021586976) (lf 1135009369000935482) (lf 175926021586976) (lf 175926021586976)) (node (lf 1099004218327990436) (lf 1130522266477199422) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 882808892869345328) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140077751713934) (lf 117653515976748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1794251) (lf 9298167937122211463254) (lf 1794251) (lf 1794251)) (node (lf 958515) (lf 5682272792713718054926) (lf 958515) (lf 958515)) (node (lf 3252619) (lf 140752253911108) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 102265185689658) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1144026463994478636) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966939847) (lf 9298194964217533874272) (lf 14966939847) (lf 14966939847)) (node (lf 1859795) (lf 1153022669206519822) (lf 1859795) (lf 1859795))) (node (node (lf 10403045515) (lf 126452897726518) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 139646433132590) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 124804636934166) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 855787293360242710) (lf 2089087) (lf 2089087))) (node (node (lf 10256632912558071889926) (lf 1144040758115811430) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957843482) (lf 1135009369000722486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612319) (lf 138001327194160) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 1153025968949411872) (lf 3211553) (lf 3211553))) (node (node (lf 12684845197) (lf 117658348077140) (lf 12684845197) (lf 12684845197)) (node (lf 125907840344261) (lf 9371981919621785370682) (lf 125907840344261) (lf 125907840344261)) (node (lf 892971) (lf 16846127184) (lf 892971) (lf 892971)) (node (lf 3473749) (lf 120958627741752) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1220741) (lf 119855693643820) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 1144034160575987756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 1022424876948422668) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543))) (node (node (lf 1215997189164187654) (lf 1144016568994218042) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12148170899) (lf 1144052852273938478) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 1130504672277626912) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249067233) (lf 972859989864153110) (lf 17249067233) (lf 17249067233))) (node (node (lf 5972893719) (lf 126454441230380) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 1026938369496236086) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490649) (lf 124806918635576) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440941) (lf 846773497975144484) (lf 3440941) (lf 3440941))) (node (node (lf 990895282853200012) (lf 1144034162723766362) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15503777987) (lf 9371927886321861476428) (lf 15503777987) (lf 15503777987)) (node (lf 2056363) (lf 17181925596) (lf 2056363) (lf 2056363)) (node (lf 3244383) (lf 14765490256) (lf 3244383) (lf 3244383)))) (node (node (node (lf 335889) (lf 117656670355502) (lf 335889) (lf 335889)) (node (lf 7046832169) (lf 1035926877187244078) (lf 7046832169) (lf 7046832169)) (node (lf 52232775721043) (lf 140752723230734) (lf 52232775721043) (lf 52232775721043)) (node (lf 17248985305) (lf 6493992585651732906004) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805715087) (lf 123154362794068) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 9371864822732938641460) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224362949183415074970) (lf 124805308022816) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 103364428627994) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 963869286907691060) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866527) (lf 1144040757645852726) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 138003608993886) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 972867686445547556) (lf 3391803) (lf 3391803))) (node (node (lf 105014032031887) (lf 138546786975788) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 1035951066443415636) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 792710505600253964) (lf 8523735143) (lf 8523735143)) (node (lf 3309929) (lf 120959030394942) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384593) (lf 1026919677798285319) (lf 1384593) (lf 1384593)) (node (lf 24741897609229) (lf 981886979388424238) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 1022405086409916438) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 7231817313704694988822) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 1026943867054456839) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8412724202890844700724) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 103365233893414) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 792721500716531744) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 102265185271866) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 8486466146488078221370) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 120958896963632) (lf 3342661) (lf 3342661))) (node (node (lf 1297089471455625232) (lf 126450682740780) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1679437) (lf 9298194958719975735382) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 675618014800035854) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 118754235842640) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 999920078051590232) (lf 90119)) (node (lf 1008894837821472912) (lf 1008908577555300396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124497688531386436) (lf 9298167939321234718810) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 6493974567954688507918) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793767374980) (lf 1135006070465789959) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786292748) (lf 1144016568389681198) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 118211661586583) (lf 103364160151574) (lf 118211661586583) (lf 118211661586583)) (node (lf 208915598884980) (lf 720658409120333846) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1220629) (lf 1144037459715145824) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 9371972909123995729972) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 1022425978204897318) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 855787294031331360) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776331) (lf 1035930179480633402) (lf 102815008776331) (lf 102815008776331)) (node (lf 8338874188302428700867) (lf 8486484160886587736122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135255434215590) (lf 1130525565414785092) (lf 135255434215590) (lf 135255434215590)) (node (lf 3293511) (lf 1153029268558086192) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 126454441230341) (lf 1597579) (lf 1597579)) (node (lf 125905424130211) (lf 138546787287084) (lf 125905424130211) (lf 125905424130211)) (node (lf 14899822734) (lf 9372081021903331885156) (lf 14899822734) (lf 14899822734)) (node (lf 8389566549) (lf 1153025967741452302) (lf 8389566549) (lf 8389566549))) (node (node (lf 42332338626571) (lf 918836587625283642) (lf 42332338626571) (lf 42332338626571)) (node (lf 11215841098488869093392) (lf 1008926169741606958) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332425) (lf 124807187480602) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544365527102) (lf 999902481436360726) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118208171548823) (lf 1144052852877934716) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648939) (lf 1035940071326974006) (lf 103916399648939) (lf 103916399648939)) (node (lf 9371954918371161194654) (lf 124806381764656) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3424547) (lf 140748226428960) (lf 3424547) (lf 3424547))) (node (node (lf 14832378005) (lf 138549069316180) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878649892996) (lf 1035940071327039564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811083) (lf 17181925456) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 104466221760574) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 139646432804869) (lf 319495) (lf 319495)) (node (lf 126455112851590) (lf 1035953265466703916) (lf 126455112851590) (lf 126455112851590)) (node (lf 981902380672499858) (lf 1130525561656688652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 7969669061156398088212) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973581) (lf 1008918473160097799) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579221) (lf 1026919677798301748) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844702937114) (lf 1130507970812559392) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 7231844337501482516506) (lf 3162371) (lf 3162371))) (node (node (lf 5972959257) (lf 102265185058862) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 1026940568519524406) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 124807724630084) (lf 141302345474209) (lf 141302345474209)) (node (lf 3457327) (lf 846777896021721124) (lf 3457327) (lf 3457327))) (node (node (lf 105014166282395) (lf 1135032461027147876) (lf 105014166282395) (lf 105014166282395)) (node (lf 4899528773) (lf 9298194953222417596492) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 999917877149286488) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 126452763508782) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 5637586990) (lf 11879653541) (lf 11879653541)) (node (lf 48934106488855) (lf 1022408384810631188) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134904) (lf 990893083023835156) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1204243) (lf 138547525812308) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1144013269855010868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 1022418281489170468) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 84669375315994) (lf 3178765) (lf 3178765))) (node (node (lf 1270046982567772170) (lf 102265185058870) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17047216286) (lf 8486421110491804434490) (lf 17047216286) (lf 17047216286)) (node (lf 107598678076773038304280644) (lf 17181409403) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 855787294433984550) (lf 3350935) (lf 3350935))) (node (node (lf 122608365592727) (lf 1008905279020367916) (lf 122608365592727) (lf 122608365592727)) (node (lf 6107521091) (lf 1144040757645852756) (lf 6107521091) (lf 6107521091)) (node (lf 17181802672) (lf 140750105968652) (lf 17181802672) (lf 17181802672)) (node (lf 3285391) (lf 1153040264614051902) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 17181671528) (lf 548875)) (node (lf 11476967587) (lf 1144016568389681196) (lf 11476967587) (lf 11476967587)) (node (lf 130306960629901) (lf 9371972930014716657754) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056439) (lf 846766899428884494) (lf 2056439) (lf 2056439))) (node (node (lf 2885787659) (lf 1144013270459334708) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 1008918473160097838) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116066455) (lf 1022425977131155478) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224522429) (lf 738672807629848598) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182981044251920580612) (lf 1144039658134208519) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622761) (lf 918836583665713206) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 1022439172344627238) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 999902482107449376) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 963882481047224396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 8486511182484352008250) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282128667113555558440) (lf 1022435875957178438) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178833) (lf 8191327243009885143088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 139648581034110) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 1026938369496236076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513254010118275088) (lf 15235252347) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852433461) (lf 140747018469390) (lf 7852433461) (lf 7852433461))) (node (node (lf 13758472331) (lf 981886979388424197) (lf 13758472331) (lf 13758472331)) (node (lf 3959857203) (lf 1026943867054456878) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 1022435873004388378) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153061709118619870) (lf 882787997316579350) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 963853893275631750) (lf 102265185058860) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 119852807913526) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 138001327259704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 999920074293493792) (lf 3227941) (lf 3227941))) (node (node (lf 12684796045) (lf 1026938373388664918) (lf 12684796045) (lf 12684796045)) (node (lf 12027736542807803314182) (lf 8265105227498765598796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941731) (lf 1130525566756962392) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 104466221957182) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 98964972404782) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 1144052852273938476) (lf 3288670247) (lf 3288670247)) (node (lf 48933972254741) (lf 103363623280654) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 693635713455046676) (lf 2023639) (lf 2023639))) (node (node (lf 2214731789) (lf 1135019264605519877) (lf 2214731789) (lf 2214731789)) (node (lf 11363446580124630417428) (lf 8486340042399976734772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610379350171) (lf 137999447359520) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 738675006653104154) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 119857371365422) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 1026943867054456886) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909216) (lf 16845865040) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473717) (lf 855787294299766820) (lf 3473717) (lf 3473717))) (node (node (lf 122606352326807) (lf 98959536537644) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416069) (lf 1144031961552699476) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 846759202713157644) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 17181671612) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384583) (lf 98965106638900) (lf 1384583) (lf 1384583)) (node (lf 3154485291) (lf 125351036895278) (lf 3154485291) (lf 3154485291)) (node (lf 103366625961301253300994070) (lf 1022424877485293588) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753864687800) (lf 140750106034196) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1812127763) (lf 1135024762902249558) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 9298122882434240004148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980386013) (lf 1022425978070679588) (lf 16980386013) (lf 16980386013)) (node (lf 3326221) (lf 6125057710773940551712) (lf 3326221) (lf 3326221))) (node (node (lf 10404369013426299748362) (lf 119857371365430) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3825606689) (lf 981886979388637242) (lf 3825606689) (lf 3825606689)) (node (lf 1099008066820260036) (lf 124807321092158) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522881) (lf 140752253665318) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627843104918) (lf 102258474139692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14698520779) (lf 9298140915524447191126) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 140752253452300) (lf 974965) (lf 974965)) (node (lf 3424627) (lf 972885277557784644) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1008918473160097836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062970472097464460) (lf 8486529217773582450784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 846773496498749454) (lf 2056419) (lf 2056419))) (node (node (lf 10403029131) (lf 123154362794038) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 119852807913518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 124809334931478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 8191102048734865047574) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12147957909) (lf 1135033558256893959) (lf 12147957909) (lf 12147957909)) (node (lf 32439015923739) (lf 1008908577555300406) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245099679) (lf 103365904982064) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277083) (lf 7969849211738563002400) (lf 3277083) (lf 3277083))) (node (node (lf 14832378011) (lf 1035940075085283404) (lf 14832378011) (lf 14832378011)) (node (lf 97926681115941660810297348) (lf 9298185936127558189114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 124809065988176) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 140750106329144) (lf 3342673) (lf 3342673)))) (node (node (node (lf 303109) (lf 112155286667269) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 1026940568519524396) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1022408384273760268) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 140752253468686) (lf 16980549861) (lf 16980549861))) (node (node (lf 1215980696489771014) (lf 1135009369605242938) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3691405331) (lf 1135032458745249838) (lf 3691405331) (lf 3691405331)) (node (lf 14564384921) (lf 1022407286104293408) (lf 14564384921) (lf 14564384921)) (node (lf 17249067261) (lf 999881586957221910) (lf 17249067261) (lf 17249067261))) (node (node (lf 1677910037) (lf 119857371365420) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 139646433132598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025212121) (lf 138001057972280) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211559) (lf 6789149506826970382372) (lf 3211559) (lf 3211559))) (node (node (lf 846764701211852940) (lf 1026940572411920474) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15503794375) (lf 9371909871923351961676) (lf 15503794375) (lf 15503794375)) (node (lf 1859787) (lf 138003609256030) (lf 1859787) (lf 1859787)) (node (lf 3473755) (lf 140750643232836) (lf 3473755) (lf 3473755)))) (node (node (node (lf 139269) (lf 102263507337262) (lf 139269) (lf 139269)) (node (lf 3825541157) (lf 981883680853491758) (lf 3825541157) (lf 3825541157)) (node (lf 12544308434414017740820) (lf 1022435872199081998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001689) (lf 7969714097152671875092) (lf 17249001689) (lf 17249001689))) (node (node (lf 5436088337) (lf 1144026464598868044) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 7896125296833490157620) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675210) (lf 138003474546720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 855787293628678170) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 139648580960302) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 1035953265466703926) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 14765490275) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 140750106165284) (lf 3424567) (lf 3424567))) (node (node (lf 87421577519247) (lf 119852807602220) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047094345) (lf 1135026961187029076) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 6493974566855176880140) (lf 16980484325) (lf 16980484325)) (node (lf 3211625) (lf 990899682912272446) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1384581) (lf 981883683873701940) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 918836583665713198) (lf 12550758563) (lf 12550758563)) (node (lf 119311441748119) (lf 124809334915092) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 140752253517844) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 8486484157588052852788) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 124805576458276) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 990882088712699936) (lf 3260687) (lf 3260687))) (node (node (lf 14698143899) (lf 138549069316150) (lf 14698143899) (lf 14698143899)) (node (lf 175925618933792) (lf 1144016568389894202) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 138003474792510) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 891816092124102704) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 119852807667756) (lf 1318945) (lf 1318945)) (node (lf 1663115) (lf 9371954913417183887446) (lf 1663115) (lf 1663115)) (node (lf 974947) (lf 5903633721598635327502) (lf 974947) (lf 974947)) (node (lf 3449251) (lf 1153043563551637572) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 112160790339660) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 117653516222508) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729743) (lf 9371981940512506298464) (lf 13624729743) (lf 13624729743)) (node (lf 1859763) (lf 855787292823371790) (lf 1859763) (lf 1859763))) (node (node (lf 11476787339) (lf 138546787041285) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 981902372551442478) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1130491477735243802) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975227999) (lf 882808891124514838) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10256777027746147745798) (lf 1144040757645852679) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104749883086422042) (lf 1144016568389681206) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587351) (lf 1022421580829409328) (lf 17114587351) (lf 17114587351)) (node (lf 3244321) (lf 990899680899006496) (lf 3244321) (lf 3244321))) (node (node (lf 14832328845) (lf 119857371365460) (lf 14832328845) (lf 14832328845)) (node (lf 918844288368394372) (lf 9372080998813587701818) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 124809468690512) (lf 909411) (lf 909411)) (node (lf 3490133) (lf 120958627938360) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1351813) (lf 125353251864620) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 1026943867054456876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430134467) (lf 1022425976460066828) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 6051207677487115059220) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671497359) (lf 112155823800325) (lf 10671497359) (lf 10671497359)) (node (lf 12550824099) (lf 98961684086836) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 103364831240224) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 999920073622405142) (lf 2105597) (lf 2105597))) (node (node (lf 2214797333) (lf 138549069316140) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 1035945568885194806) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 104466221916222) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 7231916400593078714404) (lf 3457325) (lf 3457325))) (node (node (lf 990895282450497676) (lf 1026943870946803808) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 127008023044291) (lf 8486511192379956658252) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 138003608305758) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 122058407919696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598033) (lf 119852807602181) (lf 598033) (lf 598033)) (node (lf 7046897705) (lf 1135006070465789998) (lf 7046897705) (lf 7046897705)) (node (lf 48934106587159) (lf 140754333843470) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248985273) (lf 7231862348601457147924) (lf 17248985273) (lf 17248985273))) (node (node (lf 11879456911) (lf 125353251864660) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995733) (lf 981883680853753908) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956382669815962) (lf 137999447556128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 140750106083354) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161576596) (lf 981883685417205812) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819316894) (lf 1144052852273938486) (lf 12819316894) (lf 12819316894)) (node (lf 1859779) (lf 12617318499) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 120957285761060) (lf 3440955) (lf 3440955))) (node (node (lf 122606218076303) (lf 139646432821292) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270277) (lf 1135030259721961556) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 1153018271025725452) (lf 7449927727) (lf 7449927727)) (node (lf 3342697) (lf 999903577189777470) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1646737) (lf 1026919680147488820) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 1008908577555300398) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 1130491477466808342) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 693636812966674454) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 8486511179185817124916) (lf 65425170161703) (lf 65425170161703)) (node (lf 1576329145255452758) (lf 124807187578918) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3227925) (lf 7969786161343779700768) (lf 3227925) (lf 3227925))) (node (node (lf 14698111115) (lf 963872585442574394) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 9298122885732774887482) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 124807723745348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 999902483181191216) (lf 3162439) (lf 3162439))) (node (node (lf 10805829785) (lf 138546787041324) (lf 10805829785) (lf 10805829785)) (node (lf 44535388921925) (lf 9371981935014948159574) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7969669057857863204878) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 140751984590928) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 140752254074968) (lf 155655)) (node (lf 2617548835) (lf 1026922976333217836) (lf 2617548835) (lf 2617548835)) (node (lf 12249124496039062568972) (lf 9371954915616207143002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 720654011073822734) (lf 2007267) (lf 2007267))) (node (node (lf 1138699) (lf 1144013269854748677) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 112155823800366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804653068487) (lf 124807187447830) (lf 135804653068487) (lf 135804653068487)) (node (lf 208915598884972) (lf 7969714098252183502870) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 46732801122323) (lf 1135032458745249797) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772813353) (lf 9298194940028278063156) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202833862871) (lf 124805710479398) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211543) (lf 103364831084576) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820747) (lf 1135009371282964538) (lf 120407194820747) (lf 120407194820747)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 124807723941956) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342663) (lf 972874282441506864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 126454441500774) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 139646433132588) (lf 125906229436579) (lf 125906229436579)) (node (lf 14899789966) (lf 9372081023002843512934) (lf 14899789966) (lf 14899789966)) (node (lf 8389566517) (lf 1153029266276384782) (lf 8389566517) (lf 8389566517))) (node (node (lf 42334217707533) (lf 102263507550266) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879645328) (lf 1035947767908483118) (lf 11879645328) (lf 11879645328)) (node (lf 53332287332377) (lf 1022424877887946778) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457101795695841518534718) (lf 140750106050582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118208171532435) (lf 10603577388) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399648923) (lf 1135019264605519926) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 140749300326448) (lf 1843297) (lf 1843297)) (node (lf 3506467) (lf 990910676015448096) (lf 3506467) (lf 3506467))) (node (node (lf 12684894349) (lf 139648580960340) (lf 12684894349) (lf 12684894349)) (node (lf 1630279) (lf 1135019264605585484) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 124809335472216) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 972881985733853246) (lf 3211609) (lf 3211609)))) (node (node (node (lf 581639) (lf 139646903238700) (lf 581639) (lf 581639)) (node (lf 126455045701766) (lf 1135032458745249836) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933972369477) (lf 124803965845516) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 675621314945531924) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731791) (lf 1008918475777507404) (lf 2214731791) (lf 2214731791)) (node (lf 29140480991253) (lf 1135006070465806388) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 1022424878290599968) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3187075) (lf 720660609754202138) (lf 3187075) (lf 3187075))) (node (node (lf 5973155865) (lf 112160789856302) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 1035947767908483126) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441441) (lf 108864268427334) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309873) (lf 7305739405685070168100) (lf 3309873) (lf 3309873))) (node (node (lf 122606352326811) (lf 1144039660281905252) (lf 122606352326811) (lf 122606352326811)) (node (lf 5436416071) (lf 9372081008709192351820) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 7231790286609372577804) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 118759873118296) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1106053) (lf 138547391594542) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 117653515976750) (lf 12416524453) (lf 12416524453)) (node (lf 52232641372183) (lf 103364025933844) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153056760913395896) (lf 855787293226024980) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1543675923) (lf 139647037456468) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8043744285419708792884) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353243) (lf 103365099675684) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 990910675612794906) (lf 3195149) (lf 3195149))) (node (node (lf 1270064574753816586) (lf 112160789856310) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228325425) (lf 9298077849736501100602) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 17181925564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 103365233934374) (lf 3375425) (lf 3375425))) (node (node (lf 122608365592719) (lf 1026919677798285356) (lf 122608365592719) (lf 122608365592719)) (node (lf 6107521035) (lf 1144052852273938516) (lf 6107521035) (lf 6107521035)) (node (lf 1933488) (lf 990896381021896716) (lf 1933488) (lf 1933488)) (node (lf 3482023) (lf 999920076306759742) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 112155823800364) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097464516) (lf 9298194960918998990938) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 1153011674090078222) (lf 2023651) (lf 2023651))) (node (node (lf 5033271307) (lf 112159112134710) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994319) (lf 1135019264605519918) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061571270) (lf 124804636737558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104127525053) (lf 7969732112650693017622) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 83418980840614172431630340) (lf 1144039658738401380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 102260219002934) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 124805710676006) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162395) (lf 103364831281184) (lf 3162395) (lf 3162395))) (node (node (lf 10805797013) (lf 981896879556739148) (lf 10805797013) (lf 10805797013)) (node (lf 55531042086981) (lf 9298167921729048674362) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 124809335324742) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211601) (lf 972874283515314224) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 8925855788) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 1135024762163740716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1513262256791027728) (lf 124809066274904) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2072821) (lf 990910674807488526) (lf 2072821) (lf 2072821))) (node (node (lf 13758505101) (lf 981886982408585274) (lf 13758505101) (lf 13758505101)) (node (lf 3557187619) (lf 1035951066443415598) (lf 3557187619) (lf 3557187619)) (node (lf 12691792317210304249880) (lf 124809334964250) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153061709118619838) (lf 990900779739562006) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 963857191877664902) (lf 112160789856300) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911211163) (lf 123151745450038) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 1022421581366280248) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 140752253616160) (lf 3260709) (lf 3260709))) (node (node (lf 14832279693) (lf 1135024764445753430) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821732469624815622) (lf 8412679180088710447180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 124809066119256) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 140750240579646) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 98965106622510) (lf 1630343) (lf 1630343)) (node (lf 3825541159) (lf 98959670804526) (lf 3825541159) (lf 3825541159)) (node (lf 64327135043605) (lf 1022421578547707918) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 6789122476433113088020) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 1135019265344110668) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530148) (lf 9297996781644673400884) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733439179) (lf 1022435873407041568) (lf 121510733439179) (lf 121510733439179)) (node (lf 3416479) (lf 7969732114849716273178) (lf 3416479) (lf 3416479))) (node (node (lf 14563877015) (lf 123155906297902) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 1035951066443415606) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214430691488) (lf 118759873077336) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3506485) (lf 882808892064038948) (lf 3506485) (lf 3506485))) (node (node (lf 105014166282383) (lf 3624255532) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286981) (lf 1008926169741606996) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 675616915288408076) (lf 1941733) (lf 1941733)) (node (lf 3539301) (lf 122058408001630) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646727) (lf 98964972666932) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 126450682740782) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151126) (lf 124804502519828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 990896381558767636) (lf 1024123) (lf 1024123))) (node (node (lf 3422773267) (lf 1008926172358901850) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 9371909858729212428340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353229) (lf 124805576261668) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 6493992592248802672672) (lf 3162383) (lf 3162383))) (node (node (lf 10671579283) (lf 123155906297910) (lf 10671579283) (lf 10671579283)) (node (lf 175926021652528) (lf 1008908577555513402) (lf 175926021652528) (lf 175926021652528)) (node (lf 1099008066820260004) (lf 138001460625470) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 846777896827027504) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 112155286749228) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758980235) (lf 9371927891819419615318) (lf 13758980235) (lf 13758980235)) (node (lf 958563) (lf 5534689832924518449166) (lf 958563) (lf 958563)) (node (lf 3506547) (lf 107759119499332) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 119855827861509) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1026932871938015276) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 9298185957018279116896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 792711605111881742) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 125353251864630) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 123151745450030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061472918) (lf 1022439171270885398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 846773497035620374) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 810731505810817156) (lf 1135033558995271782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 1026922976333217846) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587355) (lf 124807187660848) (lf 17114587355) (lf 17114587355)) (node (lf 3293467) (lf 990896382364074016) (lf 3293467) (lf 3293467))) (node (node (lf 12684845205) (lf 1135019266887614540) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115943860034904068) (lf 9371972912422530613306) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893027) (lf 138003205521488) (lf 893027) (lf 893027)) (node (lf 3375445) (lf 990896383974686776) (lf 3375445) (lf 3375445)))) (node (node (node (lf 565253) (lf 112159112134700) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 1035947767908483116) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107603027) (lf 103363489062924) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 1153043559927758862) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961448974183116652550) (lf 1135009369000722439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550840499) (lf 1144039658134208558) (lf 12550840499) (lf 12550840499)) (node (lf 15101272265) (lf 1022408385615937568) (lf 15101272265) (lf 15101272265)) (node (lf 2105599) (lf 82470352060438) (lf 2105599) (lf 2105599))) (node (node (lf 2214797335) (lf 123155906297900) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 981902372551442486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490653) (lf 124809335210040) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227943) (lf 747687703466000420) (lf 3227943) (lf 3227943))) (node (node (lf 990879889287708812) (lf 1035947771666677850) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127008023060679) (lf 8486484170782192386124) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 15235514472) (lf 1859755) (lf 1859755)) (node (lf 3490139) (lf 140750777450566) (lf 3490139) (lf 3490139)))) (node (node (node (lf 204805) (lf 112159112134702) (lf 204805) (lf 204805)) (node (lf 7046766629) (lf 1008905279020367918) (lf 7046766629) (lf 7046766629)) (node (lf 12544308436063486509076) (lf 124809334865934) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249001657) (lf 990879888884105236) (lf 17249001657) (lf 17249001657))) (node (node (lf 5436219409) (lf 117656804573268) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 8412634130898297126964) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 1022439171941974048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 882808891392950298) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 918833290633904180) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 1135032458745249846) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 15235514556) (lf 811043) (lf 811043)) (node (lf 3473719) (lf 120957285564452) (lf 3473719) (lf 3473719))) (node (node (lf 105014032031895) (lf 123151745138732) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047159881) (lf 1144034160575987796) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 720652911562194956) (lf 15906676941) (lf 15906676941)) (node (lf 3228009) (lf 990900782423916606) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1646725) (lf 1008905281637974068) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 102260219002926) (lf 12550758539) (lf 12550758539)) (node (lf 122610110881991) (lf 1130525562193559572) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 6051225692985136201750) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 1135026961925505114) (lf 14161191059) (lf 14161191059)) (node (lf 65425170178103) (lf 9298140896832749518900) (lf 65425170178103) (lf 65425170178103)) (node (lf 69825498701915) (lf 1022413883576811558) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 738678306798600224) (lf 3326223) (lf 3326223))) (node (node (lf 12550627475) (lf 139648580960310) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8043744288718243676218) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 124807321288766) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 103365904826416) (lf 3260741) (lf 3260741))) (node (node (lf 6509830169) (lf 123151745204268) (lf 6509830169) (lf 6509830169)) (node (lf 14698504387) (lf 9298185951520720978006) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 6124994650483552600078) (lf 974931) (lf 974931)) (node (lf 3187075) (lf 990910678565584966) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 119857371734106) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 119852807913516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966907023) (lf 9372081019704308629600) (lf 14966907023) (lf 14966907023)) (node (lf 1728691) (lf 103363623125006) (lf 1728691) (lf 1728691))) (node (node (lf 13624270987) (lf 138547391594550) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 1008923970718318638) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603593) (lf 1022407285701640218) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902529118) (lf 103364159995926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559987) (lf 112155823800374) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967038111) (lf 1022424879364341808) (lf 14967038111) (lf 14967038111)) (node (lf 3277089) (lf 1153029267484344352) (lf 3277089) (lf 3277089))) (node (node (lf 14832607387) (lf 123155906297940) (lf 14832607387) (lf 14832607387)) (node (lf 8412634141899923931268) (lf 963882476215369804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007727) (lf 138003608223824) (lf 1007727) (lf 1007727)) (node (lf 3408215) (lf 140752253812792) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1613957) (lf 125353386082348) (lf 1613957) (lf 1613957)) (node (lf 92370185240710) (lf 1035951066443415596) (lf 92370185240710) (lf 92370185240710)) (node (lf 14430134419) (lf 124803965648908) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 6789077440436839301140) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671480971) (lf 112159112200268) (lf 10671480971) (lf 10671480971)) (node (lf 12550824083) (lf 963869282075590708) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 124807187529760) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249050849) (lf 140752253534230) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825410069) (lf 139648580960300) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 1135024762163740726) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490593) (lf 124807321976894) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522861) (lf 792723699739787300) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853150860) (lf 1035951070201561184) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15503909063) (lf 9298167931624653324364) (lf 15503909063) (lf 15503909063)) (node (lf 1126029664382959786) (lf 140754334498910) (lf 1126029664382959786) (lf 1126029664382959786)) (node (lf 3375457) (lf 12617318480) (lf 3375457) (lf 3375457)))) (node (node (node (lf 335897) (lf 125353251864622) (lf 335897) (lf 335897)) (node (lf 11342766245) (lf 1144013269854748718) (lf 11342766245) (lf 11342766245)) (node (lf 52232775721031) (lf 1022405086275698708) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443449529) (lf 990882087907393556) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805715085) (lf 125351037140999) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 1008905279020630068) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709890977997) (lf 140752723378208) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260681) (lf 990896381961420826) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1008905283181477940) (lf 1269787) (lf 1269787)) (node (lf 17047216314) (lf 918836584202731578) (lf 17047216314) (lf 17047216314)) (node (lf 1859747) (lf 15235252328) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 140752253648932) (lf 3473723) (lf 3473723))) (node (node (lf 122608365592731) (lf 918833285130780716) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663051) (lf 1144037459110920276) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 855787292689154060) (lf 8523735087) (lf 8523735087)) (node (lf 3359083) (lf 140750239694910) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384601) (lf 1035926877187244037) (lf 1384601) (lf 1384601)) (node (lf 59926403915789) (lf 1026922976333217838) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415255) (lf 1022407285433204758) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 6051252714582900473878) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1135030260460388448) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 9298167918430513791028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123710025195735) (lf 1022421580158320678) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 8191147090228696973344) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 981886983952089146) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 9371909862027747311674) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1022435875822960708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211591) (lf 103365905023024) (lf 3211591) (lf 3211591))) (node (node (lf 10805829777) (lf 139646432886828) (lf 10805829777) (lf 10805829777)) (node (lf 44535388921869) (lf 9372081014206750490710) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 8191029986742780477454) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 122060555403344) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 1153043564893814872) (lf 548871)) (node (lf 87650737709102135901454371) (lf 1035930175722176556) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 121509793849485) (lf 8486529214475047567450) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 720654012684435470) (lf 2007251) (lf 2007251))) (node (node (lf 1006739467) (lf 1144013270325116980) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 963882476215304238) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609976533143) (lf 138001326981142) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065756268) (lf 720658410730946582) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46732801155093) (lf 1135032459349426276) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 9371981916323250487348) (lf 3825655849) (lf 3825655849)) (node (lf 123710025162911) (lf 1022435873809694758) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 972880884343177248) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 1144016570537721914) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412128323) (lf 9371927876426256826426) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108012517094375590) (lf 140752723673156) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457357) (lf 999895880608383024) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 138549069406332) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 981902372551442476) (lf 125906229469349) (lf 125906229469349)) (node (lf 122059348295822) (lf 124805710831654) (lf 122059348295822) (lf 122059348295822)) (node (lf 7852564565) (lf 1153030365788028942) (lf 7852564565) (lf 7852564565))) (node (node (lf 9887652990688889487364) (lf 102263641767994) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1135026961187029038) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 124804905173018) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358756543) (lf 990896381692985366) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 711652314142883974) (lf 98966650126380) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399583387) (lf 1144026463994478646) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018385) (lf 103366441852984) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 972865487422292000) (lf 3178789) (lf 3178789))) (node (node (lf 14832377997) (lf 981902377114878038) (lf 14832377997) (lf 14832377997)) (node (lf 56630687899719) (lf 1144026463994544204) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 138003475005528) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 120959031279678) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1171591) (lf 139646432804871) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 1144039658134208556) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 1022405085873045518) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 6051225691885624573972) (lf 2089207) (lf 2089207))) (node (node (lf 3288473615) (lf 1026932874152804428) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1144013269854765108) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 1022425977802244128) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195139) (lf 6493992588950267789338) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 10603888686) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 1135026961187029046) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942040) (lf 12617277520) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375413) (lf 990893084097576996) (lf 3375413) (lf 3375413))) (node (node (lf 88521357582479) (lf 1135033560538775654) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973286983) (lf 1008923970718318676) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 666609716033650700) (lf 8389501005) (lf 8389501005)) (node (lf 3424613) (lf 140751985410136) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187975) (lf 139646903238702) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 119852807667758) (lf 12416589993) (lf 12416589993)) (node (lf 65426780905495) (lf 124807187431444) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 972880883537870868) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1812111379) (lf 981902372551442437) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 8265105214304626065460) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218701) (lf 124807187562532) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244301) (lf 972862188887408666) (lf 3244301) (lf 3244301))) (node (node (lf 1270064576834265106) (lf 10603888694) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228325409) (lf 9371864826031473524794) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 1022424880303865918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 140750106181670) (lf 3408193) (lf 3408193))) (node (node (lf 7010483411371519295630) (lf 1135006070465789996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1679563) (lf 8265123247394833252438) (lf 1679563) (lf 1679563)) (node (lf 17181802672) (lf 990899679556829196) (lf 17181802672) (lf 17181802672)) (node (lf 3359091) (lf 140752253861950) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 963882476215304236) (lf 11476983971) (lf 11476983971)) (node (lf 990904631520952460) (lf 9371981937213971415130) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 846767998940528654) (lf 2023635) (lf 2023635))) (node (node (lf 1812062219) (lf 8926167094) (lf 1812062219) (lf 1812062219)) (node (lf 61026184060943) (lf 1144026463994478638) (lf 61026184060943) (lf 61026184060943)) (node (lf 8191327264458147414166) (lf 137998776270870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131228) (lf 8191093041535610290198) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981059645284720644) (lf 1135033558256893957) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716906541208) (lf 963872580610506806) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070935) (lf 140752723427366) (lf 14967070935) (lf 14967070935)) (node (lf 3195163) (lf 140750106132512) (lf 3195163) (lf 3195163))) (node (node (lf 10805797005) (lf 1008918477321011276) (lf 10805797005) (lf 10805797005)) (node (lf 97926090784102505085681668) (lf 9371954898024021098554) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353597059530792) (lf 1022439174492110918) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3244369) (lf 140749300367408) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106501) (lf 9060073516) (lf 106501) (lf 106501)) (node (lf 1026919682161262724) (lf 1144031961552699436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396644407632368042000) (lf 1022405085738827788) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 972855591817641998) (lf 2007269) (lf 2007269))) (node (node (lf 918813498284261508) (lf 1026922978548154426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1135030259721961518) (lf 3959873587) (lf 3959873587)) (node (lf 15101272279) (lf 1130525562596212762) (lf 15101272279) (lf 15101272279)) (node (lf 9445881521099733975230) (lf 8191246163922941165590) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963857191810515078) (lf 10603888684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227824150620029098) (lf 125351037141046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 1022424879901212728) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 999887085186564128) (lf 3309861) (lf 3309861))) (node (node (lf 14832607381) (lf 1144031963700510806) (lf 14832607381) (lf 14832607381)) (node (lf 12027736550504451858438) (lf 8486466156383682871372) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941707) (lf 140752723837016) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 107764756643908) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204807) (lf 8925921326) (lf 204807) (lf 204807)) (node (lf 7046766631) (lf 98961684070446) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623812) (lf 1022424877082640398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 846764700808249364) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957261) (lf 1144026463994478597) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530132) (lf 9371783757939645825076) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439131) (lf 1130522264463933472) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 7969741122048971030554) (lf 3482023) (lf 3482023))) (node (node (lf 10805780629) (lf 125354929586222) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 1135030259721961526) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 124809066807384) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 103365099520036) (lf 3522869) (lf 3522869))) (node (node (lf 122606352326799) (lf 102258474074156) (lf 122606352326799) (lf 122606352326799)) (node (lf 7047028805) (lf 1026940568519524436) (lf 7047028805) (lf 7047028805)) (node (lf 2072813) (lf 7969669056758351577100) (lf 2072813) (lf 2072813)) (node (lf 3457383) (lf 140752388063326) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187973) (lf 963869282075574277) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 138546787041326) (lf 3959808043) (lf 3959808043)) (node (lf 122610110882003) (lf 137998642053140) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 990899680093700116) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 1026940570734198874) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8265123228703135580212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520908) (lf 1022435873675477028) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211535) (lf 846766900636844064) (lf 3211535) (lf 3211535))) (node (node (lf 10671579275) (lf 125354929586230) (lf 10671579275) (lf 10671579275)) (node (lf 175926021652512) (lf 1035930175722389562) (lf 175926021652512) (lf 175926021652512)) (node (lf 1062975421309026468) (lf 1022435875420307518) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178821) (lf 855787295105073200) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843072142) (lf 5637586988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 8412724221582542372950) (lf 1663171) (lf 1663171)) (node (lf 958547) (lf 1153002877996924942) (lf 958547) (lf 958547)) (node (lf 3539315) (lf 972885278631592004) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 10604306476) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 1135019264605519916) (lf 24741763391523) (lf 24741763391523)) (node (lf 1062970472097415308) (lf 9371972933313251541088) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056371) (lf 1153018271159943182) (lf 2056371) (lf 2056371))) (node (node (lf 13624254603) (lf 126452763508790) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 138546787287086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 1130525562327777302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 846777895082197014) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 1144040757645852677) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1035930175722176566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070879) (lf 103365905178672) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 8191210140623480274976) (lf 3178785) (lf 3178785))) (node (node (lf 14832328853) (lf 1144026466142371916) (lf 14832328853) (lf 14832328853)) (node (lf 125907840311491) (lf 9298194943326812946490) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 15235514448) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 990899682509619256) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155205) (lf 8926167084) (lf 1155205) (lf 1155205)) (node (lf 56628540203047) (lf 1135026961187029036) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107619411) (lf 124807187365900) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 140747018665998) (lf 16443547829) (lf 16443547829))) (node (node (lf 1215997189231337478) (lf 1144016568860000314) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12148170915) (lf 1135033558256893998) (lf 12148170915) (lf 12148170915)) (node (lf 15101272217) (lf 1022418281220735008) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 990910675344359446) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825410071) (lf 125354929586220) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 1008923970718318646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212065) (lf 1130525564609478712) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375405) (lf 6789194542823244169252) (lf 3375405) (lf 3375405))) (node (node (lf 990895282853200020) (lf 1135026963469008986) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14430036163) (lf 9298140910026889052236) (lf 14430036163) (lf 14430036163)) (node (lf 2056395) (lf 17181728988) (lf 2056395) (lf 2056395)) (node (lf 3539291) (lf 118759872987216) (lf 3539291) (lf 3539291)))) (node (node (node (lf 204817) (lf 8926167086) (lf 204817) (lf 204817)) (node (lf 3825606697) (lf 1026919677798285358) (lf 3825606697) (lf 3825606697)) (node (lf 1761367) (lf 124804100063246) (lf 1761367) (lf 1761367)) (node (lf 16577667257) (lf 1153009475469443092) (lf 16577667257) (lf 16577667257))) (node (node (lf 9731956877) (lf 119852807913477) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 9298077846437966217268) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 1130525562998865952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 103364428431386) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 98966650388532) (lf 14563942553) (lf 14563942553)) (node (lf 69823216672815) (lf 1144039658134208566) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 122058407960670) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 90166933454884) (lf 3359035) (lf 3359035))) (node (node (lf 122606218076311) (lf 125351036829740) (lf 122606218076311) (lf 122606218076311)) (node (lf 13490512069) (lf 1026943867054456916) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 846773496364531724) (lf 16980484301) (lf 16980484301)) (node (lf 3260777) (lf 972881979022901310) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1253521) (lf 1026919680013271092) (lf 1253521) (lf 1253521)) (node (lf 102266058326154) (lf 963872580610506798) (lf 102266058326154) (lf 102266058326154)) (node (lf 135804653084887) (lf 124804502716436) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 846761402407534614) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 9371927873127721943092) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 1022418281623388198) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 846773497706709024) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 918836589168787514) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 8265105217603160948794) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127207) (lf 138001460822078) (lf 65427989127207) (lf 65427989127207)) (node (lf 3293509) (lf 972880885416919088) (lf 3293509) (lf 3293509))) (node (node (lf 6509830161) (lf 125351036895276) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 9371972927815693402198) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 7231799294908138962958) (lf 974899) (lf 974899)) (node (lf 3219847) (lf 120960775290960) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 123155906617440) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 123151745450028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14899822790) (lf 9298194966416557129828) (lf 14899822790) (lf 14899822790)) (node (lf 9224480056518695862450) (lf 120958896685070) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7453250302387237781643) (lf 139646903238710) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 1135024762163740718) (lf 3288719377) (lf 3288719377)) (node (lf 53332287348809) (lf 1022408385213284378) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529086) (lf 972880883672088598) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777044238889312262) (lf 1144052852273938437) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105016045559979) (lf 963882476215304246) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699579551) (lf 124806381568048) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326241) (lf 120957017128992) (lf 3326241) (lf 3326241))) (node (node (lf 10805747853) (lf 125354929586260) (lf 10805747853) (lf 10805747853)) (node (lf 1026930679425286276) (lf 1008918473160163404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909387) (lf 15234564176) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 882809993186279486) (lf 3424599) (lf 3424599)))) (node (node (node (lf 122887) (lf 126450682658821) (lf 122887) (lf 122887)) (node (lf 1035920284480454790) (lf 1135030259721961516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698569923) (lf 137998105182220) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 846759203250028564) (lf 8523800631) (lf 8523800631))) (node (node (lf 711647915559436422) (lf 963882479503720524) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 837768498751226002) (lf 981883680853508148) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696389844703002698) (lf 138001327063072) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249050849) (lf 999881587628425238) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972893717) (lf 98966650126382) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 1144031961552699446) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 138001461510206) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359023) (lf 7969786163542802956324) (lf 3359023) (lf 3359023))) (node (node (lf 88521357615255) (lf 1135030262003892320) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466154191170060422) (lf 9371954907919625748556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 17181728872) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 17181409360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598041) (lf 125353386082350) (lf 598041) (lf 598041)) (node (lf 11879653543) (lf 102258474139694) (lf 11879653543) (lf 11879653543)) (node (lf 65427317923927) (lf 1130491477332590612) (lf 65427317923927) (lf 65427317923927)) (node (lf 17248755897) (lf 846773496901402644) (lf 17248755897) (lf 17248755897))) (node (node (lf 11879456909) (lf 126450682986501) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 1026919677798547508) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 140754333990944) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 882790194729222170) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 1135006072748081204) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650796044446) (lf 7896125300132025040954) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 17181409379) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 846773498109362214) (lf 3506491) (lf 3506491))) (node (node (lf 105014031999119) (lf 963869282075574316) (lf 105014031999119) (lf 105014031999119)) (node (lf 5167996995) (lf 1144039658134208596) (lf 5167996995) (lf 5167996995)) (node (lf 17248919729) (lf 103363488907276) (lf 17248919729) (lf 17248919729)) (node (lf 3391851) (lf 990910678028714046) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646745) (lf 1035926879402246196) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786292772) (lf 1035930175722176558) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122609976631495) (lf 1022408384944848918) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 6789122477532624715798) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161240211) (lf 1144037459110920197) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9371954894725486215220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321435) (lf 1130507971215212582) (lf 15101321435) (lf 15101321435)) (node (lf 3293461) (lf 846777895753285664) (lf 3293461) (lf 3293461))) (node (node (lf 102815008776339) (lf 1008908581716361274) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 8265123232001670463546) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 124809335308356) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 140750106263600) (lf 3227975) (lf 3227975))) (node (node (lf 15100813471) (lf 918836583665713196) (lf 15100813471) (lf 15100813471)) (node (lf 42336231399437) (lf 8412724223781565628506) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 1153003977508569102) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 17181671504) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p29030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdba8a9c70d02c545461a690a8912f225444b914f8b8242a28a6c52106b5452e13790d08d0719b4341502b84de40aa8a4c6490b05451e2e490a8a1ab10dc27c84c0a1071a0484190d4a287450c7d55145869e0d2442951438ac23e7a8a0c4f90d391a1e3438756a27f2014369836ca21f112c887513d88e2187a89bc21b226d44ee40990a6a2730ad419c82eea26f17142a7862905520c0c2b29135859a1f263e487e50e9544ce13690d0a2631f1c3f98738a2470a74891512f85520c0c17e512d853a2102895d0810eb9416682c85fea253140c2a5473f90121cfa893c2491a19442e8858062a24b01bc03982a50bc5448e1358292a243155c317856aa23f01bc03982a4a23b1f943e446c5807e1b1236dc7f10db6018a38fc79303f21d8c38f511b885a43be8778062a23318842e0854f05da08542b28681222f1f1c3f987fea22b052c04141ef88ea11ec0f75103a20612aa889c7a30e071fd438150f9896e020a3fec15521f11fa63fe87e90bfd1b7636e8062a20307e48808706a21f443c08591118f4a1be63fb86f8a21f0f34256510d80c6029c885d0fd0db14426072811aa0e7053409346e5a0e61b9287fc34921fd1d4e3f98752a20f18a43f5c7f30fd617fa3d3c7f10f4d441638b86ed8fea1bb2881c7a722031fc438d4b1986920d3458c50ff868e2ae287ec7f70dc943ee0ab90f981c2020a5f4c4f517d143de1c2844e8dbb1b7408587e30df943d6031842f21df43bc36d50f387a2050c29684ad085e43c63d390ef8fe21e3a876c26705491cae3f8872aa1d724244868082a1d319dc33d8360a1cf405c1b650e58a16152a871c15901051ed631e84f9086e13043da87c30ebe204418c85a10d49438613683188cff407431185970cfd437e3b0876d0f6d437607082028fc31f84356479f8fe61e7a86dc76d0ec11f3e3f287cea1b305cc0f550898ce60d4c84450d7853a0a521dec3bd0b01435640387570d3f19bc34f85f70629434e82887f8a1a319cc1a29088a19f10dc27984bea19b1ff43df50cb8c76176434e50c98b66186426c50c7853a0dc2862c3e70819430e33d900f066a404415d82bd21351c363fa870ca1831c7483dd07b00c5403e33d85bb04e609d480746d58daa1cda85fc5d10bc11f86308832e8b531f842d450bd8c9e1aaa85dc66d0c7a1a8284cc67b0c3a0aec15e909909b51b3636687faa11f19c41f085c7211d1eb640487ac8d4719bc35141898cf609d40c48334a08719ec82150b98cda172414e868506e21f063fd87fd0ecd1ebe31f86a0898719b4403880b0daa1b343fc87af09851b4636887c08987130c26085970bde19fa85bc0f7025d42d624d846ca1471724851869ca16719ec1ac86b0a163420c39f50af81760a9224ac2bd0c3d123e24a860f091d42b62ee866f0c7e0d5c34f50ab87e60fbc01550a98cde19fc84590a78cde18ec2ec869e8afb15442be45878ab20ef43288586a14b171c344c6230d11428e8458684a14309742b647df8b520a4c3ef87fd0e811f762d487f910121f7211fc5590aba08fa84fc6d10f69424633d9090a13b1ff43d7509b87ee42661fa802a87db0fb41f4802aa09f1a7482787aea12f156c2ae802aa12b10e428984da8f0f1f943c3509382fe060c01546c58d8a1bb40595091867a1a5a847c80b0d9a1ebc40386d50ff219fc2f784bea11b19bc34f508ba106201a367c66f04d60d3c36747438d4a41fc14946cf8d4a203c3678743053a0a4a844c2af0629421e21984688d3b19bc34e50858f5a420e40487f8a1031f943a1507f8e861f94407507d81de045211ec04b047941ee3f186dca0f300ec12e8209045941de025825f047941d637c90738fee1c620b4c43909a9059e0b4800902cd03d607a80f30c3d11de15a832e88df11bc23b861ea0e30824115506f8c620baa20cc41920de0efc1bc840ca0df0f5c206506d87ce16f2775c24f04aa3baa835c25904aa3bb2242c3eb0b7911fe242847f0c3d41a618790678c620bba832c19f034a0bba394c7f70e51418612e9060a0c70554101506180960824120505f8096097c121477b8fea1dea343c6d50ff21a1a82ec6750ba618cc348505ba0b61a1c3fc86d50eae1f9c18a85a50bfd416e2ca85990bfe0c5482cc7eb0fe61d6a82bc07709714156219849b08d1414e0c08185005541464048756a09f1b34405500da01a136a826cf9f1bba10047d150298a9e18a42e29028a0970c0c1b75049856a0bba22ac54f0b860e3422a82c70acd411e3d68435071a1b543ca844ea08b155c2b5504386620ccc30485b10d2d410638387f10de140fe10a829b04fd408e33c90228ed7204c1b886d38da61daa81ec3db0cc140ee80a87bca0731a142cc8314a06f0e5c01550358cf210e428783f109a540ce33c84390a1e0fc426d502d8c4a172434050278cde40ca3acc66f205a1b543fc90270eb21b3440590338d421a8c2f585930d01409e18b85f1204d40c6405902f8ffa1d62816c66f0eae201c18b85f70d4140ae1558314a053086c2b350278632166434050258cde1eb43d786d50d9a1fe4405867f0b261a72811c3f10872136a810c66f0bba09ac34f901f8b52202c3fe87dea03b19c421a84bea0370de41eb862f073d406614e85dd069e0db434f90178eca40564048806a0271724342501189b2187419a500f89b2403621f84410055) (ReplayFast.packedGroup 6 0x165c2cf91e18d02422c34e51df8c561faa8eac6230cfe409425f880b23a947763b6878ea3b71efc3de86cd202a476634085930d39475e80a84bf23ab167c34e51d3a1161a028e8c20d0451473e3cd8802a34f1a0418bd0d3062d1e863d0872289cf139c8d351cd89d61a3a8e5c151061d472684e84be8a8f13ac2a351c7871e1d8c03151c58ba618cc34751c3813a10821ccc5d5073241128e0d09f0e4546fe1c690d4a37b026405f51bb81ee46e60a58126a32318b48c851b786720cd28dac267061d428e2e190a2a1ab435480951b39016427480951b18b921a0233fd09d0d9a19fa8d7c38d093610cc313844ea35b1b1c37751ab8e061b2a8d4c4eb0d25469e2eb868ea34b16bc34751a387c21f5a8d0c563233f113c8cec79b0f95466e272868ea333171c34044e18bae1384347510987e244228cbc5c7231e46568428680a32713b42eb8694a323175c276868ea31f10dc8b1c3e1097d458626e84d2a2331424355510989be134a879c263046143863168662a1ab113c3cb87b0a19f171c85450a3871a158a82dc6470d5540e63cf8468a0570de41df5019a13e12fa809c3e1203940463149160a01b19b488c47438cde1d0a404c66d21451ff6336905a8fef19b481c44558c52115204ec04701391ed633987b48cff19b433f47f58cf240323f9c66f203115ae2ab856a8fe3034c87947e18cee1f82367c5dd0d9d106602684188fdf19ec80847ed8c1e458a3f3c67320551f9602091088fc7099c3fe47db8cde43523ecc67321c11f5e33890ce8fab19b480947c782960c3a3d7c66f0f5d0c6633983188ac7153c2b141098062042210fc033043d08860198220843b00cc10e4391806a0e421c7c035071d0e4e01a8392814f00bc05340a9805e02a208ec0410239046e020811a823f010408f411980820462086c031021902d601f80b4816700fc05940b9807e02e205bc03f016d08e60218238821f00c40874395806a0e5211dc0430475042e018810a875701141d543ad808a0eb21d4c04507510ebe02283ae8d4319bc350472190121c8236fc8090dbd00463f180108eeb1f8c3ba472d8fc61cb2374c7e30dd11f0e3f187d68de71f8c37947918fc61e423c0c7e30f011b263f886c88eff1fc43ea47738fe21dca39ac7f10e691c1e3f887068df71fc437d476d8fe21dfa3a7c76d0e9d1cf63b6873c8f431f0c3d0479b8f861e6a3c4c7c30f1116a63f285a88dc31fcc37047498fe61d223cbc7f30f2d1de63f987c68ec71d8c3bc47bb8ec61f6a3d5c7630f551e4e3b187928f0b1d8c3c247718f761f623a2c7bb0e891cbe3dd872e8d8f1fdc36347318fee1dc2387c7f70e1d1b0e3fa86c28e4b1fd439845ff8fde17fa391c7ed0bfd1c863f385fe840f1c9410346e18e46081a36fc721040d018e37080628db31b7c03146d78db2018a365c6d700c5004636580108d931b2400846c78d8e004218ac67306290c5e3398316863719cc18d46858cda1a12352c66f0d4912fe33884be898319c426044c58ce213122b2c54f0ac9159e2a78566a0e70124839515d8cee45728c6c5d10bcd42f633b90bca317097411e50a18aae428283ec03920f942de02490b6a12b19e484a41698cf205a223bc67b08ed41c612e90708483012c1204245809609121dfc04d077d1abe33b86ae8d5b19dc35646ab8cee1aaa358c6770d61090e0258242845700ec11544d78cf2135a26ac67909a90cde33d833689b719e426d44d38cf2134a26cc67909b11a4e33a86928427157410943838ab60e0a094c049025104ae024812a825f0124097412d809204b205fc047017d02be01b80ae822b00e408a41278092049a2b6c5570ad915c62ab85708b0b15642c245838ab2160a2c0c5590b0108a601d8228846300ec118422d807608b2117c03b045d0e7601e839c873700f41cd43a1807a0e821cfc03d073d0e8e01e83a2865f19ec19743318cf60cc2199c67b06650cd633d8334a05b19b4816456f8aae15ba2b9c5570ae51a5e33a86968d2b19d434a46918cea1a42347c6750d1d40f6336903ca2cf00ec8b351218b9a4482864c679219108fe025823ea03700f480d46c38d8600428c4c53b0971027605f809b013a16f28c3c06302121be436c5185877e156c1bf861ea307187c080917aa30316d413a82730c3e45fe21d843d005545f67878fbf0a5a3f1a8bdc5b522f5443e09f8035221d45ee2d9809f212d45e67af8f6d05ee3a5289bcf0f1f260dac7bf4f45837a06dc04980ae9e670c0c89b821b1e8a15e479951778c0a183433051758c5e155c2b6866304ca45b28b9c62f0cc145c62e2821b04fd40f6338866f18210ef63258559077915ae317903d0ad519ae2ee85d9156d19a633486010cd545be1f980bd013d43e625a90f8a2db1984331916b82b20c3a8b4c3e70845459e035801d045944ee136835321121d863b0876d22751a1e33686868af715442ed86430af54596310826f21070d5484150cd86020b323fdd0cd0ff515ee11b857aa10717743abc66d21051b5636a8756a2c7181c2398664900f202440390a6a2c31d1c16683010cc5457e31085c10d0319b434051498ab245228aec6470d59456e3a5873b8fca1cea8acc34d228d455e7a98e6b058e3e4a8aacc6719ce0b1c6944897867200e401d86312091225644a8621112d453e310914ea02f191482d436fa02e)) (q (ReplayFast.packedGroup 6 0x1042993c6550cb6187a861c17d09c6430a992c0d923794c8e024804703e14c860c3909926354c7e98c8334a63b0fac26e84d6a637061c98c8336a133187484c53198b7609cc13a87f4a5eb0e3497a531787d6134a98ac26504614c4e3798712a403173c19d9200a62318f421b9024a61f086c902530d8c3a131c268900f066d4c2e15486450e414c26012823ca133136c1fb9098a60f10e424651418c7a4502982c4d121854c0e86d8813211905a627e8168a603061c94d52ff869a423297ec2630549458627e9160a5f742342d08314a40b4a5c1549204a5f3478c1cd837909194bde88e87b2a5eb158c20192f38f121f2a978d09f10061a12977c26d06294bb6104823ca5d7184417452e9a02a4232973c2b902220baa93dc60f0ccd47ae0be843923d5489e33d92268243009400f812124f54b960a5865d0cae4b8e09592e181f603e430f52df87524b763c286f4a5b7071c05f44178896103e072810c8817105c2d7840e880f102c20385bca4ff034c93f52d9856e0c3a96bc2bb04e60cd296ac71b03f14b4e01780cf0d954b462d885bb08254b3e17181149d5f1e143854745808a010475742a38e8a0a8a966c34f068e0d2c58d52bb8a5a401a393d2bb0e4d4b2e1c787630dd54b26040807d09714b1e08592c58ec61c02362c08f0d894b0e1e486daa583189434052bf8c6a1a5a08ec13f01ca118c08e52bd88ea12e295dc72504714a3606b928ca57303f430f52b781ca042a95ac62f0ad94ace073810aa5631c14957c6f902154ab607292ab82161bdc397c7030fc91bfe39786fea547021c95152a98212497408d52a7810e02d2951c0b325461bba952c0eb02ca046c3838710a54743f4054469fa02a414434f52a18be617ec94fd08d253b40c418a529b87e2145c26d529984ca08aa94bc2a906060b3294ac0e120c54a4e09a8c5301d61bc4383811aa5230f44947c52d01a6446a946c091015d014e2e880530bc94a2e21c8490a50b13d454d5279886e10cc5e94fc39f863edc2958f0697ff13dc27c8bfea4e7164c846526da22e158a935c5f70629014e1f380532512108a775cd590a4e352a029c0530ba2179477581e525093bae2e885e50d4e014c1f384210cb619549358267229208f41ae820f0cf616f2701c0eb0231315e06380c51df1314e04780b2988f034c0648e0288ff00c401a80331cb5014e2e885e504ce49d42e892730bca014c2ac920304ce155c2ae822b07ce10842ac860d24da0f5c1e0842307f23baa029c5570ab60f9c945928d07ce1564901928b08fe108c93c8c5304ce155c2ae83f901be08ac947804320c6014c62b8cd91b3e33cc064814307a200cc948405380860f54127858f0efe1dc43c78053199233b462881430066031436c40538856015c0298c46a51f33846828d0d189209541e8928ea52309248774c47a1de03240698c4698a70fe46c98d071b5a093c1e98c53251f0324215878f0efe163a946c41107ae0e7a23fc60d0c2615641f3841d01b611fc05f902b01221042945c26707ce49d421052738ba20f9c93984210bca4a261339274a50f362c68385791b594a1606d90e901394a0606f90eca4fb1cbc36c4eeb83c6074493e8eeb199234146bd8ced1b3e31440a18043049e00d42b080c525053bae9408cb5198a33647758cb318f2311c02180350ac204e406492838db21dc42c8528181a6050c296927f8e3e10aa93ecc531b2635f46838dad1922333401f80c9006a093c09a90eea4f745fc248526f84de0a52815c3d7205511fe133804d07ce49bc1d8808302961244303861d0c3211fa93cc5350a06106210ec205043949de296910e88ff11fc93a8422a4e71ad432d865524e52fbe3128af097d32fdc5f48beea4eb036c15252738ba217942ba926aa4e314b4072910ea4df00f401b8410a4d7099c02683e706ba0d8c33d926b24da16f4194831f065a0a948c2806f244149b62ad8619077e147421181df092149ae133926980f60a92933c63f244549968458684a4c710cc2285261829204b292fc10924bb1be4382525b8bba1a9292cc7c12095495e12a907aa4ab188c8d8522f8b8648ba929c6e90df949461f08404a49f41ec3d484a8a49b18f4350524b8b8e1a12924c0f70251491e2fa859f097d491618182a905fd490e4088803204d49062f58680a47f126433047438bba1d0a91ec21b0c52159291dc5dd0d4548e63118682a40318d434847e1a4021f8434852378c5a199291ac5990d0148ce10d82cca46310d4260522f871a159a916c363245148ae19c8476a4530ce49095227856a460423b5225a15616f2911c68121161a82910d1810669487e31b9044a43b168c25f46af8c8e1aba90dc2a90c4a485290cc147024d485e11b8292a42b154432187eaa4270ad4198521184ea0cca907c6250d05483639087f8a4171b6c3785209846e3da285ac4332169481e0a6812ca40b1d3c2ff520384c2090a3f0c5b10fc1480630086aca3ff166c34e51fd853a0db28fdc2b505d547e60a48126a3ef1be436b51f58c4646648429012a3e7165c34051f182fa430a8f7c17d23d547b6219844ea07718f424d86a1207614c28f5c3eb09c613628f4c2b50c3d1fee311849b0d061fec29850efa1de10aa8f3c6cd0d01475621a91d4a2c30fac8b051db8c4618f424d91db0a61479630f91e386fa0e6a812d025097e) (ReplayFast.packedGroup 6 0x3dc0a68ed105ca4f6c709803f2416314a3d0c0d300624ef40718d171a260104365907b0dba1c0c37e81090c564f6408d81190866191423482a90f414f66069852b27b14f6e06b8ef701a6397c01893bd083a3dec29593d91d2a03dc0d953d980824f5683d871d03f145ae7ba8d151a3245ac74a93c99efe4e2632c865325c145ae0228f7d0792397c01893d3277a080477b80d30d961c0c0718119008a4ef47be83c927a6397c018907b0dfa038c08482c1060645ac7b64201a7a63df472f93bd003600540ab8f7507a6080474a804127aa3dcc9c483db1ee24f2401893bd25861b9c7bc81a70326375c768808927594f561008e9500823df47ba83d302ae4f4c9de801b002a0f649c4d3890106375c06080d925a6384c3768087016546261ec815708ea4622100c157003600549ea8f7307b211ec041820109714f5607b8ed11efa3dd40ab93d31cbe00c49de801b002a009c9ea8f7107b64e240418dd70182022496193d78dce02a41fc839aa7ab011407b8ed107a600c49de93c51bae442e04480cf22164eb29e9ce5f026604fc09e8e951eee3db49e8cd151a324eee32b93baa79f05240aa9178a79b11842318f7b083a3dca9e5c44b276a10247b853c9819e4f1e6eb93c5834e3de29dcc0d30276038c22593b8a787033c7ba4eaf9d5e0eb2957d041023112a625492af0f494ef612380251efa093c9de533ba67607e29e0c4092752375a9dfcf770cbe3dfa9dec23d1ebd4eee32e92e0a77314b483a53b784823d7a9dac44b07363dc29d9c37907ae0e6a9d8c3db09714ebe0d18f78a75b033c20080a8a75714f47bf53a9811202a228dc64f0a361ac29d3c3c50751440609a910102354d5e06c8202a56304cc9589356a74b098418753a3818610049515249837e49229d0c3db01054e7e04380c30165457635a915ca73b0ddc9cdc465075120a6415882901054b0e02292c2a73318c415a846e85cb005400d808285ab0b9416a861ea717075c9c5539788120e6a9cac64b0c920efa173c11505ae0b9c30f53938b0640aa04bc13b2565025604a80970b794e2e23c938aa7230a4405a533184ba4cc236ec0310db94e3e018813f07a21b729c6c1d923794e2e0a69248a71300dc06e8082a70f0d1c3f353858a3642f29c1c63f069a0c0c873908ca7030df41d0537f8b9a178220dc41b0b794df60eb9248a6f7118c08d537981ce0b1c0845377829a11e4094422d805208b29bac033027201041ea9256a6e704d40759101023144460859111094d4dc607b9072a0af01ec82b536f8492081411052ad82664ab29b6c5d1082941d60fc907502154dae01a83cd20f54da604780b4a6cf0d9c69e53659a2a0dac6944d6f9ade14b46b55293818a4a4a655ccab0a5a329a9b1d361130e0d144ba536186920d344b14b13869a2c4a9afc0c518a14d7662e813f19994d6e3bd83aaa6b304cc9abc0e502314d362b08ce6a6934d246c283cb1b3d449e9a6912719e54d560a1813b18e14d4e06b8091017d4d4606580a78112029a9a7cd490a5a353a9a6c255049e33829a5c035006633a29a4c3d3079e35ea61ec0cb01a630f29a3c6db0de202ca9a2c031006a31aa6d7c2e3265936a61ec8dae99ab36a46668cd50a4e33226d4cda91b2614a46cd4da98a5a14ac6d4534398e214b463653418e12046a99ec0e7221d4ce608d9113094d4cde0658089014e1b9637281f8a65b155c2ae8dfea34341443a34e378ac2331271ac135023538c60228041191538ae05d84229c4f33446cb852d1b4938962e1838d2341388e27984c1886e130270cc5570ab60e7a708c7710db136be2ac855b08ea0efa66ecdaf1b4214b466e4e0d99e631dc1638d388ec30d543b087e69c13338c2b08d2e830b334469a836b1a4106060c28181212d37fe132822c9bdf097c120417782f605dc0154c5989f213d45bb4b7596ea13dc5bf4051808201446ff48dd8f021ea243cc14d08f604aa028cc59008a389c028901b1c49014670c8def008a389c43c847b1c62121c71a845718b2010c708844b00a2382446e855f20f238342b08e369c13149c7154051889638d422b8007000a013c02882c10c6a043437e87010eea1eac1c784a707f214942948e331c1213bc0c990229c333164318907c98b70de41cf48dd800e013c02884a707261dd43d4487998b2010c7088e3710f238c462d807f010204ac01280ef11ba090262dc8791c6238dc62d93390255316e62c80451c4e009c07783bf11bb37bc0228e270c0218c480d862f265a3894706844b0ac2237243cc0451c4e010c7088e3718b2053409580ef0c62406c32e862f1bde389470c90791c1a0b1c2b0887898b3010c70880451c4e316c62c8e23029a11ec1ec812b004e4b842bf83be9c474cdc70480431c2201147139333008638440228e2718b631647118027004a03e4120933f01020efa711c149008638440228e2718b631640958127267e07241088e230482097c1308e1706ca386299bc0451c4e316c62c933d267e4cdc0228e2700864ccc708533f8906122c30f533d8086384499e80451c4e08449998240a67b097c1308e1706d6386299dc7190df2042299bc0431c224cdc99cc14b0cd14cde09580250cd24cd61308240a66715fc330507d828e41f2998c20904514cbe1488f5e94af18943108a56a65b41e42c1532b857609cc197532981be))) (q (q (ReplayFast.packedGroup 6 0x1e8412e8f5f008612a48b593b50dae0fe47bc90fd27811e865748f710e5a3ddc0078f73075e047407e8e9501de397c01880f71da2000404093bd004e3ce43d0916b276a0fe47bc84091bae4ea437386fb0db64de40218f6d04c23d7a3d0c72d1eee0ebc08e80fd1d2a03bc3d08e5e95d303f474a872d1eee03bc72f844b075e04743d0c0e309511cb60078f7301fa3a540778e5f000202040138d151a324f4423d8f6d077e4e549708583203618bc318825d1ee23ce42b082c715d10ebe9a88f74801f003c1e48f7c801f03f474a80ef1cbe00041d78f5f04c23db412e8f39058e047407b8ed101024ef401393790dee1bf43bd872d0752003c1bb8d1704410ebe022800100f2007c1d78e130f4202fa68bcf710abe0e7a3d0c11d01fa3a540778e5f0062000403e8081277a078409281c71ef63bdc9e1907b0e3a07e4292852909723dda1d7c7a1075e15e47be47a181fa3a54022811d01de397c01893bd0ef61b2c0648f74823b03f474a80ef1cbe345468c813f027a3ddc9dd8f6c81fb345468c80fd026604dc09c8e5f1eda4aac7bb40fd81fa3ddc08e86531efd047608e8457000202040138f7d1a2e15fc12e8f3922f2047422b80fd1eee1e847be8d170002009c040857f04ba4a3c02d937b1da23ce41df85751eda4ef468a8d190b1a1f4c37c939701ea4de472f53978f4203f47bb81170c0e182432c8101275e44da9bdcd151a3203fc32c8f7ea57338442c6528f9efa4a3c1e98f74a51f00040138081023a115c68b857f04ba3ce401983bf0aea3df402093bd0db21dc42c691798abe15841cf8f709a2f1e8408e84570002020403e80fd1eee3dcc2328f7b1a2e04742328f7b0f42115c000808100fa03f47bb8659097214ec89b4d178cc614e425c47a181fa4efa2bfc583077d03fe07f92b881fb047422b80010102009c2318f73077e03f413093950b05105e0438d1681fb3db408e84611ef6118c7b980270002020422b8f7507a24ef402087a1251e3b440788e5f006241ec38486fd01fa03fc1df811701c6345468c811922f209742bf8f390c3e0b1c20b901b1ee14a3e08e84611ef6118c7b980011eea0f4420e8e130f42010408b93bd01c6314c37887070db604640198f3904ca09748bc4d17818602a208ecf75023a04cc09b81391cbe3db47bb8d191a2a4aaa100c5d50ad904761008e5f023a4ebc77b472f86ee4e9a100c03100824ef4100872f26a241ea397c0cf1bae04749e28ef6823b01049de8135023a3b440788e5f00623dd406993510e5d080638487e4823b3dd4020813501c638d4384870521fa000404093bd004e034c7bc811d1ee24e5c6eb93db0735047601a83cb20f500067ba82011dee04740778e9501e23b449de80e301a64d449618dd7251e00d47b8800101ae345c7bb852d279a440268bc01b002a054c9d04001a51e00047be811d26a2080477b80d301e23b440128e1326f63dcc62986f10eda345c1d5537ba51e00d47b8802707ae0e6c94780351ee2038c9de811d01e23b440778e9504023bdc9a892c31bae10247bc528f823a4d441008ef701a603bc74a813501e23b4402093bd0d961bb49478c531c254a3e08e80ef1d2a080477b813500824d4406993bd0d964dec7b980e301e23b449618dd70036005406b928f1eee054c9dcc3d901054a3e9de811d01de3a541008ef726a204d4020928ea6f704740778e9501c6080477b813501e23b4438186ed0ef63df49de93512586375c069801b002a00949bd8d171eee054c6298e1301ae020c1ed8f7106ee0eaa9a8c3d31ef94b0e044802f01a604d402086cb0dae4f64381870d21fa046408d816502c64d4405484372266437c8b152ab8cae197407a4201a75e04767ba811d258605241008f771cbe4ee42258f712556011401f8f731c260f5c06c82e4a557397c08e80f71da24b0c1008f7727724aac7be83d527a600c49de80270dae43f49e7807b01ba4ed46eb93db87f24ea29e7ce5f003e047407b8ed1258608047bb8f7927a63df41ea93bd255600c436586ed034e375c04480b3278f4b6c70953b9823a4b0c0a492ab1efa08047bb83d527a6397c9de80e30036005436e810b008a00fc00186fd1ee6384c37480d901060f5c7b893ad278d4b0e955811d1efa08047bb93d31cbe3bdc7ba92c327723dc2961c52d01c641d42968031277a4f3c1eb8f7325864b529e7cf790a5a03dc7688027276a4f2c1fc8dd701121b9637280a8a7873bdc9dbc0d31ee94aae7ba80d3019e4f1c77b516b88963dc47bc83d727964f0c6eb411d9efa08047bb83d527a6397c9de80e31d2a010408e8f7108961b74955846108c63dec3d08f72823b3a547be82011eee0f549e98e5f22d6047477b83d522d6010401893bd1eea034c296920ba0f61ea4255516b808200c49de80e3004e11842318f7b1ee60f5c3d086db0dba3dd43c7849b276a0fe4214411da78e047474a8f7d04023ddc9e98e5f1ee60f5c1ea8031277a009c1cf855f1eea01040679282823b3a540208f7d04023ddc1ea93d31cbe4ef48b5811d0e063de40d38dd725a63dd23c2c78500c545ae0128f7d1a2e08047bb83d527a6397c071930922f24f3c18782c102121bdc3bd83ae8e5f1cbc3654d178aea15e49db47a1883a3dd40648e1284033df47ba83d304023bdc069916b1ee60f6424c93d31cbe00c49de87a11d2a) (ReplayFast.packedGroup 6 0x1932a3fc75b21a1503601e803b0ae515b6a06856ca8fb0d64a3951bf886a46faa3dc3eb082551e60a88114a86717248d8829d04d650cc400503f8b9a179481f856ca8ef1a0c3a78804a3fb0d2c8fe54758c2a18647be547382e248a2860c1f900864302a38ca19053a2a3a80bc66d068a0abc80b546f82ba5102a36c5b30c3d1ff615786230ff950c60c39430a8d7192c31882b5230246da84dc2b7213551a626f9440a8cf45e430f45fb8b4a17ec18a47fd88661ff2a32c50109be05cca2954638c964a2aa30c45f0fd5517e2b08390a8bb0f4493f545b964e51661a58a8ea8af2d241a58aa8a4f7181c93d51b7856a46daa2ac3d30db5514e1f884d6a8a30f4c214478b819210a4362878a852f010c01f8296a89f18243088666a89b434c8d847fd8c8a1ff2a25c303059d1616025804d0b094f9619c93e482d3137c0be8168a89302cc882d10503f1511e38b81f88dcb022406586e4a4bf497c08c544581ce042299dc0e702764ceaa21c031006a114aa16c551285951061f884ff09ad1d363cd874ca33b46742b3543f8ce60abc899864520b150f632a82e6a8770d1c1378318a8734a8c14152f3a5e64942391c44f0f361c8aa1bc4390c3d13f627e9306a86b0e5c8224f6d8bae3db2a19c73b05054c762808173263950c628093bea85f4a340da542d8c821faaa15c3db073550a605680ab017d509e1f38412a84b16bc2f244858ba21212a11c07d00ee0a92a10c0df015d507e119912ea83b4c6484c8334a837135426b861d0b760cd281bc637206d50664e38973046e25423a8c5510c8608dc3a854138c4e0e34a099417886a0f8426254158e421f12a09d2f70acd504662d90c486f70dec1d0540f87b60e7a7a2c1bd01be3d1281bc5d5208a40dc2b6540d844a00aaa05c37b073550261b18330a80f15b42b883d706f217541cd52b987a64ae2a02c15302290eee02683bb0055470e2da85bb2385500e21a84c4a803254c1a58974a7ff4c6484c8336a7fb2d6c1a58ab8a06f089481b51c9a28210dc27c91c910151d5617e829321021d52975c60125d54fee9fd8349068a2cca9fdcb73161b0d34586531f830e4c7a9fcc0ef02514fde31f901520a242342d090d0a34f457c3fc9051202a18842e091a7063217dc2d0908c8acb17043108564a7eb0fac26b509b8c3a0ae484d84daa7e7137c9f8d3ed02ee4fbe26a84d708820fdc01553ed887e0fd426953eb853a09ac8b853e984de457c86990d0a7cf1a043fc9051069218fc86885a123a54f063fc85a127814f9626f91f0a2c310e48b053e382e6136a9f0c73d1009474e8e9908ca7bf4b0486987e6a7bb0aac97752218cf6488280fc66f203d12a609f84a885cf05441735075827641d2972c55925c94a460a19290a07713dc81d51818cf646028c2c04d23094c0e31f9302a6370f5498d51ed8c4647b29ccc67b273144060759100a58703ac9614c59826a07e25bacc5916e904860388120a60b131c98252a18b364a8286ac43521a946fe31391bea78b0abc9e253ab878e4eaa9bcc13d26f14f660648c52a7a703240595337826a4cda9e8c13b02154a8e06192a2840f155410346e18aaa1b8236fc5550dbd4ebe0a693ae9edb0cfc7b6421d84920872967c151259d4f3e06192a6a79b098c1154c578192315a623c0d5188d4f2e0a5812c8fcb04cc3f244e78d7a139a028c03f00a1316e1eb8c5aa7930f6c70c464d8c9a1ac29e3c5ad0bc1462e104918aa0e300ec838530386a64c0c84453c584da0d4c18a501f8aa2407c8535179857245e2888c13f22213dd63238f74a78707f40fd8082a783414418a53bf87d6138c26b53bda76616025ebca1f0b922f6c35d8a1f0b8a2f5c2e48bdb0b962e7c27691c4a777164c2cc929ea1c7099c87153b7873a008c05753b584c608a29d7c47d02551d463f4875105f908061cd8201073d237622e85272756237425353ab88ba0ea29d0c08100fe08f4012812aa73b010409c86daa43f08a490f822aa4d3020493453978c9216029bdc5e526a316bc211531b84b64afe0a286daa56f00d43b986db000e0e3a8dec0db23794ac62dd8426a55f43f420b528f8c96125a8f4c3f9276545e615b802aa2d700a41154f7d87ce17442de4f798b8e0f842014f758d6a1aaa7b9c67b23d13dc615b82b921553db627692be9ebf05e40ba90969def17448b48e5f81b60272273c62d09cd1fb6247864b0fda12326ebc0c50de20d3c05b4d1998a603ac9574d1790261a8a574c61d261a4c6a3d0c1650e1a1bda396c0e525611bae1e5939c875f04cc95b411d890e04a207ec42522d24eca007c39b27660dec20f40019a2a346407e8e9500024f247bb4001801e03f474a80ef1cbe03dc76880010102009c1d7811d276a126c7ba83f91ef24f2c6eb80cf27521bac3c98428823b003c08e80fd1d2a03bc72f800100fa01e49de80e30e5a3dcc022845d1ef61b749db8ef70396080c07e8e95001e1cb47b9845d1ef6047402280ef1cbe038c9de86dd276e4eac77b472d823a03f474a80ef1cbe4ef4071872d0f42384c01f86dc8f43047407e8e9501de397c071841d1eea3dec293810b0e021eac256472d800203f474a8079003e3dd406980c9278e3bda007c00f1ef9097687e93a8801f003c7b983af023a03f474a80ef1cbe00c407b8ed1000202049de80e3004e1cb47bb8ae91ee2)) (q (ReplayFast.packedGroup 6 0x47161f084350b860e34337854f0a3e404c8df87b30f6244743c385a90f2e428c20284030bb2114c12a83d3019e04fc5b15089871a4bcc91750598cde0abc82c9088a34f0d248d35109a212113a8a9c63d294144260ff95048d5714843554ff387721602708c63f29452e66a5b91b0972f505c84290a497230edc24b4b8b83ee042437b86fd0e1a41ec00181649707454c37b4b7989fe44225b7c349211a422c91c427984f210125b1ce110b1d260e31691cc8a3f404c97b922e89ab13544c1450d883e139e1ec83be89c3192c333418b8132062a26acb6f0a1a13845c584d509ce2d8a26ac4e11716143428f8b7907f21af426a8b83172e47145c8838d2a162e6427c8ff320560dec20f550baa1e14328e2c50d09c22e2c35e91c4972f13842858b8a89ab13845c584d50a19138628f8b7909c2542c2908517172e2e62a85c50d09c2147c5bc950f1732542c5cbcb971705542e286919b8b9e1aec316919a972f0f84a8591c895971acc503c52120b5138650390150f5a14345b1851f16f218b435d84e117061f5c2cf9141162e2e62503ca0716c503b607682ad07c60f94a814a078a3e2de45b7849b08661e5428685d7140e113c1c284ed2189281e286862b1eda2b2a286cb970a1a1fe4503450d972e14345c58b171732147c5bc863d09ee4054a85869ca53705cc94d4b178a423dd2286c6c1162e2e64286905aa63b14347ba4b178a3e2de431e8b6f162e52845c14b1796de4c745b190a50ff2405428f8b790c7a544a28fc51f2a3a2e0a53fc4f523a9193e154862b0fd1147e5b7851d2a1a545c28f952317162c5c34c834d09ea546c5cb835d09da3f9228fcb1714fe147c5cc84e7172e42b4327880aaa2f2d8c5b79521171614740ff9516aa432c5c28e950d2a42548e7ba8b98aa4318fca8fc4f5209d54760b99032aa3713d4a8cc6a30cfe202aa8bc6c1095e152aa8ac15701060f6421252ff8c7e4bfaa89d4b114fd54461d884248c9f1b34503451f8c9e147c36086aaaa1f1acc82d4a078faa281aa86ca7f0bba2e6428f8f74aa17177453f5509825a049c32592e09e3b18b43474e579e3a3ca42258e56821b04fc073810caa0f428c1c692f2aa0b12642a5548d81a643ba8e0c671234610dc8e048dd878e237234bc69709ca5232a81c0110e26058aa71d02d0436538c3ff55018aca445c8af54ff81ca1b72a26d44d226553f61f085a8a9f710dc80b5235a05e1b3491a90d08e4f092439354358baa50d2242c67909094c4627a9310824301a4090523d8b9a1792917c627245d48762e89486a147189c85151358b8a48f234bc4e5067a05f419a86090d2e1fba280c5c5247a086c89a42fd855e0bf48a544d589d605cc28084d48b2b10d490e86810b2a165c3f587b12039501e8c59406a38b13ac8e2540da13a1f5a2e9c5d3281953e636a83148d2f16bc34b54f7a1a6452aa79c08f25491ae635c94f2a55304cc95454f582e607a2a79c50521794aa607292a8a9e309bc18a4317862e1a0a34ac4eb0d29056e1bc839c8247048c0ad54ef89ea488a99cc139267153b62858548a36746cc35251f7a51a50841f98422821b47dc08654eb89ea458a393c2050e4e08828d2c4010dc9135626a84d70c0e4692a51c2af06a6528aa74c5af0bc51c8e2a7838d0e45539e0b6812503d54c5e2aa82b10e410fb60928100872f17541f683970055051e0a3812a872f0e5c206463788724c5a2b6c5cd0c6e15b2a72d3bb23a5538621a9272982709bc3434bbb98260e345dd401b80365382343c687062949ce93985950b36474aa71c749059953860348114a41b153c906915ea9bf0edc1c154dd8092011c0f354db8f0a4e9aa6cc26d26050bf611b875b0ea60bf290ec7ff0ff21fac3d6921ca9af05cca0d54d5829604aaa69c26d24aa434c18a4693867a1a4a3f0c33d0fc153469b88496a4e719b43f487eb10161ffc93954cf84f209f42d454a58ce21a7440694a5101553368989170a997086c91e87c905a14686155826d04360c6c8d082d0a53f0d542ee826f253d53263f594c78f6212faa62d0510f8918d631a833f0d21397e72f84208fb31f6492a5039a0722032a61d035032640ca98bc4e3262d49ce93986808633168418c417b82f60fdc26d508384da1724841540389f226a28f9d09d0d9a47cca0154c1818a07e2a5fc3490eb1506e1f8851709ad1f6686987d88adb50342b6521785b2187a269c4d3033a136a821c26b053a485a349c17d09ca410ca0d86a70d26181c304817d09ca0cd4a5ec5bb09b152ee0be9032a97300ec01c82eea96f1f048fe54b58a2a1ac2a59d05127b94fe60a393f8a9630d3c97d54afa3661a82a56c5dd23a54ef632892208fbf15442ed82370fbd413e8279012a08b4ef482254aba13e404aa54c34d069e29a2a53c2370af952963f5909d243917fe33785fea9474eec9f354a189f2475297dc5dd21194a862ee92e90ff117fe95085ff0fd6436c40692faa5431694950549ba9362c4c5c7549f9f8e3ecc2258e6aa93b17248e9549b86920d1c558549984be0a92a4bc0c526e552560d48d64a92705f491454918a2a1aaaa47c339218552360be900ea167193c28f90b2a91705cc9df54898ba2509aa43c3e708212e261c68b88a4bf0394099925ea35746ac08d54858a421ac21ddc3bb0b01520e0ab8202a9030f6c1d1464d8a42) (ReplayFast.packedGroup 6 0x16240aa81a905de0c3a2c4ccb50af23362222c21d0aae156c22283f9074111162718bbe885f08742ab855b07423634271821d1c3236242ad8557074236342048c3b019e0fe463b8ceb00662e2c68180431b220f548938385085e09045ee442f80f614b42938cc71b1e418c0e581cf2ae109063118c17180a10bc8af84350f1e1ffc36d8797027e114a10ec445043a0b7c996421d888a0c042ab85ab043a2d5c120810305c232cc58182670552178c35d8c230c4a51dc1674241ab12197cac48557043a2d5c2ac8c2112162e2c893934b088a09045ef86c1182e2fec6158d23185a31c422684471b4a1a2c61192390b221ffc3e992150e520aa42c44d2388961294639928303ee06a462e4c2b97f631ac6be813f1afe4a0c0fb81a919892fee1e783d51af916262c48dbf26de341c2258c628b1333a49b78d00843b56242ac8241171633842228c2b1966162422485790792183430c865f17c61b049a68c1b1afa126c35d8bfb043a124c16087c699670544aaf421d8ab230943108b5917163384893830117c6197c2c7934d0fa21f4c67487250e52081411c8b99043932ae0d79564985716ac13385e4971715642ae93348b131114ac4865f268a09042ac8043049e16245f1934d0d8231ac6be8c1b07aa04fcab2858f0f7606a403181f719651626ac486c12b121864222865f04821aec2c4824f060216cc2d58c2b1a4612ec2699565033a06a4659931700fe020418785e505820ce414d8b8b171e2d4460e83452af52e2e9aa934519562e2c9a153178ab2156c28783be9a4713bcab24c2b8b6616aca9844499af2158467544458c1a181415086610482564c6d78d230d760a8412085570ab2350c1e78c2b19ce353c12a8561088a11246108b571846164434186430fa61ffc3fc8729242a4c5c1548220ab270a841208c772b2a348a9a6c5611b7f33bc2258c609a47155c5ef934d1a8531de2ab855d25310a8632f9588848336fc32f82411aba0984686804304ce348c1328cf3048e36146d683cd006a155cac58c7708962f7c512821b054209ec0868c45033232c2120c24102a2557c6ae42418aba15641208d0d1b5a361463b844b2b262a62accc8a1123a08dc434559782fe060c84b55959a9e350c2258c669c6f16d430d8e36ab272f8c11b8b3285cb052c17291b8ab23073483150938b6a186c2ae855b10ce29c443483451506424c19b54c5a26a53149ee558f8b561792ac6cc371a8610046a4558b835e36d2ac4c5ab0bc1561e03c807d040556162d585e2ab0718343028666ab032974a1989e8aaff15642ad847b077d338667085611a0155f62ac855d1bdd55ee89f915eaaf346c49f093ea9c6f3d7c19a4cb39c6e32ca9a7d34f197955de36a8a4aa19315742ad90c8a6ef07849bb557585560b32ab9c2ab0e4155c603a806d0c1a186430d86130c0a068c0c99182aadf069c20650c982ee4322ab6c4f318154d969b28cbcaad7155c2ae93cca9f309b4155836b06ce53e48b855698c1a18143315567855618a4136821b22e2456c166556599e215846bf54b99a5a346c1b58cc0a44f18c4a5c9226aac7038487655619e5a3ffc2959008aabf0b84187528f809a012421c928e90332064aaec04d008e1092aacc04d008e0f9c2104819aab201a403684b90a3a2062aadc6cd22bd55662858818a7df0f6420f5053a7da414c9f7555784d617241a785dd0cde0f843ea88010ff216a480a85f325f5435e13590d6aaab18fc1a6912eaaa701240268496a4e70aa493951ada35a02caaa8c173212951a60be94688f8318943e04f118a4e3c42a24c0872891553e1b48faca43303bc90c53b9809a4ee2391c6270e454dc60ea9370a6fb052c9be554d86924f7236ad3870daa4faa895c5db2255552e136835528db17743ab501f8bb209b42e5901ea8cf17c434043f78c6219e42d983f728cd0bbe0d182ee89b719e4a3684da8bff10cc31e85feaa9318ec35242fd8c860bf28efc43523bd0fce1f980bd084d551e2a785c10fba457aa92d5250ff15516400911d22694f9e31093e6aa8709b41a487578eae550c2f8929caa8742342f587568c6b173c31a47b7a13e20443db90db2a2544ae1a8914b046e44ac14955418c62462c11e826105d1431e15d8273066d1f061818b988ecb177486387c10eca4ba62f592e88fbf09ac14e87deaa7f1d2494b4093812600aaa9ec5dd069e1a92a1bc679286d54ee2fe85f50bde53961a493c1a77653949e08680aa7318c401d803905d94b9e0b891b6a09318c49738111253241227ebc52b1fad501e2c094070b051a1e2fb8686aa6f0f9c20f5535865a4c623e0d1b10f82431a5c5c0e7171554ce1058276a4db1704936915eaa6310340d88410aa5f3e0c2b08f40aa5b036ca4c552b86b22622a94d4b11295549e1c690a5239e47b2a92d0152159548e14280cd04fd475e3d691d6aa430edc20f54bd89be05f4a5e91b6aa2f0d343d75513869249aaa87c5dd069e1a8a08bc11703d5498e24d9262aa1b0d54351541187ce174420f84e9282109e62d38278a4df02c414d926eaa170d34a82d0a709a9407680e9243a13e490a935c6a30d42168493554b788963992a51d15f0ffe1e5c4008787086a0e348fa8f790a4e113aa50c07f040550a61f39169083e50a462d921ca39b10cc8e652f3886a0e342295143a2863d2a8e6c49b089d)))) (q (q (q (ReplayFast.packedGroup 6 0x94c48d423f847234bc09e823f191203942c4810908aa0baa2c4c2391a5e155c2ae82c10ed50bae02082391a5e04f40188590847f08e4697823f0dfa0bac67493790b1e3292049c55d0ab600dc04942eb847234bc09e823f0dfa040c30d86050fe20b04175810901ce1624652472981224b6a11fc4551af61ca411c8d2f027a00c483d80431a02242c040823e921700c46bd8729047234bc09e907b007e313c0228d790f2255fc20e8d7d1b02149c216472987820f441e287291af91fc62ab855d045d1dae163822f19d1163e2c48d4284731dac68e8b8b1a0200c4021824b047233146bd92911afa197c6c342398ed6347411c845521fa163c3f880a7194a064c6bf47f18aae157413d8a5e8ed7309c9448c4f250230e40438b8b1a0211540219349006204ecab58ce904924d1a2b2c0e70ac91cce2d985ab036210349464589833a35fa22acd7b0192033c0698c4f18721624662423997161c1408180311a02010c11c8c890266292422a86d71af6033c61c861b0aae157406a80d31a3a331413393cd034a05548344455991215642ad83c11b0a0f246bc83bf05cb115c3f242398dde1fc46b384550ed6347417283c104ce052c1878d0100861ccc01885570aba4f346748205049208e46c285791af20f6458342e59856099c0a5804905ca020c0e481df006e33146278c3912164a9a615c0db01be313c9e78c388ed71fc46b3876b0182033406880c7187233146278091039202fa3b5cd010fe2359c0a580311b0a1dac48c813b027e33146be81c90cbe04b41b18479217911563f88d670dde11547ba86a71b0d11561b1845503be07546628c4f194a242c62947f18fe234741b48c27998a350c0d48d7e97f7071c10147f19b0e099c0a58d01008600c43f88d85061e197c1278b079afa04fc36b8d7b0c36155c2ae860501a6033c6628c39279a419252fd29919d129261278d84923733a4ab58d1c9233010c12786d6922f072c09644558392071c6b38455189d242e06280cb189e30e40ef8091018202fa3f8cd850ed70f045fd83c90e5355fc6bc468f81ca461a2c8c6fd269241ea2c7cc39034a350a2c4c5b30b5655bc9464565827604220b7c16f212d158e1a68a5e88ab15642ae8291048a34021b9c6290c4a291219dc76b214d09069b38d28843b090410e834b043a0d0c8498952848329c444f88a1043a0d0c2da861b259a0cdcacb8974843b0dcc10e8241113e228471b835d1a7908762d5821d2ad6179210ec24106762b1c35d8b5b0482155c5ab860d043a1814333849922be1ffc3cb8801223a16cc2d585e5053655ec9e49531164e1154599433b84820cec306821d0c0a199c9e4821d0c361814176855719562d5a19dc2410aae2d5c6ba856316b627f46ae833b19e6086c19f8ac68677155c2ae822f06760d722b1c2410aae2d5c6ae915f100244742b282152b16155c5ab821d0c361814706900d158d11166b78cc086e70874ab44321aa8a457a143c0390aba156c04c80f100550906120828706420ce44ed8557156a08742ae822f085e2972190c24106422ae42ab8ab50c422a0ca2689da86430c842d586050d761a3a190c2870d16087430690e0850f34f41ae821d1a520c841438303110e38da143c61b0b6a0cd469483210ab21814a9c82e905d6565c8308286864301240258372851f31fc64c857919150a1e90c837284830a1c1ae8d3d0ab21574122828706ba33f411b821d1a5a0c0c5838241067e3092120c5590aba0914143835d19fa155c11b8c2127d20902143c287051e55ac19082370ab2155c610861b0b6a0cd410e8339160e2924217c3030436338a190c61b0b6a0a3c19a8287053615642ae8245043a155c67b8303067a0ce44f48b0716062c2413585db0526556c3a0428f8ab21574122828f19fa0c8467d428f8ab2566411b89191ebd0a1e10e8559050e566411b8919051e565c1b194b91a364c941458c4c851f156411b821d0b6a186c19b8363051e344418192e7160d0a3e2ac8237053a2922143c5590aba091467e8cf506c633ec19085590aba091464f8c27043a33dc30686190c36155c302836b053a343c65a81cd03a2312468584db050e0a3c5238a390d7612f4aa38a4a86e7321417b8cfa8483135411b8a82843b0874120860d0c0a4f2433042418d820902177c07f01020c3a120c241043a0dcc03f8081061e155c2ad8f6d0741090610e85570ab60e845c585590482309410e837307ae11149e49287078201ec60e892118ee449c306861907f22f9424d8bfd09261234177842f0396418a222c5911b1110be2c48cc686e7386410e4241843a4f2410e855718b60904ac7829b04ce0dcc222842f1b1511161e483c71b590dce2ac8557184218842e08c1b171631dc893821d070a0c048af8801100a447436985630b1e1eec1b985590aae30845ac85b52af60d0c1a2922b09a90dce48d891706020c3c098806303ee0dca120cb8b250e10bc1208591078e01145c58c77224e08742d9861b0aae16ac2ad86050bca099c70c807f061e0e841fc841305de41942c442ef828614b406988ff21e909065c58591088a13bc2d5821d0bca099c5c585911c3201fc1878445078e011463b9127070a186c2ab860507f209042c481a905dd090629687f101a623fc12045919b3e15e4682444598ee2e2c30d85ab0c0a179413384450a5a) (ReplayFast.packedGroup 6 0x20c414e952e80eb00ec01e856e80e30d1c9ef406f84fa00f4890806f10ca241c314884127d6086c39c8749252e2272037c03d22420054038806f00e601d43f3886721d61cfc42247e7807a44847ba84f10fce20b446d91f511de1464410482d8fce20b44318856905b1ad47ba84f10c8e20b441b91f5292220e2416c62527d6086c67187390e924a5c44747e78d6a44942e88625007a448441a8855118e4fac10d87390e924a5c00a889f111a1ad4670473f8c4a55e213ec27d0ae51cae137912a84fb0cf413e42978c5248ca13ec27d052e174e1ad915c852f2b2c13ec0150ba62424422829704fa086c4168886852f005442285d31212219c19f833d110e1b5445b427d802a219c422829d223e00ec79c416f8d7a043e2e78982806f18b435e91a8805b440c0fc4015802a05bc39f834f107609ac2ee829d0fce52c440790810526214c14b90d7223e00e401b802d007600f435d8f411cc23e0c6ed8d250fe6094c13e80c3010e04f481083ff01521b9c37d872b0db6043c1c5936e90a708cc8a48911046e22723f3c0150c7e15b444e473f907605bc1a785dd002a1f9c31d856d1222327c8a493eb04661cdc39f91228fcf05bc41d834f002a52c4407880b0e7640bc9f587e7115e327c427c33d0ae7173c316857290770054420856d8b9e1aec2f0416f802a21940b7856d105b173c31885738d761a422b6c01510ca0cfc0b7c01510ca174c42e803d02de215c35d8fb3071a464c42a416f802a219419e884b002a21942e9885d105a086c31488530556215c8a2954d0bfe414442c862d0d76192c808406586aa225200cc63d109d005601e91211076215c41d8837002a20ec67988db04d617742b9883b0cde457caa38801223a50cc1ff902910d9005641d8013112e215c41b88db02de2292009c065002a004c00c856c99e7189443648bd8c7a13dc8f045738ae620ec41b489584de51b22b9c83b112a18c445e857311b6188442b829d069e420cabd88a506020ad4a9c48959076215c43685dd053a4e0c447484f89ee1a7241dc83b109e0d3c0398017047a00f48909149112933b6137869e90c7338c416483b9076188c0398017047a452443185d90c7e0d34a4e882c907742b440586cd007a4484311883b0d0133ae11b9554906b174441a4ce985523142671c38d196533862e89124998f11ec25c46358d7618d22b9c03b007a17542b94cc5a1ce1a8a464c5cf11913306324916c996b13d43db94ea996740b488b90289957189c8e24ca7aaaa32961199148993f00f48908906960f01045834c958c921982646c4f12a2d15be2e6856e98fb18fc82c4c6d87c24722628c54f220d105e2008416987b067481948af915e174c459483b8b82172441d4b0f8c4e3892464c6bb1e391d16a6691348c670e3481445d38c66174a203cb0f0ba22c3c3a285cd187a3acc0218e93161e17348388e8f080e374420088c90ac23afa203c03f1bfa2c3c2d88c97192a4a342038eba987b3aa40adc3d702b52c3e2f2803f1bfa010ca968e9295771bfc9bc46b18b864bd208fc11f0e661ac455d81b119792aee3998cd08d63047c0d381a51aa908fe225872c829f343417b8d38823f047c11f8c3d019a030c0678733018208e430d8605199232346288d1f1b2655f46828c7d1a620bdc358814f18da55ac176844b19da0b1c55d46b19b26323430686190b6a186c10181cf039a07046cd84910d622c3c6b54c7daafa34146c98c8d0c1a18642da861b02aa56441018d6b039e070417c8d9b09221ac4587c33708c22c3c1a4821c823f08fc61e80cd0186033c39980c11992314468f8157023e099c8578202823f183430d860518fa184c2ac83d9230a115c61e80cf019a347cabe8d05191a08fc69882f7019e1ccc66481570186314402b80c10c1a080c0e681c1023e35aca428ca70e0a087407580890e1e0d240b14c7d987a030c0678c510e6633240ab80cd1a3e08fc2d9841f039e437261dc239070a15846708e0905ee31f211fcc3d047e033c3998cc90a8a368211fc60d0c3208fc2818490847f08fc61e80cf0e6616cc6648d970a6e107a11fc525187a030c067873300b608e41c285b30b5610446648c8d18a2364c20e8d9b08c207fc64f8ca7047e31b42258c3a993f118411c855701d64ce44d5838d13153246381811a987b31043998c2f035230da399c7331879322e75787e49717118408d473381a62e2c11c83850e66352202cc05b00b21dc42c6444984720e14224857919c132260ef80be990b0ddc1d44c71835a0402635d2532751313e1e2907a989b0f2483d4c4981b64e3212ec25d0dad30ee3068605178e1b043304c398c52532a615c143026a324248dd22d06bd08e611c8c2b123530b602280431a0530ae11c8c2b24ea563a524ca491b1930ae0408e188d8b07e43628716984f44149b44b8b81a64d7a42fc1e5083d214635a835c909b011c62a482f8a76520a217c557105e217c426842f10a105be2e2916482db05b40b7491b8b66246c2104b07826653fa52fc3c7257d29266d284631925114e21984529237155c62d490b9b6236342328c928fe31884936476b829249222c8c3d92afd163e08d870b0f5612aa2c4c0cb2201115630686190092013424942eb81d6046a143c0ef26ed08e611c8d7e847f011c1434239847231ac0d78d42847308fc11c8d2f04ae)) (q (ReplayFast.packedGroup 6 0x48ea346c8c9113622ac346868b0bc122ae2b9889b89ea204440188ab11761a8435185eb0b261774340889a917713d4408924c915713d440886a31022200c27a85930cd6490435048a9867a13ba44dc3bd153d22462ec9548891b056c9c0948109191f9ea1d90db0fce20142f7868290fb41049cf4871812a02ba437c25f0b052186314821b29f2559caba836929661d1a419c3e72652036c81584208e9b13b405692d087d319c4a7e439781560e5a1c1c3e9070505a60178033006a00c472e8dc30812396a01cc74d02d200e4419885b8d8242fa419c8bb10c220ca40ac265061d1fde1a4908d101640bc27ec6cd0d0617c43fb416982d2235c36084df005e00c46f58e7303563f2a0b4c74d10fa188c01a803102d248e43ff87f90f2e4144a218453086213f45bc88912296216a0b4c623006a00c40b484530f2e226a0b4c62324721ffc3cb9443086205a440a88e710e2192c19c8d2c82d305a4a5e886e90fb188c44d803300623e3a27ec8ab1152137c25784fd22c24ecc43e489b8ffe48e2430c62310c2473c92a487d806a379c7d840398b8e00e443e474d82de1d34470889b1872203c88e80330d824dfc482922f217e232a61cc06f123e243e1a690a691e303d4a0244fd8c9613f246fc791085921f6017803524a1208e1558c388e9b1d344788823121e139441188c9121d1d3680684d5201e21f415580330062237c21a862b28861d341684de7805e00d40188de7035639ba807c8230c6a243a806c823109e243a430c435288520fe168915b0509208e46f886110fa20fc2e4802f00664954400873b050a09a413684d525ce208a430c83f0b9200bc019902d10021cec142826b10c13e3e3cb8749288617f416840398f0e00e2627c0eb02c520d61468c4e82db052c0e488348027004c0b64e37802638da7c1c01321910fde00983f69ee7004c9e14f7180264ee27afc01327fd3d1600990529e83004c8f84f39802654d278ec01327c93afe00995148d2f004c34b4ebb802648921ddc01307750e5e00983969d67004c9904eaf80265072754c01327793a4e009946a9d1f004c9f94e618026523a712c013206d38360098f449c13004c9f84dfd8026426a6edc013263d36fe0098f709b5b004c8bc4da18026438a574c01315d1366e00990c29b1f004c98c4177802605da0c0c01303013626009930c9b0f004c84c4d8580264c126c0c013244135fe009917e9afb004c8c04d7b8026460a6bcc01322f535d600990f89adf004c87d47e380261f8a6b5c013201d359e00990aa9a87004c84b47f580261fd2015c0130055020e00980829a732a1c14e8a0e9a63070c1b18d3101c21ad42f44d318c62070c69886b51eea191c33186610a76418a698c1c306c534be6f1827b1ea534b60098e371595349690186689a470ce417447e98a9e18a415487e89a3f08249e685cd243d347609b81189a37189ca5145958cda1652459c045116502de1e880b694bf011452f4d11a69a08e2687c2b5244d09e62cc82789a1b00948244d0b8c4a538a4c1c621130530e62e28c38921316e44844859808a2162681c5c127cd34061f38e2a99fb144c8114cfb8c4e4bca67bc5c32a0d33d62e1908885fb0d4417e4cf38c4647ca670c5c32825327e27b91da801704cc0054c858786321201dc3d90075322606d8c88989f03149b4443b8876537a613c63123f52b2e3188f7285d318c417444078082101a4c1c66d2419244631194e0921316c48e149078c524682477c5cd2089236e1a693f6918f1b042f448b789ea409200ad3d30a564412005c0e50211000e20092b70dce02a4001800b002922ce0698c4e915f100442048a58266039423283a9268102de29380b6913f3c3c1b38f92913b1b3481782ab2582166418a4897aa4a4662443c63d29c920ae009817d261a4ffa40ec5a70b4a19c421a91df298d206e023804d084a206c291804d008e0fc4210481b9056011c026842509e240d4aac881b103a221c44b8826910f19f44434897a11e432c2c28824912b18b484845858ca21612447d1f511c922362d78420910f232441348778c96124a436d01325ee428a433c7ff0f2e4732176c63105d9219623c920690c7196c32a92e090bb036483141278296049c096848925c121661e4882c90af0f6c62d93b306f24e5423d901b0baa42842bf425d805e097242ac0c5184d0ea637987810166002c1d44853805e033c36c484b879600d406981410dad129602284a50936536a422c60f0cc1210606593a88e8b2f7c36a8a988a0318a413687450a020d94a62438f879a0e3a41dc0130c221874aa994df005520e64e0896d06a625fa41bc14b106b1f1c3189508906307548dd482d8066495a410c13902351f9e3af90db213e2014262873f8b2e1a122b7c01321c6198a13ec5cd256902de09f84610956444c3f240738026012488a403d819202da01dc47b10f2009c1df40179fb237942008fd2802b00d420083cb238d004e009803b22ba45347ba4013807a005400b80131211005e00b803b002a22dc43393e9113d00ee44b803c807320043424017807a18c401c803b227215bc13e88b3113a01cc00b823d10ca1cac8a489108adf09f4896886480eb16ec208406f8c8e1adc88c403d80de00f44258015110e1ad488f8831053a3e3a01ec01500de221c425803b007a01d443b86b5223e) (ReplayFast.packedGroup 6 0x115c5028d9d0a5a36ac6d9847b192e3564072813b036206746218caf0112046c95292a90e0a0b2487e86f9115e39bc86a810a940b115c33c86750a4a14a42958d991b2a11ec6478dc30e0a43f46a581b1033a30fc65484ef01964f6a172cd2b0b5a337c2928ccb199e334c63d82e5019e30c40d88cbe93ef28144fb4c7b87b204c46488cc718f5324609b865f19710b961ec82e518f611ec62fc14d09710b966b983d91996368c17283d319b50b9602082e518be06b40cb84b91862326c22b92d301d63242172c04100621b2c38182e50971368e0208d73199619e433a815318be00c42778cdb07f20f4c8774d998a5636626b9c65f19b6096c65c4d51806200bc63a81ad188534ae2db841e8b7315e417b88988b5b16e487385b70a4a16b42938d5102ae34aa6a8cda7035235422d6c5b90a4a16b469f8dab1dd636ca2d6cdb30cf216dc2d6867509de069c2084d3f82ae4ec2695d3ef0971321e2d685e48b7316dc21190e91b46073469f85b7083e0ec430a860b2aa6108c06c90e90106368c0e381cd0382185c6b98491017a0edc2dc85ad1b72438c32f85e504c6097c109802b020206846438d2aa1c719dc33d92cd14e136e6a4a8db89ae735cc6d981a91ab135ce8718d3f9ae606a469f50e98c2a182c0a481570921368e2db8da29dd706a477550e79a9606a46cc50e38cf219ec27a90cfa19e2c441ab8a78a19f0d4c1aa8a669b7b2e1c1a28b489b47108c292935699bf368c66f852b1b7943261e5910a99af16ac2d98410999f335c2938ccea1874f6496e8c84a17b033c36586ed273d0b7631882dd0c3d05b60e490e902d942ae1049076990f34fc1798c86a143096ca2a4e5ba42200aa006c96506ae2512004d10f089600240068e5a914b0f14452509b9ffe37ac2008ff080070f2c0014d2f9a5e3dfa70ece5d29491abe0628e1c8a131424357509984da1724a338314a12f12bc89450938d6a4dfa848c625219d1d5e1368756a11318c490b5083a5460a52832c5c92a95418631e905989ee1a82829c3d504b6482a823c3c52735400610582289ff703ac1e8858e9ca316cc2104dc7a7b24b741d54dc381ca38d2254c46301ca12a26e0c1570971221e1558625110d33b6012801f04ed2cee10d9171226248ba510c699144e2882577c2ab055e2b1a510ca211461289e57784f509ee289a577ca3909e628ba573c63f0c7618f459d4ae596fa13cc5c34a4787a212b2522c0db0105275e29089d71381290e5218dc701a63702521c0cf0196394251dc7bd0a61056e0ad841e9467416c2788b789457189c8239416841b08341174a2189f228a250ac5af084f011c0268426940b281427a84f715c9281657784f915cd27de57f8af709e62bb24f2c6270c562c0a4ebd4031361269e95d9000926f073c44648958c8a47023e4c2970f9240a241ec561006d1d16230858e8dff2b8c512874516e5148629089b909e626ba290c4f709ea269a1fbc52b0a523fea167c1d3036509262b083cf2505087e58d82a9159d00de10f8a3b07ee28141248a45067a00da124c2cf1466092427885211441175e2cb85ef097d14862908a4723aa18fc4fb42498a42291c10f8a3b1442188c4fb941104910b3e1fb8a05107a275c51089370c46087c51d83f7140a14845239431049227da10fca210a42291c10f8343059e28cc61c8a1507ee281421a84f50d1a427c25f859f2a3629142eb84ed11290b3e1fb8a050a42291c37f8a15059e29148f590588dff0fdc502883d0dfe275e34b8a448dff1484523862313ee225c4eb44e59e963e441638e6487ef0fdc5228a210c46148452383490d061fe44eb85dd19d90b3e27294d7126d09264eb88971429087e4fb905313ca0fdc52283730a42291c7088a0520a627941a6883d043e28cc6e184f120c21eba10fc2a906061484523834d0c7e2444515880d0e921d4c16792972aaa49141028249043e1bfc1d74a2b8a42291c35090a709f2290c1de8a2a87ef213c1fb8a04a0a7414ca398936a0a714845238a0507ee29148298e108a433dd429089369a470ad4691505994564164830c80b0d9a48e4510505989ee18f4a9e89d68d570aac18a43f791920fdc2758a3a87ef1aec8cd8a330d56291c46484f50f6e13b4510901314290fd61fa83f68d57191c35690590d560d6a82cc359126d414e3118a20a093145c759407780ee0c3a280c2ab0a0105fe15e817f066141162ed94a6a083085418082e8a06f08f4812c2610cc51e2621a83e1071a48bc28f883b0f96149c3c4840290770e348cf922e891b184415d82bd091a20ea811c34d0c7e0abc46d93bb0ff21a122ffc62b055617fa2f3c88d0bcd40862e392f1234540461558c50a01f13dc27c8c02a01b0b7c114437d86fa0e7a7d8c0e125f90ed612f807320be0ed49d04f8f85d20adc11e458f8272163a737c0cf27510dbe1a6836f2a2d39762cf859b2991396e9d684012595379e07581649b8705f47af4d2d8aae18bc30f4c398d1a13d4a554b8b89ea1a3435086a3213e491a5bcd23f237d24160a993b091cf11e4470c1cb27f1235e0e890dc919703ac5c548bb86ba07aa455c35524b5226e13182e8902318fc346909f09ea19bc21a84bf0b3e168c352864f10151a363468811100613d4813468d913622ac346881109ea493454f48ab8d1a13d44088891077a2adc44dc4f51022))) (q (q (ReplayFast.packedGroup 6 0x3ab44d08a15131126e6189833d04460c4c2f189b9138f26dc91c87f9202a26d61de89b50c7654a24dcc2230626178c4c98435093226fc31192391d5a1ffc4c78797089e0e141c691211375264e27a83bd1d5a26e453f91f50c76264a4dcc9c7145626522f1c9a5067a26e2189c2231bea0c4c2f1899d1dff266c4bc873f13450c4e1118df50bc63bfc4d8866f09323ab41894eff9dfe201e4db897d24720ef41a487f9100e26d277fcead1dd713d421a8eeb0e7e47d44bb4eeb930a32d44ca4df5844626942f18df49cff13b44644df5844626e64e089b9093210d44e4862324721ffc3cb844f070a448475689c51a36265a643cbd7165a0ef49328b888baf1a142eb86829777189456e4b89869a42b48538aac96c30d3485690a7154911c66018a3116823004311915885b319445124227a84a107a111c2270cf6192c2588ead08e209f431785cd22420b648f1942b00d6088c30f8027091b0c8c75d44718cf6192c28e85e90cb217942d7841f084611c405e848d0c3d28ae2ec8df4844f089c2f1c6bb0b9e178a3dbcbd700ca2a5239fd53b069213d45c587b7101612fc366873e942b423c8654313886a0c4c31192390ffe1fe43cb9015089e0e148908a150692429c1de8bba942b2e245b04313977a2e341de8c190aa2176431d8313247a3052189c4350c4e0e342e18a2b0e46113c18983e90f3117c627a843506921edc3468b8b097e1e6c40585a707ba40bc18a95310be243da113cead142a09f411384b10c96321c16c4a159cfe3ab432c864b29020fbc28e8c870bca4dec2d78a15068202f420f8dad22793ab62e885e49d2f0d1ca784e7f896612c4325851d1cfe178c50a8341010618c418586629cff53a47154e738616020a738c3b72a6d0dbe181836e8f7b475c3de45138872192c0b98513212a4a3c1fa83409b3f0d344084cd990162e2a658c5c1006d30f661e90349933265c67189c485b309f4317912105b24792622c239070a4d2466c8d9f188a32c49618c989b2b011c6ca4e6387ce54c272dc15721b9134e21c84d29ca354c42774e4d878a322a6e3c3c51b8d390e04780149c7b0ddc1e183ac9c6b14ac0fc4c3d987a13ba70bc0eb1c69371653384f514e12bbe04492a48007033c001401581a600523efc13b0fbd291e0a18a46843f2bbc10f48cb8286232a3b2c34f0ec9343619c8d0c881f04cc2074c9199223712502c13b14093856360937e8877099480643ef87de10ea086c03102190976065825c8fbf032ca24465186961f7a1ddc6510775381631d91d49b7f10946e98423009a36fa6fac63b209d37ce1a5834712c535ce0228d729bcf1474212847b03e1376662d8201044f089c1a04497a3c64ecc24b41ed83ce11e40f64dd59bd639cc7198ebd10fa1f926e9c425227a37162d984229b871474212420fa0da083c2bf4dbb811e379a635c0cf18d52ffe2dd82131acd28865108a2714812fa65f48bff2ada305a6dcc55b0ab216cc2864db382e205f429145838276398a108c04d0b060ee410846918c5a1a426d5c0c901aa385a6d3d057017d368e80085690b790cae354832a9af7056425c45958c461652623c6050c3618646bd40c7988e031a6cec24d1ec9366606f856e99973d546658e709b2b036c2b7487181be21c216cc2d923a101d62d880749b07132c2774d7380823ab26acc5ab0b6610326a8d32b02fe396a663c61b0c32331a6a5cdad20dd051e07781469a6f0f6ca054d33829a16da695c263148932466d48e5098af315c6484cdf8a9e15446104cdb841608ba669ce971f220be47b04ccf9e9e3ef42b08fae9937326c7274ccb858e3e6263ac031006a00bc6e240cd98ea0332648cc911c7204dc7264c7581a231d2066cc7501aa03346ea432b8656187a657ccaf04a6096c7ad4cc78202350a65cc04119710846108802a997f108c21283ef077d311e0688c468d5f034c35740c7818e311a62bc13b18ad031e06a80c6841b0834117855d0c3d32e6021803f1be932be7a382551f35325e0208c969953012c12f808299373bfc1638eee97f703640a48bfa934f14ac2968f8a87ef0fdc4d34c97807e37ca648c13d027604cc73f4a45808e2912647c04b010531ee318830b0ccd31d663a80cb01a6376263acdd3019e3be262bc141026a38f2623cc57188e3852637c26304ce0bb2618c13b1861031e0638e04989b01341eb8082948f14b45234c3f809630fa621c27b006d20f613d883c987f36b4015820920cd30c609f81331d09281609a81431c85212e0228c4c8b6f03dc09545ad8df2212a097c487025d0b962e890c4859319e433a85251a560b9416485ad0a5214ac6cc8d9518de06b40cb83d902a613bc25c8c3f19520fe422b847b1082323c37380eb0e0e38d22d6c2c905ca34ac2d68cdf0cf219d42928d9d18ea034c2968dab1b660f640a981971aa206b465784ef0972310c32f83f908f636ec69b8841080e050485086e685930b942d68cdf059216dc6ce852d0cbe36aa2dbc5290a56197c6ca42c985ca0b2469b852b1a650b2617285ad0cf219dc2db8525059228142958d9913ae108c05d8d4b0362067408186170cf619d40d98c87054a0d0413182ec940b0b24172813b006234ac2928d9d01a614b46d58db307b235640d8819d188632bc50286e7097205346dd8407214128164578e6f23d2360a164c2e51a56) (ReplayFast.packedGroup 6 0xcec0358067109a10bc1528d090516348219dc32508e2197c0f68457067611e423a84d286770c940f685b50c360b6c0b88337068642cc10e85590c32192c2ab86130c0a0ce410684b11c32563c14d8db51b62365cab284f50a560cec603432583da0b6c2588e19064a22a216dc1ed07e611c435a82db04390fce0f6855908ae0fcc23c847508e2197c11184d3009634246498d8d1b6a16e469a44d39c62047c11c80350026324c6c68db51a6a32b41e1825b092b04dc07591aa88e307b41118db6863b07b411c86050c9612c422b8013063a365462a8d97195a430c6c643f383da08e401a84b10b661864259864b2aa60c8c32f82231c56020c1238327023e563c654956b1a1233c46da8d351926010c09b8248864f164409283f31a850c960d8921c8647192c0f686192aa608e430284b104460c746ca8d9918aa365c9d18c40863b56140f64223896207b470c85b30b5639420f7c50f09a507b60f7919b03de088c4dc81ec85872bfc5df8ce3182d088e2888f7483db07b4111899d03da0b0c311831d1032224c7088902863b192c0f683410c6207bca1b82a7058610e433c908904fa088c5158475272e0c8c4bf831d09290c8e5c78a41063b20e4a6942c383da26fc111c1ef0a26061c81941ef83de0cf40f682c3133a088c16184b303da07bc18e8f75212611d49cc91b5272e43cc82f8935137a25b44dd8f3312b90c760f682c3136212640f682c31382088c0f7867b086a0c7431192390ffe1fe43cb9015089e0e1489083bd137a26ec865838d09e23bdc4c7431d83da26fc161c1ef03da088c14d90b306720b0c5ee8bd717b62b745968625069a0c0c89f8680858707bc0f6833921660b0c47e890311da224c2468874858707b419182c3077a11c2161c4b304460c8c0f781ed067246d4859903d0536192c24c8435064e188c91c87ff100a1e5c3698451089e0e1489090f3077a147424a82c30cb2177c18e88a9064a07cc1b88765069a29a224ac03713ea28f41a6914e8587188c2e482c315f6454456042c3886a12345a68b4b0c76086c62882c31e91123631f834d05522442193c43504460c8c0f781ed067242cc81e829b169e2bf431f834d06064e0c1b6859b0c9e1d9a191c1ed03de42cc6028435216607b424c8c1d16a2290431192550ffe1e5c3a4844f070a448460b833915fe086c94b4313a03a19fc2cf880b0d4507be2b683130c9607bc35a86ac83df0c4c0f6899d03da07bc278831308ea4e5c4e0897f06920c8c6018a311802188c8a34323937e38144de43138a3a07ba15cd0db1a2d07be2b681ed1eea07bc25884b3044627041a086310572177c2f18e632a6e0c4c8b441ef83da3dd4111832317ba2f5c5b68bdb0692287c3ab85d903de2f62191c22303da3dd40f78323064e0d2424686231c2248e43fc9015214e2d32246c1ed04463dd40f78323064e28fc60c826d0bb24c0c5a74327971a135450186230b922c4c8544323971e30745208623289a2d420f7c4b30c9612c443793970b0a29147b9835d03dd0c4e7388dd914890ae69e3864b09620d043188d951b7d07b60f6833d057107b615c89b9187a088c0f682b91cb619ec18986590bbe0c8c40d848d064b192c18e83390cf623c4258800f23ee44840da90f3064e0c940ba85bd1ba654b45ff448d88de0aec1f6c2bd09190c8e15c83130cb2192c454831d8cf63df4aac83231af90c4e11181ed0572396c19c84b3236a42fc45483631e5a3e741b38fe683db0ae43258223067205c433d81ed034a06a40d08313218e4ed413e851d29124c8ca4083ef063a379c05e8d7f092a00aa18ed0c70c0e182419b827507da00aa189c4b3044607b432582b90cf60c740e688d7062619646e9431383da072432582230966235c15c8fb101c212c4152806b063a32a418f8213039a06840b8856f0c0e04046b3842283db0ae40b8864b044619ec18986590bbe17c486381ed29ba147405e94e71afe3aec191861e8be305c433d84b30c9612c418e831f0c3e11bc2de8473087a07a40238a452a5a098c5ff4313862606bc28e956086270ae40b8831303da42fc454942e86270ae418f81710cf6088c18981b50a3a3df48fb431385720c7c33d8f7d11510ae661e856d0572340c325834105b619e421c908904fa0c4c32582b91a060d0431882db286e0a9c2f892390ff24d8c80a880729a6408c49448079032258c6468a2a8be3209c2878a2a85b73bfc24c85f105b61cfc40342dba4721ffc3cb862312fa10d4775844f0ba20b6a2f8c9a3130a26dc77585d10be1340e15c89a51392261c91c87f920a224f4899897498df419454942db870a398a15cc223068218c432582db0bbe14741648dbf008e18c4325851d1b7e02f425984b1148a340c0d082b918dd340e28e86310966192c2588dbf148a02f415c8c6f0c3e0d740ca847303d50b6e318864b09620b6a15cc2b7057209dc75d42dba78e0b6c070856f00d60a9216dc64b096218c46ca8d0305b63756035806705490b6e32584b10c62365422b8d992ac211e423782db1ba9340e0ce835d03d9088e1118c3d8d6a4e12356c35b0d5928ae21c834107ea134a50ac623289926e68f58c3c862725e44d189671a06267a111c22323360c4a2f1c97f137e263c2e3806512990c4e1118ead1879088e11183130bc626e419e89a19336267427a89a3077a)) (q (ReplayFast.packedGroup 6 0x328a004cd050472353c6a48c370012319a63cd10f18e5317611c8d4f18ce4cf46514c2b985631e2617cd05047233346648c2f18b9341611c83cb079a364a631d35526b9290e11c8733148633346648c2f801230ba619c2391866341c682800918c5386611c8da51b2e31cc0048c40996f1a2c7284c79999a04e463c4c7f8086010463f4c81990232dc09b8c78990304d40a08c809c27078c9fc4e119fba14b47f1440fa4ba103a244c489028d36461e283ab23ba10b26c5c3c3079a362a422c5d128f512463258601108a12426a8cd7d066d060e6a88183005501e66c880789c1f093c4254cd38c9612bc91b46918c9618b434880130cc90bc61788cd31d320bdc7b142958bba0a526cec25b1b39379e12d82551e850bc666982f305e23a422c1cde70282160a6f3cf01027a39526e9c0310db536461448de685173d8c7b7828b1c3528167e18dd31b21264e502899282030af40804e05a646354419983b725612e460158d7f172118063008607092137ee11c8c73195a4cf46d24df587a20f147fa4c318a4e3bea4c9cc31132604e471c4df39bea37cc7fc83cf1fd537d61e883cb07a63fba6f9c3cd07aa3fb26ecc3d1085243c46ec44b3896612c40414def9bde393c09f8f069bdf050c09d8e669bcf0a3470745638692158a6edc52d1ff537661e884aa9ba714a42938f049b7f0d648ae4079a65e384a03bc07900ed36ee0a492e29b6704fc71f445988b251826d8c21b0b8a0a123aac6430bb61d526cac34f069a2932213c51707e24c045ff84270c323ce42de46aba05e1aaa51dd1d7147536467dd852d1e15081e84f82069b0f0d5415c94f09a8715842c64187830e363a1ccc62f0731348628b8cb09a3b2aa4607823716912d661a792fb20fe448a1f4c5510bb60fa2320c6410c8a2d62674c34f069a299a3aac23706960aa4181875497db19146744b3597da2a6c8568b349a2f0d2c2ed90429a131724681c29d04d609fa66bc63f24e532c60c38d871bb517fe1a78aa687670d242ff437b87664e5a0adc37b02b532360a592e28ac70d3c2b14c558f4e12aa628d21d205654da621cc43224200a41cd82ef0cd1310e13e82650cd11fce18187f2980313c41a18bff830e4c8c7594bbb9f8e3a942308fce96ff09f401b4b75a2be1a042e480369683188c5dd4af98c4a188457c4b3786060aa41a587509627191415787ea95f70854a9f87fe95bf02c486b4a8b913e3eb20c0c6190c1a0602515c3eb26d90aee13982bb0425060630d818109b516be2d785e0938f18c483789b98c22198a4d0c6070c1e198a488c9111edd264e5028c311ca5258e11c838519ad25066f98943068a250246bcf011caa0b1c779426584ca08a21fbc96307ee235a4b1c3f71e5124468a18f4b18863772484c20b2799240e020803f1bf523ee09c813f1c8123b62d885e491af3cc42938f228f43039c3d09444918b553c7bf40f3a87a03cc99348a98186224e6dd931318a521d606d85df013921361798d1c907337f4837482788ba0f1c2554819854e41ba403ce1b25463772116c3a30742020411646038c06182c33347b58f6a3f923eccae70d390236312862315c5022e046808b0b5112a622584a88f6b3f7c2948f148eb3188c310862515bd1c7e2e48cb0812b16f404a95328d5f3f7c7ec852d1e291ab631e863f166d19fe2a7867305565054814464f8ce640422f8c49b237d0c762b9831c8b37316c484431d863a3d042cd94d70639178e2ec85c92a8516e654590651425166e192897f0b360c9418e8935138226fc1a4945302ba1f644ce459b864a25fc2788325137e24d44e089a90692161685d880b0a2740bc36690988a230c3473944718a2211c4294852b1fed14467928f2b0a4e3c7a269c033007e092612a824888e33ff4296900287e73cb4802852920110c7618e83f3064a3f042388f09028636cc0dc928d1f721abc26944719f9211c44eb44d387a2125638f842c88e305c40dc81b7028e4a340f4442f8bba31b21f9c3f9064a3f04784814328ba3ee2165c2cb0677085413e4327a346427c346431d863a0c967e08f090a5a3ee218ecfc11e12050c18e8bf1171a300c60e84f906923f247d387b50a46079470f8323818a1b1218ec32316ee2e3c5bf831d0c7a47545b643239e120c8c5f98c05086e2f74311901716a10c8e8118b410692408c19184f9166d0c8e7d38fc90eb2148c0f181e51d42525c70f431d96ea2e3a16dce5f231909ee163827b13b9088e27a84351c39083611c83cf078636420f6c8d911f60e34462401380262324009868b03da192c30284b107e65612009c20d096207b470c82390b66155c2d5801311b223ec1c695311189004e10684b103da38642d5822300260b6c32f85e5047200d42ab956b1cb64d246da8d35195e3344ab281410e6623e494142db83da088c6db401383da088c11c845700260b6c32f8cad1b6a34d41e7825b063a11e4193431d847200d408f8c930082125216dc1ed04463e0c18e84750645088e0ce9033044508360f685b303de07b411c8035096238642d986190c26155c2d585590aba181432582db0672083419284710cbe1ad419d8e5b1ca233c46688caf1b6a34d46f7873302823424021824887e73654648433b83da08744d08993138d0c960f6861905b6192c2ab86130c0a0ce410685590aba0914238865f064a) (ReplayFast.packedGroup 6 0x10bc3c4862319d21d5c2e485c714211d5e91190a90ead1e26a2b8d1d1ed11a46a1191b4885f2f545958a9317a233a4904400d8d82003416ccc95229218c42f4866928464e92024c2d91531003627884df09d640f42748e150a0600348fa899715ce4752006c42f174e0034024442f928e171c1f082d9085e1a4216ccb3305b22f8a3abc63f16891cce2ee826f26051a465ce8a1b2aae2a42159c2b32a051a2e19c8c268cff18944ab414f8c560d341548435029e46ca004c0091b7519060048c8c8c3f0024438461b801221d216ec00905b90b6e00482da8c33002499340f3801203ca04ac00901290fb600483ec841f002410746138012368a306c00925c505b6004816c8c0b002447845bd801220da093c009024d16d600488628b670024a1b45ad80125422242c009090916ae0048f7c8b3b002477b459180122b2a07fc00901fd106e004841a8b0700249c442d580120b52173c00905cd157600492aa8ab7002499f455980124b8204ec009013903d600480f488df00242374557801216f22a2c0090c3d14fe2e485c7143114e62ec8b6e89b718c415a8d5089530ddc1d644a58b62178222ad4b112490cae004867706551126811950a884f52c497f8a6e83074cac0c14415935a13e44db43fb8b8e19b466f8c0f18162bdc51c8aa91a3a086c659915f0bb609ac79a83fb0fb91046312862115a90e5e6e48e8308023a02150c1851e950a3e00482b5264e309a13dc2551a8509762ee8d86849317745ac42418c5219fa11cc34b208508ae33d8426843b1a4435e8cd2842318f4320420d807e42f20f6c3c5094906e649b8522805b050c0164195806243220c2c033049106062048396829f167472e411f8c4e1e22088c25f1a3d04363088210812717243ab404b8c4e20ea024cba1229e2e8a00dc0890f410026004801b1aa9002608680130036024c026804900da002411c83851ab2370446a853b1215006e0868093009a012c02480090c36155c2ac81a30036197c0d4906f22ce455443d887f10d611240a7828e8037006c6b0410d8126013402480090472353c0868111033e36946c68c93095231ca088c10d04720e1404985b30b561054088410d821a560a088c049009a1154474410d801206a40d1861b012601ac2ae8557045601a48344093823e0444004809302ae18142a081930346069c4b1818521ba04340c085730012150427741858012069c0d1861b0aae1574106906f045e0612049c0932b05061630d906f12c608e41c28d1518ce339c61b958d04f634a2049c093023f04446aa409380120554088860522ee150c0c981a3034e258c04990dd021a06042b984ee812700240d3811118ee024a088c111002600240ab860d0c0a047c3318545034a06440d09057040636e4086c60d0c26043208fc2a1022300240d0958f001206a411c83851ab255ac2ab81a51b4a36d46cb8c4118e65594200844b174104360e781cb188d006e0d480098c3606140f681110a7e06140f681110012006c02580490c36155cab582ed22aa21ac43d8c3b1ab900260c28d550012065c2da81850c360cd40ca81850d6a0d742c1821c801307b40c28239070a00246ac8e0c8013047c08881ed030a002411c83850b6616ac208956b04ba066c2c88ca3197a319c6948ce71aba35246f3810d0371047e0c285730a7213bc0f680090c36181430c860d0aba156c0bb84db1b5204340c28e37032a08e41c2934902221ad408f8c2f048232f208fd56b22aa08e401a811f190255f4893907b197a319c65186fd0ac914e60048195095e14e46dc45838ac634f229fd56b05d10976055819b198d083632f8d6083db00240ca81850cbe4d920cacd61030b15642ad80090026139c29f820d030a197c2c181ab021a55ac0f68195047233446cb8d35195e31046568141080209722c1c1ed0ab2156c004801309ce0614086956b047200d429f865f19a233c42c18db50e6609220c2c0090a7e197c0f681848a7f07b46db4013895e004a0f6c1112b1e18343028663001214fc00992c924ea32420dcc5ad26f104461508008821b55f46164009ab06002408681951aaa00240cb810d801204340888e2703720b8483e8c2b047233446cb8cad234a3102088c009022206bc9a74111a2ee1aec683810d001206bc30d8239070a16cc2d584110c1a18642ab8605199a044427781ed09b635e4664844583c24862086c445021a3342222cd05001236bc6838239006a155c399810d1c4e36946788db5028609542b088f927a904360d680088127345411c8557186e339c41e8d5c8013341c11c83851a0a00246ac8e27021a386411c855703da024c0718c791b4904366fd8009821a341c0048cdd19aa132c9a78239070a16cc2d58cb680130434222819b001111160ce810d94864d3c5218cdd19aa563c1338d0704720e142d985ab0d16394425d81b1021a1f1c35a821d185e1112096c487025930be0f1835e8f8f0ce43e3410daad655f48938d0518c608e401a811f18fe311436b870f185e0d041608249250633bc6308c9d1a220432617c11f2ad608e401a83110492059c64e4a4398ba563c6828c63047200d4ab581b1148630bcabe8c33224e4302222c563088929260f193ca91d3292446ac2390aae22fc46a838d11d1353e6c582389a0f1b048bb4ccda0fa33266158239070a32f4ac68c370dca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc28b87f4903f145ca454695867a1a5234bd40906bd1a4e7088f188be7037410141758ada25340ba897f068e08e44df817512fe24d4a6982af12d912f614e826b096105d625e8175129a25b484989bb0c62257434b8934897b08e40ba869311f212f496b89bf212626ec2e0894d12da1ad43118647206e45244de89351a2e42c434044bd847205d434989bf212626ec2e08f7509e2188c8ca88f082eb08e442789bf0c4605d425e898f214a1ffc3a488010e7617ca3a0c29d085d17ce916890a897b270442788f9137e207c4a685dd1b3626c411c86230cde1d041a7893524725464a4e829d04d650cc40084bd0be6533c2584741909e23e44df881f1b3626c41fc8239138225342ee8623069e24d4679829d04d650cc3a0908282eb270411c817d136205745cb898f22a626a40bc81750cf6207c91c87f90f5a16ac478827309e21e22485c93512ba242c13e89bb27d62532485c95d042a4a5c4b648f9926a0ce44ae89bf0472188c92a87ff0e9225b41548303252e342c10a827d137523c60ae817d246226c2474c0f723f123661ec8533257921ae077812b275e21aa46ac2e3266122fe2d7841e910701140c2488181ba520a385d2df18a5016e38587030f561c5c02d84aa89f7375c27d487f82b20bbc25c415182a2205243dc1351c0521d623085271ff51fb6325866520361fb2438cce928ad21ae23982e69097096c425483b8276390a41bcdab18a51f7631f94ee88b31f7422c806f12c11f7622c86c1263a222c41d44598fba116441b885b22420e1498e84350c461b0429f8c430932113c431c7970ffe1a0241ec5cd0d8245d241bd31d10b61b0441b88d3107520de98e86230d8247d485287ff106e243441dc1ff001e53b241bc79709e210d41c6910888b301bc22c40398c8a00e222cc85b132e1f7422c90a510021ffc70a911d0f2e271491782c519f511663ee87c723ea42943ff8e150f2e188c33689c5135e153c1c6845923d91f76037885b0d822ee457b937f1816338c51c47c7895e1b043ee87c68fc3558c2f447dd8cd2558c46347c78d82425a3d0c0df25f91ace99a866680b7016c0fc40038896000a106c02f04190fee12f83fa881f103c3f244b18b9246c49f0827e892f4ecc24b84b1091d1a4e31686b30c8e1e8419e8693232241744d8898f146626ea3d0c3590fc11a5e15483030c6b4fac8ad8296847308e45ee863516da45741ac899c847315b45ed8a1f04722d0454a85dd069e5274643863d178d08e611c899d152a177431a8b6d17ae236431882b502e20ce49738757165a09a450f863f0d9e1a9411b880f10162f6439d9081213a3aa486b8bc70d2e2f3421b87c717b63db43d047c7853a1edeaab94388d2f08e431a8b6d0eae2a542ee8b2d0c7e1a9440586cd143e236434b87d517b508e627887b7179a13e45e38b2d152a1774856880f21020ef45ec8239143d1ede4ce8a950bba18d45b68bd711b21a5c6588bdb165a1d5c19c863f1682474a3d0d163173d18d631a8bdd0d6a267431a8a0717b918d63db87a115ba18d45ed47a18ada0aac5eb8bdb25821fe48288e9715291af60d782ec8a1b10e41fa9094821f14345d8833f0d7a0cfc286810f17611936181862527060db42c991e70ecd143658f833f00de2ecc1a6863f150e283c2ee87a129390cfe4c587c717660cfc28686351761143633e8a870c9a0d3c97382b5067209a45078d390b9210bc28647a18c462e7219fc7dd067e2ec45698a0f205a1fe480a8b1f215a2a1a19fcad317561e8419f8b5e8f4322fc34b8ba9163e2a1c3d0834b176620445ce45b189ea28ea19fc3110c9a34e4543834704de15cc3d08bb30b624e1c19f8ad28f431aec3d0464d96be2a1c5d8864d175a170403287dd97661f1e58b898a8f43281c4c5464d97622d7c54390931766419450745b18bba1d7486d90811026429c1498ca5175d15be86d88050fa9143691c8b9c885f201436988010e7609fc820836c833b4b340ce43fba3163e3a1dfc63d228213e421b90388753193428d83be833b158c217414f81920ea208ac34f124901262d793ee80470d143fe400f801e4524360800d0a6617842f4952d26a1003e00685331eea12dc25a84af09321b0400784e909be231c14d905f004605c49bf8cbf148a098c2d785e1083e16c401d92e703d60d0c38f87590d02201436987f9202a1ffc3cb88010e7619b40a7811505b20f840248435033a113a16cca8f15b22f049f58a18833b0e341f08037156a2d5c3288c20829f2b9c854908d0bba0db452c830314d904561fd8bb8804732fc06d80bf0b5e008c286400f801a14cc7ba84b7096a12bc36084e9118e0d742d78e15001e107c21191f7077e00ec06d8a450046009c13180bf022a43b445d856f032e0674975814e822b0d7433e86310cba04541a0814f913e450c272904d15a90036037800c80730aa42ca400d89d6003401c82d9139100e600684eb00720b644d14039801a13ac16c897309d6003416c834d0c7e13a436087a1029e18c464a80391c2a152c2788995236616842ec8c1f122632aa0a7c6c1069a38542a584f1132a18fc8d9814f0b42220c4408cab16011e8616c800d09be13ac4db47899ace54840154757869a0d3c531442f94e20d14541400d801a0b6636090e4801b0034360854a801b003427886c109be13a416c83631a4a) (ReplayFast.packedGroup 6 0x13435884030976056c22c8bc482b7173c35f8695035d01363588403009a056c22587f1178a213c0d7ca190a022d9a0adc4030ebe213c50c882316cd0136358804d177e100c46788d1086a18a450c85c5043644d44ae87c50f961f341c583890f5a1b443cd873d097e11442d383e5020e0414298852f01a610ac877878f0f1a1b2487e82ad0dbe4eb41258280809b2efc201855f09e213cc5d9815b035e1d7c50c821b0d76213c026886116cd01362e78573009a087400993151de106be5df84990a5206bc3afcbc52a02086c50c41af8d7623242b9804d035e395a358c435080618a42a7867107c233dc43690a3161e1ac43e287cb07a2149c3d6879b282e33ec4bf8089020a1d7c3d487130956117cab981628a8f1afc2a3475f819e237a201c55f15b22b8c1f089e5086a2594292840319ee428c58786b1019e1f143e583d10f5a1e6ca0b8cfb12fe511446f86fc88072b644b28ae3080620044b090a50ebe2c22201cae30b860e341f0911d0f0e48bc201825507a62b8c1c685c30f0e49441f08403019e14942af89e5110a222488d816f1612218c4bfc435071a33ec09f844e92db457c584496595c62b6457f8d1b128715b4584475f95c613ac36081ff0a9213c48df84990a990d9613682ab071a18cc59d87c90f8a0d94a5944c5886a09b4155831b0ebe427c26247f38c7e1fca0bcc27502f20cca0bdc43902f6007229bc5370a660032404d1f512f1146653a85190ada2a0228cc943101229dc4b28a7b0a322a0c1de84d50c7629fca8e8a789013273c2b68a8112ca29ec28c8a8309ee18f440487d50bb21ffc26a879f272e0e9482a8a7492cb25940b78a8092cb25943e38a7692cb1464541894303fe003c4b28a7922a629d24b2c1732881146661e909314fa1ad428c8a7900de29ec53b84f314ea126c8df90bf14e514664a185191ee9258e1ab91a317952576313919d089d253680c868c926f0d24586493582e614323e7c7cf162e26223e7c7cf150a2e9c2b689351745230619c88c0926b176c31d834f174a423440586cd0faa2832491c631056a19f497347cf8f9e2e9c491931d1311248e3e78ba722ba0d0c7ba86b50ada2e949cb93b322422e844918b5d126a2b442e093df150924d69cb86490c62325433184752592415c1868f7092471f3c5d3952b22b91f3e8a48233163a18fc5068249150912f600794ec86af15b425e8bd517a628741ab8c6f16d512f658b899a86af0d5c2b98a1d17a612f43e78a93053a0ad42e4826b06ae2f541a7891d885e1f5225ecadb123a2f4c31284bd1525247610a821b04fa2f3a3e7d47d13350d5e549835717aa177419c8adb143a0a749c18b2a86af45741ac899a85271f3c840863b0bb209ac1ab8237208a0a6414983a501620a6c44685e4813b02740f0841e922b1774a864913a546435a47cc0f528f1007600e88f891e30074478450d803a14323c4c01d0f11003e00e800e830700740c14839803a20e226dc01d09b512ce00e84b2921b00745c84187803a061a47ec01d196123de00e8d208a230074288431d803a0c721f6c01d07d923d600e8d4a91e700746cc48eb803a41220c0c01d030120ae00e882a87eb00741fa48e5803a3dca471c01d1ebd234e00e8f44918300747a048b9803a3ce2456c01d1e39229e00e8ebe9147007475748a1803a3a4a44cc01d1d1d223e00e8e60911700747124873803a3822434c01d1bf9212600e8dac905300746d04825803a2ba240dc01d1b35205e00e8d8e82ef00740bb47f5803a36223f3c01d1a1d1f8e00e8d848f7b00746c0472b803a35fa33ec01d1af917d600e8d748bcf00746b744c9803a1f8a261c01d1ad5128600e8d6687d300743fa402b803a00aa041c01d01050cfe4d38f848613269c7c3422984523f842968fda845314a47eb41f58ba21ad42f0406d8c4a465c21b866d0d061ffc849899117da2592035c4a103ea14c2034cefd06123be2033c4f50f7a14ba026c8c9035215ca023c26b07d1007600e8047009a37542f3401d809a557427886c10e5619f435a9397003a0d0c033955911c60774034804d008e10846e183dd0b7601ac47988c1098642448db887280d701ac92184be80d717d421b86a1211e0cfa034c4f111ee223c4694067809a011c28b881b0992108200ed55d0d821cac35a806d00d2019c10184f10fce007491c88e4803b20043fc873b20a2007442488b92266228200ec01d00d651cc4458229109209f448693eb10d11f9e02693970fce1fe480a90cb2a2e22623f3d15f0faa1a1491c86830fce164c2f587f7114d1f9e00e806b28e608a45bf44c38c76176486587f7115a423c451406d89e2130c026939700d2019c035806d10522094865880b0d9a1f5440b44c3809a4e5c27894dd02ba05cc0b884c3123a52fc26a44c382ba13c426188f711721f9c43444c3a97e432c26188ac91c713bc40d48cd85560972395c6c12aba1aec35a88e3124601349cb891511fa1cac4759559009a4e5c48a85d90c762334a8f850f11e91cae2ec804d008e10841ee83f1239223d22bec1e3024d15ee8fa8bca874f177c2ab43098a5630c217ed4f70d050a7e21982370bb61544157867322960bf4395875d0eb60c1c184829f0f9e1fac2bd857d0c4e0e9c941490b8c4648e43ff879724c61e7c92f90b491f318c46d685448d7b1af417448f187e2)) (q (ReplayFast.packedGroup 6 0x153c0ad821d00b21e0a039c0e1029200546938d47009e0f440398ca9010633e412382630086356c672825f00661eec3b8806310a6032461a8729189501ce1e881490aa615441eb8d5b1a8a097c3e8877b075a4eac22b89171aad00566a38c290aa615440a58267002a01cc62683db1a8a0a2465d8055194216f46e381c718950a266a68d470a5a034c2a985511b2100566a3804f01c2036c06f8cbb189630d400a8d4d07a20a241064015810e052c0278c290aa6154400a8d57271611e4650812b1b8e009c6a292e509cd0a2603080df186a036c625808701c232ec6a3852d05121f7c63242899852154c2a8814708ae41f431882d70ab635141d692dd27a50a161d58d4485030f3412042218aaa153c163822084bf15442a7825b07aa1632120c5530a9e112c1c9423b84be179a10ec47b1a8a0114027815b07921e1210cc3671a4d06fe0698d4682b7154c2a8845708f635141e483ac8263093c6ad405f86ce34ea02ec0d31c69013e0278cbb026a320c09d8c650282349c0a18d4d026230a4435404f809e01546418133031a319202ac1bf11d1013e650815f18ca04cc641813f1a9a039c02a804f0aaa154c10c8c3501ba01743e886c3011e312c0e3815a80bb356c02f805d0aa2153c2c642199942057c6328d5b01ce0154027805f00ba15542a985510a9e022436387d30b1906be04481ab833e30d20c1c08f02c30634650415f8346354a0adc0bf003e41ca092d4b71f3d047e10a8d08814b02945ef4107a11a300434e4105a4fa0882080c0eb0e8902760bf8182809b013442d80718abe013401c80710cea13b42d582e50e9a166a038c4bb0abe013401c8071014a157c4f289c90b821a043fc905112c2254c9c3898680e30f9c2e8867b2852148c038807585b6108430d85e480e319ec2d5827504e61cac2e88c5b076e121c862921d005606b40cd81008073013405285d10abe39fc03881050072521c1c284350abe279403a809d089e041c24d8c1d19662902083cbfd196628ba04ec7990f2e44743ff902922be292a03ac55f13ca2bfc4b6886715d900e62af804d00e2041433d85ab19b617441f380a51cfe27941fc80a1015a00e42048c5b2a6e108404e81cf03ca35cc03a81ab02d2047c4c981070bca0a9487682471996235c6fa948c823f4b241528eac80eb05c40db831d02fe501201cc04d015a02842af8071020a19ec2d5826919b617441f38171014a39fc4f283f9218a54c40d381ad00ea13c408f833103ca078c08384350ce204945258a2f007227f2092c21b1e9a3a247a78eef1d92382c6d8838b026a49fc0fb92930e722fb468c411f80e201341f385d12a62157c082867b0b5605c430486110c3a0af4194818307063fcc20e81e7007619043334107ab022c2203ac071009a0f9c2e895310abe041433d85ab02e254dc03a86090c220af4194818303d60ee401d8641289d01d602695370abe01c408280750c1e0dfc75682a5293202042bf407580e2157c02685d107ce42fc211953102e20cc40ef81050cf616ac66d861918ae3ab415292c91be60f9c2e8953107f2157c667807515fe49fc64d41058cf616ac139827502e2174428e872b2a6e1e2462d82bd024a4314638921c80e3013473f810515fe30745c785c100e22ac2082c55f009a1744082851d1ce254dc03a940f08f6431490e81a7033622ea082c55f009a029473f89e5020a041c5cd85190b821a04400873b27d6282a083c1072aee2ae2083c5c100e22a8427987fb10c2276a082c55f13ca12ec5848acf14ba2bb44fb85c129f609bc1a38687121501d61f385d1084654dc164841b18b601d48629531034e2812052c55f014a04145b98ae30c5217041558a99068e304a082c21d15c502960ad8be4809b013420186290abe153c33881af0dfe10d405288d1119e28645b385c504360aac136821902c245c4a91828504b2041408f80a9020e1b9c16889070e6a1d2c3a3815f223a4144390856727ba0e2436486df05f60a2411d41618556086c21a86290e721cec3a4864f10020b3431c8301205a2f1435d90e0820b09b4155821b0b8a10d431486db0d961b9c3928241020a0a0414287390e6e1de43a4864f20a20b3418d93dd02c20bd436a823b0ace1b841c486c2847715dc11d4281823e02a2120c26d0556086c2e28629120e20fc0b080a8843310d41ea83cf12b9047e04483e5098902962af81af0dfe10d402684030c520e3408f85250432086c671863319ea147c02587cb005e029427884990f3625fc2a3824084971e4c21642419736248415582410f92117c82942198abe06bc37f838d0b860f8402684030c52210c423824b0432292a125c1af0806157c37f816f023f047c5208281049612ec5178a270be1092e316864b0ae61aec0098660823f170c10d811f06ca2e3a0d7c1af04950a065128a4b1a362902125c24b109e2f12125ca190806157c81688010e760b620d7c403035e0876512884f17ca40b4400873b27d62a620d7c04d080606bc4218847043a213c525421d871a170c1f0862904331a045cb88010ffe44743c38797245e10147bc897f043202241e980cf221906be2e184030c52338c10d8633023e338467a87cb0f9a0574050879b0e7a1d3c67d93eb252e040c55c833d037613ac5a8404d880601340d78be5064228920d7c04d0abe056e42786fe809b) (ReplayFast.packedGroup 6 0x33948558cf8818300cc0df8cba8167005464187e508ae4d643808041009e018c0518d13016634ec6248ca10aca316416083050a4a21fc69340b3802a320c9ac82f919f2462c6ad825519c9028e12c8d5a80bf00cc65d87630e020054641805f18ca039422593d080bf00d43b780331976017c6508091832e354a02fc703002a320c02085550aa6385c07588cb08c61b0c6ab8d45011e00f620e8c4a80671dbc01a805f00663534225803d18c900ce03987630ede00d400a8c830082013c2aa85530066030407080d901ba018c6898c4b186a04c412b8251010e33e46938ce50d8623540728c648067351c0ab80730ede1dec01a8015190601646a286eb1aae00cc41740598ec61ddc00a8c830082013c2a8854f1ee2091c03180591ab501ce1e78d5a80bf1d8c38080151906017c1d78c6480bf1dbc01a803d802a320c02085550aa6067c0c68c351942022407586c28067005464180410aaa154c0e281cf1942312c075805e802b0054632815f006500560198055194200546a080350aaa154c073803d038e312c01f808f0d8e1bbc9ec8d46807b00cc02a8ca101ce00546a0804f0aa2498422b803d0efa38f46a2847b1a9a112c9638280807b00cc02a8ca101ce00546a080350aaa154c39882811a9a11ec6a280451aa61b1c04481a7186900ce00a8d41006a15542a98cbb006601cc632803d1aae07840f181d7189634ec650803f018a023c07395030d8e1bbc1a3936880e700cc65d80151a8230a42a880ef028e115c01e8d5708f207840f181d7091212042438d4d189634ec6508d45079a031404784a90eda1bc441a93911a2633e483e82e707f500f601e8cbb0a56351a01ec033012232840ea81d71a76355c01e8c65028e02cc22b80731a8900f601980911942074c62580151a8200f46a683cd1976013c12087310e325302048c0151a8200f46a683cd19760244632844b04824b1404b4091802a350401e8d4d079a00cc0278551028e115c0518c4b03be34ec04880b3828e32ec614907d0c62156c16b82188147051c22b80151a8200f46a683cd197600d40278c290aaa154c2a7803f018a41f416086310e16351424584830ab60b7416b8ce51a4e094c0824091895635143d1877b095100f60198cbb002a350401a804f029a00f42db8ca10122355c0f08c4b007e0314047815a8123053401e85b7194232ec0958027006600546a0804f012235141ec83231896077c69d817f07520672048c04f0aa615441e18d4700ba4d6c38b403d997600546a080351852154c2a8854f08ae11e4239847d08f6355c6a28045078612a43be87830ef61cc43b88717072201cc650803d18ca356c83e827b05ba3392039c0151a820f0c2a884a90eda1ee40198cbb03a6075462584fb1a7500f61fc804f0aaa154c07386c7298207e40518c4b251a30d2019ccbb002a3504027855100663534903886508f6115c6ab8d45078612a43bd871700ba351a019c0332432319400a8d41009e0f3422582410e621d8c3d28701094e025c22b90b7194100ce90c8c65002a35042a880331a9a0f34294844b0482355c3b787630ef61c0404b93d11942038c85b812f08ae12a46a24033985200cc83940159a8e00f40398015197614b42958d4d10ca355a00acd5b007a498422b814900e648646328031002a344c6a380d50aa615442a7825907a608742c58d4d0fa2149c3bd8d57075a04b46a240739a8e005468985510a9e01cc3e18d5b04b20f4c2c540739ab61ea401e807324c2115c90c8c65006200546898d4701aa013c12c83d3043a12ac6a64073807a00546898c2919760dac6938d5f0b6a46e201ec0151a2600f402a81d500e500f600a8d13007a355c0e581e300e701cc65d403d9942351c01e8d4d07a2149c0488d450166071c62591e90f1502ce6508d47007a353429383d1002a344c06a804f197603dc0ef8c4b1076023c63280b3028e1bc422b8c5481ef01cc68940919a8e00f46a6852707a2013c2a993ab08ba1dec3d184aa807b00546898c29029a0a2465d803d19420244632886b044100f66a380151a26154c07b93711a66074c43c8d3b08ae312c6a2828d274e4b7401e4091851232ec00a8d1304be023c048425f81ce0a2465d803107b605346a3804f0aaa154c12f8c4b03c2355c02e87170d8601140218d4519f2215c05d8c8e84bf351c00a8d131076097a144cd47002a344c2aa85530aa201540e481c7194234ec6258dc7051a00fc0478d45007a21e437780e301de1b1c0188c6484bf355c0f1807284430dac69340919896077c039c3691a75017e04786c28067160c6af401580e600cc00a84571976351c6a6852d07a2034c6a6802d1975005602f8c4b007e051c632803100e632ec6a380331a9a14b406980151a4e013c96a931b1ab5017e1108c3500e632ec00a8d270122322402f4221828e01cc6a3803301420884625825f216e06ca12fc147059d088665d814718ca353429687de82b715542a9812b01c61b0ca23403380e632ec00a8d271a8e0f6c6ad814d01a6013c2aa855304b60f4c0198ce504c6020c52280df189630d401f802f25a6021c10e86c301c604aa019c25b0066087469981471942319455d822080e7005469385510a9e01cc6a683db0bce08ec6ad8d9d04c633e4672815b240e051c0e481c718ca34ec62582c705221c9a0adc0330aa2))) (q (q (ReplayFast.packedGroup 6 0x72c0548fb5090e02dc08e88e101c639ac060807301221b72060c02f1f263f1c0a2949f00e6107404893b31c421b5c1fc92ae8153037476d8089005e02d47c98fc7028a00b40e58045078e03dc52f907b0db21b9c37e877101520fe406092191cd6527c9bc94451ea60b0411693311fa2157c7b385790b19030605a8f931f8e05141e3802f008a03dc83d86fd01ba3b6c01681cb256639ac9fc8457018103de05a809081833f1c1e38045005e3e4c0a2924e816b00b40e58d65024e18240608f6701ee02d47d640f7839605b49e588312b0e141434b40c184c24c248dc40b58182388406e8edb011e00b40e5810500a20a4407b80b50de2219490c8fc71cd63f4409f83d51ba504260d38fca820b03247df40f7849e3f4206ec0590059030601681cb24c200b42818bfa805b03048be938b005a0a1c0f080c5a6a606ca016d38b1db605340168f0f1c420374735813b01ce03145248fad06d23dfc7df93d90de21bec08482c12369031644f8fad03c62192060c02d1e1e02cc0628fb501824df476d841d1c421b1409d81471cd503060628fb5083a03dc7e380b71e1e00b405980510182384c54540f79e1e3e4c0a080c51f6a02cc9c58edb03f21c5c376841d18a63882062c0c527163b6c06e8e6b1e1e04ec018814d005a02cc0fc87170e3a1bb47df8fd127b222cc70782591c42091c7b38f7f2742291206ec02d028d03167e383c71e1e02cc7e3814303f21c743c8842d1f7d03060488fc71cd600c4787814327a900b623c8fc7090e3ed41e38f0f08ae02cc8be802c816f0f447df40b381a63efa051c00b1d4a3c3c7c9814106060462048cf9304b63f42039c04500a210747da40639f7e0f4c7e8404f84a64f52003c0071fa100f60d18fca800f1dd43798fbf1bc6033c26480071ea600f40278fc71cd64dd475280ef031a3b6c9ec8e21038e46e2003cde31f7e1324031800705c60542031c6e91f7e378c06784c900e60f6c7d9840100c501ce7da826700e639ac17191ca80e73f1c7df8de3019e00bc09f8e0f1ece3f2c03981931db501ce37993d92a5a3882031d3a900bf3b6c02cc1931f95001e3ba80cf1cd60f041ec83d71f8e3ecca4f813f08020e541c7855f000e4dac838824f1ecd013e3ba80cf09920f04070803d1f8e04fc9ba882d10b23a940218fb5076a3d9a01ec3c107b20f6c7da8fb306ee1004a2f403598d64aca019c2630bcd005612c80d1160d00460088031005e016463240119a8e018c65d80d30066350400a8c83009e154c0088d570a5607e438b871d0ef61e4482380731a89004601e8d4d002214cc6a94011806a00440ed8063197600f46a68d471aa6357c0cb84cb18ca017c69d865f0431017e00a8c830d4e148c20e845700be3512039d3b307f251446ad40358022351c00a8c831896024463280e50146021c61a819b1aa500466a380151906328407580111896023c0514011994200440448c3500e61be43878063197600546418d470066350401e8d4d07b6168c2f685f91aa610240d693b318ca351404b83c500be113c01a84650f2a355c3d690510a6612fc6bd81671a4e0d9c2fd407380c632ec00a8c831a8e034c01e8d4d0082013c38c870510f601746ab841d1abe351432f83c51a4e0c1c36b401180c632ec00a8c8301d601042aa85530d8e004438c87050e2621ec0318cbb002a320c0758d47009e168c2fc85a500ba058c0b290d121be12fa031c0331a8200f46a683db1a8e00546418041009e15542a9815700c632840758073186a00bc06780890d8e1b0c37180b31896036404182470dae0f149d491e91a8902ce00a8c8301d6028a039c1a71aa5018e0198d41007a35341ed8015190601cc22b8dc10a8214ec6ab846500c501ce00a8c83006635040c68c651a8e064c02f80639a8a316c9d985d5031e509a02fc5530aa2393201ec05f1976351c01e8c65002a320c03180eb02c1018e6a3805f197600f463280731896018c059818d035e3282031c015190611840318d568167005464180410aaa154c410870501661b1a039cd4700be32ec01e8c6500e6028c059c02f0355028e0648015190601040514073807a060c632403d802a320c020803101ca01cc6ab803d00c6312c06480a3010e023c61a818f1941028e2aa8553235900f60398d57002a320c072803107a201042aa85530aa21f9464587051a8a1b1c6a981a7186a021c01e4073802a02dc6414063802a320c231841d1a89017e6a3852d01a60f440198d41002a320c02781f90e2e1dec02f8d4527660fe493f405f8aa6154423183ac806700cc6a34035802a320c06985530aa2115c64591011a8a14ac23a8d568067154c2a7803307960e442008c351aa600d40d38cba806b356c069854f006a0e1400a8c830082013c2a892b9049e096412a8cf91a2604446724059986a06b46a9403380e600cc65d81bf006a1d8c00a8c830082013c03180590146344a02cc015190601040278763006a018c123805f1a9a02cc63281530ede1dec2a985511a8e016462580db1ee20a1202cc05f1a9a02cc63281530ee61b9c3b7877b006a03046a2805901be105c61a40c18aa615441d540b3806a1d8c0198cbb00be353439887190ede1c0c3bd80151906010402785550aa6154407286c30182018c05980a31896344c0438c3501be0314693882907b20a12062c253049a) (ReplayFast.packedGroup 6 0x7c752804f02ea14ac7878059004e39ac37b87030fca119427b8fb507b200ec017905b12c1013e00f8ea5007a3f3c0278edb005a3efc0138e6b01ca04cc0288f0f02164ab439686f708ca1bb43818fb507b200ec7c9884d05ee3eb47b381cd047620dc7104059803e3a9401e8fcf005a009c73582c1081e11947da83d90076271a027c0271cd6007c7528fbf009e00b401e8fcf00a23c3c0e08e21019222947da83d903863eb439682f300763e4a028c0e501a614ac83a404f807a3f3c7df81750a560164787403d807a00b400f8ea5004e39ac072813302164ab437b84570dda3f2c0278e2103364e7c6f1404f8132076c6d3403d805a3efc0138e6b1db600f478780970dee1bb40278e21018a3c3c0f28fad118a4a2444f404f81a6314a01ec02d1f7e126476d801f1d4a009c73580e50266042c39686f70dda1c3402781cf03a238847d6808f007a0d44627404f803e3a940138e6b01ca04cc08586f70dda3b6c2788175009e06ec9a993d91c41013e00f8ea5004e39ac072813302161bdc38692ad03e6069c2988de30f7e00d4044909d07fa1f5c0b2403d81924da2016cfbf003e3a940138e6b005a02041e083db07b23ecc7da8447089a3f2c02787e526b2119c01e8fd11f6a3ecc00f8ea5004e39ac0998d63002201447b392ed11063d4a028c1330062246437c8883240a002a027cfd11f7e007c75280271cd604cc01887050e121be401e8e0f10b2212c7b38f531f26082400582c104c9001e0d38006807b034c06780a91e1d00b600f8ea5004e39ac0168dc108ae00ec01792a8807713242f4402f804e455c01985e8805b3f2c0178edb1f7e3c3c069801f1d4a009c73580e50336378c016803b113e44dc7d68c491c424e7c37886fb0e0e028a01dcfbf003e3a940138e6b01ca04cc018804102b235ec03188d908ae3f447da811b0e1241ec0a7824704b238845228f7e805b3efc00f8ea5004e39ac0998fcf0a5601740ba87df0e2e388438181d90fca4d647d6845705e600b2017c02702ba06cc78780271cd63efc069801f1d4a03940998031005e115c08d91010e1214ac3798fcf08ea3ed49ec88b31c42091c06b84b2805f415c9648d7b054a44da016cd7b1f25009e01e802d004e14dc7e540279e1e00b4278803b004e3b6c7e581ad1bc645f404480cb005e007c75280eb1f8e04d402082390dca4cdc2c4937303f2116c24e804f0e2e4f547d9870d07fe0e1c0b281630d8612fc13682af046a085c103404f9f8e007c752845708c601cc7da403b805a00ec2998fca80773f2c78780b302a600b400f8ea5026a35940cb88d91db63ed402784b9120a0f047d98fbf1fa2220c7a9803b1f26096c1b592c31efe1e846f1404f9e1e007c75281971db600b40a988d91f6a04d422b8e170e0a1c240d690fd0f02378c0448841254a0fe425d84ef20ba52046428fb2805b3c3c7e780a71e1e00b47e5801f1d4a04d402081ad1bc600bc06581f90e361c7403186db003e3a940208d651fa2096c4168f931ea600ee2ae92ce805b007c5dd8fc71e1e007c752813500b6385c76d8027832e3f2a00fc02d00a2007c013803b0a9608e201dc027003e013c0288f0f029a051c0958e6b01c602cc83a402780a23c3c01680a71f9d007e0288f0f005a3f3c05380b51f8e014478780b300be053402780511e1e35940a38d33025600ec7358edb004e007c07c80fb0c92452499d8d2d25ca007483c915680bf014478780b3016a3f1c7da8fbf078a017c24a40b580a23c3c0a18499009e00b47e78147293e01cc7da83c7104e1ea43c880bf1f7d01ce815901b26664522027cd6500e603047da848b090602d4027949f20fa03bc31882e70cc9013e0168fcf00a23c3c0398fc70a52013c11c40b5805a3f3c0288f0f00e63f1c2948457016a0fe47df814301a6376205ac0b501833efc22b80731f8e0f1c0288f0f028600b47e7852909561ea43c880bf81a610b2039c0511e1e00b47e7805f00e6029e2958fbe80e73efc22b847b00e63ed2027c0511e1e013c735813b005a152c23d8fb51f7e149422b8073878a0144787802d1f9e017493f871707f21dec39793a71f660dd4a15404f9f7e00b4028854b08f63ed41e2804508e611f478780d30a9214946b280ef05ce41f40d68f9305ba378c02f8f53005e013a02fc14d00a23c3c6b2814102763e4c4358e6a80a300f4028802d00e6017c7e38e6b027e115c7df83d11f9e149c25587a50df243f43d480e7288a3f2c88882c1034e527c6f187ed0c96033c7378007014e0fe469792f9045a15a42b54073a4c21dac76d80511f8e00b47e781c71c4201cc7df40b5a7663ed2039c52707a20324629824b0de9014602880558a823f2a028c0551db6014423d8fb508ae3efc1e28073038e388406493d921861c2c3778fb306ea43f47e581a71bc64f6ca154073805a014423d9073003e109406c80728153069c6f14073817e1092028c149005a014409481c703fa4b244534051a40e1dac76d81091bc603bc73581491aca071c0288e210186314c37880731f26197432b800880e700c4180813d01221b6c1e084b8805b00b40e580b51f26037476d80730a7611e44738e6b027a46247da80451f7e024405488811bc502a60ca8d3f1f6501ce03980a9016f378c0678fbe80e701cc6f180a9821200b2039c0b51f263f1c0a2802d0292)) (q (ReplayFast.packedGroup 6 0x27b43118c9f01f6171c0f9879f244642d41a18116816715b405941bba036199a0d7c56d139106ae59f84f31691067e80a9504832b09b41a48cb5171617f494e4135a0fe0a52034c069026a14a419f41838a9e060a0c8c04d1605063e5718b1712ad063621b863d09ee18ac8eb87952399042e0738b83021506263ce879f213a20343eb859f0031060e322817a808f172c023417b8c524c3a0b7c4cd07e905b6287946282c33f8c7f485291e31057e0a6860c82b710cc313807282af433c6de410d821a16020a9c353278a40c43d741518cde40548ff8720829f52c428c4147a62a26820a2d2e706c5050e26f9034827f192c286407980f20a2a088c083061e0f041608110827b18c41698544826b0c2477e4131806e013451c404b8866012a097c0bd121904a6199817f04ea0eec0954125824a15b45aa4125825e2d5c0948b390f8e04945a541298ada2d54094812f024a2d5a097cb1712dd04a65a58129168625bc097931d16ad04be097816f16a904be8a98b2e82532d2ca32896e824b049458a812f168605f41f8812920662ce459784f70c7a03ec3cf9055074a107c28b896e825f13d44b7812f06860c4c597412f824a2c5427a9473006e2b0c81687f9017e4054097412582622c840948124826325bc40f873f168504964b791990ff240540928b43262213d4097cb3921960ef45a941298c462cba092c17323321fe480a9033167213dc48a8a6a823b04cc08840f18bd20ad407884a5066903c60788171094a0472078c171025204940be80f10c6219ec82d915d237a0cac19684430702155c1bf888c824b4e1432587e70c620ad409287bc825b0ad40c486310cf60cc419a92d7114616ec05486a90a8904a609682b50252416c0fa90670f4248040de85371b0504a615a906702520cd2096c2b520ce04b43d081b2825b0ad4833812508ee04a69bf8908824b05c41b1411d86c611da08dc30d0226309a064c0c909ee4a1208cc2671135044602080310d1d042632386b52921041631d88b681fb064419b40fb8ffe20348ec40f987e213742ea90c508264d4c07e40f78f2a1e5c80a87ff23b1039636080c10cd1038e6e78dcd0a4e3742062c0c5132d037626784ee81af08a47898f111e2d034e20a89c881932aa42798aa0818b043c27c898c81831b043f086c1018100ce25a86c10a7600cc11d84c9003e22642528212818705bc2a0800f0a663dd424c885b0186137c0628c1117ca2f148df8e15184503163e3885b0d82126425a85330a82003c06184df01924dfc06240c9893249e431e80c906ae1f3c8b187b10f3e11a41d288be819318f40648a17151a1774367834f2a7a08cc407914921022b7c65f40c9893217a431e85e1117e4d441d2952d210e45243ce879f0cd6427440690130bfe1a92062cbeb021e2f248df8bf48187150400787c70186137c20a80c30a82003c29984b509321b0442d87c709be38540628beb17ea043c5e48a2d086a153c313838d0096113c10d8799094a2bac3c392e704f22dec63e8b3c818b19bc24c84f924f218f41ab8bb7181228dc391804b054e085410d85e90b5e2bd471588290d79030e2a0800f0a663dd424c86c110b61f1c5f28bc517fa137c21989c91c2a308c0178a4b0c4e0e342278795094a41449738b5b22662e6a060c54d0a6e152a05fc63d086e475c3fc86850b26165c8e440b7893618f427a9055077e1e742cf940c816b09f491e820b276902ce1a080068153131c1f440a7993224f2051c71f25421a12048c6310cc101ce3398b1280c719e40bd4003827e000a030c64b092d017e33d828e80bb185c1f6405b869a193202cc3cf04f5015626187ee80a300a4107404f8a3a381201ec671044500ee3098230806b19ec2d6402f98460134608402d8ba21032013c04d1389007e30489b880233ea47d28fa31cca3e847cf813f024a0ddc46e400b895e1242003c007001602cc787400b800e3f2c0d380b6800f002c7e3801f1d4a009c73580e5002200b4710917d1f96001c24d81a71bc621f44104007803e3a940138e6b01ca04cc085800b1f8e007c7528fbf07a2009c73581330062010437e907b0122002c37e80111f9645f400385e8805b002c7e38011005a3f3c2938fbe805b00440058fc7004e39ac00f8ea5005a127c25192ac805b0044005841d1f6a3efc8be8fcb039e064c06c8edb034e378c017802d0022002c7e380271cd6007c752803b01ca04cc018804101121b7401a837503d900ee123809102aa020a01ac031273a4f5a017c0d900221494a50402d8016007c75280271cd604cc7d9949f080200d2008c00b1f8e00b47da83c7004e39ac008801f1d4a03942c7402d80163f1c0138011005a527c9d983f91f7e0f44017878f085100be0058fc7003e3a940138e6b02663152016c01f1d4a009c9568e6a8023002c7e3801f1d4a009c73580e500820044016938f1f7d00b600f8ea5004e39ac07281330022042c38087ab00163f1c03084ac8023002c7e3801f1d4a118c7da8457004e01cca4f400b803e3a940138e6b01ca04cc6b18011005a14940178f0f016600ec83a81f90e2e1c6438186f90fca4d6400584330c560aa4182930b0e8e0b3412a8fd0807700b40178f0f0166149400f8ea5004e39ac09980310082018c9ea402f80aa00b600f8ea5004e39ac0728133005a042c7df803d1f9e) (ReplayFast.packedGroup 6 0x10fc268802b11da027a00dc53d10e5005682687ce8007000cab188ec8007535c28b8655000205bc00a800327c5005633c83a68007196c32a8001035219e40d184390c82133c32f830b061a0b0425d88e503fa069c1e080550006005401a801b00823f147338fb704b20354088401b9c7e39dc00d8dca8083118408092a91c9100d67bb8ed102023a5200ac0150a4e00d47bb40159f6e005474e403580aa03542938fc51d3e399c12c811080073a8c6f08fcd1cd23dec7dd80cf04b20472000c001006a02bc1bb861d104a0c7c001815503a201740d488d280070004057803506ee0bbc03b84390882535432d86550cf223e40b9861d087e0c4425d865f132643b41c184c7099a137c27181b1073603348908df3262a0e1c2ba8003008207e438b871b0e3a1c343bf879102ce10b476f8ecb00b23b8a020cc751be603344c9806920d62d8c0208397118501a66f98f2f03a63c9c0808ec4800731d46f980cd132601a4063825101fe000c02081c11e5e3c9c79088751d89000e0718e831d0238e40018e8481ff01a407f8041080e14ac2948eb081ff094463a8df3019a264c0e080ff03a637a47f692c31dc10e1e33c82ef230a107a1c1d4d700690e069079239149d0dfe336921a86ef4a6c01a40d38ada034a06ec56d01b900be2b6802e86e715b421343658ada4ff21b1c56d21fd0d4e2b6900e86a315b41b943478ada19aa1a0c56d20790cfe2b68b18867b15b460a43378ada248219ac56d18450cb62b6891e865715b45a343298ada2cf2191c56d154d0c862b68ab6863715b452d43138ada26b2187c56d153d0c262b68950860f15b44b943058ada300a17dc56d16f50be62b68acc85ef15b445a42f58ada22c2179c56d136d0b762b68b8485b715b45f542d78ada3032169c56d17c90b462b689a2859f15b454b42cd8ada2d3a163c56d15f90afe2b68c18855b15b460e42a18ada29ba148c56d16b50a3e2b68b8c851b15b45f8428b8ada2612144c56d17790a1e2b68aae850b15b455c42818ada2fe213dc56d17f909e62b68b9a84db15b461242658ada2f1212fc56d1495095e2b68c1084ab15b41a042538ada2b12126c56d12bd092e2b68aea848f15b457a42418ada279a11dc56d160908d62b684ee845b15b454642298ada2652111c56d176d08862b68b24843b15b456b42198ada2d9210bc56d1785083e2b68a16841315b44ec42078ada28da0f6c56d145907862b6893a83bf15b451f41db8ada28220ecc56d1811075e2b689c283ab15b455941bf8ada2e4a0b6c56d166105ae2b68be0829715b45e441398ada2b8208bc56d1445042e2b68b7081ff37cc4c9818503a607640b387110db609447c4852d1f19031e06380ff0082070479f8f3d0a5a3bb207fce8d1d1614b473e40c79dea3d5c2968f58815f15b41a08000806b15b400080350681029e7ef8fd3089639b202ec815274a084a01ac65b00ba052c01a405d82fa15b432f805d128e24fc4a886230d6a254c360817524721ffc3fc8797202a05b44a4892509ee18f42198c9f24c6006485d815106d2168416284b0810b1b040ba405d80ba1ad400082ef06c6431c47187f5087647bc13e83a280bb44842b680010d6a19e4180807706c643b486388e310563ab4278861900ba16fc08b8085134a258405389c8810b15b42ee950f198a202c14e86cd0d0a24ea02ac0551d3e04cc7334055827236ca01fcddd1da6386c4548e98802b149c09c84611dae2bbc6ef400587462442000c6c10cb6197c0008691037e05f4a1288ed06220bbc03b867900aa228c96b83330afa03fc47684bb090a48f405781ad251a4edc13280851326031c6f9803f002a042c74d816b192e0014481416b932606147468e8b1cfa075471d410b9be239d42698e78802b264c020810b002a3b040c28ec2802b010476a81851d9a391c020844b030a0054763410b808211fc075816b0e221c4c36d882d04b2396479d8f3f0896042a01fc47f1be6031c4c9803f03a6076402081d683b3392c7628ee31dc249c477341d781d605ac388870f0f4e1b6c38c8f0d03f23d441288f8d1f12126c52341d383ae3a1a01fc99303a600fc0ebce7b1d6a39147558eb903ab039c93b403f807e38a47008ddb1c5d00fea798ed8800b010401f80051bda37e493b8df683a7381c76294f31d0d070612c8b62837f00040be88ed000201dc36088a3066603fc45187e30cf206fa07fc1d120c5000635a86790caa196c32f81c103a603d407f85590cf200042ef83f10aad0006220802505de509400084d906ba06747d18fab1f4a3a6473283d101aa096447d804100624a0c2af8dff2286138c1d141d383820bbc35a86790caa196c32f835d033a3e8c7d58fa50d223dbc06a81d3057e18642d9843f0c823a640208139090a48f41ce826505423e7a0e9c2ef00ee00a40108485247a02bc1ce93151221070634888ec837f03cc0d941bda10208cc89141438ada506208bc34f280103ee07d89f5022e1f1c4f84117822e27f44e685dd028627cc07d89f518da216c4f641438ada045c4fe80fb13ea27ec0a189f10c7a1fdca3489ea81f7045c49480fb13e206f4a8e89f2837b27bc2b689fd09ea27ec07d89f123aa18ec1de89f881f715b44fe89fb0c7a06f449480fb13f906f64f98a7f13dd045e58b892881f715b44fd84f70c7a05cc28b881f13de)))) (q (q (q (ReplayFast.packedGroup 6 0x231c92588050da6007c79680438d823e740a088c701ca402c12d804301be036c7ff8deb1c660f4c1064043896a03c442d86c10bea32a41318f6b04fa3d7402194811fe215840c2899f129e032c3119432803f0a6c36081f3003e0dc41a1805900c64d8a060c6c110b6030432e84b50cae0264a4085e911e6426a088c6c1201104060888101049a07d4114863105a2191c08482f321261ad45bc81d6822313c47ba4101a126075c184830706060aa431a81e081ff18ec29c40f78f8e03da07ed50f129503de0ba80f701f21fe480a89b501f21fe480a84f52196545c1de897081ef52ec07b40f9a4721f5449740f781ee202c366923912f2408c4b340f7a6c2429c1de844912e103d60348cd88043415c01040f3962e2882078c06f03fe1b0425e40eb8c5e00d206ec339000d03364028813204d01be49780f101d624c406e893d019a188c38f86810ff21eb440186d10ffe1e5c01b854f086e19b403781750fae13cc9318e2300d60f940798927261603ea079c2c1002e53ec07d40f181ba424c49e40eb81ba30f449e40dd81d624c406e80f112650376079892d0d320374271817501ea249c456892b01ee13c4a2980f902ba469c01b40f78d3203740ba80f5124e22b449580f3125a138ca3794be81eb1a6406e81751262221ca34892a81e724c4497863d0d32454c85289330ff20374828817528d213fc26f892b28a60d243fb815d063103c68a9892e81d70ef449c863b0bb224bc91c87f9202a045484640e382fa48b206ec93d01ba24b4071863709e224bc91c87f9202a543c49240e3927a24c427b80e31272432c40586cd247224ba071c93d126213dc31e9397074a2494a58880d0f3e415449740dd927a171c34287f9202a0374498863d08a9037606e863b077a24e206ec5c70d0a1fe480a8454819b042406640d582fa230419c812c819f188c11c40cd962e24ca063c0fb06960d344ed40bf92b625548fa8956800b309c1858004815f0d6c28d4097869a0a82038c871012e03ec0928071069e365468582a0812f0d2c1a689db050a297455a83031a1501ce09d86e70df6159404b862b01d61b9c37187070e1a0bac43d816302ca191421b82a900e62074a3f40ad8a9e056a053c4f9017d027e31180f708a101de2ee80770fee1fe42f58682813318bc42d93c7224209f48b983db0cc620f48f182d4810b2274405926b21a6409a03dc4f509ee0b6a03bc26f06aa177434f4069a13a1b342eb4063894a03f4197405d867203c202cc6b70a1101568d8829d227d01060208b0a808b42b428c4041808a27fc8a4823300822d9c31f82490a3101160208b6709aa17644ff804116ce086431f834d293a188c3e74041962e25da01ac66700021982008c011170e2d24157815704ae28e4a698356802321c401a8af706722aa415a8a39053a095c2e4801104d210bc92a8356806b28e402088010e7600d451c4041a05a095a01acaa904ae172414e93eb04d6302c19d827e80630aa4a254025a18e0ccc1988275057a0eea010d2c90549007600e81f30a3a0fca00ec64b0cd219843188f2d0bd205548da400b8a0e002a00bc0e717065112008c1452455001630e844322d6419a001c5350002195432d865f0d6a148c00291bb002200541af8002802b164415a867d28ea0372008c099083a124c30a843d0e5608d42d582730315001629a86b50002148c1de86550cb6197c48d84db26c6001442e841d0022124c30a82350c363ab2008c127088a46e46b68d69198635dc6348d71004a011401886b32522093c67f40058a46136c001d363046a0fe42e88ead07ce10841db83b10a2202b4994820105be201a000c0110a2a000c33c80050022131c079865f0caa000427184cb027a06cc9468619002a0adc33c813d0b220c2c6f7835d033a08f47d18f031f4a3b4c70d80790a5a215200ac5df0c3d004600080030cbe004400d8017002a1ad41af936301ad005600080030cb6195433c801110d216cc320801500370ce445140178006196c32a80010cf2004443485b30c82021400ac85103d500460b9817d00220d6c32a94b48023197c360800306be4d8c06b8174800b1b0400180010caa196c32f86b5002200149f688c100c60c7416f827d002a05cc0cc835f26c621143da83a1014e08e200ac8730042135c9fa81b528425092002c00111820012008c67905c203d417384390639001635a835d0a2e197c00186c10d6a4d8c357817480071b04000800500060c3486e9424800b19e4000830d0cb6000c32a865f000a00a40108025003a004400d86c10be6080c03d80350736005c00a82250ae1005e4608940802b00a4186820300f6008401285f3006a0e6c86e8015002e06844884017814e005c3e7401585be0b8c00a40358816222c1be4015a702029c00a401b800a0044000800311820d6a008c65b0caa0004186830b25b216cc01486790042007401280030cbe150c26784c70346080c9df807b03520e6c96b8c3f0afe006c1ad8010800b000c000830d000a150c2f9885d0352068c0c9803f06b600d201fc05f0fc6228a01ac01b0cf20004186865b0b5a12ec01f401b800219541a19213296a4d8a002c0010006195401a8591128219e40008003003600d426c8655027a0b54186820300f643742f98d31108a09f400240358006000400d8873061a217486e85f30882) (ReplayFast.packedGroup 6 0x1c2a182348203138c27481f513ad0346278863100ea010c01985c90faa20043ff873b0f2e034400d84df12f601044bc8175235e188c4c091cd0a320e1468182150ae10346021800f046900c682890d104e248d43b383450606412c018929706da0344073825102ca0a8c38a40dd8c7a13dc0968b6e81a7010c311867e80eb00cc069804300ea05d418893630a26202c08080f701ba188ca69944d0bee41644b441018086269450a897481bb010c4d28999069213dc2c240d38622174a03ac01f0087010c183863f02020d3408282d102ba0c4c03a822901ba0bcc06994ae81bb041c06e81d705a20c1c082815d062610cc0a188ad0499041e183810501ba075c168815d062601d411484330286058c12640758cf6010c31f85d1020e20343cf885b02ea126c27b9087074a0f9c03a415d820a19ec0ae8631056a05bc325867d0b5505be3e38229020a0574168830702c7010c1a6810102ea30e407182f282bb0b4406e81d7020a0c1c1268143086a52ec1794143808618fc33787e91016041a06ec1e104fa010c183863f0612462c06e8248820f010c1a6863f25f60c22082c30705160abc021863f253e0c2206ed149028503161bc9395037501c60338dbf00b601c404b89d50b922ac415a863125ce0ce4a39826904e655041a18a6922922ab45c4914f101e2aac39d903e812f1b0406e407180b602dc02d81631b7e01c402d8aa900ce276c3ea87f90f5a29c43ff879f01922a8432287d707ba51cc07083a520aa2a62038c067018a025c03840c580b602de19c88f680e3019c6df8070812f13d403480a700e6202c082407194ce274c3ea87f9202a545c5b083bd0191016e062849900e2016a039c4f501e901c636081ff21c9016e08380c500ce36fc1c087ff0ff220143a490150da601cc02d815d016e297453880970c4a4a5c154904b067601c205bc0b702de2e2c082c1050ead05be5338a5319d2412a082c62309ea10d4082951714da0ef4532415d83062ac20a2ca9d0472454c55140b78936029c1ab4073820e019c1c087ff0e92019c6df80b714ba29c43128072816f016c3fc90150ffe1d4c3cb80670b92060c0a28a4d016e0d0c4754145900a1b4c3fc9015069a545c82584f729762942083c10701e2019a083c0671b7e03ec4ed89cb018e0e040b79258818b019c6df80c514ba29c40838144818b05ec0b3806702ba17240c180c500ce059c0bd815d0306172481687ff0ff2200c3cb8753202a1b4405b8343069a14c46df84f117fe37120c1ca5514d252a492c902c82bb059c4ea817b139603ec1b784f502ba274a0bdc16700b605144e5816f80b6275402d816f02f613d44e9417b9b7e019c4e980c701e905be03386251b7e057411580fb018e16fc933415d89ee52ec4e841459b7e276a02dc0671b7e016c52e8a71020f189481687ff0e9201ce94b821504fa01ca02dc0670b92016c52a80c59b2a29340628a592292462c13e8a5716ea1f743fc8a53202a52ec0a29516818b0574854405b80b6019c2e481711b7e40b43ff87f90f2e1d4c80a80b7068652a41b4834d218e03148a48a6d0bb218ec86581071b8903168c59077047a09f4130812504363cda05bc0670c4a42a405b8a69194e2ab205bc0670c4a2e2c05b9301103e08aca5d84310b9a335c06240b794ce329c552405b9b7e0dac1b3809700ce36fc1c087ff0ff21e5c80a80b7103e08aca5d85cd018a016ca8b8a55028b13dc52840c594d2298c5308a65235e049205bc0b700b629a45338dc501e902de52a8b8b14a5025e52e830314e101ce55a821b14b9019e104806728e60a841ac828500ce0ad404b830f02e20ce497392d72a8216ec8a4832100e618f4487880d0f3e1294360828709ee41541674073874a0382033c0671b7e0a12033c097061e18f4337831b00ce0c8c980822b08620a842e6814503a9019e04b830f0636059c14384f70c7a19ec21b818923ae1cdc3ca80b7101642748d187db0fae08b42d385a307ca16ac05a82cf03aa18ac0c6849b018a42d42288db100ce01cc45740b780320d1c9cb83a5016e0b3a0b3c6c103fe439406194ec812f42cc150828502c605c418d809708ae1f1c143816719fa0c8a0b3c303055218fc6cf84f52a2e20343a48753052e0bfc0ea92ad0595058e325892282bb188c527414192b626cc1818140821b184408640a9899e02a200dc17d0035046e19c811a82b7190c14f41458a9e05ea0a0c2a9052d04f60b9813e8277244ca19412d8b26488a088c1111a49049e8cb857a823b0ad417441158336521c11a4111a592090a01cc3690ff500be1a08011005e029421a803903221d645ab8ab5166e3082070c85f084100360ff800c81bf0cd412f821b1285036e21b818281970c3c13d80cb04960ad4194863f0bba0dcc407908102e20ce496b81ed2a82345c8a4828081970ca43f981ec818b10d431e849b0b6103062eb8356809301241fb406f94e213dc532406386c614641a7827880b3197c2f480e124d220a2021c101035d00ce03781e0801b030c006401f8f8e1b0442d80070182007c02180e50a7617a47ba811100660312021c6c10bd2216c36080070182007c3e79239100a1b4c3fc90150536010c180836d0a920d0c2788059128a543c4cb40438d82001c0608f2d00c6010a060c1a9001d007e00f8063896e039200fc6c10182)) (q (ReplayFast.packedGroup 6 0x1b457c871f01b61ab408340db8682004460b8b5117e6290406d8afe820f52a4a56406d80da0b1a082c71f15f2474a080c3f103dd03fe31784e081fb01ec18788cd049503e621a84f5129903c62cf85a705560d2415c831481df233416740dd81e2290206ccaa500ca1352034c0d90ac5010603885188067003c94d86070c1e00d2006c00f0066003458b826480670324006803315b2286481688010e7600340648a8f0066286429f80ef05b100ce06e8041006605f4064800d06720ad4a4991b7143214fca38834304d22472019c0330192003459380f900d2037402080c9001a0ce456c8a190c4a0c0c02a8a8e81f30324006945880670324006945b019200340198b2681df0cec68140338192003407c88050da603bc087803315b20c0c1b680c9001a51c2019c0dd008200cc45040ef819200345df8bb901ba233c46887f90f5a388c3eb83e307ca03bc07bc2b1056503be32280c9001a2efc5dc84f30b2a1f3a06ec0c9001a1f3c91c87f920a22c9c8a58a8e819b434c977400d801e03dc40586cd001a033406e86250faa2772066c0cd01de03dc40586cd02e2003419c82b525ce228496b85bb2a8203848a4902b22421c7c34487ce81f348e43e740ef81de03de06680710bba0d3c97f94b1214e18f408783bd164503be00680cd02e248a4038880f10161cec36680dd0c4a10444ee811f04f90376341800c81b30d3c03840cd819a03bc06680c1008200343e7915300ee2a22066c04106920364020800d019a436ca8984fd1015036606c810f01ba13d400787cf01ee0ef4a8e8bb481ef003407f804081bb01042dc800c81b3010400680d909ee16e206cc00d0f9e188c020863d0d42202c28980dd14250036107800d0512088406c804129b2054c2ec80f881b303dc006828904420364a8b84f109ea006c11140d9901e420411682210c7e345c06c824881f313dc10b83bd021d03de10e822d04420d3431f92fb101a1d4c8978ceb01b308cc06c400d84420034077c7c7021d003600780c1044613e4a8b880b205e203c840834d041e44cc020822d0bba435c3f980b1043a0ce400640d9a292085a006c17103fe142c0f492d7001a108c0db80ef0941034e324803480170d740ce800a81a30a4427b8328808b405446d80448183519400740bfa4720d5a044c173001d01663d887ff24720302005c0bf0072003c0f880d90c96002c0d381fb00b2123c300928b09c208d490e8ead04ce313202cc039001e07c406c84b300b202fc00581a90346069c22b8ed31cca3a646ee81332552022495284e50976098c75682348017150c00540bf9fca003c01c81ff017e00e476e80d100c23f4c0698de5034a3e9a069cea708ae3f640448875275a3f7c37380590e0e3e5409b82ea81a33ab4a9b948905ca39c43d083b12036080205fc00f162e02fa064cb17001d02fe01c81f31d4e514c05f846108ca3f7c7ea83d91b8102fe05f80c917e60a3454e87651451032606484f504f642e451340bf80222a6c5f382db0eca289a057c2551f51027e0b68139059e555467582330b0e05aa04bc071001d01d639d8d0280db0d0406581df059a0c1406d833c8087003c58b835c807307ac007403382e2003a013c15f03cd007e12f81df022e081c61c820e802b10e4a689306801f01d40578015001e009c04b897a801f00540578043003e05d4007895712b248e4219849b0c7a13dc3ff87f9013e1e7c80a846d2a2e497a013c015015e009c00780d30086007c0ba80bf01f220043ff873b0f2e00cc01c85c9224209f41c282151a06251c8e689488073010c07c87f9202a1ffc3cb88010e7600cc38f806d117a18f427b90bb0b4217744a3843324c600e40a882c504fd02fe0be867909c6130c2d54015815e009c00a800f01a6010c00f817500ea261c4d289af2472126c3ff8797239a0e1489089c52a4e265c2e88e63103502be00a804301ee25d400a804301ee254c007896101a60c0c1a580550065009e00a800f01a6010c07c87ff0e9202bc4b0802704fa085494b8974815f010c00f817501f21fe480a8015001e034c07b89d72a1e252498880fc804f005400780270021005600786b50166042400a406d81a2010a00ac0430d6a001c8ae831f1eea13c4849867701f21ffc3a48015015e00cc05f806d270a034608789ab19c6266205fc00f028225aa057c6770d6a001c8ae831f0b55005600780430b5602fa007c075001e00544c38043012e03dc4bd4097812e1fe480a80750c7a053a04bc04300ea48e44bc40158ba6003e021801f0672001c35a833902ea035415a867b001e18c400a8325012e3f247dc852b1e11025e2378522802b046c19c82b521ba502469888ed2455003e04b80af001e18c43258015114102be00780af01a1038e2ed813a81a301d402180f7130d025e007809700ea010c07b86b9130d01a63608006801f010c06880e300d213a40808339000e150c007410180ea010c4be8809008101a607180d1058201d40218175020225ec4be80690f7e01ac07c89790ffe1fe431187970f5a498c26087d7002f0f9400b41018672001c11a81f50a4648b40cb81930d16197c50240e389be138c0ba810101ab03540714101808603e43ff879700ea25ec02089790c4646bc8e68981070a4482068c4f1020203440d481930346001c08280011071041608080d10352) (ReplayFast.packedGroup 6 0x4054856876501f503260c981a9066218440bf817925ae069c0ff81f1021a04bc06441bb81ea06820cfc33f033e04ca064cc510469007e064801e80db03240364075819201d2046c0c90119002e064800a80df032403741278192049a065c0c9019500be064802e8023032400841ab819206aa0c8c0c90321055e06481568263032409840a581920292026c0c9009906e60648962836f03244d241b3819222ea063c0c9018d06be0648210834b032459a41a181920d920cfc0c906c506760648cde833703240ce41998192087a0cbc0c915c906360648520831703249fd418981920d020c3c0c91415061606483368307032419a417b81920cb20bac0c9166505be0648ac682cb0324538416381922df20aec0c9154105660648aec82a703241b041518192148a0a7c0c9167d05360648b1a828b032457b414381920b4a0a0c0c9052104ee0648284826f032413d4133819209e2096c0c904d9047e064825e8237032412b41098192250a082c0c9159d03a606489e881bf032451740dd81922e5206dc0c917ed033e0648b02815f032461040a781922f7a04bc0c91449022e0648b7280ef03245e5406981920d740ce80ae808f08d4804403580d2022c01a80cf008e01dc04b880b0d9a457c01b9149231609f204bd0ad01f501de1a785dd01b617ac05340478192011c034808b006a003c067807701ba4a6c28b881f0c0e183c00d823911de0b0a03bc0c900d200d404580cf293601dc5c783bd17e608e43fe8b5080ef01dc83280db0c7a025a06dcca5049101de03b8a02819f036c51e80c918360d3c2ee80cf2939036e0648c1b0c7e2d32053d1b1100206f48a44097877a2dda01ac00f008e01a40458aad012e14640538a550c6205cc1de929b2836207c30e860f11de45241bd9071006a35ec35e40a781922ac444383bd1539022e00780c901162ac403480410bc62752045c04701160266a8e800e81170324023808b0686526c475800e811703242ed855100d219b4023800f103e4a6c11c800d0862188c2e390a5215220043ff890111fe2fcc06e873b21021e5ca16826b053a036c14190d7224616a4102808b273e0ffc1ef86f108a603a4364406981920ab4143834f00d20afc853880f2102077c68b82cc80d3032415691490466077c124863f0599011e06480690622526c04c8047055a0a1c39982cc808f03240538c05077a08e40648ab11836188c91c8801008e2902053c07701be176405340df80ee08e45b7863b014f0ef45564069819202640348b8f29360a3c11c92390ff20ef40cf406981920264007864b124601a452081df1462278c07d848d047101a60648099001e192c4918041053a01a415682c7059a17749c1406981920264007864b124601040348aff0f822d42034c5c9053a09ac2ee8069014e09f410a8d0309624ba439b40a7820a2be431f84b1024a086c5604099801e037c084809903be28a40538a308213003c06f810900ee0512084c28d06a60a1c31e88ab04de202c81790d10599038e8b4800c8133037c02085dd00d202641828be70b9218f406791d28133037c034804104720a7413580df0132495414683530c7a1d0ca9e8233059a203c8a48293057d02662ee88010ff21cec84090152246435c119914901c60a341a9809881c70a7413585c90f6d037e06482ad180a08e406e85c924aa200439d80df171e01c4135829d1a06085413e8c17009a51cc15a8339068610ba06fc0c904720ab45f9802316a1011e840804701c5026644882be80c7492c84291628043126406481092592003c01083f10a2e522c94d817327de0034218861d23c612e46e09121029a07aca7a8343016202f447888bb019608ac0c392e700ce16fc11882130466090c9cb83a500c60cd406f838d12b9018e31e85dd25f6203c40690810f3e0a64843826b09ee077a010c0210212003c0688235001a009c82b92c90192026400f8063247a520408d838d1f2e3e047e9836b1e3607340e888a6803f076c00f834904bd046e19e8335037e06540ec402182120082087d0af22d1042606186c1001e041e0ff94ec81eb01a400740998cbe17a404c80c320ae43b204cc5e90b5e0264016800d2502426a04cc65702b20f6c25c885b01325202079d149204a3302036c25f053a0a1201dc67b0b3a3ab2013c00f02ce009c01085e8804f1964329803b28e6059c8ae867b2592415c01086051d5a08d401381fb1ee217940dc8226804f196432981710cf606d49468026807719ec007817102ce03cc068800d00da448413e92c91a6e00ea068c0211d5901b6007817102ce03cc0388dbf01a201b2079d1b7004223b2068c3f9001e01c40b38dbf0686034403ac075001a03cc07d81250436042455f40f3801a01c408d82a9020e00dc1a8854f021e03cc44a80f5145d043e008810f040d046e006807102120044123810f8c7e028a084c0f301ea4084576410780e20c0c10d805501e6076202ac62500a903ce065832701bd01d6006807100ea03cc06d87370e761eb43b48801020e0c0c8fe4107801a1f5406591a3048d03ce006803701e6041c4f4824113c2029c4ef410786a24a5a079c7470e921eb43ff915f0196468c10340db8b96340a03ac0fb0b9601d43d980db0022463c59f40db901e48ea068c0f313ee2fa410d862927d61ce439d874910024a5c92580d080db))) (q (q (ReplayFast.packedGroup 6 0x113c228838502060fbc8908019024a02bc1bf92151032064200cc02b006a013468d88f5001a02f48b44007800e003a004cb2919c62af2003c00900c2066c004806d003200e40d48006807300241f895510a2e05cc01a81610092317c01c401d9282054c7f3401980120224004941b001d002600e80350012012c004801d0032433c1ab92390ff240548538055272e42fc9d9937f001a08d47f8838d1702408c092405588922d1201bc56f25dd007600e80350012001c009801101a20034810803726fe036a01bd15f0ff21eb402b401d80320074021819b1fc5007600c937f0022015401b90bf006a0024008915f0ff21eb4007800d003a015e68d81b8806f00240928345055e1c7c01b80cd0d0901569bf80dd009a00248af8801210205343188c95030e135468b85188033003c004800706720c44020801926fe1c7c34288010e760154063834b053a09ac092917102dd01569bf8011062201040038339009a04c40c881250606015200cc311008200d4004834f0bba01cc05f87f9202a4bfc8538019008f0ef45a2401980320692004c05700ee00ac01a800f217e002400e807b008d007624c8035046a0072004d0bf001a003c0048077006a147401581bb00fa0c9c02c4057801e015c03f800900ee00d4015805d09ea0166123832b016600ac02c806680bb0174803405780ae002403b802b006a092c16d83291b3e052a03fc057001201dc01a851d00fb00ac06580fd05f501d6077813880af015c85f800c80af01dc01a802b03760c9c004824700ae0b741d9835680af01dc01a802b0376002427b83f908ae4dfc03a4009801e002401a80570a3a0fdc02ec013000d015e02b800900ba01dc01a807d00861a4a03ec02b006a008406883570216045c0ca800c80af002402e819e8013003c03b8009005600d403e807f1fce070c0e881c9039a3ba48048ebd1c6613dca798057112501fe0158343069251cc16e407d89ea40240e781c5039607447198ee91d7a3f9c0478349069e313c98980b880ef00d401583f1001e554494d85170c1e0184059806d033e3fa427b814b00420242036c04300c34a6c30786070a2e05cca0d83f12aa223f411588eb003622e40d885cd22de051c07980a902220aea02cc7f3040d012e07a80728067012c01990a7229e16644058af10d562e02025cc070b820362019c63b0bb2474c8a78bee805f00cc04c83bd0c96012c02c848f076201dc101808300da31ec0309121005d0166025805900ef07f4007405980962fec8b4864b2a224be4890803301320ef410180590105012e04c804b046a01b6a9b83b1006a0b248b48033077a192c7568d2b148a167413e805998f600ba025c471006900ce01a80330096530c1f8850f2aa252ec080894102a63ea478185291f49012e019807f0096003402c81550292018c07f8c5b06fa21da031c2e5034e487202cc033006a012c006809d0ba2192ca9b91690592048420d809b0f1209cc021819b01ad012e01a83f9046a01b402584f108e1012e019864b00da00ac025835700b2018c3a485ef0bfa01dc052818f04fa18bc10a90cd0ccd01de1868113024606da025c01123ea00aa019c07d00fe00d403b800d006602b4472804a815b01dc0198235001a00d4015801108e213c403185ef024d01dea118eac80db01fc03e88e5001d012e0158011031a47d48108076805701b4325811f0282012c09991330eba4204015862f0276501c68b812c80db00ac13e8141009604cc0c2817b026e050c09d918b02b64524096404b8056448413e811f0282003c0b8813b00da462c1359149025a1d5408488a125ce48a481585bb01c100ae094811f0306153c0a0802b0602012c08d80c9026e10dc0568133287e189c0a140ad8672047400792e7121223b2025c00f00560c04094811f030605040608173006a04fc09b804b026644cc3ad80ad0285012e19c811d111e050c10a804a805704a40c1811f0b8a153c0a080c9026e050c3138433287e04cc68683390056035400d87e3253500ae0998339056a04dc2198141030a05ec0c4811b004e003c0b892e702ce4b5c09d81a104ea00d4aa0802b093645241ba812d0ca208dc3a883e501ee3b3a064c64b0252060c08f81430c4e03240998923001d03260a1864b028219cc89982af0eb6003c0648935023503260a08435242a0322025c00d0936012a094c18302120504154811f060618d409d410da536003a073c81f001d03261de812c813b14740074065952201945b4408783220512012c3a5272d002e28b800e801307fc11a8087004a00240c99169038e002a043c025034e07f40fd8ead2a6e48746288c4d0c9221ba012c1a703fa07ec0e7802507ce48742108c5b189a46241eb923d04ce031203cc75916e9013e7328e991f3e3e94178823e804b07fc11a40098346064c0d481a703fe07f403892d7025251cc198809d02f205fc08681bb0012073c0e580790662182496b8311004a091411a8cb906ea50d411781691c3639946ee8ed31ec63d2c04380e7040a540a004c1a90252064c19886110c1219ec0ff80c900122fec0274129839a07440ff9169046904360fe81a903264b5c038833102f205fc09481cf0a3a01e60868027048a513c8768078825306a40c983310c120274a3992d700e207fc0fd81f3019204a411a94350e3e00bc3ac86810ff2) (ReplayFast.packedGroup 6 0x18fc0058248801300d400280010006004400380710c96248c006820701f62044004400d806a001400080030022001c03885dd0c96248c3f9832b09ea543c407880d21021d4c86b809f016230e428e80e2800f03d400240038002005c00380150005001e0038940800700d4001800500e6000400183bd000a00345008b110faa422c224400da0462d142f180fa800f000400b813d0006001401a804b02ad000e00b8001033e003475680030026003c28e80191ce245a408c80bd1091000e00380011d5a18c4325803509c231ec0298019252a035c00186ae80331474087400d8002005c00a800d033e0ef40028035003e006461c83e10216407c0b5401985ba0cac89d82d6802b18c432585b32066143c49a82b702ee0edc00a4017800a00641a480190022005c0078001000a0ef428e801b048e0b5c3b08322803700041de8005068e00d427a86a3101e420400d8139063630e40068ead24de45a200dc035000a13d407780f101f1006601a801700220b740028019002e06ea00cc4f505f20bdc17a80010d1a427c1de84d5021618ec07c862b246203b401e4017801e0004a8e80170032001401a873f00020ef4579863b0bb22dbc1ab4019800a00d400b873f069200043128085113a0aac40593c1214e1a6c04983bd1469005e0088035000a012c564800f00020ef428e84d5002e00342e8953722d203d4164841b016a00ca00bc00501ea4242008c00f2a3a0002005c233046e452411d40018022002c0068005006a492c3fc9015000213dc07a90ba80030044002803500960044000800b001a492c3fc901503490046005800d0002001401a801105b6052c07a8c388023002c0068001000a00d400b801106ad005e0028001006a01ec0058235001a126c00780170042400c07a903b1fbe07dc0ee81e303ca3b9475b88931c59005e0028035002303d4193400b800200d4756800b02a20b242ce400b81a23ab400585d1000a508c0218563002202f405d952d21da0a94301808104c616ac13b827d19da00a4095839f05ca398c90e81ad009d0046005804300023ab4a1180d107ce17448b48421002e4524008902b0832182c08a80630b56079c676812a802f17448c5949904fa316c99440119d5a17448a493931066487487682a50156180c04085ab00a209da005c0050ba20004013800b02a201c42ee84f11d5a0a6c33d85ab04e609a41f3803520ee45244198ae70fb243b4152880f101a202c13190810f3e1b3413e8d2300f206ec0658295016210841d290550011002e756829b0cf616ac13485d1007654dc8b48d0102e201c405890af2a5a43b40409149289e0314731833115ce0d0c09a92fa80030004073800c8003004400585c70002492c3fc9015000a019449b801a8023003c00585c700020014038875724ca006c8568b28801700040a5800b002202dc06a4011800a00d427b8001021605b4157825d059d002e0058005006a13dc00080750215002e0028001001e01c4004c11702721fcc0b640018112003c0058009000e0434008860f0c0e145c00092390ff2005c33c80d306f64b240af88e50365005e002803515ce158c0348045014601ba000c001004249ea004c00f07e205f408694d7098e205c086800500e2177401a8007000210fc0088019002e00343078607001619e433385570b7e00843118008802f138c1f5802c8023043430786070016001c0008679224209f400b80eb073218146e08011041616aa00dd0610069002644b88bd024a002407d400b821a0fc400586310036107c21f860f000e000433c802306f649ec6e0815f21b2003a011c4e724f5006e00d80428033503c93d4017a24210fca15927a802310fc22091e302ee138c0c081b4800b003c00c802b006a00bc311923910021ffc39d87970f3e00140a7849b0866498c8e68385224204948d7800d00220b0492f801709e2522c0d5401788da11ac01281ae802305bc07d93eb02c90016015802f0c460064002801102e2016c00b815906062e6406f4017869600ac01a92390ffe1e5c311843324c647343228103070a448400b82a9010e033c07491af217250cc00681f30142138c0da40178ea600ac33687eb13060674067941f22910046015803524721ffc3a487970ff2188c33681990022008c21991cd020a2fb41c2912101b90046828802b02b2058c94b8345289a0c5c9c38215006209f402680da800b00ac01792390c460064002801102c60bf40ae401180564b9c15a94730672057406f8269068617243a04005800e00ac01a92390ffe1e5c311802324c647343228103070a448400881710672343402f803f000900460038035005648e43ff87970c4647341c2912124c6040c21982c110061b443fc87ad01ba46bc4c1800d054e00dc01a8011032e1f5c711806b002d00de2e886790002138c1f582ed012a28aa017c175005e00ac01b87d5012d00de01580370c42029c01c827c806f1fe48288175006e00e610a80970ff24144400873b02ea00ac2e48d032266010201bc02b012e44cc0458d2300e20c045cc402f807200aa00cc02b000e0264008800f0a3a00bc24c865f002600640ba803700730234052818f0d062bec13e4037800e00ac04c8011001e147401784990cbe004c00c81750c96248c045818b055e00dc04b40198a3a0ef4015866d0c4648e421a87ff0f2e)) (q (ReplayFast.packedGroup 1 0xe0728001800a000c00780710bba000401a80110012012c003835724721fe480a90a725fe011a004c00f0002000c3258005124601c400482530482) (ReplayFast.packedGroup 0 0x80c100021f1c00086c10006009c06181070039))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29030 : (runProg 6 (evenMask 217) (s29030,get4 s29030 0) p29030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h91 h96 h103 h104 h106 h116 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29030 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R (R Z7841 u64 64) u104 104),(R u1 Z7 1)⟩,⟨(R u78 Z799 78),(R Z5107 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨(R u121 Z2930 121),(R Z6930 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4305,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1099,(R Z5233 u87 87),Z1099,Z1099⟩,⟨Z2228,Z6190,Z2228,Z2228⟩,⟨(R (R Z3180 u30 30) u64 64),Z7194,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z436,Z4671,Z436,Z436⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2431,Z6418,Z2431,Z2431⟩,⟨Z3420,(R Z7440 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z638,(R Z4973 u15 15),Z638,Z638⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6618,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z3647,(R Z7663 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4098 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z888,(R (R Z5151 u86 86) u106 106),Z888,Z888⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),Z5856,(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,⟨(R u57 Z2951 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z228,(R Z4368 u91 91),Z228,Z228⟩,⟨(R u32 Z1196 32),(R Z5284 u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2249,(R Z6253 u30 30),Z2249,Z2249⟩,⟨(R Z3234 u64 64),(R (R Z7253 u30 30) u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z523,Z4731,Z523,Z523⟩,⟨Z1476,(R Z5448 u91 91),Z1476,Z1476⟩,⟨(R u103 Z2447 103),(R Z6478 u46 46),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3477,(R (R Z7477 u104 104) u116 116),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5016 u15 15) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1763 u106 106),(R Z5666 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2729 53),(R (R Z6670 u64 64) u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3722,(R Z7734 u30 30),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),(R Z5177 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2128 121),(R Z6014 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7044,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z334,Z4484,Z334,Z334⟩,⟨Z1288,(R Z5320 u91 91),Z1288,Z1288⟩,⟨(R Z2318 u46 46),Z6314,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7293,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4922 u15 15) u87 87) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5481 u91 91),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2493,(R Z6537 u30 30),Z2493,Z2493⟩,⟨Z3538,(R Z7511 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z733,(R Z5041 u15 15),Z733,Z733⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u53 Z2758 53),Z6733,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3762,(R (R Z7759 u30 30) u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4233 u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R (R Z5210 u87 87) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2196,Z6114,Z2196,Z2196⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7117 u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4581 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R Z5380 u106 106),Z1326,Z1326⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨Z3359,(R Z7375 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z619,(R Z4951 u15 15),Z619,Z619⟩,⟨(R (R Z1603 u87 87) u96 96),Z5525,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2576,(R (R Z6566 u30 30) u64 64),Z2576,Z2576⟩,⟨Z3596,(R Z7578 u30 30),Z3596,Z3596⟩⟩,⟨⟨Z749,(R Z5080 u86 86),Z749,Z749⟩,⟨(R u53 Z1879 53),(R Z5781 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R (R (R Z2906 u104 104) u116 116) u119 119) 120),(R Z6845 u30 30),(R u120 (R (R (R Z2906 u104 104) u116 116) u119 119) 120),(R u120 (R (R (R Z2906 u104 104) u116 116) u119 119) 120)⟩,⟨Z3806,Z7788,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R (R Z7850 u46 46) u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5113 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R Z6945 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4311,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R Z5250 u87 87),Z1134,Z1134⟩,⟨Z2234,Z6202,Z2234,Z2234⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7205 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4690,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1400 32),Z5417,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u103 Z2435 103),(R Z6434 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3427,(R (R Z7449 u30 30) u46 46),Z3427,Z3427⟩⟩,⟨⟨Z645,(R (R Z4992 u15 15) u106 106),Z645,Z645⟩,⟨Z1720,Z5566,Z1720,Z1720⟩,⟨Z2669,(R Z6630 u104 104),Z2669,Z2669⟩,⟨Z3677,(R (R Z7676 u104 104) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4118 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u86 86),(R Z5158 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2052 u39 39),(R Z5914 u30 30),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2955 57),(R (R Z7025 u104 104) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4385,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5291 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u60 60),(R Z6272 u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3256,Z7269,Z3256,Z3256⟩⟩,⟨⟨Z541,(R (R (R Z4906 u15 15) u86 86) u91 91),Z541,Z541⟩,⟨Z1484,(R (R Z5464 u91 91) u106 106),Z1484,Z1484⟩,⟨Z2461,(R Z6494 u30 30),Z2461,Z2461⟩,⟨Z3489,(R Z7482 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z694 78),(R Z5022 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1787 u39 39),Z5672,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2736 53),Z6678,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3729,(R Z7738 u30 30),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4188 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R Z5186 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2150,Z6050,Z2150,Z2150⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7058 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4491,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1304,Z5332,Z1304,Z1304⟩,⟨Z2323,(R Z6326 u104 104),Z2323,Z2323⟩,⟨Z3321,(R Z7310 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4928 u15 15) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R Z5487 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2504 u104 104),(R (R Z6546 u30 30) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3566,(R Z7521 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z737,(R Z5056 u15 15),Z737,Z737⟩,⟨(R u4 Z1828 4),(R Z5759 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2762 53),Z6749,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3780,(R (R Z7763 u30 30) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4252 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1023,(R (R Z5215 u87 87) u91 91),Z1023,Z1023⟩,⟨Z2210,Z6136,Z2210,Z2210⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7134 u30 30),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u1 Z395 1),Z4600,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1336,Z5384,Z1336,Z1336⟩,⟨(R u78 Z2389 78),Z6370,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3376,(R (R Z7394 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4957 u15 15) u91 91),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1614 32),(R Z5542 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2605,Z6576,Z2605,Z2605⟩,⟨Z3617,(R Z7604 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z753,(R Z5087 u86 86),Z753,Z753⟩,⟨(R u117 Z1903 117),Z5790,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R (R (R Z2910 u104 104) u116 116) u119 119) 120),(R Z6861 u116 116),(R u120 (R (R (R Z2910 u104 104) u116 116) u119 119) 120),(R u120 (R (R (R Z2910 u104 104) u116 116) u119 119) 120)⟩,⟨Z3835,(R Z7795 u64 64),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5130 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1973 u104 104),Z5837,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2938 121),(R Z6970 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4337 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z5268 u87 87) u106 106),Z1146,Z1146⟩,⟨Z2238,Z6214,Z2238,Z2238⟩,⟨Z3206,(R Z7217 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z472 78),Z4702,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,(R Z5423 u91 91),Z1447,Z1447⟩,⟨Z2439,Z6450,Z2439,Z2439⟩,⟨Z3445,(R Z7455 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z681 78),(R Z4996 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6646 u116 116),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3692,(R Z7688 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4126 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z916 u86 86),(R Z5165 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z281,Z4413,Z281,Z281⟩,⟨(R u57 Z1250 57),(R Z5297 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u124 Z2276 124),(R Z6286 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3263 u119 119),(R Z7278 u104 104),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z546,(R (R Z4912 u15 15) u86 86),Z546,Z546⟩,⟨Z1496,(R (R Z5471 u91 91) u106 106),Z1496,Z1496⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6510 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,(R Z7487 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z698 78),(R Z5029 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u103 Z1796 103),Z5678,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2741 117),(R Z6690 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,(R (R Z7744 u30 30) u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4196 u87 87) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),(R Z5199 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2159 u46 46),(R Z6078 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7076 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4511,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),(R Z5353 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2334,(R Z6334 u46 46),Z2334,Z2334⟩,⟨Z3337,(R Z7333 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4935 u15 15) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1564,(R Z5493 u91 91),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6552 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,(R (R Z7529 u30 30) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z741,(R (R Z5064 u86 86) u87 87),Z741,Z741⟩,⟨(R u4 Z1836 4),(R Z5763 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6761,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3793,(R (R (R Z7768 u30 30) u64 64) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4281,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R Z5221 u87 87) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7159 u46 46) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4629,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5391,Z1346,Z1346⟩,⟨Z2401,(R Z6386 u46 46),Z2401,Z2401⟩,⟨Z3385,Z7406,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4961 u15 15) u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5549 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2610 u116 116),Z6584,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3633,(R Z7644 u30 30),Z3633,Z3633⟩⟩,⟨⟨Z757,(R (R Z5093 u86 86) u91 91),Z757,Z757⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5800,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2918 57),Z6901,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3854,(R (R Z7814 u46 46) u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4068 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z5137 u86 86),Z879,Z879⟩,⟨(R u103 Z2014 103),Z5845,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2942 121),(R Z6991 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4352 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R (R Z5276 u87 87) u106 106),Z1155,Z1155⟩,⟨Z2242,(R Z6226 u116 116),Z2242,Z2242⟩,⟨Z3211,(R Z7248 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z514 u15 15),Z4706,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1471 u30 30),(R Z5429 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2443,(R Z6456 u30 30),Z2443,Z2443⟩,⟨Z3470,(R Z7460 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5012 u15 15) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1750,Z5580,Z1750,Z1750⟩,⟨(R u53 Z2725 53),(R (R Z6660 u46 46) u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3712,(R (R Z7719 u46 46) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4158 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R Z5171 u86 86),Z940,Z940⟩,⟨(R u121 Z2121 121),Z5998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,Z7038,Z2999,Z2999⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4420,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1271 121),(R Z5312 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u106 106),Z6308,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u120 Z3298 120),(R Z7285 u116 116),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4916 u15 15) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),(R Z5475 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2486,(R Z6526 u116 116),Z2486,Z2486⟩,⟨Z3530,(R Z7502 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z702 78),(R Z5035 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u103 Z1803 103),Z5686,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2750 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3753,(R (R (R Z7755 u30 30) u46 46) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4218 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z5203 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2190,(R Z6098 u64 64),Z2190,Z2190⟩,⟨(R u124 Z3090 124),Z7083,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4564 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,Z5362,Z1319,Z1319⟩,⟨Z2346,(R Z6342 u116 116),Z2346,Z2346⟩,⟨Z3352,(R (R Z7360 u30 30) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R Z4943 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1595,(R Z5502 u91 91),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6560 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7559 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z745,(R (R Z5071 u86 86) u87 87),Z745,Z745⟩,⟨(R u68 Z1853 68),(R Z5769 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z6823 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3799,(R (R Z7783 u46 46) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4291,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1082,(R Z5227 u87 87),Z1082,Z1082⟩,⟨Z2222,Z6174,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7180,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4651,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5397,Z1358,Z1358⟩,⟨Z2413,(R Z6409 u30 30),Z2413,Z2413⟩,⟨Z3413,(R Z7428 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4969 u15 15) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z5554,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6602,Z2623,Z2623⟩,⟨Z3641,(R (R Z7648 u30 30) u46 46),Z3641,Z3641⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5097 u86 86) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R u57 Z2926 57),(R Z6911 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3873,(R (R Z7835 u104 104) u116 116),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R Z7843 u46 46),(R u1 Z8 1)⟩,⟨(R Z809 u96 96),(R Z5108 u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1945 u46 46),Z5821,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),Z6934,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4307,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1100 u30 30),(R Z5234 u87 87),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2230,(R Z6193 u30 30),Z2230,Z2230⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7196 u104 104),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z440,Z4672,Z440,Z440⟩,⟨(R u32 Z1395 32),Z5407,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u103 Z2432 103),Z6422,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3422,(R Z7444 u30 30),Z3422,Z3422⟩⟩,⟨⟨Z639,(R Z4974 u15 15),Z639,Z639⟩,⟨Z1706,Z5561,Z1706,Z1706⟩,⟨(R (R Z2661 u116 116) u119 119),Z6620,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3649,(R Z7666 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4101 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R (R Z5155 u86 86) u106 106),Z894,Z894⟩,⟨(R (R (R u103 Z2027 103) u104 104) u119 119),Z5862,(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R (R u103 Z2027 103) u104 104) u119 119)⟩,⟨(R u57 Z2952 57),(R Z7008 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z232,Z4376,Z232,Z232⟩,⟨(R Z1205 u56 56),(R Z5285 u87 87),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2253,(R Z6254 u30 30),Z2253,Z2253⟩,⟨(R Z3235 u64 64),(R Z7254 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z526,Z4732,Z526,Z526⟩,⟨Z1478,(R Z5449 u91 91),Z1478,Z1478⟩,⟨Z2450,(R Z6486 u116 116),Z2450,Z2450⟩,⟨Z3481,(R (R Z7478 u64 64) u104 104),Z3481,Z3481⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5019 u15 15) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1764 u106 106),(R Z5667 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2731 53),(R (R Z6672 u64 64) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,(R (R Z7735 u30 30) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4185 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5178 u86 86),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2131 u106 106),Z6020,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3014 57),Z7048,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4487,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1291,(R Z5321 u91 91),Z1291,Z1291⟩,⟨(R Z2319 u46 46),Z6316,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z7299,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4923 u15 15) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R Z5482 u91 91),Z1553,Z1553⟩,⟨Z2496,(R Z6538 u30 30),Z2496,Z2496⟩,⟨Z3540,(R Z7512 u30 30),Z3540,Z3540⟩⟩,⟨⟨Z734,(R Z5045 u15 15),Z734,Z734⟩,⟨(R u4 Z1822 4),Z5700,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z6734,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3763,(R Z7760 u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4234 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2198,Z6118,Z2198,Z2198⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7124 u46 46),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z387,(R Z4584 u106 106),Z387,Z387⟩,⟨Z1328,(R Z5381 u106 106),Z1328,Z1328⟩,⟨(R u78 Z2383 78),Z6358,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3372,(R (R Z7386 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4952 u15 15) u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5527,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2581,(R (R Z6567 u30 30) u64 64),Z2581,Z2581⟩,⟨Z3613,(R Z7588 u30 30),Z3613,Z3613⟩⟩,⟨⟨Z750,(R Z5081 u86 86),Z750,Z750⟩,⟨(R u53 Z1888 53),(R Z5782 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R (R Z2907 u116 116) u119 119) 120),(R (R Z6847 u30 30) u64 64),(R u120 (R (R Z2907 u116 116) u119 119) 120),(R u120 (R (R Z2907 u116 116) u119 119) 120)⟩,⟨Z3823,(R Z7790 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R (R (R Z7851 u46 46) u64 64) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5114 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1970,Z5827,Z1970,Z1970⟩,⟨(R u121 Z2935 121),(R Z6949 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z181 1),Z4312,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1135,(R Z5251 u87 87),Z1135,Z1135⟩,⟨Z2235,Z6206,Z2235,Z2235⟩,⟨Z3200,(R Z7209 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z462 u14 14),Z4691,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1435 124),(R Z5419 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u103 Z2436 103),Z6438,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨Z3430,(R Z7450 u30 30),Z3430,Z3430⟩⟩,⟨⟨Z651,(R Z4993 u15 15),Z651,Z651⟩,⟨Z1726,Z5567,Z1726,Z1726⟩,⟨(R Z2689 u56 56),Z6634,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3689,Z7679,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u86 86),(R Z5159 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5915 u30 30),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2956 57),(R (R Z7026 u64 64) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4389,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1242 57),(R Z5292 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u60 60),Z6274,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3258 u119 119),(R Z7270 u116 116),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4907 u15 15) u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1485,(R (R Z5465 u91 91) u106 106),Z1485,Z1485⟩,⟨Z2463,(R Z6496 u30 30),Z2463,Z2463⟩,⟨Z3491,(R Z7483 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z695 78),(R Z5023 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1788 u39 39),Z5673,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2738 117),Z6680,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,(R (R Z7739 u30 30) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4190 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R Z5192 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2151,(R Z6061 u30 30),Z2151,Z2151⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7066 u116 116),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4505,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1309 u30 30),Z5335,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2325,(R Z6328 u104 104),Z2325,Z2325⟩,⟨Z3323,(R Z7314 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4929 u15 15) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1558 32),(R Z5488 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2505 u104 104),(R (R Z6548 u30 30) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3568,(R Z7522 u30 30),Z3568,Z3568⟩⟩,⟨⟨Z738,(R (R Z5057 u86 86) u87 87),Z738,Z738⟩,⟨(R u4 Z1831 4),(R Z5760 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R Z6754 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3782,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4256 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R (R Z5216 u87 87) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2211,Z6138,Z2211,Z2211⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7136 u30 30) u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4616,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z5388,Z1337,Z1337⟩,⟨(R u78 Z2390 78),Z6374,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3380,Z7398,Z3380,Z3380⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4958 u15 15) u91 91),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 Z1623 32),(R Z5543 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2607 u116 116),(R Z6578 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3619,(R (R Z7629 u46 46) u64 64),Z3619,Z3619⟩⟩,⟨⟨Z754,(R (R Z5088 u86 86) u91 91),Z754,Z754⟩,⟨(R u117 Z1905 117),Z5794,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2914 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3837,(R Z7803 u104 104),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5131 u86 86),Z859,Z859⟩,⟨(R Z1974 u104 104),Z5838,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2939 121),(R Z6972 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4344 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R (R Z5269 u87 87) u106 106),Z1151,Z1151⟩,⟨Z2239,(R Z6218 u46 46),Z2239,Z2239⟩,⟨Z3207,Z7224,Z3207,Z3207⟩⟩,⟨⟨(R u78 Z478 78),Z4703,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1464,(R Z5424 u91 91),Z1464,Z1464⟩,⟨Z2440,(R Z6453 u30 30),Z2440,Z2440⟩,⟨Z3446,Z7456,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z682 78),(R Z4997 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1736,Z5575,Z1736,Z1736⟩,⟨(R u53 Z2721 53),(R Z6654 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,(R (R Z7696 u30 30) u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4141 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R Z5166 u86 86),Z917,Z917⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4414,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1251 57),(R Z5301 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u124 Z2278 124),Z6294,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3291 124),(R Z7280 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4913 u15 15) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,(R (R Z5472 u91 91) u106 106),Z1497,Z1497⟩,⟨Z2481,(R Z6512 u104 104),Z2481,Z2481⟩,⟨Z3500,Z7490,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z699 78),(R Z5030 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u103 Z1797 103),Z5679,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2747 117),(R Z6692 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3738,(R (R Z7747 u30 30) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4198 u87 87),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z984 4),(R Z5200 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2161 u46 46),Z6082,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3084 124),Z7077,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4512,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,Z5354,Z1315,Z1315⟩,⟨Z2342,(R Z6336 u46 46),Z2342,Z2342⟩,⟨Z3339,(R Z7353 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4936 u15 15) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1566,(R Z5494 u91 91),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6553 u30 30) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,(R (R Z7530 u30 30) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z742,(R (R Z5065 u86 86) u87 87),Z742,Z742⟩,⟨(R u4 Z1837 4),(R Z5766 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),Z6781,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3794,(R Z7772 u46 46),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4284,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z5223 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2219,(R Z6154 u46 46),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7169 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4632,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5392,Z1347,Z1347⟩,⟨Z2402,(R Z6394 u116 116),Z2402,Z2402⟩,⟨Z3386,(R Z7407 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4964 u15 15) u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5550 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z6588 u46 46),Z2611,Z2611⟩,⟨Z3635,(R Z7645 u30 30),Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R Z5094 u86 86) u91 91),Z758,Z758⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5801,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2920 57),Z6902,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3861,(R Z7816 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R Z5148 u86 86) u106 106),Z882,Z882⟩,⟨(R u103 Z2016 103),Z5846,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2943 121),(R Z6992 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4361 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z5277 u87 87),Z1182,Z1182⟩,⟨Z2243,Z6236,Z2243,Z2243⟩,⟨Z3228,(R Z7249 u30 30),Z3228,Z3228⟩⟩,⟨⟨(R Z515 u15 15),Z4707,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1472 u30 30),(R Z5430 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u103 Z2444 103),Z6458,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3471,(R Z7464 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5013 u15 15) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1760 u106 106),Z5586,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),(R Z6662 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3713,(R (R Z7728 u46 46) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z942,(R Z5172 u86 86),Z942,Z942⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z7039,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4473 u106 106),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u121 Z1279 121),(R (R Z5317 u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6309 u30 30),Z2295,Z2295⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7287 u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4919 u15 15) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R Z5476 u91 91),Z1533,Z1533⟩,⟨Z2487,(R Z6533 u30 30),Z2487,Z2487⟩,⟨Z3531,Z7504,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z703 78),(R Z5036 u15 15),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1805,Z5688,Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z6704 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R (R Z7756 u30 30) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4221 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z5206 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2193,(R Z6100 u64 64),Z2193,Z2193⟩,⟨(R u124 Z3091 124),Z7087,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4566 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1320,(R Z5374 u106 106),Z1320,Z1320⟩,⟨Z2347,(R Z6344 u116 116),Z2347,Z2347⟩,⟨Z3353,(R (R Z7361 u30 30) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z595,(R Z4944 u15 15),Z595,Z595⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5508 u91 91),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6561 u30 30) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R (R Z7562 u46 46) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z746,(R (R Z5072 u86 86) u87 87),Z746,Z746⟩,⟨(R u68 Z1859 68),(R Z5772 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z6828 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3800,(R Z7784 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4292,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z5228 u87 87),Z1088,Z1088⟩,⟨Z2224,Z6176,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7186 u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4652,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,Z5398,Z1359,Z1359⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6410 u30 30),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3415,Z7429,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z634 78),(R Z4970 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1692 65),Z5557,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6606 u104 104),Z2635,Z2635⟩,⟨Z3642,(R Z7649 u30 30),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z5100 u86 86) u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1925,Z5810,Z1925,Z1925⟩,⟨(R u57 Z2927 57),Z6912,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3874,(R (R Z7836 u64 64) u104 104),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R (R Z7845 u46 46) u64 64),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R Z5109 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u46 46),Z5822,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6940 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z175,Z4309,Z175,Z175⟩,⟨(R Z1101 u30 30),(R (R Z5248 u87 87) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2232,(R Z6194 u30 30),Z2232,Z2232⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7197,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z450,Z4685,Z450,Z450⟩,⟨Z1396,Z5410,Z1396,Z1396⟩,⟨Z2433,(R Z6426 u104 104),Z2433,Z2433⟩,⟨Z3424,(R (R Z7447 u30 30) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z640,(R Z4977 u15 15),Z640,Z640⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R Z2663 u116 116),(R Z6622 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3651,(R Z7673 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4104 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z5156 u86 86) u106 106),Z899,Z899⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),Z5868,(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩,⟨(R u57 Z2953 57),(R Z7015 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z244,(R Z4382 u106 106),Z244,Z244⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5287 u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2255,Z6262,Z2255,Z2255⟩,⟨Z3237,(R (R Z7256 u30 30) u64 64),Z3237,Z3237⟩⟩,⟨⟨Z532,(R (R (R Z4904 u15 15) u86 86) u87 87),Z532,Z532⟩,⟨Z1479,(R Z5452 u91 91),Z1479,Z1479⟩,⟨Z2454,(R Z6489 u64 64),Z2454,Z2454⟩,⟨Z3485,(R Z7479 u46 46),Z3485,Z3485⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5020 u15 15) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1765,(R Z5670 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6674 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,(R Z7736 u30 30),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4186 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5181 u86 86),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2138,(R Z6022 u116 116),Z2138,Z2138⟩,⟨(R u57 Z3015 57),(R Z7051 u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4488,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1296,(R Z5325 u91 91),Z1296,Z1296⟩,⟨(R Z2320 u46 46),Z6318,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3318,(R Z7305 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4925 u15 15) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1554 32),(R Z5483 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2499,(R Z6541 u30 30),Z2499,Z2499⟩,⟨Z3550,Z7515,Z3550,Z3550⟩⟩,⟨⟨Z735,(R Z5046 u15 15),Z735,Z735⟩,⟨(R u4 Z1825 4),Z5707,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2760 53),Z6740,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3775,(R (R Z7761 u30 30) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4246 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R (R Z5213 u87 87) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2207,(R Z6129 u30 30),Z2207,Z2207⟩,⟨(R u124 Z3101 124),(R Z7128 u30 30),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4588 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,Z5382,Z1329,Z1329⟩,⟨(R u78 Z2384 78),(R Z6361 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3373,(R Z7388 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4954 u15 15) u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),Z5530,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,(R (R Z6568 u30 30) u64 64),Z2582,Z2582⟩,⟨Z3614,(R (R Z7595 u30 30) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z751,(R Z5082 u86 86),Z751,Z751⟩,⟨(R u53 Z1891 53),(R Z5788 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R (R (R Z2908 u104 104) u116 116) u119 119) 120),(R Z6852 u46 46),(R u120 (R (R (R Z2908 u104 104) u116 116) u119 119) 120),(R u120 (R (R (R Z2908 u104 104) u116 116) u119 119) 120)⟩,⟨Z3830,(R Z7791 u46 46),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5128 u86 86) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u104 104),Z5830,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2936 121),(R Z6958 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4322 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1137,(R Z5256 u87 87),Z1137,Z1137⟩,⟨Z2236,(R Z6210 u104 104),Z2236,Z2236⟩,⟨Z3204,Z7210,Z3204,Z3204⟩⟩,⟨⟨Z464,Z4692,Z464,Z464⟩,⟨(R u124 Z1436 124),(R (R Z5421 u91 91) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2437,(R Z6442 u116 116),Z2437,Z2437⟩,⟨Z3441,(R (R Z7451 u30 30) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z679 78),(R Z4994 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨(R Z2690 u60 60),(R Z6638 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3690,(R Z7680 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4122 u86 86) u87 87),Z35,Z35⟩,⟨Z914,(R Z5163 u86 86),Z914,Z914⟩,⟨(R (R Z2055 u39 39) u56 56),Z5935,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7027 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z269 78),Z4392,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1244 57),(R Z5293 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2268 u60 60),(R Z6278 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3259 u119 119),(R Z7274 u46 46),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4909 u15 15) u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1487,(R (R Z5466 u91 91) u106 106),Z1487,Z1487⟩,⟨Z2472,Z6498,Z2472,Z2472⟩,⟨Z3493,(R (R Z7485 u46 46) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z696 78),(R Z5027 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1789,Z5674,Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R Z6682 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R (R Z7740 u30 30) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4192 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5193 u87 87) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2156,Z6066,Z2156,Z2156⟩,⟨(R u121 Z3036 121),Z7071,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4508,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1310 u30 30),Z5338,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2326,Z6330,Z2326,Z2326⟩,⟨Z3331,Z7315,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4930 u15 15) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1560 32),(R Z5489 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2506 u104 104),(R Z6549 u30 30),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3569,(R Z7523 u30 30),Z3569,Z3569⟩⟩,⟨⟨Z739,(R (R (R Z5058 u86 86) u87 87) u91 91),Z739,Z739⟩,⟨(R u4 Z1833 4),(R Z5761 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6758 u104 104),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3783,(R (R Z7766 u30 30) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4274 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R Z5217 u87 87) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2212,(R Z6146 u104 104),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7141 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4624,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,Z5389,Z1338,Z1338⟩,⟨(R u78 Z2394 78),(R Z6378 u104 104),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3382,Z7399,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4959 u15 15) u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5544 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2608 u116 116),(R Z6580 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,(R Z7633 u30 30),Z3620,Z3620⟩⟩,⟨⟨Z755,(R (R Z5090 u86 86) u91 91),Z755,Z755⟩,⟨(R u117 Z1907 117),Z5795,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2916 57),Z6884,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3840,(R (R Z7806 u104 104) u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z5132 u86 86),Z864,Z864⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R u121 Z2940 121),(R Z6976 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4346 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R (R Z5270 u87 87) u106 106),Z1153,Z1153⟩,⟨Z2240,Z6222,Z2240,Z2240⟩,⟨Z3208,(R Z7228 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R Z490 u106 106),Z4704,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1469 u30 30),(R Z5425 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u103 Z2441 103),(R Z6454 u30 30),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3447,(R Z7457 u46 46),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z684 78),(R Z5000 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1738,Z5576,Z1738,Z1738⟩,⟨(R u53 Z2722 53),(R Z6656 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3707,(R Z7701 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z919,(R Z5167 u86 86),Z919,Z919⟩,⟨(R u57 Z2089 57),(R Z5989 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),(R Z7035 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z304 u39 39),Z4415,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1268 121),(R Z5302 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2285 124),Z6298,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7281 u104 104) u116 116),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4914 u15 15) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1498,(R Z5473 u91 91),Z1498,Z1498⟩,⟨Z2483,(R Z6518 u46 46),Z2483,Z2483⟩,⟨Z3501,(R Z7495 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z700 78),(R Z5031 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1799,Z5682,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R (R Z6694 u46 46) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3739,(R (R Z7753 u30 30) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4206 u87 87),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z986 4),(R Z5201 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2162 u46 46),(R Z6086 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3085 124),(R Z7078 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4556 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5357,Z1316,Z1316⟩,⟨Z2344,Z6338,Z2344,Z2344⟩,⟨Z3341,(R Z7354 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),(R Z4940 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,(R Z5497 u91 91),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6554 u30 30) u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3577,(R (R Z7553 u46 46) u104 104),Z3577,Z3577⟩⟩,⟨⟨Z743,(R (R Z5066 u86 86) u87 87),Z743,Z743⟩,⟨(R u4 Z1838 4),(R Z5767 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z6787 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3795,(R Z7778 u46 46),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4288,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z5225 u87 87) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2220,Z6160,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7174,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1348,Z5395,Z1348,Z1348⟩,⟨Z2404,Z6402,Z2404,Z2404⟩,⟨Z3390,(R Z7409 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4965 u15 15) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1659,Z5551,Z1659,Z1659⟩,⟨Z2613,(R Z6594 u116 116),Z2613,Z2613⟩,⟨Z3637,(R (R Z7646 u30 30) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5095 u86 86) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 Z1914 117),Z5805,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2921 57),Z6904,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3866,(R Z7823 u46 46),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4092 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,(R (R Z5149 u86 86) u106 106),Z885,Z885⟩,⟨(R u103 Z2021 103),Z5852,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2944 121),(R (R Z6995 u30 30) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4362 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R Z5278 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2244,Z6238,Z2244,Z2244⟩,⟨(R Z3232 u64 64),(R (R Z7251 u30 30) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z517,Z4708,Z517,Z517⟩,⟨Z1474,(R (R Z5444 u91 91) u106 106),Z1474,Z1474⟩,⟨(R u103 Z2445 103),Z6462,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3472,(R Z7467 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z5014 u15 15) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1761,(R Z5663 u106 106),Z1761,Z1761⟩,⟨(R u53 Z2727 53),(R Z6664 u104 104),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3718,(R (R Z7729 u46 46) u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5173 u86 86),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u121 Z2125 121),(R Z6006 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7042,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4474 u106 106),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u121 Z1280 121),(R Z5318 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z6310 u30 30),Z2310,Z2310⟩,⟨(R u124 Z3302 124),(R (R Z7289 u46 46) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4920 u15 15) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1536 78),(R Z5479 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2490,(R Z6534 u30 30),Z2490,Z2490⟩,⟨Z3534,(R Z7506 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z704 78),(R Z5037 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u103 Z1808 103),Z5691,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6708 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,⟨Z3758,(R (R (R Z7757 u30 30) u104 104) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4230 u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R Z5207 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2194,Z6110,Z2194,Z2194⟩,⟨(R u124 Z3094 124),(R Z7091 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4567 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,(R Z5375 u106 106),Z1322,Z1322⟩,⟨Z2376,(R Z6346 u64 64),Z2376,Z2376⟩,⟨Z3355,(R Z7366 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4945 u15 15),Z599,Z599⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5522 u106 106),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6562 u30 30) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R (R Z7563 u46 46) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z747,(R Z5076 u86 86),Z747,Z747⟩,⟨Z1871,(R Z5773 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z6839 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3801,(R (R Z7786 u64 64) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4293,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1095,(R Z5229 u87 87),Z1095,Z1095⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨Z3158,Z7188,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),Z4668,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z5401,Z1363,Z1363⟩,⟨Z2428,Z6414,Z2428,Z2428⟩,⟨Z3417,Z7431,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z635 78),(R Z4971 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1694 65),Z5558,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6610,Z2639,Z2639⟩,⟨Z3644,(R (R Z7650 u30 30) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z5101 u86 86) u91 91),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1928,Z5816,Z1928,Z1928⟩,⟨(R u57 Z2928 57),Z6914,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3875,(R (R Z7837 u46 46) u104 104),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R Z7847 u64 64),(R u1 Z11 1)⟩,⟨Z833,(R Z5110 u86 86),Z833,Z833⟩,⟨Z1959,Z5823,Z1959,Z1959⟩,⟨(R u121 Z2933 121),(R Z6944 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4310,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R Z5249 u87 87),Z1132,Z1132⟩,⟨Z2233,(R Z6196 u30 30),Z2233,Z2233⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7200 u116 116),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z456,Z4686,Z456,Z456⟩,⟨(R u32 Z1399 32),Z5411,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2434,Z6430,Z2434,Z2434⟩,⟨Z3425,(R Z7448 u30 30),Z3425,Z3425⟩⟩,⟨⟨Z641,(R Z4978 u15 15),Z641,Z641⟩,⟨Z1717,Z5565,Z1717,Z1717⟩,⟨(R Z2665 u119 119),(R Z6626 u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3675,(R Z7675 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R Z5157 u86 86),Z905,Z905⟩,⟨(R (R u103 Z2029 103) u119 119),Z5903,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 Z2954 57),(R Z7021 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4384 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R Z5290 u87 87),Z1235,Z1235⟩,⟨Z2264,(R Z6270 u104 104),Z2264,Z2264⟩,⟨Z3247,(R Z7261 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4905 u15 15) u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1481,(R Z5453 u91 91),Z1481,Z1481⟩,⟨Z2459,(R Z6493 u30 30),Z2459,Z2459⟩,⟨Z3488,(R Z7481 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z693 78),(R Z5021 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1773,(R Z5671 u106 106),Z1773,Z1773⟩,⟨(R u53 Z2735 53),(R Z6676 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,(R (R Z7737 u30 30) u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4187 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z5182 u86 86),Z970,Z970⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7054,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4490,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z5326 u91 91),Z1302,Z1302⟩,⟨Z2322,Z6322,Z2322,Z2322⟩,⟨Z3319,Z7308,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1555 32),(R Z5486 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2501 u104 104),(R (R Z6545 u30 30) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3563,(R Z7518 u46 46),Z3563,Z3563⟩⟩,⟨⟨Z736,(R Z5049 u15 15),Z736,Z736⟩,⟨(R u4 Z1827 4),(R Z5754 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R Z6742 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3778,(R (R Z7762 u30 30) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4250 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R (R Z5214 u87 87) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2209,(R Z6130 u30 30),Z2209,Z2209⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7132 u30 30),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4589,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,Z5383,Z1330,Z1330⟩,⟨Z2388,(R Z6362 u30 30),Z2388,Z2388⟩,⟨Z3375,(R Z7390 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4956 u15 15) u91 91) u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),Z5531,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,Z6570,Z2585,Z2585⟩,⟨Z3615,(R (R Z7596 u30 30) u64 64),Z3615,Z3615⟩⟩,⟨⟨Z752,(R Z5086 u86 86),Z752,Z752⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5789,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u120 (R (R Z2909 u104 104) u119 119) 120),(R Z6859 u46 46),(R u120 (R (R Z2909 u104 104) u119 119) 120),(R u120 (R (R Z2909 u104 104) u119 119) 120)⟩,⟨Z3833,(R (R Z7793 u46 46) u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5129 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1972 u104 104),Z5831,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2937 121),(R Z6961 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4330 u91 91) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1139,(R Z5257 u87 87),Z1139,Z1139⟩,⟨Z2237,(R Z6212 u104 104),Z2237,Z2237⟩,⟨Z3205,Z7212,Z3205,Z3205⟩⟩,⟨⟨(R Z466 u14 14),Z4701,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5422 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u103 Z2438 103),(R Z6446 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3443,(R (R Z7452 u30 30) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z680 78),(R Z4995 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1734,Z5571,Z1734,Z1734⟩,⟨(R (R Z2691 u56 56) u60 60),Z6642,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3691,(R (R Z7687 u64 64) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4124 u86 86) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z915 u86 86),(R Z5164 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2056 u56 56),Z5970,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7029 u116 116),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z277 u86 86),Z4398,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1248 57),(R Z5296 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2274 124),Z6284,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3260,Z7275,Z3260,Z3260⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4911 u15 15) u86 86) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1495,(R (R Z5467 u91 91) u106 106),Z1495,Z1495⟩,⟨(R (R Z2475 u46 46) u64 64),Z6502,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3495,(R Z7486 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z697 78),(R Z5028 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1790 u39 39),Z5675,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2740 117),(R Z6686 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R (R Z7742 u30 30) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4194 u87 87) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R (R Z5198 u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2157 u46 46),Z6070,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7072 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4509,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1311 u30 30),Z5339,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2328,Z6332,Z2328,Z2328⟩,⟨Z3335,Z7327,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4931 u15 15) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1562 32),(R Z5492 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6550 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,(R (R Z7525 u30 30) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z740,(R (R Z5059 u86 86) u87 87),Z740,Z740⟩,⟨(R u4 Z1834 4),(R Z5762 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6759,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3789,(R (R Z7767 u30 30) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4277,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z5220 u87 87) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2216,(R Z6148 u104 104),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7148 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4626,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨(R Z2395 u106 106),Z6382,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3384,(R Z7401 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4960 u15 15) u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5546 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2609 u116 116),Z6582,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3632,(R Z7643 u30 30),Z3632,Z3632⟩⟩,⟨⟨Z756,(R (R (R Z5092 u86 86) u91 91) u106 106),Z756,Z756⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5796,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2917 57),(R Z6900 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3841,(R Z7810 u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4052 u15 15) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z865,(R Z5136 u86 86),Z865,Z865⟩,⟨(R Z1976 u104 104),Z5842,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2941 121),(R Z6981 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4350 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,(R (R Z5275 u87 87) u106 106),Z1154,Z1154⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨Z3209,(R Z7238 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z493,Z4705,Z493,Z493⟩,⟨(R Z1470 u30 30),(R Z5426 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u103 Z2442 103),(R Z6455 u30 30),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3469,Z7458,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z685 78),(R Z5001 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1744,Z5579,Z1744,Z1744⟩,⟨(R u53 Z2724 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,(R Z7708 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4150 u86 86) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R Z5170 u86 86),Z935,Z935⟩,⟨(R u57 Z2095 57),(R Z5990 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R Z7036 u64 64) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4418,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1270 121),(R Z5305 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2287 124),Z6306,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3296 124),(R Z7283 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4915 u15 15) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,(R Z5474 u91 91),Z1499,Z1499⟩,⟨Z2484,Z6524,Z2484,Z2484⟩,⟨Z3527,Z7501,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z701 78),(R Z5034 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u103 Z1802 103),Z5685,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2749 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3741,(R (R Z7754 u30 30) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4214 u87 87) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z5202 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2189,(R Z6094 u116 116),Z2189,Z2189⟩,⟨(R u124 Z3088 124),(R Z7081 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4557 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z5361,Z1317,Z1317⟩,⟨Z2345,Z6340,Z2345,Z2345⟩,⟨Z3351,(R (R Z7356 u30 30) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4942 u15 15) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1571,(R Z5498 u91 91),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6557 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R (R Z7555 u104 104) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z744,(R (R Z5067 u86 86) u87 87),Z744,Z744⟩,⟨(R u68 Z1848 68),(R Z5768 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6819 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3797,(R Z7782 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4290,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5226 u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2221,(R Z6162 u116 116),Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7178 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4648,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,Z5396,Z1349,Z1349⟩,⟨Z2407,Z6406,Z2407,Z2407⟩,⟨Z3412,(R Z7424 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z632 78),(R Z4967 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),Z5552,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2622,(R Z6596 u116 116),Z2622,Z2622⟩,⟨Z3639,(R Z7647 u30 30),Z3639,Z3639⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5096 u86 86) u91 91),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1917 117),Z5806,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),Z6909,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3868,(R (R Z7833 u46 46) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4096 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5150 u86 86) u106 106),Z887,Z887⟩,⟨(R (R (R u103 Z2024 103) u104 104) u119 119),Z5855,(R (R (R u103 Z2024 103) u104 104) u119 119),(R (R (R u103 Z2024 103) u104 104) u119 119)⟩,⟨(R u121 Z2945 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z225,(R Z4366 u91 91),Z225,Z225⟩,⟨(R u32 Z1190 32),(R Z5283 u87 87),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2247,Z6242,Z2247,Z2247⟩,⟨(R Z3233 u64 64),(R Z7252 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4729,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1475,(R Z5445 u91 91),Z1475,Z1475⟩,⟨Z2446,(R Z6470 u104 104),Z2446,Z2446⟩,⟨Z3475,(R (R Z7475 u46 46) u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5015 u15 15) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u106 106),(R Z5665 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2728 53),(R (R Z6666 u104 104) u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R Z7733 u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4169 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z966 u87 87),(R Z5176 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2126 121),(R Z6008 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7043 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z328 u87 87),Z4480,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R Z1282 u91 91),(R Z5319 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2316 u46 46),(R Z6312 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u120 Z3304 120),(R Z7290 u116 116),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4921 u15 15) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1545 78),(R Z5480 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2492,(R Z6536 u30 30),Z2492,Z2492⟩,⟨Z3536,Z7507,Z3536,Z3536⟩⟩,⟨⟨Z732,(R Z5040 u15 15),Z732,Z732⟩,⟨Z1815,Z5692,Z1815,Z1815⟩,⟨Z2753,(R (R Z6710 u64 64) u116 116),Z2753,Z2753⟩,⟨Z3759,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4232 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R (R Z5208 u87 87) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2195,Z6112,Z2195,Z2195⟩,⟨(R u124 Z3097 124),(R Z7108 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4569 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,(R Z5376 u106 106),Z1325,Z1325⟩,⟨(R u78 Z2378 78),(R Z6348 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3357,(R Z7371 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z4950 u15 15),Z618,Z618⟩,⟨(R (R Z1602 u91 91) u96 96),Z5523,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2560,(R (R Z6565 u30 30) u64 64),Z2560,Z2560⟩,⟨Z3595,(R Z7568 u30 30),Z3595,Z3595⟩⟩,⟨⟨Z748,(R Z5079 u86 86),Z748,Z748⟩,⟨(R u53 Z1877 53),(R Z5778 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2900 120),(R (R Z6842 u30 30) u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩,⟨Z3803,(R Z7787 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4296,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1098 u30 30),(R Z5230 u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2226,Z6182,Z2226,Z2226⟩,⟨(R (R Z3179 u46 46) u64 64),Z7191,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4669,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z5402,Z1364,Z1364⟩,⟨(R u103 Z2429 103),Z6416,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3418,(R Z7434 u30 30),Z3418,Z3418⟩⟩,⟨⟨Z637,(R Z4972 u15 15),Z637,Z637⟩,⟨(R u65 Z1700 65),Z5559,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6614 u46 46),Z2659,Z2659⟩,⟨Z3645,(R (R Z7651 u30 30) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z788 78),(R Z5103 u86 86),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1931,Z5817,Z1931,Z1931⟩,⟨(R u57 Z2929 57),(R Z6916 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3876,(R (R (R Z7839 u46 46) u64 64) u104 104),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29030 ok29030)
