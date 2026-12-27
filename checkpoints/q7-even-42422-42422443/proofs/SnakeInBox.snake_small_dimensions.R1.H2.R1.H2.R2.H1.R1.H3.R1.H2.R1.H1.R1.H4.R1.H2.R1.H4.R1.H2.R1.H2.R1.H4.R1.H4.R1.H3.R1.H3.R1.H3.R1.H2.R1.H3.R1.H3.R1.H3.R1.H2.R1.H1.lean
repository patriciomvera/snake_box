import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s24039 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 1116988373153480750) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1044959919931719728) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 738678303577374752) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 1116988374025961518) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 9371909862027747311674) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 936833394284298252) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 936852081955274808) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 963864884028997660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1144034160576168026) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 7010510423617259749390) (lf 1777879) (lf 1777879)) (lf 3416479)) (node (node (lf 1318945) (lf 139646433361948) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 1022408384944848918) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 720658407509721110) (lf 57731139018789) (lf 57731139018789)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 9150548929844295155764) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 1022435875286089788) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 7010609512704666730528) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1135019265209892940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 8043708269816829296716) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 8117360102938608271372) (lf 1761491) (lf 1761491)) (lf 16577781975)) (node (node (lf 963853893275631750) (lf 1035926877187244060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 9298276032309361573990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853147) (lf 8560145012202737745934) (lf 14832853147) (lf 14832853147)) (lf 3211535)) (node (node (lf 88255274414894044026257412) (lf 7527109346167288709164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094107681) (lf 103364428587068) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563297027211302) (lf 7010609507207108591638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 918834387058524214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1044959922079203408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 7010555471708161441828) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 119855828041818) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1117004865827897420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 7010429358823966933006) (lf 14564237461) (lf 14564237461)) (lf 1007707)) (node (node (lf 14563877015) (lf 1026932871938015260) (lf 14563877015) (lf 14563877015)) (node (lf 8389107765) (lf 846753702403866636) (lf 8389107765) (lf 8389107765)) (node (lf 2072797) (lf 6493974571253223391252) (lf 2072797) (lf 2072797)) (lf 3440927)) (node (node (lf 56628003266595) (lf 8412697176895033917484) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953832472922519257092) (lf 1130507970812559392) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 891800697484918816) (lf 66527500738633) (lf 66527500738633)) (lf 3424599))) (node (node (node (lf 1646725) (lf 7516422151) (lf 1646725) (lf 1646725)) (node (lf 131403519221927) (lf 9372062982216054931510) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 6936642381429482881036) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 7010609521500759752752) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 138546787516421) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1144027563506401358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384967) (lf 846761401870942222) (lf 14564384967) (lf 14564384967)) (lf 2089087)) (node (node (lf 33537050976269) (lf 1117010363385823260) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341815) (lf 1022425976594284558) (lf 4228341815) (lf 4228341815)) (node (lf 1777825) (lf 8560136008302017871892) (lf 1777825) (lf 1777825)) (lf 3408175)) (node (node (lf 7046766631) (lf 9297978763947629002798) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 124805710282790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 127553684439096) (lf 909355) (lf 909355)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 9372080992216517935150) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 124807857881144) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 7674593220167616217120) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 98964972896308) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 9298140900131284402234) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226540187664) (lf 6051252709085342334988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800663) (lf 990896377800671288) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 810743593928343580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 9150621013826612281444) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2040025) (lf 7674638246268285353998) (lf 2040025) (lf 2040025)) (lf 3178761)) (node (node (lf 10805772432) (lf 7527055302971760164908) (lf 10805772432) (lf 10805772432)) (node (lf 105015844192430) (lf 1022424877619511318) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307766132933) (lf 7674566193072293806102) (lf 130307766132933) (lf 130307766132933)) (lf 3473723))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 1116991671688364084) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 1022424880303865918) (lf 14698537163) (lf 14698537163)) (node (lf 8523751535) (lf 7231979448788838760480) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 113258624057422) (lf 3154255887) (lf 3154255887)) (node (lf 12550856883) (lf 9371873843126332932172) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 7674692288364302270476) (lf 14698602707) (lf 14698602707)) (lf 8121032793)) (node (node (lf 1677910037) (lf 1144013269854748700) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1144050653250650224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 7010438369321756573716) (lf 1810525) (lf 1810525)) (lf 3227925)) (node (node (lf 125905692565667) (lf 837764096207568940) (lf 125905692565667) (lf 125905692565667)) (node (lf 499745) (lf 124808529657936) (lf 499745) (lf 499745)) (node (lf 128108608413863) (lf 7305766419586253045782) (lf 128108608413863) (lf 128108608413863)) (lf 3375437))) (node (node (node (lf 335889) (lf 112159112134684) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 9150512902146787754038) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 5460875833932270125068) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161841) (lf 6936768496512700645414) (lf 7584161841) (lf 7584161841))) (node (node (lf 5435957263) (lf 1035953267681312868) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 9372062994310682837068) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761350267028) (lf 5903633721598635327502) (lf 118761350267028) (lf 118761350267028)) (lf 2056411)) (node (node (lf 120409073868939) (lf 1144026463994478620) (lf 120409073868939) (lf 120409073868939)) (node (lf 33538661785629) (lf 1022431474018287628) (lf 33538661785629) (lf 33538661785629)) (node (lf 1794255) (lf 7674566191972782178324) (lf 1794255) (lf 1794255)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 9371927868729675431980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931139) (lf 1022435873407041568) (lf 13758931139) (lf 13758931139)) (node (lf 136904835899561) (lf 1044923084815794208) (lf 136904835899561) (lf 136904835899561)) (lf 3178841))) (node (node (node (lf 1384601) (lf 136348502523932) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 9150503897146556252218) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920480632667160590) (lf 693636815382560780) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 7969840213335401267248) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 139646903238768) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 981902374027870294) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134471) (lf 936833394418515982) (lf 14430134471) (lf 14430134471)) (lf 17114718399)) (node (node (lf 10478020867438799912972) (lf 1117012562409111580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 516151) (lf 1044959917650018318) (lf 516151) (lf 516151)) (node (lf 14832771233) (lf 8560280123490093989908) (lf 14832771233) (lf 14832771233)) (lf 3522863)) (node (node (lf 3825606697) (lf 9371783754641110941742) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 1022431475763118118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 1044938477978583100) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 9150404814656219037748) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 127558583386168) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 7674638256163890004000) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 837769595174993974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409704) (lf 9298194943326812946490) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027448521) (lf 7010483400919983849484) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 8117423179721670639676) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 1026916379263352860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751533025091634) (lf 1135032458745348196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711884953) (lf 7010609502809062080526) (lf 16711884953) (lf 16711884953)) (lf 3293449)) (node (node (lf 11476967587) (lf 6862999537914772619308) (lf 11476967587) (lf 11476967587)) (node (lf 4228358201) (lf 1044959918186889238) (lf 4228358201) (lf 4228358201)) (node (lf 1062977070778040484) (lf 8117315072439892623382) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 9372062981116543303732) (lf 130304812916909) (lf 130304812916909)) (node (lf 8043708269824413548682) (lf 1022431477776384068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 8117423164328507850784) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723237347941498886) (lf 981902375571374166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 981896876469731404) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (lf 136905775456473)) (node (node (lf 2214797333) (lf 1144014369366392860) (lf 2214797333) (lf 2214797333)) (node (lf 4094124061) (lf 1022395190134030348) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 84672327909396) (lf 68725718491165) (lf 68725718491165)) (lf 3162391)) (node (node (lf 125906229502117) (lf 918828889500385324) (lf 125906229502117) (lf 125906229502117)) (node (lf 401441) (lf 127558583795816) (lf 401441) (lf 401441)) (node (lf 9076870067985174806694) (lf 8560145016600784257046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440975))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573212) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 9371927874227233570870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 639588116658765836) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 1044926379994841126) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 1117018060839911524) (lf 3288604689) (lf 3288604689)) (node (lf 99517749035156) (lf 963883577471844430) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106587207) (lf 7010438366023221690382) (lf 48934106587207) (lf 48934106587207)) (lf 8389501021)) (node (node (lf 119859250946186) (lf 1035941170838618140) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021045) (lf 1022399588314824718) (lf 139100906021045) (lf 139100906021045)) (node (lf 2089167) (lf 7674638249566820237332) (lf 2089167) (lf 2089167)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 9298185928430976794668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1022413883442593828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 846773497304154160) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293529))) (node (node (node (lf 1138699) (lf 139647037456412) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 927843785336537146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 7969669056758351577100) (lf 114912858267791) (lf 114912858267791)) (node (lf 1126035161941164210) (lf 8117423173124600873008) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403094675) (lf 1144050653720461432) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1144031961552912470) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430036119) (lf 6936696425724523053070) (lf 14430036119) (lf 14430036119)) (lf 8523817073)) (node (node (lf 4228128791) (lf 125351842578460) (lf 4228128791) (lf 4228128791)) (node (lf 34638576148527) (lf 124804502323220) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 846761402407813142) (lf 843875) (lf 843875)) (lf 3473717)) (node (node (lf 11879653543) (lf 927837188266770478) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 846773493613166640) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 1044939577490210878) (lf 1941675) (lf 1941675)) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 918833287546896436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 891816086956720188) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 855771894291824672) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 102263507779642) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318323159184) (lf 1144016568390123578) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 8560009903114404757516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 8560226103384309628990) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 1135002771930857500) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559987) (lf 9372081021903331885156) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558312547454246986) (lf 7305766415188206534670) (lf 1558312547454246986) (lf 1558312547454246986)) (lf 3244301)) (node (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228259873) (lf 124805711085606) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 8117360108436166410262) (lf 1892455) (lf 1892455)) (lf 3260741))) (node (node (node (lf 188423) (lf 94567060045852) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 837769593765707830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 1022435875957178438) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 8117504229121800667168) (lf 7449731119) (lf 7449731119))) (node (node (lf 927820697673220230) (lf 1144031962022789206) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 1026932872743518284) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787605) (lf 8560280119092047478796) (lf 14832787605) (lf 14832787605)) (lf 136905708339416)) (node (node (lf 5972959257) (lf 1116994970222805020) (lf 5972959257) (lf 5972959257)) (node (lf 33539064438813) (lf 1022407284762116108) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853197) (lf 936833394821169172) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 8412526040113556504708) (lf 9150512896649229615148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 124805307629600) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 87971265445920) (lf 57731273498665) (lf 57731273498665)) (lf 3244369))) (node (node (node (lf 1646727) (lf 125353386082332) (lf 1646727) (lf 1646727)) (node (lf 105015240155307) (lf 1116992771199991862) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132620) (lf 693635715870916620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 855780690384846896) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 126452897808486) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 9298140911126400680014) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713690646) (lf 8559964868217642598414) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 139105000063196)) (node (node (lf 51129505521685) (lf 1144027563506122780) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198964) (lf 1022408384407977998) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810649) (lf 990873288056438804) (lf 1810649) (lf 1810649)) (lf 3375405)) (node (node (lf 1384489) (lf 1144008871808729132) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1022424878559035428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007725) (lf 1044931880908816432) (lf 1007725) (lf 1007725)) (lf 3440987))) (node (node (node (lf 11476770955) (lf 1135001673023848492) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 8486466146488078221370) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 84671791038476) (lf 13893197967) (lf 13893197967)) (node (lf 8389566565) (lf 8117459201921619902512) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 783720896249823260) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 8486529214475047567450) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549287205854838808) (lf 8117288046444081840142) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1024121)) (node (node (lf 157234323783702) (lf 1117019159478976540) (lf 157234323783702) (lf 157234323783702)) (node (lf 8523341883) (lf 1022435872601735188) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 936833394955386902) (lf 1892579) (lf 1892579)) (lf 3473719)) (node (node (lf 15637815465) (lf 9150566940944269787182) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1022425978875985968) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 990906277566316624) (lf 1859787) (lf 1859787)) (lf 3211625))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 1135002771931398190) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 103360737280056) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 7010501426313609642016) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 1135002772535476270) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 8486484160886587736122) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 972862191303327756) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 972880879511109688) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 94565516541980) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 9298276025712291807322) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 8117315068041846112270) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 270365) (lf 1135043453861691420) (lf 270365) (lf 270365)) (node (lf 140200551866551) (lf 124804636540950) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 6936696430122569564182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 981883682330198068) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 990895278759051324) (lf 13758980291) (lf 13758980291)) (node (lf 1135037413527748780) (lf 7674692299359418548256) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 1144026464464650316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 927853680941187148) (lf 12282405043) (lf 12282405043)) (node (lf 1794259) (lf 8560081960708442816524) (lf 1794259) (lf 1794259)) (lf 16577781943)) (node (node (lf 963870386017198214) (lf 98963563118620) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 9372063008604333998182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 7674728318260832927758) (lf 14698569883) (lf 14698569883)) (lf 3244303)) (node (node (lf 88255274414894044227608580) (lf 7896044227642150830124) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 499769) (lf 138001327013948) (lf 499769) (lf 499769)) (node (lf 131407277777095) (lf 7305757412386998288406) (lf 131407277777095) (lf 131407277777095)) (lf 3260743))) (node (node (node (lf 1368199) (lf 100064618266652) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 9150503894947532996662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1022438076188426328) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 846766893926121508) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 1117012563281772634) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 1135019264605814860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832672917) (lf 7674512145478718750734) (lf 14832672917) (lf 14832672917)) (lf 1007675)) (node (node (lf 10805780629) (lf 112157702848540) (lf 10805780629) (lf 10805780629)) (node (lf 4094009373) (lf 1022420478901846028) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 720657307998093332) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 56628540203047) (lf 981879284283686956) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 1022424878290599968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 936836693758705696) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473751))) (node (node (node (lf 1253521) (lf 9060614172) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 9372080996614564446262) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182758551622) (lf 7010429357724455305228) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023651) (lf 7231970450385677025328) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 138547391594608) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407757334) (lf 9298276019115222040654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384919) (lf 855768601125699598) (lf 14564384919) (lf 14564384919)) (lf 14093884496544902529086)) (node (node (lf 51129237020685) (lf 1135024762163740700) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341807) (lf 1022431474152505358) (lf 4228341807) (lf 4228341807)) (node (lf 1712289) (lf 8117423157731438084116) (lf 1712289) (lf 1712289)) (lf 3440943)) (node (node (lf 3288670245) (lf 7527109347266800336942) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 846767996055027750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 855787293628678204) (lf 811083) (lf 811083)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 6863008549512073887796) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 124808529051704) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 792721499105919008) (lf 7584194605) (lf 7584194605))) (node (node (lf 42333143932939) (lf 1116991672560844852) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524526761) (lf 9371927876426256826426) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716465226405969936) (lf 6493974566855176880140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 990900775847247928) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931263069331460) (lf 819750793317302300) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 9298194966416557129828) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 8117360104038119899150) (lf 1777817) (lf 1777817)) (lf 3211529)) (node (node (lf 1335331) (lf 8412499018511429255212) (lf 1335331) (lf 1335331)) (node (lf 139650796044470) (lf 1022425977131155478) (lf 139650796044470) (lf 139650796044470)) (node (lf 130307766132901) (lf 7969714098252183502870) (lf 130307766132901) (lf 130307766132901)) (lf 3506491))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 1135006070466281524) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 1022435875420307518) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 7305766425083811184672) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 113258758275150) (lf 5301739535) (lf 5301739535)) (node (lf 12282388643) (lf 963882477960216652) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 8117414146134136815628) (lf 14430134467) (lf 14430134467)) (lf 8121032761)) (node (node (lf 2214797335) (lf 837769590141796380) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 1144052852273938544) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 8117243013746342936596) (lf 68725718605901) (lf 68725718605901)) (lf 3277077)) (node (node (lf 125906229436579) (lf 9371783753541599313964) (lf 125906229436579) (lf 125906229436579)) (node (lf 3825606689) (lf 124809066528856) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 7674701301061115166742) (lf 131407143297191) (lf 131407143297191)) (lf 3457357))) (node (node (node (lf 598033) (lf 112159246352412) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 963870383332311094) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 693632417335984140) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 8117360117232259432486) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 125353251962980) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 9372081008709192351820) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960373522580) (lf 6493929531958414721038) (lf 120960373522580) (lf 120960373522580)) (lf 2056379)) (node (node (lf 102264984453258) (lf 963883575726948380) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 1022435872064864268) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089179) (lf 8117288049742616723476) (lf 2089179) (lf 2089179)) (lf 3260709)) (node (node (lf 100617059360931) (lf 8486529189186280128556) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907840311491) (lf 1022438072430329888) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129425608) (lf 990882088310505508) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211609))) (node (node (node (lf 1646745) (lf 138547391594524) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 9298077849736501100602) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448523) (lf 5903633720499123699724) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 8117414165925346115632) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 139647037456496) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1035945569556414550) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 990876589947060238) (lf 14430134423) (lf 14430134423)) (lf 1148555360443678910)) (node (node (lf 10478164998020239958036) (lf 1135026961187029020) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516143) (lf 124804905730068) (lf 516143) (lf 516143)) (node (lf 14564335777) (lf 720660612841209878) (lf 14564335777) (lf 14564335777)) (lf 3309873)) (node (node (lf 7046832169) (lf 918829989012013102) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1022435873809694758) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 891817190159335486) (lf 1958125) (lf 1958125)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9297978767246163886132) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 855787289937690684) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 8117360113933724549152) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 1116992772072472630) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 797232803100295312) (lf 9371981919621785370682) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448465) (lf 7231844329804901122060) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 8117504244514963456060) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1035923578652311580) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091626) (lf 1144039658134306916) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1794139) (lf 7674692289463813898254) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 124805308432416) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 6936768487716607623190) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178821))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 9372080995515052818484) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1022435875822960708) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 8560145022098342395936) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198713999) (lf 117656670568534) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 9150566957436944203852) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 7969930265536739541004) (lf 14564352197) (lf 14564352197)) (lf 136905708339416)) (node (node (lf 3825410069) (lf 963872580610506780) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 1022399588180606988) (lf 8389107771) (lf 8389107771)) (node (lf 1810651) (lf 846761402273595412) (lf 1810651) (lf 1810651)) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 9150503889449974857772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 1022407286104293408) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 1187975) (lf 119855693643804) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 1026920778115612726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 7010402336126691033100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 8560136018197622521894) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 1117018059967332359) (lf 5436088337) (lf 5436088337)) (node (lf 846776247694688404) (lf 9150548944137946316878) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106488855) (lf 7674521152677973508110) (lf 48934106488855) (lf 48934106488855)) (lf 8389369917)) (node (node (lf 981886983751221386) (lf 113257214492700) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 124804905680910) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114554583) (lf 8117360107336654782484) (lf 17114554583) (lf 17114554583)) (lf 3211559)) (node (node (lf 8486322021408760414342) (lf 9371972904725949218860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 124805576065060) (lf 1630279) (lf 1630279)) (node (lf 1117020816129196200) (lf 855780696558911536) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342681))) (node (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 9150512904345811009594) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 8117243009348296425484) (lf 16040730831) (lf 16040730831)) (node (lf 8389599349) (lf 7674728336952530599984) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 1144050653854679160) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9298276023513268551766) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7010483402019495477262) (lf 135804116066455) (lf 135804116066455)) (lf 1040505)) (node (node (lf 4228128783) (lf 1117018059967332380) (lf 4228128783) (lf 4228128783)) (node (lf 4228341815) (lf 846758100450377748) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 855768601662570518) (lf 811075) (lf 811075)) (lf 3522869)) (node (node (lf 15637749927) (lf 9150512897748741242926) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1022420481317765168) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 990899680496549956) (lf 1958115) (lf 1958115)) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 9150503893848021368884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 936852083230507068) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 936836688792453152) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 963882479503720524) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9298276008120105762874) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6936768482219049484300) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 8560280156475442823248) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 1144009971319816220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559963) (lf 1117019159479058534) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191374922) (lf 7674701296663068655630) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 819749697698054188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516145) (lf 137999850618918) (lf 516145) (lf 516145)) (node (lf 57731273252903) (lf 855766396733685782) (lf 57731273252903) (lf 57731273252903)) (lf 3293509))) (node (node (node (lf 319495) (lf 95666437472284) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 9150422830154240180278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 1044959921408114758) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 8560226086891635212320) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842263877932630150) (lf 1144031962157006934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 9150611993433217990732) (lf 33538661720085) (lf 33538661720085)) (node (lf 14161584277) (lf 5534689832924518449166) (lf 14161584277) (lf 14161584277)) (lf 16712007896)) (node (node (lf 5973155865) (lf 1135009369000722460) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 1022408384273760268) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353243) (lf 972862191840198676) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 8412526040113757855876) (lf 8412679162496524402732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 846764697520144416) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 846764701211131936) (lf 66528037642343) (lf 66528037642343)) (lf 3260753))) (node (node (node (lf 1187973) (lf 126450682527751) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 1135007169977909302) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 5903624713299868942348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 936845484885475376) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 1117019159478976517) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 9150611994532729618510) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 720660612304338958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105000063164)) (node (node (lf 33537319477261) (lf 981902372551442460) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150198956) (lf 846754801915494414) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810641) (lf 1044916484390191124) (lf 1810641) (lf 1810641)) (lf 3440941)) (node (node (lf 2751782949) (lf 9298276000423524368428) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1022431475628900388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 103364428267576) (lf 893003) (lf 893003)) (lf 3473755))) (node (node (node (lf 13624254603) (lf 918829990421299246) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 963872582355566650) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 846761401736724492) (lf 16040714439) (lf 16040714439)) (node (lf 8389566517) (lf 7969930285327948841008) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 810742494416699420) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1035947768579670106) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549304248486510616) (lf 8560009904213916385294) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 1024113)) (node (node (lf 157234323783694) (lf 1144040757645852700) (lf 157234323783694) (lf 157234323783694)) (node (lf 4228309039) (lf 1044959918052671508) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 990876590483931158) (lf 1859779) (lf 1859779)) (lf 3522871)) (node (node (lf 3154485291) (lf 9298140893534214635566) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 1022431476434206768) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 1044949473094860880) (lf 1859755) (lf 1859755)) (lf 3260777))))) (node (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 1144009971320356910) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 124807186710584) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7674584212968361459744) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 1144009971790233646) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 981886980865081402) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 990876589812842508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 1044938474622779448) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 1116987273641295900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639543) (lf 9372063002007264231514) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 6936768483318561112078) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 270361) (lf 1144050653250650140) (lf 270361) (lf 270361)) (node (lf 140200551866543) (lf 846759199962005526) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 7010483406417541988374) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 9150566944242804670516) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 1044938474623098940) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 8117414157129253093408) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 963883579015348302) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 9150512914241415659596) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 891789696731381772) (lf 1728707) (lf 1728707)) (lf 16577650871)) (node (node (lf 963870385950048390) (lf 1116991671687872540) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 9372081023002843512934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698504347) (lf 693636815919431700) (lf 14698504347) (lf 14698504347)) (lf 3178773)) (node (node (lf 99517145063587) (lf 8412553061706957799468) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094042145) (lf 124807724351556) (lf 4094042145) (lf 4094042145)) (node (lf 131407277777063) (lf 7674692293861860409366) (lf 131407277777063) (lf 131407277777063)) (lf 3293511))) (node (node (node (lf 1630343) (lf 102263507337244) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9371864823832450269238) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1044959922616074328) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 7674701308757696561188) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214731791) (lf 1135026961791287386) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 1144026463994773580) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960776290500) (lf 8117234003248553295886) (lf 120960776290500) (lf 120960776290500)) (lf 2072827)) (node (node (lf 14563877013) (lf 1117004865827602460) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 1022424876948422668) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 6936696429023057936404) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 88858040197222780681601030) (lf 9150566939844758159404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 1022425977802244128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205353373736) (lf 972865490777735200) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490135))) (node (node (node (lf 1384593) (lf 136348368306204) (lf 1384593) (lf 1384593)) (node (lf 131404458762415) (lf 8486421110491804434490) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920481182758551566) (lf 8117234002149041668108) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023635) (lf 7305757426680649449520) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 138546787516423) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 9372062995410194464846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 882790198889971726) (lf 135804250415303) (lf 135804250415303)) (lf 17114783983)) (node (node (lf 51131384569877) (lf 1144031961552699420) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 1022435872199081998) (lf 516155) (lf 516155)) (node (lf 14832836817) (lf 8560226080294565445652) (lf 14832836817) (lf 14832836817)) (lf 3457327)) (node (node (lf 3825541157) (lf 837765195719196718) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1022424878693253158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 936852086921494588) (lf 811051) (lf 811051)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 8043600170231632674868) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 124809065988152) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 6936768493214165762080) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957921293) (lf 1135006071070359604) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524526737) (lf 9150611983537613340730) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448525) (lf 720652909951582220) (lf 14027448525) (lf 14027448525)) (node (lf 7986798679) (lf 990910671452045368) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 837765192095219740) (lf 12147925139) (lf 12147925139)) (node (lf 34638576115755) (lf 9371981942711529554020) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 8560081961807954444302) (lf 16711885001) (lf 16711885001)) (lf 3227913)) (node (node (lf 2617548835) (lf 9150368781461153497132) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 1022435872735952918) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 8117288050842128351254) (lf 128108474179749) (lf 128108474179749)) (lf 3522875))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 1144013269855240244) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 1044959920871243838) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 7674701306558673305632) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 1135020364721520718) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 9150548943038434689100) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7674701295563557027852) (lf 14430134419) (lf 14430134419)) (lf 8120901689)) (node (node (lf 3825410071) (lf 100063074762780) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 9372081032898448162936) (lf 4094124085) (lf 4094124085)) (node (lf 51133398229021) (lf 720660612706992148) (lf 51133398229021) (lf 51133398229021)) (lf 3293461)) (node (node (lf 99517413531813) (lf 8043699245025388494892) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 124809334964316) (lf 466993) (lf 466993)) (node (lf 9076870068535266394310) (lf 7969849206241004863510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125))) (node (node (node (lf 598041) (lf 113254932381701) (lf 598041) (lf 598041)) (node (lf 34637770711055) (lf 981884781841825846) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 5903597691702104670220) (lf 121510062301325) (lf 121510062301325)) (node (lf 7583965233) (lf 8560081975002093977638) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473613) (lf 125353386180708) (lf 3288473613) (lf 3288473613)) (node (lf 103366241173668) (lf 8412679181188222074958) (lf 103366241173668) (lf 103366241173668)) (node (lf 120960776175764) (lf 675618013189423118) (lf 120960776175764) (lf 120960776175764)) (lf 8389566557)) (node (node (lf 119857170497674) (lf 981897974504865820) (lf 119857170497674) (lf 119857170497674)) (node (lf 68723570810909) (lf 1022438071088152588) (lf 68723570810909) (lf 68723570810909)) (node (lf 1761487) (lf 8560009907512451268628) (lf 1761487) (lf 1761487)) (lf 3309861)) (node (node (lf 127005875364007) (lf 1026915280557473836) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 1044959918857977888) (lf 13758963909) (lf 13758963909)) (node (lf 1117020816129425576) (lf 936839992293589030) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227993))) (node (node (node (lf 1646761) (lf 138547525812252) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 9371864826031473524794) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 7010438364923710062604) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 8560136023695180660784) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1135043454465704056) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1117010363386036310) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 6493974567954688507918) (lf 118211661586583) (lf 118211661586583)) (lf 8523849841)) (node (node (lf 10478164998020239958028) (lf 1144034160575987740) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 1022405086275698708) (lf 8523341871) (lf 8523341871)) (node (lf 120960776274080) (lf 792718206879268886) (lf 120960776274080) (lf 120960776274080)) (lf 3375413)) (node (node (lf 7046897705) (lf 9150503890549486485550) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1044959919260631078) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 936853186433122366) (lf 1941731) (lf 1941731)) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 837768494254080052) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 882808887701962812) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 8560081971703559094304) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 1144014369836744758) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 1116994970223247418) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027432137) (lf 7674566187574735667212) (lf 14027432137) (lf 14027432137)) (node (lf 16712130791) (lf 8560262131081817030716) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 95665028186140) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281258) (lf 9298276031209849946212) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696388745191374922) (lf 8117414147233648443406) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3178765)) (node (node (lf 8338730055520019054755) (lf 9297969755648862617644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228325409) (lf 137999447965728) (lf 4228325409) (lf 4228325409)) (node (lf 1044961022799544484) (lf 7010555464011580047382) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195205))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 8043618185729653817398) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 1022438074846249028) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 7674728328156437577760) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198697611) (lf 117656804786262) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538930286629) (lf 9371927886321861476428) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352149) (lf 8117504218126684389388) (lf 14564352149) (lf 14564352149)) (lf 16712122600)) (node (node (lf 5972893717) (lf 1035930175722176540) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 124804905664524) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853197) (lf 855768601528352788) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 8412490009117514285188) (lf 9371864818334892130348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1022408385615937568) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 738678310154043424) (lf 62129454243941) (lf 62129454243941)) (lf 3539279))) (node (node (node (lf 1253511) (lf 119855827861532) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 1035927977370370102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 7674485122781442850828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 8117423167627042734118) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 1135032459349426276) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 981897975981359182) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 7969669057857863204878) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 114852565098911132447113276)) (node (node (lf 18143888187405) (lf 1117005965339246620) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971885) (lf 1022405085873045518) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114554575) (lf 8560081965106489327636) (lf 17114554575) (lf 17114554575)) (lf 3309863)) (node (node (lf 8486322024707362447494) (lf 1116987273641852972) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630687899719) (lf 846766896543399972) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020815994978472) (lf 936845489851727920) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 94566926385196) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8043744288718243676218) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448463) (lf 720660612170121228) (lf 14027448463) (lf 14027448463)) (node (lf 8121131109) (lf 8117450194722365145136) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 1144052852743716988) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 9372062999808240975958) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076770979996205891734) (lf 7674566188674247294990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1040497)) (node (node (lf 4228046863) (lf 1144039658134208540) (lf 4228046863) (lf 4228046863)) (node (lf 69823216705591) (lf 1022424877485293588) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 882790199426842646) (lf 811043) (lf 811043)) (lf 3408183)) (node (node (lf 11879653541) (lf 963865985285799982) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1130506872374657072) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 936857584479633478) (lf 1958091) (lf 1958091)) (lf 3457383)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 8486430114392524308532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521091) (lf 1022431477239513148) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 972865486348288032) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 112159112429644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 9372062984415078187066) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 7231916387398939181068) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 118209782145171) (lf 837768490630152220) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 1135033558256975974) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558312547387064394) (lf 7969849201842958352398) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3326221)) (node (node (lf 88255274378863047984037892) (lf 9150404810258172526636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516129) (lf 124806382174256) (lf 516129) (lf 516129)) (node (lf 108203214782563847118798918) (lf 972859988790149142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661))) (node (node (node (lf 581639) (lf 95666571690012) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 9297996782744185028662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1022435876628267088) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 8560280130087163756576) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190414786694) (lf 1035947770123173978) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 64324987297813) (lf 1035940071998275660) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836805) (lf 693635716005134350) (lf 14832836805) (lf 14832836805)) (lf 1024123)) (node (node (lf 10268893333) (lf 1144016568389681180) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 1022413881831981068) (lf 4094074925) (lf 4094074925)) (node (lf 139103053766861) (lf 990876590349713428) (lf 139103053766861) (lf 139103053766861)) (lf 3522845)) (node (node (lf 1368103) (lf 9150548925446248644652) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1022420480244023328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 855771900465889312) (lf 66527500754985) (lf 66527500754985)) (lf 3342673))) (node (node (node (lf 1253509) (lf 126452897726492) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 1144014369366868022) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 6493920523659648335884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 972874282441310256) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 1117019159478976519) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 1117005965339525198) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384979) (lf 792718206342397966) (lf 14564384979) (lf 14564384979)) (lf 139104999932092)) (node (node (lf 51129505521677) (lf 1035945568885194780) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551150149804) (lf 882783598934523918) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810593) (lf 7010609506107596963860) (lf 1810593) (lf 1810593)) (lf 3457325)) (node (node (lf 3288670247) (lf 9372062976718496792620) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1044959919126413348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 104463939911736) (lf 892971) (lf 892971)) (lf 3490139))) (node (node (node (lf 10403045515) (lf 981880385204600878) (lf 10403045515) (lf 10403045515)) (node (lf 3288719401) (lf 9150548933142830039098) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 855768600991481868) (lf 13893165199) (lf 13893165199)) (node (lf 7852564533) (lf 8117504237917893689392) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 837764092583575580) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 1117012562409291866) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691900403601495359512) (lf 6493992582353198022670) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 991345)) (node (node (lf 1288063580436086798) (lf 136347495825436) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8523341879) (lf 124804905746454) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 1044919786012475414) (lf 1859747) (lf 1859747)) (lf 3178809)) (node (node (lf 3959791659) (lf 9150611976940543574062) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 1022435874480783408) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 990910675612827736) (lf 2056395) (lf 2056395)) (lf 3309929))))) (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 9298276001523035996206) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 124807723647032) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 7010510433512864399392) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 819754097153851444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 9150566947541339553850) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 1044919785341386764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 936853181466918968) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182728842672787832836) (lf 1144008871808172060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120639541) (lf 9372081016405773746266) (lf 8120639541) (lf 8120639541)) (node (lf 1777865) (lf 7010555459613533536270) (lf 1777865) (lf 1777865)) (lf 3383707)) (node (node (lf 270353) (lf 1144052852273938460) (lf 270353) (lf 270353)) (node (lf 140200551833775) (lf 855766399216762902) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 7231844335302459260950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 9371927873127721943092) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 1044959920737026108) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 8560136014899087638560) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 981897977524863054) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 9298086866831360507980) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 990868890009927692) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 1253401) (lf 1135006070465789980) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 1135043453861691504) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 5903633724897170210836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 99517413499043) (lf 8486340038001930223660) (lf 99517413499043) (lf 99517413499043)) (node (lf 499761) (lf 124807858569286) (lf 499761) (lf 499761)) (node (lf 135805324288199) (lf 8117414151631694954518) (lf 135805324288199) (lf 135805324288199)) (lf 3342663))) (node (node (node (lf 204817) (lf 102263641554972) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 927841586313281590) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 1044959922884509788) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161873) (lf 792724797640802342) (lf 7584161873) (lf 7584161873))) (node (node (lf 3288473615) (lf 1144034161046044762) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 9298276018015710412876) (lf 103915996995733) (lf 103915996995733)) (node (lf 120960776290452) (lf 693636815516778510) (lf 120960776290452) (lf 120960776290452)) (lf 2089211)) (node (node (lf 14563942553) (lf 1135019264605519900) (lf 14563942553) (lf 14563942553)) (node (lf 8389107741) (lf 1022425976460066828) (lf 8389107741) (lf 8389107741)) (node (lf 1794263) (lf 7010483405318030360596) (lf 1794263) (lf 1794263)) (lf 3178789)) (node (node (lf 88859811084653856798556166) (lf 9298140892434703007788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 1022431475360464928) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 990879889287249952) (lf 136904835916005) (lf 136904835916005)) (lf 3539287))) (node (node (node (lf 1646737) (lf 136347495137287) (lf 1646737) (lf 1646737)) (node (lf 96218744414351) (lf 918836586081779770) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758518798) (lf 8559955859918876213260) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2023603) (lf 7674692308155511570480) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 138547525812336) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 9372081009808703979598) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 891797398144729102) (lf 119311441649815) (lf 119311441649815)) (lf 17114783935)) (node (node (lf 51131384569869) (lf 119854284357660) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 1022438071222370318) (lf 8523341883) (lf 8523341883)) (node (lf 14832836769) (lf 8560262109091584475156) (lf 14832836769) (lf 14832836769)) (lf 3506479)) (node (node (lf 7046766629) (lf 9150422825756193669166) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1022425978204897318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 990895282450038844) (lf 614443) (lf 614443)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 819754095744565300) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 124809334456376) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 7010555469509138186272) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 1144013270325116980) (lf 42334217805837) (lf 42334217805837)) (node (lf 797232803100295312) (lf 1035930176393625658) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858316945) (lf 6936696424625011425292) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798647) (lf 7674701321951836094524) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147957909) (lf 927837185984806940) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 1117018059967430756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 855761998687174670) (lf 16711884953) (lf 16711884953)) (lf 3260681)) (node (node (lf 11208532131) (lf 9297942734051098345516) (lf 11208532131) (lf 11208532131)) (node (lf 139650796011694) (lf 1130524462816133142) (lf 139650796011694) (lf 139650796011694)) (node (lf 1062977070778040516) (lf 8560009908611962896406) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 9298276004821570879540) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7969849211738563002400) (lf 8523735143) (lf 8523735143))) (node (node (lf 5301985295) (lf 1135020364855738446) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 9371909871923351961676) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 8117423153333391573004) (lf 14698569923) (lf 14698569923)) (lf 66527500640313)) (node (node (lf 5972893719) (lf 1116992771199516700) (lf 5972893719) (lf 5972893719)) (node (lf 4094124077) (lf 138001326563388) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605853) (lf 792718206745051156) (lf 68725718605853) (lf 68725718605853)) (lf 3326229)) (node (node (lf 125905692598437) (lf 8412634126500250615852) (lf 125905692598437) (lf 125905692598437)) (node (lf 466977) (lf 138003474497628) (lf 466977) (lf 466977)) (node (lf 9076870068535266394278) (lf 8117423158830949711894) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408207))) (node (node (node (lf 598057) (lf 113258757996572) (lf 598057) (lf 598057)) (node (lf 91276186993368266130636814) (lf 9150566945342316298294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 6493893502061884063756) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225344864161882050265136) (lf 990883183661088806) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5435957261) (lf 1117018059967332357) (lf 5435957261) (lf 5435957261)) (node (lf 103366241173652) (lf 8486466157483194499150) (lf 103366241173652) (lf 103366241173652)) (node (lf 1761367) (lf 6936651389728249266190) (lf 1761367) (lf 1761367)) (lf 8389566525)) (node (node (lf 119859250946194) (lf 1026933971449659420) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399665325) (lf 1044959917515800588) (lf 103916399665325) (lf 103916399665325)) (node (lf 2089175) (lf 6936768486617095995412) (lf 2089175) (lf 2089175)) (lf 3326245)) (node (node (lf 6715398561535624495238) (lf 9150611975841031946284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 1022408385884373028) (lf 15369609413) (lf 15369609413)) (node (lf 1049465172316979368) (lf 990883187822133286) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 139646903238684) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 8486430117691059191866) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448519) (lf 7674521151578461880332) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7674701315354766327856) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1135043454599921784) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1135024762163953750) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650887) (lf 720654009463209998) (lf 16577650887) (lf 16577650887)) (lf 1040509)) (node (node (lf 2214780943) (lf 1035953265466703900) (lf 2214780943) (lf 2214780943)) (node (lf 1040447) (lf 1022413882368851988) (lf 1040447) (lf 1040447)) (node (lf 827491) (lf 84672462127126) (lf 827491) (lf 827491)) (lf 3424565)) (node (node (lf 11342766245) (lf 9371864819434403758126) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 124806381371440) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 990896381961666622) (lf 1941707) (lf 1941707)) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 9297996781644673400884) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 1022424880169648188) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 846764694902865952) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017453136398098436) (lf 963872583764852794) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318457376912) (lf 1135009369001164858) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027432081) (lf 8117288045344570212364) (lf 14027432081) (lf 14027432081)) (node (lf 16712130775) (lf 8560280145480326545468) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 1116988373152940060) (lf 5838659603) (lf 5838659603)) (node (lf 11585104751532957909034) (lf 9372063007504822370404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1558312547454246994) (lf 7231979438893234110478) (lf 1558312547454246994) (lf 1558312547454246994)) (lf 3195149)) (node (node (lf 55528357437477) (lf 7527091331768779194412) (lf 55528357437477) (lf 55528357437477)) (node (lf 516153) (lf 124805576867876) (lf 516153) (lf 516153)) (node (lf 1062975421309026468) (lf 7674638250666331865110) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227973))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 8412553067204515938358) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1044959921273897028) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 8117450185926272122912) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 1135024762902249558) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 8486529206778466173004) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787653) (lf 8560226075896518934540) (lf 14832787653) (lf 14832787653)) (lf 16712122584)) (node (node (lf 3825475609) (lf 102262098051100) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1022405085738827788) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 891797398547382292) (lf 16980353243) (lf 16980353243)) (lf 3375389)) (node (node (lf 8412526037914533249156) (lf 8412643133699505373228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1022413883174158368) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 792721505682587680) (lf 66527500755045) (lf 66527500755045)) (lf 3211601))) (node (node (node (lf 1384583) (lf 125351036682247) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 9150620988537844842550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 8117206980551277395980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 846773490995888176) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 126452763590758) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 9150566958536455831630) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 8117243010447808053262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 139104127525053)) (node (node (lf 33537319477269) (lf 1135020364117164060) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916332548268) (lf 1022407284896333838) (lf 103916332548268) (lf 103916332548268)) (node (lf 139652608213198) (lf 972858889278521364) (lf 139652608213198) (lf 139652608213198)) (lf 3326247)) (node (node (lf 8486322024707295297670) (lf 1135001672419770412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 1022420480512458788) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 990888685380272176) (lf 893027) (lf 893027)) (lf 3391835))) (node (node (node (lf 10403029131) (lf 1116987274514333740) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 8412679170193105797178) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 792718206208180236) (lf 13893198023) (lf 13893198023)) (node (lf 8121131061) (lf 7674737344151785357360) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 1144052852877934716) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 9372081014206750490710) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 7969714093854136991758) (lf 1777753) (lf 1777753)) (lf 8389599345)) (node (node (lf 1288063580436086798) (lf 126451354222620) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4228341807) (lf 1022425976996937748) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 891797398681600022) (lf 1876195) (lf 1876195)) (lf 3424567)) (node (node (lf 15637749925) (lf 981880383795314734) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1022424879364341808) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 990900780008177734) (lf 1958059) (lf 1958059)) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 9150512901047276126260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107521035) (lf 972880880249536572) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 990879885126205472) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 1117004866700378188) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 9372080998813587701818) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 7674638245168773726220) (lf 6107586627) (lf 6107586627)) (lf 17114783927)) (node (node (lf 819738705199775878) (lf 918833285130780700) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 1144040757645934694) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853203) (lf 8117423154432903200782) (lf 14832853203) (lf 14832853203)) (lf 3162383)) (node (node (lf 88255274414891845003001860) (lf 9371765739143089799212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107697) (lf 15234973752) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563847118798886) (lf 990874387568066582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439))) (node (node (node (lf 1171591) (lf 98964972404764) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 9371783759039157452854) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 1022438075651555408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 6936768495413189017636) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837190347636870) (lf 119855693824090) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337380) (lf 9150621000632472748108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836757) (lf 5903624714399380570126) (lf 14832836757) (lf 14832836757)) (lf 1040507)) (node (node (lf 10805780631) (lf 927853678659469340) (lf 10805780631) (lf 10805780631)) (node (lf 4094074909) (lf 124803965452300) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 1044919785878257684) (lf 1810637) (lf 1810637)) (lf 3408159)) (node (node (lf 56628003282983) (lf 9371909854331165917228) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 1022421579755667488) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 882793498230161440) (lf 66528037642341) (lf 66528037642341)) (lf 3408215))) (node (node (node (lf 1384581) (lf 8926396444) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 9298276005921082507318) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 666609714423037964) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 1044931877552980016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 1135033558995271782) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 1135020364117442638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 84671925256206) (lf 119311441748119) (lf 119311441748119)) (lf 1139548160517701820)) (node (node (lf 51131384602653) (lf 117655261069340) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564735) (lf 1022424877082640398) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 8117414150532183326740) (lf 1777873) (lf 1777873)) (lf 3506477)) (node (node (lf 3825541159) (lf 9372080991117006307372) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 1022413883576811558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 120956614574136) (lf 909387) (lf 909387)) (lf 3539291))) (node (node (node (lf 11476787339) (lf 95666438012974) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 9298122885732774887482) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 891797398010511372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023543) (lf 8560280138883256778800) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 918828887084204060) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1135026961187209306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248486395928) (lf 7674584203072756809742) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162371)) (node (node (lf 157234323701774) (lf 138546787516444) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341871) (lf 1022405086409916438) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 6493974572352735019030) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 3959808043) (lf 1035923579323858990) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 1022438073504071728) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1044956070164627548) (lf 2056363) (lf 2056363)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p24039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b65038281164d12ae25584ad00493ee62fd85f9010e3c927dbce491cae0b6c6c94fb59f6a385c1d68e0c9f6b0ebc1d88e569f6718bc2cf4fb184020374071826f1dae08f27d7c6630d653eb623585568103020405c4fab8c22066410d4d638d2e140c35b4caf995e358c0aa8e309f5305546424fa782821ada7d2c4b70ce13e8e25186709f3b3e7400f80f703a20bfa7d0cc911a8e058c7184f9d8082010c17f4853802600540a64783806200d47ce47078e0e1e0a424c8490a56214a3f2c56f0fc93e5e7cb8d329f3f1a4c798475d90221d727cec5090999287e0ff8a1e9d6307fc75847e58fca16147cdc5b30d693e6624e85168f6720443d94f979b763e560aa8c7a9f271a647c147eb83321faa3adc1990eb51fae308856f0cfa0cf414e83010b0a0afc3b8c7eb10221dc27c8c1fd065e287a3f4c6bf0c5e1b8a3adc67d0ade184413c81fb067a161410d87e9103a1d6a7c7c7650f113b1e763865e9f1b00c40198f8b85460b427c4c1db17d93db67b680509f0f01447b680969f0b1a5c28286b29f07142435947f38fe620743d84f8185520bda7bfc8110fd53df628484c89ef718bc2ce470d90361c34028448989123d667ac80509ec301447b0819a9ef309740e84f779ece1ada398c81f0e613dd63fa87da9027209c409865e9ee7118426988a49ee31f2c393c8210e4d3dbe1fb84fe9edb1c5c3854f6b8282047a3bbc81d0eed265619f83431329205640e88150cbd1f3640d87cc8e3f207c38f4f69871609b23dbc7b70e2f208438b4f67828e03940374f6581ce01ba330c6610d6d144628886b69ec7142435b4f618e921c2a7afceb30ee93d7627f870f80a21c3c3e74f599eb21c327adc7cd1eb3206c3dc47dd8d921b2c0a741518d12127428b87dd0fc61e2c41a83130bc21b8a0a7c1510032053a7abc3131e9a14727aac3bb076a1312798c6c70c863cc27a6c78d0f221f7a78cc6c70d3618ec3754f178d223d3278ac6c91e2d264e3628f148f5b1eb45128f19132628ba79dcf3b0dd528c63ec84db0f8320743e047ad8f5a152c51848038c56120c2f4880308c53d4e074806e9d9f1b0c2968ece9e371e443c647f590221fd2755c635082e0c4c2f48f1b0f1128867628822943f1b0c7554a1b86ca3aa24c9c7ad1462153c510849d0aa2287c20d86c10c0a187430f8a1b1452264c24189250a5a023c3d44f1f8ae23c7a7a8c0db01713d3e2fc866b0a4d3d3608c82e49e970f5c2ce4f49855e13141e480249a6b056469a4f479ac6055c7184f45815e060c0bd4f43881a01ba753c425094614e429344278d963a841938ea7055e0ac42134515893a14527a0c70f00a13a863658601041e08447504f3f83ee174a401c803104e1eba3c0c7e10f013cf62d485d08e0f1c1c3ac4f3b8cce0c82403c8070bd120960c18119015e05f2380c70110493ce610586029e6f0f3c22947d5905a1f5279ac6cb042205241934f3381ee049214ac4a5094e0092148c29500ca0a422d0c5710b413cc61c286ea9e5f0e1c3754f2d8af215f40e848018e0e20042f447ad8dea28a23afc7ad0fc61d7a381c7030fb93cae41387d6884f10bc21680248847109c21180249d873b0c3eb4f2980420532793cf2110613c962bd857d00491eae40887aa9d7f150c75f44418c16120c20b808f08813bb63108eec9e47082c13847698aee186c77647058e0a1da278ec6bf1e393c8640e87f29d5b3ab42f44f1f87ae168278ec1fb06da09e4788c6e31e22094278dc811100d3c6637d8a289e2f14ec36c4f158a821b623d4c51508821f5441687a89e271f5441688228ecb20443b24f118eca20444194f0f839e18fc0e94f0d8086073c31f8ed69e1700bc78281108e1f20343874f09876a0f8a783c03303de063c0db409d805e08bc04e4f0581ea03cc3384f03854a0c82780c11f0d4a048277fc2a305f13bf601882a3055a044274fc6a31d3d3bee326848889df16a420384ee8b5715e42d586029df3063c0da4ef7808a0ee421083e08407010c100820303a13bd60f881ef04753bce5e283ef178d11de23b83b907c13bbe7778ef107ce0f9423783b508a53bc6200840308a53bbe23b8e9c9ddb1b2c102860289df010c2774eeb81e20442774c2010c42109430144ef83a6008c1f244e989de13a43384ee7808a101c0374e3b8c92193471d4ee581fe128c0a64ee38af21b1c34d86709dc308d476c4edf9db2027c310823a9dbb0c6c0a54edb81be062276cc02f01391d2641087489daf07bc021818f03a53b5602181f103a91e7e40f879e892b125403747858f0a209c39f4ed38d7a176c28c83110faa195438388230da9176e35e87830f161c1c38188230fba145c28c86530bb61b52768c377015e05ea767c3150cba146a766c6c50c2e1b6a765c6bf0d160df43714ec9882201ba2ebc5d70bba197c1878ec7902a20743c34ebd8d7e0de475e8eb50dc53b1641687829d871c044174eaf8ade19f43088eae8b1f15dc2c74ec18d4a19c275fc61d0dbd3af635f8379067207f41894ebb823205e275cc1b11d6f15dc1e785969d6b20bc759c8270f093ac614f830e9d5f06642c34ead904e200a755c2a106293aa63608312905720b44154ea78a4e19bc1934ea586863a8e047816c9d43149c25784b100493a7e2bc863f039a16c274ec3b907d1173603180690531172e2e5806d0b99) (q (ReplayFast.packedGroup 6 0x291c7d88a5d0c6a1afc7ca8a550d2a1bfc52d853d1482105c2a3853714961b7436c86890c0a185c30f8a53133615bc1b786e3106620ac3ce81fd14720d4450781990fc91bfe7d886fea0030ed41f04fb18a963e568008a591f62400452a8f950aae18ec34d8a4d1fa64014033806b200e150480585ad08064022805c06b00ce1044804c1890ad9401e31d869b080a104c2d6500594b2294c33a856f14961a0c24e8a4708361b04802900307c20eec771829b102a1f6428d85291ea940165258a590d0613dc2ac86d90c2e294c2b7867520060f4c1f084d507761efc771829b1025400e31d869b0b6216b40f985d4a00329547ca85570d363d8a7ffc4a109893e562a78f949ffb0f442624ffb83e6073a7e3c34d0da93e6e30b86d894ab295452e8fc71ef5295652a854f1f36292a7fcc07d016d3fde20986b68a1b143435b4ff581de047a7cdc5710a9615445268a470c623fcc4168f9b14b21be42db8a5b1fa6294a7cdc6930c6215c47f98f9b10593fce20d849d0fae1fc27f8c541098d3fbe26a87c10fb13fb610583208f1b0de43c68fcc9fd701f405f4fe99e0a0442789cf130da93f9e2518539079e13127f2c11b0e621c227f1c53f079e128428084c49e6f123421086190a7e3cda7f0c6191e6d3f7e24e851d0ff610642948a411fbb187436c4fd980fa3d427ebc07d01713f1e52a8d6314961a347ec8a5b1f8e15442a48a5d149a18bc1b7849d0dc620bc79589930c3a290420c851b0a5a24b27e3ca4b0d1a291c7eb863107ae152c52e836f0dc620cc3fa8fc7100d3f667ec8fdb8aa21bfa7ecca551ac63f5c2a586fe9faf292c52383d70c621a34526849d083614743ed87d90fea1f042ce84d50b6613dc35d4fd58c320f3c2c7453d8c3a14f436c4fd38c2e264a7e8c0dd01793f3e3d987da8a8b18742a286d89f8312742958fb38832146a7d8c6f914b53ea60fc85ce9f47106c28d4f9d883214627ccc5b30b053e5652e8d631ef53e1e30686d49ef71bcc52c4f7983fe0c5a7abc1f90ba53d2e3d887c109a93d2606d80bc9e770ed41f24f2f822a045c00587088fcb19f43f24f1d85623d22788c03d1f813c2e0138f86904b0da44124efb8d863d5a401c41710053bbe35f8f108f531b043d44ee5851a3ec276fc2ad1f393b3e20c8ece82a31b0c0a84eb182863c2a2ecc02f1dbd175e2ec85d6905b1a347a548278d8e3cea410c6371e39207e0228eee903b0fec77d481b8ae23eca40cc6c91f45205e3638f2e902305647d4480d82ae3e52405c6c31d61201e2b88f7a8fff010c7bc47fb8d7e3e6228ac6c10a291fbe03b8ee486271b0c18945838ade160a082c029020916762b8859c834300ac0d0419d805606720cfc02b033d066e015819a878700b41e143c1805a0f021e2c02d0789025601380948123009c0484093804e024a04bc027012d046e01c811a821300a408440b1806e02c20e3c03b038d072601d81c8838b00ec0e2410b8052042a1e3c02d078d068e01581a2820f00a408343db807a0f6a1eec03d07b90f6601e83d887bf00f41ef459f8ae2167a39cc8270e711f9e41387e68fc720b43f74799901a1e623a5c80d0e951c6e406871a8f7720343fd47a3901a1eea3cbc80d0f451e4640d87968e53206c394477b8f221dea3b9c7910ee51d163c887448e7b1e4439e47c58fc61f123a1c7e30e851cee3f1873a8f3b2044403476f903a1dba3c7c78f0f391ff63c787fe8fa71e3c3e947bd8f1e1ef23d3c78f0f4d1f863f087fc8ed71f843b547558fc21d523a6c7e10e991e5641087948017207c0054751903e1d4232fc8190cbd202640b865e8bd3202c2f44805901217a2389c8050bd1014638980508e231c44028470b8e160142384c70900a11e363c68791106e1b8a7e6c3790622197435f83130bce195c2f086e31f9720bc3ebc8270fae1472187c6c3061d0c5e361831686231b0c18843158d860c5236ac6bd0da91b8e35f86e28a331b0428c451d8d82147228bc6c10a2d146e360851a8b0b15bc2c245878ade161a040c03f01013dae0208f6a9ea300fc7a84f0180823c02786c1ef1e193c3e0218f0e813b038404e4f09808a3c22799c0411e653afe3628ebe9e071b2c7814477808a11da77cc1ef1df113be0f984ee9dd700c47754ee180ee3b820e7c043039d074602181d083a7010c0e941d78086075a1f2c04507c90fa602283e887c701141f143e1808a0f821f3c04507cd3a760228e9c8dd71b1c37541d5808607520dac03303690ca636583288a4f1b2429346dd8d8a1b72051c02f0145027e017809e832b15f40ca43bd8af60ef2088c031022102ee01f80ba817f00fc05f45b18af216c2090c0410241049602081248247010409140bd807e02f205bc03f016d02e601f80b8814300bc05040a5805e029208fc041023d16462bb85908b2b15dc2ca45af8af216ba2d6c5790b5906ce01981b2837700cc0dd41b7806606da0dcc03303710f4601a83d086431b2c19043238d960c8a192c6cb06490c9e36583268b2715dc2c945978aee165a36fc6c50dbd1b6e36286da8db31b1436c4ea78d923a9a7a7c6c91e9d3cb60218f2c9f931a4c7b146ff8dde2972005c6ff00153f0606a8fc09f8f16cc7e2c5090d753f0e3dc848a9f830fbc2444fbf823227d27dec54b029d3eee290814e931f3eec1408287131d3eee501827913ad) (ReplayFast.packedGroup 6 0x1cc0e39095812a1c5c3a9509388de13c41f0509180ee027a847c3b507c212842638447093142362858e2f07ee38a41f88e2b076a0fec71683ff1c6601a41f5908d07a212341f083e30baa1a84288508d8a1638bc1fb8e2907e238ac1fd8e2d00c60fac1e7908b88de1262844c0830299421e03f80b8a10b1d443a3508385b606340e4508180e602c283fc3ad1c3141f670c83ad1c1d41ee27083e0a0f301d406b80b8a0ef19b433182faa0eb07d40db42bf853a0c0415f50738d320bda7a1c0351e8512261fd80d3091141c61fd8c409e77100479d506f831a066a836c22b036923f6196833d067e23f2835c37703fe3b443c283129d831b2c1548ec0817f14cc05f4fa585523e92834cd8518da419e06f80a4a0bf04fc091505b81b202f282bc63d0c05415603b814c817f150405f474180fa053205fc0bf15fe1d043778b00a0370dfc31b86e2904b0d4415286db0be20c9a3a0c541017e152c4b380bf0a9615742a7855115aa2ba40c187411e322bec1eb88250a7a0da408c8e2b1b0a0fa40108124904b2b5481a88171fd627dc1b580af19e51d0605f854b0a9e154456a8aff068e2ba4294835f07061b9c37483850a7a27dc08c88250e821cfc380853f1562184c36a86f90caa406c57e504b85520be2821c63520771a243715037870a082c7988667065119063209058a06b0aa41c1905720b1409e38d872aa0470a7c1968310a01f018c14b40bf8a8202fa7d2c381142b082c19447378faa1cda413c385104d05ae30f83530db502fe2948559017e05ac8118a970fb61f643ef87650eee1d1478d8a151656409c379853d209e2c9a50ac3650a9e15445778adf0836285429e8817140607fc7688a1b074a407250ac365054204643488311142a0e84170416b817e14a40b58b2b209602fc0b58b2b1f4a14f4294897f0e0620d43ef874505522cac1b7818302f2044c807854d15de1a2437186f30c6e18bc5938a03163a1a641c09034a01f0aa459585130aae2b7c3528635201e1b8c501868707022c7481ac1cd05fd3e9605f85590a523e9481b8aef0a9a40d27d2c68b06de1c0c41a86e30de618bc5938b1d0bb71a5435b416b817e14a42a7855115de2b7c24e841b0a361f6c3ec87df0eca1ddc3e0874502d614f440b897f140605f60c1905482d70da408c869109b60f4c1eb8b1d0d3618ec2d88f31037a280c17180af0c7205f41d58254817f14a40b590230fbe1c0c78d8829017e1bbc54c8fa50caa176a7d2c3332086286a05fc16b20461f7c78d873d0fb21f043bb855d0ab6156429486c70a9e154481d853d0d3e205c2898529029e416c0c1834702da370c5c98dc51b760fec1ac835b0546084c05f905f086e3e946df505f819e122c3db8094817f01c403980bf19b5416e49b905b122940ee1b4903b14f629c424e81190d22136c1e983d7151e1a6c31d85b1037a0b8c18286b7152905ae82f816b0ab21bbc37c904f16514196377898082d7144c370854f02d60aa434f838320b2205c78c85f706520bdc76f806920c70be4830c0f702413b7e76f81d10036053282fc6ef02d54176180829d05c140ee1b4903aa0b70ccc0ff8a1a8bb70ccc1b285daa0b31a7c1c186eaa0af17dc194505586d6403a81dc3332075414e30f86daa0a30aa4338504f8d321ada777c6371ddd413620985d48b0b066433e8584a067179c18b50238a5240cc2a6853f204540ce294853f2065412e81b8aef0a9a2b7c824c41b0a31202e19b880aa08f0a8c16748178d3e190c40b504586ee3de2821c5dd0da9410615182cca07f0804138503d8402180a7cfc199057d285650a851882d73e7c4c08183068e2604294853f158a184c20c85190fbe1c0c39e882902d605b47e386d50206023c516867913b20a94589834f03620b4a815c7010da9407e20d863908d13efe31d85b09f3f14f42a7855106d214a429f853d20461f643ef87c10e8a3efc1c28f9f1e32407c08c849d02f2060c815501f8df22bb27dfd01f122a3efc0c18178a03f407c08c817902fe02bc0c18952a03f257c5688183203d409e1508373204d285650a81788bd31c142f4503b8542176a81cc075004940de29487fa9f8f19ec7e3503595be40c420d882f1e561462819d0210a3140c631a8ecaa05b1a443428aeca05740ac4af8953205a25da817c6131e2540b608c83d709b540ae347869115d540a609e811ea04f1f7c3818f1b106a0c5c2f08eca890f0ff4243502586e62a62811c5190a2e106424e8aaaa043106c20c8aa2a03f0dec807501d815e18e4129501b8d221ddc3e082e5037a070c57d86b70b6213dc1e984d8a033180411f5017883602bc31c8464a02b0a8418845db8bb60c42809c141024540461bd837313c9403e20d80af0a3240360bd8a158e8a1f7a1a6c34d14560cd454b434d869a0cec50a500b8ee6197a413c6430416209a804c06707a140162f3851c9fbf0f242624fdb854a0b3a7d8c31b029d3e5609f811e9ef706c47acc61b0b2d3c761978f0383fa0c4a751c6450c0529562518ea70a72052478e4a53840a0c82523c2a50ce1283e193820b071d121e7ac8486933708147814211841e084414a482b80f23b623f2c73b02d914f629e8fdb14b615442a4854d0a8a29745268a4b14823f7c3ef873d1326150430f86dd13360cac496852d03063a8a37fc4a3098914f67d88a5d1ef6))) (q (ReplayFast.packedGroup 6 0x10dc04a51238a821b72890c14120c1447e06b8ed8a23b00bc06f806e8f431e543d045dd86aa113a10fc3eb00ce1e4c3b58433013d0286071844500f6028210cc2190bba087a247c40d091d446e0a084e30241446601d83f30b361c443aa81c889d704d40838f7109f111e627580fb0241020623c80809ed703dc7b5511788fa0f8288ac01b016d444e0ed818d033d444623e8fd684b7128428184c880ff01fc12d80baa21f100423e90009d9303a4764510d805a0fdc7a0480d901a316211dc23b0482038404f510b89a62e4277acef50ffe0be40e950f980fa3c92860d0f921814426020804320ed441e0628b62a1fb0efc2644a1d8b36287255fc5b5157d3e2687e8c3707ea31025e7cbcf1f122f72882c2bb20dd440e7a0872b020d440603a80b6a0eb15dc2be9074a1ff113404f4bcf83ce07845e750fd87fa0fe46184f61831a3d8287dc029005a2dd287cc01300a6027a87bc03b006e2d6287ac07501750a263258288a1e743cc60081dd17d943ce0f581e117bd138620284e0a1bb04fc0c450d1a1a21bf486e496f8b7616fc4b750f1827a03bc08850ef8c3e264a876c019013d43ae5cf8b9705722daa874c5811785439e01e80391715439604f90e380320442870c6630cd615e42bd84f508de0f8a86fd0df0d521aac60650df98221ab462250dd8aee15e44bb85b712e1436e2f3851aa1b315dc2be81f7036d210624e8516907f15dc2bc8fa9218d13862bc857b09c20f92144c249051120f641f884100dd20ee41d883d00dd435e22390d588120f42869c61f0db1430e01890c2a1a315dc2bc897992e625f42da8978a19f30441d58c0097ff2f2c60783ab17fd43360e9826ca19731043268c00a1932ee45d982b916d9431e8628bb9075a2eda862c3af07622fba788c4611e21430e07890c180ee3c9285fc5770af242f603580690b9d42ee3ef8f1b06213cf62038f3c8e1f1c3c27c50b98bd617c413847978f2e1f3a79ec1f31e7913ce3cc87ce89db13b42798670a16f063c0d9505181c23b62817c14302213fee2d88ffb0b5929562cb81f70b1d14e6753853914a9402e310824094ab0044152866f14aa0f242658f99828a3baa678c49d0a39246e2648451098d24662508670922f3f04295902e8ca3066432842c385862452416c571105924360ba8cf08a3f19bc28f85231d420ca2485c64708c524267088e2d0726386a3f1c7e310450b0e37d82c291f31a64365905085870b0c48c421b850e086a404c2a906410b0e16189148fdb20043ac47738f3a2022161c2c30dfa245a327c4370c9d194615f829d201506ee0fb81ba8587151436285410a12264c36e85ed0c0a187c30b832b11f224444868909033242cc4888651077e42d42c384c70fda040c3b982c305360a7433886991215243648886dd0ca2413c1a890b3121624341df8f910f123dfc7cc86ba8ca3194448886790cea19f448c891712121b1428485410a8a264c36e85ed122a42cc85a84c7058e19c4349891aa16b199425286b3081a0f42859c4c52163199435b46518ca23f4c48c491b8dea246a329c5c70d71194637d891489af194432987c109ae13dc35b50af8d8e1a7c856c2a30ce13ae63108eb8a157109421683d0a1530df475d50a7859613322c1c5b50b053bfe34c8efea14b0f3c26550a3a14605040908f6b09be0ba435850a381f203ec358c6b10ce1415e15c819a9def0f941f08ef720ad428607d80f90ce1427e03a80d71db2027c83c80b7213b1084322903c9e0304f408f8f011dfa19c284dc0d90311110e0a0844288bb03b4084445588ba17bc22a50978e9a1e6a84ac61b0b21424e3a881c5048a02da2c4c027019e1c22236c40d08da180c224c58908920f42272c5a709ca0f923b5c3b307810a26388876b051142368498746a01f01a4807507f8cca131a839c5eb0bea116281ec621207938ae1f9870c9c5301b414b4d85854641ca31fc6a30c7e07342d7444f8c3e1b7a17ec445089e180a17ac2fd0cce0bd25e0c13501da134c08d418b896619c2026c04b009a42340c58e2f20fe383c84a80e901b603847168cf319220fbc1fa80731c5638a426084bd1a8e3e847188bc10872024c38c8729020e03ac07681211b09425684a8e2907ea425a84ad07f1c1e423401a90951c5a0fbc1fe8e2b1c6607e4773509988e202ea84bce2d212b062c2af8e2ea1271d440e3508781fa19c2842c0ed020d2f060c584e11c5d064e0c981b68b470b24088448f8b1a1752221c4e70241081e813810683170fec1f88e2d1c56421c06e8cf3031611bc842418b87f638b484380e31922037467980e91c1e01941fb8e29006a0fc471583b5008a0ffc71983eb177e2f0421984430892123c1f083e30d4216642d185a90c06381c849909703160634701858d036a081c25080250ce203f46de509384260854701858d032206d2843d0931b0a0fdc71483f11c560ed402283fb1c5a0ffc719908d07d62efc5e08f4303e607dc0fc8e071c063864707818d05b6422c219844b088611246488215212a33cc23883e30b46421c30150958096013c1248073212a0712842c3ff1c660fdc71483f11c560ed41f583d10b1a380c2bf83fb1c5a013c1f184990b3216a407180e91c0e3244707818d04924212849c3eb07f638b41f88e2b07ee38a41da9092a10b08540e390850339425e025804f0492) (q (ReplayFast.packedGroup 6 0x39b489e8e6907fe02346a7802922d203ac00f82431cca134c0d18e0d0156398c13380c101be03640738e2b0e12326c6828e670e461e7c398846121020f7c08d82450b360b548b040aba27a39a426980091cda0ffc0468d4f076602ac71f8581078a1e543e5915c84cf353c00c82671cce44e464d81630ad239aa133c0091cda44f4734808d1a9e0ffc8b482a6834739b473483ff0345090e6c980190486019c20184011cce398c8a88267227a39a46a78039001239b41ff808d005245a400f8f410e161cac3ca845d078e0acc2bf8581036e38fa153c03900521c3c133cbf317ea033c064907a8487364c01c80091cda44f473483ff011a353c12184cf0346099c70641a3805245a40aa81591ba2326c73581a30e1d099e12184cf1b26099c2ae8e6a84cf00e40048e6d227a39a41ff808d1a9e00a48b480eb0032005400f8bf317ea058c64d909f223a037c6828ed9013e395c35784fd0f921f3c3988f410236032416a84e91cce3c3c0e784452079090e6c98039001239b489e8e6907fe02346a7802922d2006401083e108be090c38687b908de445c7338d05229e38342ae8e6b02c6326c8ac84848487008410fc3e108de445c73380c91a09080e07190fe826300648a78d0508ea037405c408da116353a004cd4f002a090c0048131026a38341018e688013459c1338243043e02346a7916901d6003c08387250e561d443cc844708da10cc1538e6307ee44343b583c7078239942bf8009080e3b9c79e85d11c9216640e381c9048a13a470680c501a63414733847121e913a609f8fb688db353c046821f048643b4223d16901d6030407191271ccd0a9e07581070e5e1f4c10f9169002a112c733912707f6032406080d31a0a13e47a18e0d099e04fc6c984d3221e3992133c243002a099c73482031f69099e04680eb1a9e041c39787d30d4e090c01082671cc6103427f84fb07e20fec2678e651cce457c22585c707a1099e6a7808d01d6041c27b872b0486087c8b4910d0182006400a800f003e027c14a891a8487353c8458c9b011a353c0758015001e041c15380c10096032c06780c31c1a399c68284111dee01bc734813f0486111c73242439b26104439787d30e4a1cc4014801900422fcc5fa84d31782090c27e8fb707661a9c05c80b70b4a099c2368e62888f00641ecc47101710a9e04680eb1a9e087c8b48019002a003c00f802117e62fd488183eb22ce0fc47328295054e19c407e8dd0854f2fcc5fa86670b4e13a41f2421f8072111c6c94203882645aa046c08d1f69068e06080d321221134733408d9a9e087c8a58d93054e38fc1018c9b02c639ac04691310346159c73441a381ce399c0608129007200a48b480eb07f63d0439581090572395a046cd4f054e087c8a58d930406326c0b18e6b025200e471f802922d203ac00f81471cd2395c15c81090e561cb43a58781011a066c0d1906f001215fc72482431cca458c79e82d50d4e0c22121c3f107b102368b4808d1e820fec2b48e66847308e42f88242840704a471f916901d6006400a801f223a037c76c81470bb2084c7348e5704020ae408487250e561cc43a5906f1c92073c10182d50b522f04732421fa29a104c734840d1cc6101c73283b30822399c1f580670032134c10f879f2292117c2309152854f0a9c8a6508b826a459a223c01f004200f401d84471cca392408e84070b520f9283dd13f1935111e01e803b1cca458c72442a78042111c73291711cc60a9c1fb83f51cd241ec7334ef7828e039c89842a7a27a111c73291711cc6101c6a7801f1cd245bc2bf82a70366395c8a0858b0afe101c0948039005245a4075801900422fcc5fa908b078e1e4c3ca878f0e621f2c385872f08ba4264113809f1dee133c08d830309f9426664d823f019e030c1008e6721323412845c407003210cc04f8c9b086e422c7335141825200e4014916901d60054060805122061e3c1e391731c1a05548a08c9aa2e7018c88e80e7193610dc733516f803e45ba8b8c01f0b1a45be15381b6888f353c0948039005245a40758019002a003c00f802122de44f473480ab1cc610342c69129052a06dc1598109098e246c395844719363d040678e668157134c0948039005245a400c801f07660f6422e82b3036e15fc1e287930f2a1e7c055870a87b3134c01c916900321c94395879f1e8202ae1ec80c108be02ac8a9516f87e2459a2c4c6a30ba1087e094803922d20064208840d1cce398c2c4821f193545a68b4916d81e237428b5c147223945a68b482a7854e0b3a8b4c015001e007c00c82951cae07b473681e51c7e07640db858d227a13222d2c5a50ba5459e89e8e68a2cb1f4c27c44f389e613e28b1c5a903a545860e78e48a2bf101c1f2515d8d5213f28adc451013d4566219915781be027a8aac79f07ba133c0915153817234128a8c433086e027c64d514f82de45366c9914b81ee37428a4c3ef07b1451e2518526a28b1a7c3755143a1420482178c2e905e219c28a0cbf317ea05bc89fd09f1a0944f62b08fb4a27701d406b809ea273112c04f513783ee3b9a89ac6f912f944ce37c8afc9c5700f47155131801e0054037512f876e0f42896c8130fe2168283dc40f08de41ea03cc07900f6180a895c4e3224144a62c683d0a16f07bc85b51038052440a893c029026a0fec881512580e6) (ReplayFast.packedGroup 6 0x428409244af895e1f0a3b6d0db062d0b063b682c0a2d31b0c0fe8ec7882e45a22f1c5e70bc63b1c18b51b386e60a848bb515780ee455a8d8c083029546be0538274a313106c8c442ad8bee08fa155c2ab05591b6e30f83550db501ee051910500f6149a3e3c69d0ce11dee170877b0f8d0b161628670900b1d9440250f5827a43d2683ce0f1b2a05bc683409580e6030c04a51ad83e20a3a79cc6c70c863ce2714c0671c5146ae1c28f18a333466419451a986ca0c4a718cd1f1b5e05bc71851a788360d9477d51a5830636ea8d1c16118e916b631d85aca343185c2cb519f806a00cc2cb519d884a1162276c5710c62106c3ce44ab808a12ac2768100a33707ec13c916ca33308141ae51979df20b428cac6990d710c961948325054a0d728c9c1831d7546467b682a6a31f0ff4386518d9c620c6c712518b882e1e728c4c6390f39461e02180450b6120161b5901c8f6f1edc24243c38f721e441e145938c32164a3e2c68d0ae2106c1eb87c5100943b603190ec887f120c21f51858d860a847c886911d8d460e1b181ff06251a06340859ca3030d8480a517f8ae218c43ce43cb80460f2c89242ad855a00928bec5e7062510a632284290c0545ee35181cd05f5146e3c3851b0bc620528bcc63b0d3616ba8bbc6c30fb21f7c40a8f1b0bca0c5a8bacff3105945ce019802f047145c600e8021029545be246842108b145b60478615043932ae6af8cab02aa38928b4c6150f39459e0b081631c490ede1db8430864f0814152834f064d266e1a7899aa2c7106c28e4a13942628bc1808a5e94270c145095161964e2c442db8b1ca2bf16fc5904a15870a28528aec079013d456611d80770481454e07080a48dbf1b7c1934d2f9bae34bc0ac8db6a2a33454712816f1b4d171e1c085c69e5300747944a0f941e0c8a7d0c0510f7a1212657c06700d60622631ccaf1f4205640ae8c6288db0cf4236514f8b6a2c928a6c1410241452e2e6914981ca0622586c5bb16194506042807708b144fe046814ca27b16fc3f547ed811e1fb2136c26d1ea209d289cc01d017144b6157908f065127861b4836b13c144a631883d71fe61682509c3071425164630d82290b22165c2068f56a24f036c14c47c58f8a136a892c59714aa06ca257c7f50b41072e1548fa5029212bc17b81cb0049447e3c4878b0eba1cec10e9119876205b2882c077014543fe3b28778a1eb03bc09045e98c7209e40fd85e8a18310947764495892e12522f4c41b0bd2407285ac33d04f207ec7d54809a0b217dc40450a98d261baa10dc19903fa086a84cce9f0c7e425e20383e08b3318dc05785990dc5423e00d801f02991fb613d81fb0fda0872845c29f066a0c4276fc403211d075676f81d49e5f00e479745c58d521712843c571225942160f09118a10312cc85a448982721222401c60910051ea620c87a89c930ffc7244f0181de3c0277bc63b1ded37461ff8dd09a0b04cc68244f3808213ca83dc0c9224915fe216857ea0df076c882506d805e430282bc1e520ad207606a881c9d9303847644e65880e399272bc1f71cad11262088448a07b10447ab448f83ee123a800c40d22513fee0f991629fdb076c837482d8c6220b27dbc0c321013dc60fa906c90371a1c40d48078d0e201a3ffc1f10ffd3d9603a911e80ff036c03f4f3d88024002786c18f1e193c262008f089df300cc77c4ef78d363fea404c38310113b0e76186e29dcf1a8c2d84ecb8cca149a764c1f504560a6275bc4111cd307e42ea47bb81c602921e3c3f90b02027c76c843304260f1c84b8e688b8b0fdc32385c51ede1eec3e744bb897619c23cbc79709f139b601c812f0e19163e2c781b49cd307842c0818d033939962d483e29cc7037423a8fd69cc3191423f4e578b1a06da724c1ed1c7f04ec3864dd182761abc27f4d9381c213a26a7c0db1ff1341615c810a889b038c226909097eb400c2e54bf383f22f060748298948f07e47644083810a020c301479981c644e2279c13f1ec90f061fa843509e60f023c0c6cb148d1cb62f385e10f661fd423186470b3910fe20b843e8e47100c1f1427382860622135c2730bee09aa129c62d04a51b7e2f886de8bb342a43a288371d95171e1548fec8b3316640bd45838c0e160a2d3c0d91fad169609f847920c2149a2ccc743106915fe00e8021095e052c29344fb81be13a603b8ed889cb1994359446d833238fa133c1292109087e35684fc80134534004812f22cd00260049166811b03fc8434009811a133c01c800900da45a401084d31cca0f8410f911708be11bc6828e6707f637440788d4f00521c3438c87b901e2353c004914f04ce3832223c43902c60a9e03982a6888b172c1efc6191d6d0a9e0618092844f089c30142678aba39ac1338c9b0872058c039809284cf01948488433090902360468e0d0012090e034813180ca0622046c03902260024032916901d600840958dd101fe03f40788d4f005204c473380d3011a3d04399811b02e2453c7308d051ff209a47db410785fa027a055c40500dd02361f583fd07de39b47328bf317ea0fec73484e50ce100268b6914b001239b489e8e6907fe02346a7916901d600846c980390156440c08384cf09a6399410fc21f0806399c06780c91936341423e9078820f0ffc35481071ee213f20d1c7a700a102ae6c980390012)))) (q (q (ReplayFast.packedGroup 6 0x2a5652c91d31659296637d8598864746641914a3189423b02514c279050e21fa500c63b0d36461a4eac033226d25f60848007033d20de3798218900b023c56247e595321bbc54b47e38fc646da2ccc6f90431107620e851c86ff0dfc2cc476f8d32206231fc2db0391178607790288157011405545878672023c3f2851484af3c5c87f82568a2b0ce478144e9837a46ba15fc41b0a2a3dd48db421992fa0afc57e84e9152a086451482550dde0cc45938fcd0a8217744ea854503fa377456044e9843228a42748b270a82466a10cc255241a15044be82bf15fa448c2a289931f360cac560861f161e106429689d50332146404787db0fbe1d7439e9119043113a63778255965213a454a858715da095452c902d0bc2280412a8a5902320e1415f8afd093a3c642a88b1b15ba106c1eb8a310a3917862c38b2909d22a5412a863f14b109561c19204849f09542f0824e8c7f2bb408c836b057e2bf424e897d057e2bf40c181790e7e3cac7d98517158214bc2a28b268b0f153c59444e996520afc57e836509d2296490283871402154456e8ed1030625f22c2c3651da2106c0ff91a70a3a0e9440287da89d30d9415f8afd16520a842a7855115da40b456e849d0232106c819873f0eea14740bc82e10fbe0e8478d901484a318cc12843498d1220da15fc2bf0a6e482459342bf8a962ca41b7897d24122c9c2a58b290a922b7431a854715da1a24821882f1d663af454a91e70a962ca42a38aed0a922b7482188331efe27549048b270d1218d44be882f1d663af454a919b14523e6c58785850b6619f430881990b0e0d2439c88310ede1ecc3ae8183216a0afc5008a5904163e941c0863f02922c6c27483d71582105c752843508c53af675e908b241513a64ea81990a962ca42a48add0c6a151c57686891efe1fd42c285870b660efc31f84e9163617ac78f81bd04d948363778b26a413152c904520b93aa177451452058dc21a7c90287db0f66153c576855115ba205c3758f191402152c3128b1b15fa0f5c057841b08d11e863d083dc9f9f106c7d18fcf08d148263778b28862f127441b9033062e20bc2f086e2a40f208c3ea8fb2a40b2ca42a7854b0aa22bb457e8add22c712748b1440388060f928ffc5b3105946de34691fea2fb1a3c8db47e98d0e1fa27c7c3670d121274198851d106e45f250fc1ff203a3e3c75445d18af215dc2e843718b6216bc1dc909684a30dc450f81c31f1e0942901c1f703693686157820f06511cde20c87369a233444710816f1b41480624e852f0a2d1cde29685190e6e3a928ffc6311e3d47f624e8814a3f7199c7984ead8a62184c7e3490b80ee0092389c63107ae15c43898ead1e421ebc485882ca39b473449e8347153d47e6019803105a133de67b81751b1547de78c8b1c9da71b0c76945e986d617a2822d1f70a393b4e20d8ed30f121f6c7bcd0450cba1472768c41b1da21cfc7958eb30a3a19747bc51f78fbe47d63a2817e89d314d421291f508b6125c27451f5884a14d422946018c02114a8f8c1bd05ed46262ae8526a04f03848484ed383fe462219dc52f06763b4a7a2c6891ddd3aae35f8eaa895f12bc26d4ec381d21262549c55115491fee76187fa95230dac7a24a8f86fa28ea541c5bb0b6a2c5253cc40507c929be03e814a94cb409c13347a98f522a4437d8a8e934f153487a4935879e115452a84948f53264c30f89a70a8a299454791f11526153c2a5855114f22a0c537849d090624d42968615011e1ea28f9c52f1f4547c637a8a8ea3df1ecc2344f6183b63d828f6c229216d47ae01d8f40a0cb41944bf51e9845e364a8f3c353089d47960a18eea9a5f028c052910522a6419c00c8063022234ba8eecc8d02c6350a8eac1191b35466e1a886dca23f0064853c06302213a8e1058ea29f4712747d14f9d87be0f3c8534ddd8c2a023c296911e85bf1be437982df239a0c141b082a10d0a377458391810f0e1ddc170811923b93776182836106160b54289838b029e37727b4c52d1f390b7e37e830506c21bcc150830b0d0a0b542a28993224647648ea85eb0be2187c19589d903fa3e443c487870eba1ddc8cd916d05be281413b81bd1ed1478e26684a507a1478607691028f3b10643ce508d83b642328cdc34323353ba63648ee8a2cf05548b343cb8c320f2a896c20f225910a636484288a73005c29c45858c2216128efc0650ba946de15091b7143d47762a38af6a3b70c1417051d98dfa26028ebc6fd15dd475637e8ac48b5b1a6c2d651d38dfa2caa18ac7d90fbe205478d85e50629473e03591cea3a3185c8cf51cf80c6126268ece2f02de347228dc3730a350c3e0ff830e9447288c4e151cd86620ccc4c351cb920e1b6c4944a2793921b6c5134a238db6288a8e4c3312029471e198832d124d0ed61da83d0a0673acc7959032a38b1ca41334ec78c6a3b1a8dec4c5098e0f348de51c3898e132c28383d0a06740cc28e518b8c26462a8e0c5f508b546fe36181fd0c161e728dec10f00dd20de78d88370f161c0c8ddc49d0dc6177c28e51b98b7620b2846c18d211a067a7d9c52d1f653576100826e8fcb1f943c547078e0e45b2110c221045a180a6a3cd4702be357213dc34903f609ec8b6476d815e407a28dc2a10d8246cc28d876c94430c3c51086d4a36f070c3c3877705bd46d600f814aa1b7) (q (ReplayFast.packedGroup 6 0x466a001c5790af6100a000cc07000e2fdc907819b168a037c00180010bf217b42ae8563186a114c83a419b8006066c0004007800600040038b45033705540b18fed1785001e603819b056a2f94003825f0ac630c20cdc00300022f0c5d2815723d2305a003c007180e040c2e08bd90572000c09980290af215f402181f103a60b547ba819b1e821dfc817419b81c200bc331857907d640a43be806f186e30c47d3903c800f00ec01b8c328007301c08181e903ca2fdc2e08bd8800343746188c07026600045c480ed000e2d140cd81050e56000c3a580d51d6e2fdc5f28f752409066e60385770afa0acc15c82b717b2305c11a81b8800f00045c480ed21ba30c460381330206033c0018105057243ec5ec400381da00e46188c07026600a42bc857b0e4a1cac3988f4107d63e241f78c2f07ca133c08d82d505b62e445f24001a1ba30c46038133020600a4336857900821df41f1877f0e56097c0008b5f006e1c2c3a4800317b20b4415c8105174a03ac003819b033e047c5a2821517ee248414283091852415a08fc57d0af600bc4854003a1ba30c412f80290efa301c099800116be00dc385871707c61cac02081030be617ec2bb857d0af600cc2e08bf7023e0acc08280eb000600945d28077168a024410992031df230dc5f2826f0c96092448a411f820617045fb8037180e04cc01485770afa3c1c86c81b917ca30dc1098288800301040008bd900662c6c5d2400187c61cac08f8bf721ba30c412f877d0082301c0998029057204145d28001000e2c6c385802f0e922d1410a819a823f01046038133020617045ec82b9020a2e940758b1b00ba353c760811e84bf301c06080d50192033c0698bf716be2d145e182b500ea2f9412f80b687c74374618874b07c603540648eb717ee30ce5af8be5080f07c412f8f2c87c74374618877d180e04cc01486631e8200f401d8037185e2f945af83e300da10142038f2d186630dc35c825f0d5e2fdc325821887c700a486e8c310efa301c0998f41006e2d7c01e8c2f0af215ec23e83e28efb0fac1fd83ef0efa30ca87dc5c1075a2fda86ec563178641de1d78c069ff3098c7fc507582c62e948488b449fdb157461a4eb7986215dc2be80d50192033c5fb8b5f168a484c7b89217182e2f64109906e961b138c0914a1180760784385428596ea0b549028be50cda15e414285c103862f6416882b912410ad60728a1105b60ad2508cfed01ca06f475b8b0d03122f64331866d028e050c09f86b916ea0b4483b82b914212c362bb857916190a1614283af1786050c8a450578b6e30da142c285075e2f0a814c3eb22320fcc3becff1185d0a162e0828505b640a45c445c18cda2cb41679074850b2dd409990fb03be06f401d8bd9031a0ae40e287530ea21d243be90ff06120a1461487090b8230da817c3091fdb4854614c6a721d2104c3568c32850b030490c8bd9031a0eb45fb83af050a2f0c3a89211056b43745c442858e8e0a143be921917b2011c0ef83af178630a45af80c3168a0ad482880191fda0c2415982b9205e2dd27f6c2d505b63e545c442b5842608bc7f682b5182d30a61d78bc30e8e48645ec818d018230a4109905704e62dd2614c03f0e8e0a143be921917b2011c0ef85fb0cda486c61482d707220c2460b82b305722dd48cd832906ad486e1318290850b0a1490cceb717ee031c066839f16be2d1460b82351ec93ade59683a3182d0a161838bd91fda084c1428bf71d6e30c40678b45242e03245af521780ea414275bc6a70aee3adc90ac6ab186d484e03a809ca423077c16d81c4a41f0eac5e145678be617ec5c88567165148362db85b50431482e3248218a41305bc5a952058af215f40f881d2a3a70364139519b806215f42bd807d01e2009275ec31b06b12e462bc857d03e6074a5c5c66d0aee15f48fc82cd059e3dc475e459b97022e442cd8b8aa333198c7b15137a26e2f128c3c45f1e1141c683883ff07fa30f2838d0711889453e1f983f11889435e2bb857b21ad44de5da859b179944661fc83ff186543fe5ec911317c93c7e78f8bcca1f33b4456250e983f2174241fc5770afa20fa5edcbdb167210dc5ec50c792360f425a1cb43182e10dc60e50bf966e2edc10a8bb2a05b2df45a9816f17252e765cb8b9d042a2cd2602c3a9180940a609f9148980b0ebc6024ff788960f427f8c5790af6139c1f24fb9a1ea0b3a7bfc53f07a13dd6331866d0af215f417c87ff20ed3c7e8748bb29e07453c58c459f8d1a167a58bc6b70b9504c60988b170af215dc2e586630d6e15848634ed18df62b2a594c1f31e592c8e03380650b9d2c5e2bc857702622c362e58663165104c609886631da21ad45868c11162e17341d7914917992c362bc8b0c962f30441d68c00961b2c342df85b516452c362bb8579161a2c5a768c6630d6a43bc54a4ec18cc619b4131825f05ed3af60778fb8965b15dc2be8229107f07d40da47c5893a1f122b3c2ed04e104c62bb86630af2159c2e590bf02621ada2b3c577162615e458f86630bda1ad410c85b721be304459686d9075e159c5e641318826173c098883e9d4b198c35b4ddd8816131a596c2190df22caa594c6b708263ea2593d0df04312c6e07b90f8961f198c2bb85790b9607cc7fb85ce95fb198c35a4aed8d323d8a56ec6fb13012b0625085011fe1) (ReplayFast.packedGroup 6 0x4344620846118750f362bc845f1e12198c33585770af62f142308bc70812435c56783d1166e10cc01380c3054e1c643e683cd09822f241f8856716fe13d42698e6d025e25740ec84fd0b7a1a9c2e88bcc8acf2cdc0618027006e029c3db8bcd1712159c5db8bb503ba2dbc5dc43cd8cd6157c26340b1813a000405883cd178a242c2bb857b08020f442bc8f3b008a19ac27084f116fe243c48d90c31725243e21985f90bda2cdc22c82a709861c648e28b6c92171df45e2477f88de3c221e6c0010aee17b42bc857b079a102486b8acf07a21df48b78b1712a2253c57e920d18751df62bc8f09159e435c5ba43cd800215e448585f90be6029c23f8001079a1df4000840d0aee15e42e7477d814e17cc2fd81f903e62fe45f3826f0492243a1e6c0a70be617e41e6847f187615dc2bc877c879b15e448540b1813a029c00085f30bf215dc2bc83d3079a2534058856308fe31043bec9510efe253a390c12923c102c61e9840d0162030c0638721159e2e2459e40b18aee15ec20683d108660f4c0588719054e2c5c390c5770af610341e880a70be617e423f8b4908a22a9c427911d03f207cc5508bfb04922fa2058c3d3014e2ca43be80b100e62daa058c0a707a61df459485770af610341e8843301621c8438b809316d72a8458bc6630aee15e42b58b16954315dc2bd840d07a217cc2fc85fb08fe2d24228884f154e243c550911c8efb103401a877c9653103401a824516522dac5f482490efa2fea5b5c245165210345678b8916d6009c59d824916792e262bb85791f512dae5b58245165200dc5ef8be103d22dbc2b58bea96d71ca41248b6a96df0fc471f4b6b8aee103433185790b9e172c7d481f717de2f446828b6f09821ada4a6c5770af215ec5e38409159e0f4459b8433004e01cc06180930e321c5438f80b1048a25345948bb504923ea45db494d806e2f341f987b7179213045b68bb9026607b438647b7806e39245dc43cd813a12042fc83d30be6029c23f83cd0f6e00045e584bd0aee15ec4a68ad9881a3dfa4a6c57912a215dc4a78663179a16dc35c89548f6f00043db80df0aba2e423dbc001013a0f342fc83d30be6029c240847f0aba15e44a88577129e17e42f6857b08b20f44206877f188d0f361e983ef013a00041e687b6909b19ac2bb857b1bba0f421e6c5290bf20f4c2f980a7090211fc00085770bda15e42bd894f12a20f3422c83d1127e103421c8b4f0eff16d44a943cd800214a42fc83d30be6029c240847f07de032401b866b01be1dfc293894d17122a9c42783cd223a0764219884d090a1ee43868ad916d604cc5cf4ad989822b645d54b89927e029429590ef12ad2b6621983cd090a44743dc81d90e1a04ec5cf477f8bf20f4c2f980a708fe213c861877e8f6f17e42f980a7090211fc06480370aee15e45c987b712422dfc4a78951109e430c08f8b6d01d604a456c840b220607642dc85cf17992b66294866b098d1ede0648b3700e610e43db8092954307cc137409d813a2e4c04e8ad9000215742bc8b891e122e9420485ed0bf2116436c866b0bf2149c5d38ba9175a11845504ba58bda17e42bb857b07a211640738b9183122a9e01a866b0aee15ec035806900aa018c0a38aa707a12e262fc85f3014e2dd42b1847e96eb17e42bb85ed0af610041e8846f08b12b662ae856115b12a9e8de8aa695b3037c3358273098d2a9e33583cd098e050c898811095432b64553852f15412b66296853115b12d7e0a18eda968b15dc2bc85ca959f15dc2bd84091fed2b3609f9060954b15dc2bd807708a240248ad4921808203dc08f42898aee15ec20490d707a22f2c2258920813b0a24000866b0aee15ec04e840921ae0f44263844b0ad62db45e5892182c62cda04ec2890efe0272485cf090a9a3cea3bfc66b0ac21d2a3bec66303f243a47bb805522911d2e2ae84c6813b0a2401b80010bf215dc2f6857b16da2f1c064874b081612f4270912b07a22f2c7798bc516fe10cc22c914102ca118409480ed177a02745db81090f721212084c0290aee15f4394870d021207640f182b3036e2eca3a5c28916da029c00085f30bf219ac2bb85790af61d2c23f84011e760f4427884c712362dfc7dd8b3702c22ef418d8175177d1d2e5e38bc905121df400086630cd615dc2bc8f09178a11843a5811f01ee13d45bf84d3159a2b3c3bf8bcd0b6e1ae4569477f8cd615dc2bd840d218d1d2e000828916da15dc2bd8b3702c62f2c7bf840d0e632f345e48bc70cc61cc2144c0a7000200d433185f30bf215dc2f6857b098203c426182890e962f245e58bc70efa3c948619141166e0f4421c840d08022f3423f8bc508c22ee435c86af15491df65e38bc9014e17cc2fc8041008a0f8c5bf847f1ee62f123a5c4c30bf215dc2f6857b02861d2c1e88edb08b11d2e0a1874a851313042bb85790af610241e8844b05123c2401b86630aee15e42b18bc9166e2f1401380c307e22ee435b813b0d5a172c27f8bcd0f9e07b47a042898aee15ec204848d07a100063be8001171215841448bc2800300045ba82350efb0a1483b855d17851d2e03381888e631acc201c6a90c8e08621f1c6630cd6010402284f4861300fc81c42b58f5229f41eb8a72851300045ba816f174a001c5af42858cd6131212fc0ef1e4908d6077911a833717b436c4007807e))) (q (q (ReplayFast.packedGroup 6 0x10242638729012e2d2c09c8b35000e2cc459f8037018a04145c483ab1679041659f8b4b0cc615dc2bc8b4f0d720ffc35781ed1eba024e46d920d119d00163e685770af60004398840907a2125c00280970efa04e42bb857b00021cc420483d1086619ac26387290cc615e42be81c50e4a024c0e981d90d72243c08e810521c23cec35a90e71222001c3bf4105800a024c2bc857d03a601a43358ff5098d024e0e287290cc6216c87980970e521c94002877d027215dc2bd80010e6210241e884330cd6131c01a85790afa009c2f090e11e761ad417f870b1e161c5c1098093054e01c40828f25021a03c40dc8b9c820b15dc2be8057007e06d408241c5800a1df439485770af2481427e8041008a0f8c42e885910a2166c06b84d30b7207145a344fd800a48140008731081215dc2bd83d10e5200d4331871f10b607160029205012e1df409c85770af60004398840907a210cc33584c70e5215e401380cb0bc2438479d86b505fe1c2c785871704260a9c41f8105000e242a002c66b00021cc420484c70aee15ec1e88729012e00d4331866d0af215f43e681c52212125c7d7890f0196001408e87ff03e201bc09e82f8823b43446004005800200d439884090aee15ec1e887cd10ae442404b877d02721ca42bc8faf121e009c08e84fd10c2001438a8f6c823b025c39487310aee15ec000840907a21df43e6803522123ebc487802710ae04e435a82ff0e121c3438c80058f9a0b5404b877d027215dc2bd80010e6210241e884330e5200d42bc8faf121e00140498f3b00e2438408e8f2490af19ac2bb857d03b22f3c87981b71eea010407491bc800b009c04982a7000a2da45ac908516c11c7e33585770afa1c7a384c7cd05aa025c3be81390aee15ec000873108120f44219866b098e1ca401a857d007e03747d7890f01961c2438fc1d9179e46f40db41c58f9a0b5404b877d027215dc2bd80010e6210241e884330cd6131c39486630af2034438f81c501ba13f435a885705fe1c2442dc6b9121d1c2600380270e1a1c2438c809300e200148498b9890af1f342bc80010e62071427e86b50cd6102426380070e3e025c068877d027215dc2bd83d108661ca47d7890f122200f442b885b10ce16dc61d49118aee3c2c10982151df22e5a0e2c0010e6210243e6871f012e03443be81390aee15ec1e884330e5207144308faf121e1c543bf490fa1a22d3a430c5770af200dc42b885b16d216d4430477f804e15dc3868f0b0e32084c10a82a71df22d5a38fc1eb03d2304238ac0010af21dfc35a41c5812e034413b87cd0efa04e42bb857b00021cc420483d108661ca487990f7121e009c0e28bed16b20ffc8c841c5812e1ca439885770af6000420483d10efa1f34487802721ee09dc87980d105aa04e4219871516d20ffc5088f0b0e121c5c13c8751012600140e24715804e15e415382490e321c54386871f0d6a461c7db490f8bf617cc13b826f0aee15e45a78b311676092448889130b6a24523bec77d0e6200042048b8917fa0ec404b477d8cd600043988409098e15dc2bd83d108661ca45a580970196246c38b877d004e311448786b517d60a24508491b854e246a487c7310e522d2c3be8c451872025c2bb857b000210241e884330cd6131c487891b96ca001c5d5490f8196009c2bc857d054e1c6448781d302e605bc61582ed1719243e0ec82891c551df63be80008e631cc404b490b976215e45d58b9716fa00ac0f380390e1e133c2698f3b174d097e020825e8e8f0fec2428f5b09f11cc60c0856c8e53000404b8181159e15b2392c0d101962cf235ad14f18720ffc61d450f827204ac5c64105820a439c5b48b6516ae2cc45a88b6107fe04e40f380cb079b134c38742ff807a00ec5f342d388720a9a144c139021304dc60641058056009c59c40eb81a6441a06bcc45221630ea04ecbbf1766101c5da818d01d601d406b8b6d0cc619ac2fd866d16fe040417f82dd23d2424c5de82d306421c943a382bb20de041419c8a0a812f0274000866b079a2d5408490d7012e0a242878bcd0cc613045dc86b50b821aac9058bb68513042404b8bcd0cc619b439484c116da0a245dc86b521920b4435589248e53042486b866b0a1d025e86b866b012e143e26380071725025e56784091712143c59b8bb7019a15dc2bd83d1086613045b68bb9051204cc04b87190e52042c15990d92191143e2bb857d0426480c85f4109807e00d42fc85770bda15e42be857b178e0424398840d168a1f341e885030a1e130425e8f3b17722db422c8bc51de604cc06b8075007a01bc0128fa903b203ac5db80d522051cc65e38663179a191c5dc86b50d560862084cbc7007e00d42fc85ed0afa15ec4858bcd0e620ff432384c1097a2db44268bcb08b20594219807517262ef40128b1b23d203ac5bf8bb70252035401c81091f85242e5e385f90aee17b42bc857b081a2d141e887cd098212f42818b6d1796116479d8bb90052059406b8f65178a3bcc0998b93177a084c01e8ee123d22c3c5d990c9176e2ed406a8f608f9b3a945a243cd8002158c2ae83cc8b7b15dc2bd8ad8879b15842de83cd0f6f46645a245bd954e426a2b3c647219513f62388f08880710047bf43cd96d23ebc5b2840316c502c63548218813b000404e80b1079a00042b1857908be3c242bb91990b96) (ReplayFast.packedGroup 6 0x3402d800f0d6a02ec02e917310be0c6c0c4818319b51ae601780351a2e10dc62945bd805e00d4691843b18a907162de81c48d6b16f42a881c591d200440e246a382e605d46bf468b9112004437d888c8c0f1a7c2e2c3831f0117061b0917c8b6f16042e244fd8db2187c1ab425183fe094212ac67d1f3d004627e801123a223448e886fd119500468e8800f00ba016c02f80610022220441d85d504aa151443d4255801e21fc2df85bd110a152c43e802f0a5a264c2a0861f1972023c4394011802216f42b782550c0e18b42de88f10a96230c36088650a8a264c891889f0c3e0cac20c87ed10ed0046007805b00be0a5c008828104f243bc43a40118a8247442de801100be01842ea86fd11d2217c2e085b711ae16b42a8854f07c11706018802f194635540b18e7e8513184414444598de611622dec6f30dea086427e86f50dde238a2dcc4391ce5164e01980350b2516a6007805b005e00cc02f8621040a0a5c11e459b91960a1444e425b8abe1152007c00f04b61bbc2cd425b89fa096a2cdc8e30dea003a27ec5410f05137601c8720899309c4787826a897b128c299852684b7096c00784598dea0862228c0391fc9100e15481cd0d460bda12dc6f3001f003c12d88f10dfa23a212dc00f006a00c412d88b90f0614a4299853f0a8221bc46388a311ea184c7e087df0e061d144148fc7111e3e3444a82a786d2464a0a9c031006a0a9c265400f80ba016c0c4800f02a600c401a91f90cde0a9e2ac84c8801f205c7e4815308a2003c37c85411119003e7e4840302a60a9c2a0800f001a052c1ac8459030621141968dda88b300c40198d431c020aec70b44518a8223b41f7c6fb04310a9e153888b0602224a153c305060e221a0a9c031006a13347e4840300b600bc007800d0ac2446c265866f09ba128c0a985510abe02e440b845507de47e4153912321de0d5a153c359054e4544184c333238d0a9e18482a7113e1be4450440388063cc40188035089b19942654403870a14cc8fd820b001e00340a6832887df003c02e8121112e2244422818307690f0685d8516876b04646b5432189ae1f62184c84910d50a9e296853111890a262b788010eb23eaa142c619233d071637d88f48373399412e85a90046074208fc40107690476032806921c63b62085c36f06ca27a204ec6c50d960d62024c4b50ce10016190814e8007000c002804780920002002c55d0009000e0028b5f0005001608e8003030e00041df85770af215f40238bc7013a047c0858043008a2d540638bb71ee2001478f9137119102760c38047178e000c0788001089a01261df866b0995011e0018187008e012406085770afa032406a8b55176e042c0038f711ff2027208ec1871725042e017857d0af60c22049c66b21fa0002001c10b0006157c06781870ac22f1a001c10b019e061c00083bf0cc619ac00184f50a9a024c08e8bc68007042c0c3800303720a140e2856316fd0a162b18bc8838b03340618187008e012c000856316aa2edc5e28005080e0ecc26991370f2e0f720dcc10b019e061c5e3855d031b00041df82848007042c06180cf0af215ec00183e908fa2d8a085c10b168e061c59b8001077e19ac270811d8aba1312085cb33030e2cdc08584d30239042e00083b302162d240c38b37008e00042ae8b4d078204762b08b4a8217061c2b18b368203063402580490eaa1d343f081c922260c0c2e140978d160a8418b40938af215ec391400588222e22000c001218a025a000c5ed0002001425e84c1109a17e4049855f08b1024e04991e901c2000400284c1006a19ac336810b007e01d47928101028202dc7608b0c8217024c8f4810b023a2d4c5be857d0aee3dc400080050982038401a840b012647a48758acf175219b416885f30bf215e40a08ff100de11fc0fc81f117322e9c5d884611439047690480968217025c020920916f904161f78f408127301404b4005800200142de809281d7036c7fc40938002001486b9071012e15dc2bd8289021604140498c4518822d3c06984c308a22dec1e88029080230ec01e870f01ae24845d84093800200140858105012e0a2486b90710aee15ec2618093181a302c59f8b7101a6114401483d10802302401e870f09a62e0c4908b9e8127000400290d70986024c0858105012e0a2483881b9000a000486b8097023a034c075853f22762d22049c6630d7215dc2bc802916f21abc04941b98002001408581050cc61ae42bb8579006e06e435788d3241a23720dccb4b16ca114489d411d800a000402887d31ba22d2c5528baa821704740f581ed03ce2fbc0858bd2823b30440f481e518022f74085c4c30b81041604b80cb004e198c35c82890002001486b90710af215f408e8c45182206e4261810516f60e548678307185a042c3ff872b23d62fb20dcc097000205542618b7a823b001404b8001023a06e40aa84c316e106e6000800521ae047460680970196009c33186b9051241c486f8104823b025c1448001000a435c838811d0372130c5bc41b9812e032c01380010aee15ec357840309863d7401e8b76823b025c33186b902aa4342082c8671eb90016002866b098e025c0828027019605746218bad0272001c5b38c0f006e047462383ff0d5e07b47ae411d812e00140ae80010e6210240c08b8917fd041633580010e62)) (q (ReplayFast.packedGroup 6 0x3bea439cd731b7a05bc671486fa1021332048ca65012121ae2b087248cbf1b6c32f466f8de6260232fc86b054624b44818f911e360a8c496854110d61b0c152866f0cce0a6c89185451fa60b1c8e1897115823d8c2bf856f12be08644b38691093a19d432f486b854a21ac49e89371f921bf449c486b854a1bd449b43c98792009212bc1c307ae095a433c49d1fde3e8a432c7d51d8a4014754486186a63afa42fc20110b715dc30d86028c7314bc295894084af02bc31c8f1704ae1de42f391ee90b319bc262471d82660ae44be447d81b2445c23e91388d2f1a5c87a43b387da0ecc230907b07b61e9c38e43038a7a0c0c10c485799ba36dc0b78d6c8e5b422c75a903a8e271cb4389484d9b8e05bc67548499c6a10ec64a48459c8a32b410a8e6e8a7714ec78a85ef228d20ee28490b290530fec27f480b81b601ba0ddc58d037511fe210863d08fd124e02181f300dd1246249849100dd1dc634a85ce84ab09543b88eae9007085c2c083209003200432686491bf520066ea86471bb11fce88a81ce8fdb12741e047c5837a3efa36fc2a506a21b7a347cd851df23e2a190c32113a61bd44e643218a9e26ec401868f13161b842a88801136e272c1908ff3139e46e44e6468f90061a3c3f689ca8d1f1f144cc868f0386153c4dd87f30aa226da3f9d12910051f163e289cb0a961fcc4e047c58f8a2732401c54b13811f1640b898b10060e0c4d286c303fe1bec4e885450aa2153c4d789b70f8a26ea401c69f0dd617ac37d899313a120064e987ed8d36154478c89b70a9e0d7c20d89bb093a1fcc4cc81190fda262c3fdc0af20891fce2a789bb093a15444db8f19102e0e0c4c5858513491fb63488119093a0c8479889cf134a0c1415082e120661dd2190c643093a106c34990a91e62205c1af89a513320a8408c86910a3a0c848bb47cd86d20a74360849d0232204c3ba905c85a307dc16840b381660a346ae410780f2041a3e3c64d01aa122a3e2c57107ae200a189c1fd237e1e24189479d850e09e44f547978aee19c23c1c45915290c4632e831083630d3c0d8477f9e7611fa3bec6c10f391d6e088801f03651cc614a83bc836306c475c82050c36456419347298352119426247258d261ada391c0770295118e204849884bf1a341eb8631083612747a58462801b003412f40ab801a02aa390c00d12691c7e00691bc8557003415544ab801a12aa0e5c00d03951256006849489e700342794715801a291a28fc00d0a3d084600682108e2300347b3470f801a3a82213c00d084d108e0068422852b003414a4025801a0092037c00d00dd0f3609783cc8e1b18dc2f445b98e1a16e473e84371ce916e621d85b88e1b328464f843519391c2e38585310a5a09e44fd470b8a6214b44e347098cce1ada218c08508611c0633c8f868dab1b1c3e346bfa36e3c9c82146698cd6199433490da8d73190c31d81d08d6b00342078f528d2f1284780468b8c621f12082c03d02090c5e34483168c230ddc50f45e98d121fea2dec68523b5086e308821a8acf1b2c751449f8902159a1b8c5f506e110ae198918287b303741ec4035885600d2201c3810805107624f841c8b53051435d459d8d8217a210dc32d0435166e35e918a8b271afc763443f8c1210fa271c00d082607e47b344a9859647b2082c0d30209091e1a3824688db1a5c48c4465801a0f3c25382950846026422d443d893a136c80f87b30f850d2e77e8048868b05cc0ba8d88857b325c71c84371c6d0aee022804109521a5c27a429389c6404a125c2a304950a16057862d08d2119c2f3864d2039092e3528918805f00bc4c18b030a5a2b1a017c02f0a6214ac4b4424786820d1447d420d87660fb41e24203804e033c38841c58f32080c266415380ee14840a640bb80ce01942e940b58b3a1fcc23140618052009c62d405f85523bfc6c2899b21ea465a02ec24b0492395202dcd0b1a06091c68f4035841a02d404340338c3e08e411f8191036d00c68e48f4d1f6500be4a2852f15650046634800f82de312a006c00d23f219bc0a9400d8022003c02d800d0066017c34586b5017600bc14b80310b66017444188e3115a22842c980350502235443c8199015e33f202ec02f00ba1bec44e405d806a017437d887480bb1bec01a80310b66164c007805b00be0a5c34580110066232c514835d08d900c6017868b0062017444e803510ea1d6c2cd405d806200bc34580110df6228401a88790eb60a1446a4035801e016c02f8297002216a41ac9172805f1ad401788a900221bec456402f805e00c6007887f0022003c37d8882805f017401781c50d16004424188e310ea19ec1a5854f0a9622cc48b88be805f02bc02d800f00be01741498639082e018435a84330932003405d868b002200c40178033006a348c62a8cff198616f46848465087a085415d82bd0f5e40ac43c405d8c72105c02d80610d6a10cc24c800d001e02ec3458011006200bc019803500be01740578d2318aa33fc66185bd087a0aec15e84650f5e1c0436a82971a120a04471405d815e1ae4008848311c6184c345867b0d7a18e4006805b001e1ad405d803500ba226414f833703fe202c5108789086a2d748c546b9890600444718639038a0d7c0578f1911ae153c2a588b3117e0f5c2958fce80bb003402d800f0d6a02ec02f86b9052e) (ReplayFast.packedGroup 6 0x41345fa806507c2007405c895080c3003c284805d168a130425a841311ea174c0fb86c7009223d437385cb14aa3d642f8832480bb157c2b0849f001e43d436382670dce0122017c8910c9221da007c55910fa14242af80470ac21544283800f1f36264c46e83bb17ea17ac801805d13160edc44c802e80bb3d447a48263003a1bac33291c2805f00bc1d78de0805f01846e1400f8a0e142c2a8804710fa0174007807f1e92098c405828b0649003e284855f10fa15844c580c50a16141c2a5855111e6011c363872b109a1b9c374802f129a084c1148231044606e404890950c0644bc1fe800f0dee251a479c047076e23cc46e894e876f242c32383b690fb14244be8f9b0abe154428383bb17ea2002133c26711291c6643e86490e3125f62af854b0a1225f24d2d07912a125f64be89998dfa00ba133c2670c9223ba007c4350876003c637496f8c9a16e24aec96f12b925e61fe8dbe92a3215c4bc887f12a1242e4858dc2931708bc8a9497d9bae19346fc405da02611e402e496f8c9a25ba02ed03500b9094e14082529217242c6fc49798c9a215a4b7c6471cfd257673e86491d3525463268dc2929f2134442816302b231d24a6c2911e620d6a47dc8fb1b8d242e0ac8d3880bb42bc1ac405b80ba016c4858e70893f432c24f864917f50c96192835a92830e741d78e58912b38ec44a493582e205cc667492582b2057c699490f9b1a05d467c48ef91de37c2484c4211fc122a6454890902be243a484cc8b02ce384a454ce6b1c1a057464d439992120e64454437187be0dc47f048f183062262163c8f1058e379a490c16718e923c60af88f09237057c0ae8ca891b713042bb85a30b29234646888db02ba056462e4371a16e0dc248ac9151a7d246679e83cf200524560aa8c869227055464042e785ce331246dcca102aa354a229c5ed0bf2114a398c8db1c4d0f2621183c90e61244671c8e9302b632d2487c15b1941242e1268e4a8b5b1b1c89f43b98b5a0ee479e8600909b21346bd46b9831e1ae244fc89f1c7123ee4088d3c91bb050446e480d901a3e5c8d18d2c91ef31e40aa8d30858f057463d4049858e012247ac6c70af21a6c77182c7858e18e2479c1f91015230e1b48365118628da478c15b190923be0b88d7c80bb017402d43a590f205cc173439f874a0e7a468ce1311a23502476ceeb06460d62120c5ed0bf60902474c2250466180a471c5ed0bf608fa2d1c1451e0a168c02448dd8d8e0484809869f2141235e46b88dd02ae057c6b448dd9d2e05646b048db9c1a192c71148d79c4e35340b28e3c91ab17bc80c42ad8bd60ab2469c8d711a6235462d81671a95235e46b815b02ae057c63248d7995605640ae8c6091ab05948b38c9691a7323c8b38d448b7716fc2dd8ab68773401c1dc43b7876e372244cc96f12f1101620283e68c7305147f445aba26e3c7c5e58b0b0c722be21d9c001226e2d545e38bc507662cda1dcc6c722f216b41dc85aa87330eac1cc8e86876f20446b4815902ba319a173c15502b2315a0dcc0470a0e142c363871b045208c41118e6903f23d5c44c828d0c060f7c7ac81b9076e062c00d82e71ded23460b18c8a919f190c13742378706412a113c237044d1cc6398802491972a0c8af8b0a919308a414848c788263cfa462c17102de346a133cdd302e235b2030c26700c1230e2da85bf14ad22fe18e867090e733ec4398d8e917336cc0b88e9890e705d471942dd85b20b74727472b90e61caa300c5f10c01227e709864b1c79226605d869b0c760eec2d843fd99ca05bc6ba43a587fa3a041d28e5a9107174c2e581f723410e7e7088e1b073e388a1a2ccd3068a36aa395cdbd19b605d46b5445788ae352238dc1f91105115e6a0864b1a990ff61d083ab1ccd0ee61dc83e085a700e444f40d3808607c4037406181a6352c0308cbf1a4e316c6a188991a99034e06480d3197d099e24080c508ae099c395871b11720ff470f8c8d05a633ba45cce3d19f60b4c64c44578902031422b8cc89167343c0b88ccc9147127428d458f9ba605d46b642098be20824100858e913f00dc664489787ea0f12048c8b3112e227c03980911145202e01f880a916732543238c9890e721cc0b98171198d137609a812918e10ff61fe81ed09b922b668486471a1922466518647193d032e4488ced0186322a062c0c5115a032a44ec89d19e922b606780c91899032e64a80c319e9031606580d3018a3152454ce5b072a39ba451cd890c8e363a450cdc90c8e370a44fccf50c8e33ea22bc037005231ac6c78d8d1b02111c0998456913b0d14716489985a60ff401c812d03da3db244bcd490c8e353244ace110c8e385243ecd550c8e354243cc87d10f232ea449c6a302de3652448c0cb018a313a447c6fb0dea23da446c88d11de1bc447b488d8dde1bdc479488b9dc6174a444c2811311221e1d38fb4910b32f4696816f1a49220e2e98a0100dd2206022840100dd21fe674816f1af1132e24e8874819b031c0668c4c87773cf41f083bb09950f3601c83cc90fb05bc0b98d2890f721ec690817119b121ee0b781731b6121e60b88cc090ef193465b47198c9a359222bc8770e3107ae2f685f908ad077643c887b03d60774728487b90f2391c0f08e5e90f3077c0f681e91c9921de0f6918e86070c0c491480d9f2e056c40648758832))))) (q (q (q (ReplayFast.packedGroup 6 0x219e1eb88668a4f1b242f785f5084a4572108c8f9055208420f5c001077e07aa108c2110651147e28f852690e7478c26345c99bde1724675486182e6371a42fc69921591bde37b8cf6909309641c642e981f20ba40924295852a3f7c01245ad8b5a243c71840cd8c36033209bc12f026d204607188110f7504de09d8d80825704dc0958d9c902320ac17e480b81a60bd238dc6650989115e2518ea700f50df61be871a869b191442f415f82ca057c22b4337869a248c4bf8337126d1ffe25184c68eff019c8ef471ba04a14f21bec37d0a791bde0b8817319a91b960968d8a8d731bcc56346a38be209ba345c365147d19be07891b08c7319bc10c42df94a20b7c54543c984322a6416f8a5c813302641e442e785ce33e2300c001087610d45a445c982ea35ea2ddcd6f19be05bc6dc45ad8b5a05c40b78d1e8b5b36bc0b98cd68b57215c1d683b11b71168e00d91b48b2f099412e85b084b3096413286028b1f163c66e4595876225022c8cdc119ce05bc6bb44fd81ee4152277c15910f10dd6360868a812f0dd404b44ed8d8213b222ec68d2251076e0ed9082825304a422e42378d3e08da0d7c5c9035d07be0f786b88957007c25541cb8702072a05ac631016913860208b8a87fb37fc3248dd687c3341c3518ccb02e233b2085c36b02150eee63581631a4d0ee66268163197d0b5e16c82d71b2100be4ae871902c600ba15ec36d06ce278a145c5bb0515062e15e818b10910e7e1cf8d3d124a34b21cfc3b9073e055c6e343b9877235144928d5e87730e7c6f343b79746057c5d740919222246c04843b388fe0e621d2cd9311a5099e47d826718ea058c69641af835e42521ccc42120e61dfc22a401182ba0042145cabf1575096e0789054819b06a42cb4047910e011a065c4fd06b101860aa801080930334065404780c23ed2007cd391226370a002c00f008e03c41d28005008e12fc260825a800b003c02380f1074a003c02380f1000a152c3a040058a96011c26085090abe12fc002857d0af217b42bb85f30cc6138436c84ef0dd6127c3ff8561051601242d5428b893e20fc10983b30093060c03f4005808e1304284855f097e012434d86e7000a104c7ab856111060e644b78166800b012437386e50cce011c00780f105164224002428b808e130400780f1028a1b1c08882cb0b2a05340a7808313360d443114049801e011c25a80490f02053a0c5c439086a324a05dcd1302de3692024c0471f32003a023c28b008e154483c40478ab2003c28480490516011c05d83b70d36062c1d2c0770a9605320c5c6c7011902ee2848049008e003c1458077212202ec2a5869b0b5901262ac8049001e0a2c03b9051074a15142af85610a120eea024c3a50abe1544007828b0a1218841dc80770a96053407e814f10c2423c04d855f0ac21b1c2858507008e3f541dd91e91ee2034c529807f0dce235c0c588f10c8e01221ddc89512ba164438c43a5801e0a2c2a583bb1f62157c2b08509204e225438c895d02b20e921ddc55f0ac2003c145912b07760ff481383e08b23056403f41d183a6205c0e844ef88262fd2222caf30232297a145c28b1f7a003a1fec64d0c9222e21f0c3bb112622b2145c5590ac21424007828b0636234c1d2c6dd00fd0a2e007854b211e15642b085510a12157c8958f1907c20a2c7cd85cb077623c443d428b80fe318c1d283bb113a104c7ab828a87c33c647eb8fd91fd6019440b8643041643321e3c6e7117d0eee439864711390c962908fb0851719344684257855e009205cc37b04ad012671a8e05078e3822007c00f0aa215842af8559064a051414586e70a1201242098b45076e246422a860120f202e43638145082612d433886390b463bf43c083df17ea0e2427788ce80931514260845508a641e436390f50092088c42683bb00fe057c3238de88777191c6e4428b864a15642af85610aa2003c1dd907905150eee87a872a876f104c2e981f708890e7e0b289251b750c961db86e70a120c942ac855f0ac21544007850b0a0e011c46e854520f201fc11189510c8e02e41cf88d6876f154419290790ab2158402388dd0e550e7e117894c864b003c2af85590aa2158422a8f3d0816151428483cf17ea0edc03f428b89821152133c81111f6057462c40cd81a20332131c16302ca31ea11fc621047d08ee2f591c0844b23f41a18990844721fc6e1420983be394a0dccd7919d205d46f641678df61bf456340b981c21c6a030c3a90746382a007c5590a12003c36e806100ff1bf437d898280c3141c28585610aa2152c00786dd0a1201fc05c915301c23b24119822504761c6c00c914d00c219b402382cd022102e64cc805c80c314242a8856100fe157c363806122a6038483c823322ba1ba4395407f8abe003c4008b4511ba01fc1cf4091992a059c711407f934a1934454405d858e371a007c05d0a12141c00784b511ea3d5c2b090f5097e157c36380911f36264c2f6861f00920a4434f86e7206e01fc4788647118638b2048c05d0a12141c00784b511ea3d5c4c5856121ea12fc2af86c70172018444c807f0dce2ec4024406180c2191c04840b9896a23d426086c70b2a236c2c888c903ea0824373832481232284643815d1bfd01fe47788a080c322846fc815d1901017600790f50ab215842a885090abe01847cd805d0826) (q (ReplayFast.packedGroup 6 0x158403a40018006066c03a855f00ea15e42bd80010a0229e2000c7b7017a000c00083bf08a6001c5e68bc7086a46642bc857705162ae49068abc800f061c3db80bd000600041df845300ea466433585770af215ec06b8501238600340038601086a262c62080871839001e00083bf1f12000c22984f7233215e400381310aa20014551809315622af412f8aaa801b000c00083bf08a646642bb85790a963d3c062813112360034300828a81af1edc00083bf1f1202f40018453233215dc2bc849f0432024c62086f91129024e8cc80010aee15e421a809315722af43dc920d0f221dac61d40c5800600041df84530a963d3c48d860112b902f600187b7188e30fc8cc85770af222543238598812710d424540878da6225203ac18d000715742a080030ab201d401f8041233222342a58853205901d61f1919906c6011402085770af222d446688d9241a035a001c55b000500360f59199000231045a78437000f1bbc35c40038ab215042ae8003000e19b404990f1001a143c41f82cc801b000c003800d0126178447180871f7620244d24003801a07ac00391990002143c001883f017a1edc868807518822d3c5ee8217086e23fa05ec50f107e04bc8cc8769168a000409c807502b62d245a78b3903ce16da03ac1eb233200041df85770af22d0c2748c2705162ae2001c50f025e000c4cc9199000200b433185fb0cda17b42bc857d1dea22e403a87b721be101c8688f5d188901d645c812f00062664000802d0ed21edc86f84071eb900360038093218602f400690f100ea138428740bd8aee15f4001812f0a1e3dc406d40078cc617cc40180930a1e2cb408480bd064a001c37580c5026217e47dd813d20c243c44cd84f104821bcc0848999032e2f241d78c0c832f00040168f5d0dde07ac8cc8001077e15dc58a89db158e065c5ed49a5a3321e0a2fccb2d01b73dd490288b913324664000802d0aee15e42e590df179e08647ae8c3d0c8e311205ec8030126143c8cc8087165a15dc2bc85cb21be2692043c5f90bf600342f0808701b63b044d380bc934b46642bc85770b9604244cc8001005a000c7ba920511722f3c7ae8baa900714fc401450fa33215dc2bc850e900746642bb85791316143e2e5849f164d13a60008bd70b02309a203c40703da07845f044079822077c5f642ff8dde13a2120c9a5080e0bfa09cc241000215dc401412f8a1e04ba084c13902122f224d2c03d006e2d824ccc00107ea0fdc61e49958dea1bbc4bf491b80020efc07884bf08a641b246ac1f70599200e5d98bbd166e200c5e647698ed22f2209cc13b02722ee2097cbc9025e2dfa45cc03b00722e023b4cb4b02b6308219cc339117119be07b8722876f0edc5ca45d1804e32221b1c05900ae174215ec2bd13de0d8c536436194c20d8454e4649a02214f22fbc5f70bfe17c433743bb855a08e446a8769036d0ee6042852502990b9e1738c6302e605d41dd85ac85cf0b9c48d83b8816319240584991909a25e421a822293071aac3568e848d571aac3548e82826f151409b497d901a148446949259b7635c40b78ce08dcb24946fe426384c634ca09bcf9b1ff904ae09b812b0dca38720f1c1e903c6390a4b7c01b003e429c04f494d80ca01a4872458f81e21c8a0dcc58f0c9a06e2492cc8302ba371238cc71904322534356892487870fd41e1848a92bb2b0c3778ac48f8f1aa448a40339d9a00ca3dec7bd0f8d18762a1861d22dd253e72f86a91cb925366ab86a91ab50f2610c86f30791250618d83569057081441542c7a1720b1a0aacc7f1a6e05546e049119222371248ac9151b9124963558d669243151447a420983da082227ac4f5023e131216ecf471d210b5e16e82d71b3d246e0ae81591891041e0718106923300a40138c5e8a4f17e4293490f9bbe31e40b18d30858f0804487823c80bb017416389211b75244e30f861d2209244669d8155190510162028de4921f40fc786826a826f04e409b426581c209948ae4247848e2652202cdc302ae34e219fc33f08091c363868de8844b0cc411247ed86621fb2485c1431fd110161988347142d0fa620283e8918716cc46148fd8dea2aaa47dc6f5156123de24e8fca91eb028c88f80a48a3b006c28e48f39b6e375c0ae8c7691e3377c6dc815d18f123be6dc8ddf02b234c246ec8dd1ab2387c0aa8ca691bb47740ac815d18bd236e3ce89b091a323441cd88cf84ce0c6c63148a1914228341828a249197481c75643e99eaa0fa2464c6fb2265230e7ea88948e270f5c38944e98dea2b0a234c63107ae1ecc3fa846909d246da450c307114122fe19f8a328e53142429f83df079e1ca2045c08b001522e60fe916d0eb21f547628ece915b1bf456448a1944a0c04527487b8dea2c123afc6fd13b90cd619a887a88831bf4582427b84f61d7c220487b8d0621ea44ac8cb22c1224e50486f51405094e0ff836304a500c61b0803085cb0a8480a8f5f05c9224637c8a7c849b093480f4887a3ae2bca441cef107cd21fe2cd878890f7127443d916288cb1884232451d8c3221fa18ac3150a3921fe1e79124816b0f5c05a487d853e0c5a43dc29f0cee0c5636183148b83032c36e42518b820eb412848798226136a329c6950ca521de47b8db880631274018470d9a7e055c6e442af81923e82107c36d0e19065610782af0329) (ReplayFast.packedGroup 6 0x1b7400e8351036a157c0c541b58db2187c2a2891311ea34bc83383ad11dd062e2db85410ac206d413384c103160ebc47841b58a8216dc36e801d06a2142c280906106363bac0da854902920b9c7a888d0836b142c2a086dd003a0d44775831b0a0241842db85451fa63ca48e184a70e820b9a00ec5b70a821b6430f85451fa6141c2848501003a128c2a5807b0afe15842af83d10242060c0c54121814611642fc40a388b22b1200ec5b70a02150436c861f0dba15147e986c50a0e142c284814f0bda1eec17e898b01460294833801d00360064032877f07a206d4090880113222ae40c189791b6a16046e445ed8b6e14042a086d90c3e1b7419585450a1217b42f985f7088217e45338aab158a07f424e83651df6154481045f9800a22b2220c441156117de0a7808f0306158463a4441800a11022f9c14f0be617dc29681830ac2371a2fbc9b1000a26d22f9c9c3000a27222f6c50908b116de2a086d90c3e17ac36e85451fa6142428085b70a9600144b3895f0432250c48189710d0619d42b7849d0d820cac2f6893706a241644918651125917b624e918503fa24b434f86eb06be21d22dbc5090af5166644986ef0df628122cbc6ef15e115662ac81068b0f15bc33e80c48b0b15bc062457d86f22a3a2bdc45923b226122bcc79d1112236a083c541020d15de2c286591da5159e4d886fd136510c663e817118d1101e2a18537104e40dc36b8f290aa210c4203451b83060d942c34519938a1b6c512450f8dfa257a27fc07f0b3225fa083c55b001d0006000810689e300042fb44ed8002242a1a5c00106950846000821085e3000417844e980022122270c00110bd12ee00088e88973000440844b7800242b212cc00104b112c60009142895f00048ae42278002089a255c0010d2d092e000824a893f00042b3422180020882236c0010da9114e000846c887f00043b74437800228c2214c0010955020e0008082880f000479c440580023ba21f1c00121390f360008428878f00048604389800212ea1adc0010f0101e60008078867700047f4408d8002023219ac00121410bf6000909e85d3000485742df800223e2120c0012145079e00086b0832f000417e418d800220620aac0011d6104d60008eec8263000430140bf800219c2007c53f001d025e1eb876c806318a43178b1c801f025c2a78031012e003c05f8533077e14a42a88131128e25ac4b1895710821f6c3d5843f12fd04c603f9134817f3f2404bc139001f04d42a78001006212dc09a80971f76003c8578359067e4692007c031026a090404b85510a663f247dd8f3d096e14a4007869b0c763c6477185b106be0e242cb829b05d209a44a880be801f3eec2618f3d001e04c40f3815515c605f659083d715e5003e0008fbb096e1b1c294835f0dce0e24338829b001e065c0c680bf952e2bfc3f68aee801f130c406800f06b1025e1208031026a14cc04b8fc9206e154429480bf0dfa05f204bc551096e14cc29483351e323f2405f825f0dfa025a162cfc914b109061208a58801f000425b84c3101a003c1ad82c5081a172c30d82011eae08f20f3c9110d5a21da007c00f03ce0862098d13b026109067e48134842f0b7c58241519ac6155a09ac0310676085c7dd81830a5214cc2618dc51a5a370c3c183fb026a1a9c6b184ff0aae1f3c22f87a3103a36dc12086f506de2bfc54b8aef06620542120c183153e4734565824106ca36ec1148dbd06b23e2c1c54217867600c410b83b59ac61e0a10bc4b70a6602fc29486f50002060c5838af7042e1f7c3a281eb14c623e43c1433b876a14cc37d86ef16022b1454c84190c260d9419d43b58df602fa1d2c65d017905f60be8b0286e305cc6cd43639a1e340416d8cd0866b000436383c682fb2b8c0be8a06864b0a8c17d415395922c140a989dc85ff1aac4c18e94826304c43954241960e277c0a9c1830e6d00c601885330482086417f8aff12fe2b0c3798b2b083214a42a8854f017e146456f8aef152e1f6c3ef849d0d060cd478d8a2b02a62c447bd89d70c2a14540fe835f09da47da0a9c56f0cea183c769851b02a6280a17fc0310b320906018824100fd09961b485bc848300c429986fb0482097e37e8b0284831bf437d853303061e0c56384190a5215442a7851915c61f6c24187b3202e370c04b8a072356053a10bc8412092146420c8aa90a9a2aba04bc6c115e62b1c5718b211082182420c868d0e261f6a018c031012d054e40b853c812f3f248328d630a663f240a98aed0a6614f43778aff15de02fc04b8a9682a72c045958ac5083202fc3098a990676413c1be40319f9204e46b181530dea2bb429986fb15962c1c57b8a9f0062298a0a9c217000212e447c90f50dea3b4412080f102a61bec57b8a63030604646358d89086e361a120c6f521ea1bec0c18af7076a298a118cf310585085e7be86651ec507ae1b48eba83cf1f1c48841cb860a08620cbc001032d003e400800f0e1a262c48a400f8c8e2004202898b001d066e000823104b1065e8a9823304c9063689d813112a104e64ca8add130d04c609190ed024904be17f90f88213188439440db9d3a220a043c53f010d01d6332807481af24241b840c58d221f3205ec68d095d024e1f883cc810f186439040758962072a006c3a5073d001e0f2871c80070de439640018002))) (q (ReplayFast.packedGroup 6 0x2a6c5438a730d2214ac24e8fa30fb21ddc3e0811909b60f4c15a869b1e3216c41af81bd1e2e0b8c32a83a3122d0d4e1538938868b1be45444223868a153c53f854b0a8243bc7e98a7d14ee29ec2df89a314ea10cc499814f0a5a023c6ff822319090d162a78890868343d48098669098d0cce19686fd13c90cb64f38fc913d21bd44f243259bde34d46de40b38c8a02ca184c2a31f710c0635284b68577473c2b642238efe029207ec1410445004e75381490a72004c07e410980260422108c01304210aae009851e852b004c14a40998026026214cc013092109e600984648447004c35a4087802645aa03cc01309c501d6009808680df004c38f406180260aaa02cc01300e9015e009849480ab004c88e405380261c52022c0131e85010e00987108083004c387403f8026109a012c0130845005e0098024802b01bc009c2790026214c2918521003a005c02c81368027010c13c80790b0a011402a8053002a004c01f804106120074412816b02223b64030404384f2015c2c28043002a004c00b803f0082052c395801d053215b47cd8223091a435442c871b05f60e2a14cc54104f3015c15d4061910a244403084d31ad501e602b807905320c9403cc279007e161402080790a82213203cc2790b0a014c00a8013007e010402c814b10a614842a385490b5a0c6c18088b700f23afc24c430190a6151c45a80570dda22ea13cc27906020c9602b888e8603011445a88e70a8e14bc46042bb911e0a6618088ea84f314a413c807900ae019c45d86f5116901e62c2804500a60054009803f0082052c42985470a92229445a8545013e226c24180790636024213cc05300b209e402285490a9a1234458852d1135088e029805904f1015e2c28053002a004c02c8a010a96153c2a8814d0612088c02b80050532150402b42998ada09e62a2849880af28042a5854f0aa216140098045002a053418482bb007e010402b855b109a14bc1924223916a09e44554057802600540a6803f008228041118013008a00540a68309007e0a640c1805719b61bec23088aa864b015c45b43079e5633c202bc057115d0c0637a86ef11cd0aee45888bd07ae229a14cc8b50df622da147c0af06f60d8a13cc3d711b1015e1eb88de808f18648ce40458b0a0c1c436804520a6011402980570532011a022c32d002a004c76e832b065a0c241998869064a0a3c13c884706ae01141c382c303fe0d02022c30710da187c423832b065a0114438838d04023a7c42e86870c5e1e3442a83cd109e0f5c4288503057509e6196830710da0d4c1c08278851f014c02c805500ae20f401f804110860c042dd42799072014c01f804100ae0b0c147827910ad0c961998869065a0c1c436804300820d441a2838b0d320c921a2c30710da0d444238355107207f41958341865a0d7c183886d0a8a152c2a7884b10aa132c42843338dfa218a196c32d002a004c2c2814b007e0104395432d807e01042c2872b10c6214c183886d065a0d4c290844e865b014c02a8189007e010402b883905320a1c1f04307860e159a184c045007e01042c8430780aa014c0228015002600fc0208a0110ba153c42881890aa2152c427814d07ae164212bc4410e4903f607e825702950c0e1ab86851206259c49b865f12e21b041508f91065a15bc33a878723fa257a160c27912050a0614082c2826310843108130853b0c2414e429f8c6e40ea14ec29d067e24ea14ec33306820cfc48e41b583fe06d2145c49d05420dcc28286cf0781095612a83ef145d09563d68992842f15742ac415386de0d945364079913a23141a240678a8a3f4c3628ac11ac601e42558541003a153c29d84a109ea1a9435080670792054c37a821682a70e2c2e581530dfa15f41b041539be237bc296828a80cf150400e86df23ce23d40a9853d039623c40a181890222019c2ca41538dfa1bd40a940799fa6150414f91e70dbe10dc00e8fff077e153c03c853d120625c41818923053a0cf412a407980f21bc44ba8931120e44f4494429f8a8a153c6b186391582040c2a7854d0a7601e4378893d12da25644a485410c560a7c2f98906853f1774227892906560a7c33b830706220b022f9c1fd08320d9419788750cb20c4a03cc459130900d603c803489eb128427a41eb8662060c8c0878503d517b6154843e8aa7154c00240bd87ae02f22ebc0f71f290b26164838888f711ec79e44478822124a103c163040e111a237c46f1e7916de29080f10e81165601081368b0b01540298188801f003c2b645818a1215b22b3c6ef10e1141634888a28a03407420d87d70ec111b620d8f788883141400243359f4e12c2092c33502490cb6250846c836b1a340da43119d8a0d94188886485c30cb436181fd050e0a22135c28704d61bd42a789b484d70a1c13589970502262437a89b50c86093428089ad05c226841c2844085c31274348811906d20a84819873f0eea07ac1d582e08a030a1c37a854b1369110637586930acd09ae143828113121bd440b89b4849b093447e8aae849b3f2455686fd155506d61eb85710d86127420d8813210e1dcc3d7824d0bad062e135810a8243165409083970736382a090c59520f900762a085090a023f4c2a286dd0db217ac00e835103160484370854b000a4164220821914322aac55c8a410cee16120c5c5b70a82) (q (ReplayFast.packedGroup 6 0x2e142ba8571028a124c601863f17c502ae01d8bbb0f1e00b404cc007170a00e4096816f02e22e845ad8c1301d62fc4068805103d2300a01dc79b0eaa00ec01ec007170a15c41fb83f507f20fb460f8c1b184a30640a380e7088e27545f18c0303b62f5201dc7930f3e00b40038b85007215d42b9857100762dcc076800b174200f45a0807316b6169c06c845f07b6444460c403d80761e3c3978007170a2dcc016803902522e840968b2f05fa13ec5ad8c0305722f541158bf103d2031c028403b807603c45d0403b82861e6c3a683bf0ae615bc088803b183e12fc6118ba1007a2d0421d856b04e6306c22a8509003a03040b383c2807b0acc2ba856f01be13ec8ab821303422f540d681a70156026201dc7950f9604b47b780238d5a300a003c0070076001c0118c15025a0fdc07d87950f9613e42678f33174100ee1498c1e80472e8400385e116e600a40118bf1007a306c06a812d0bae3dac7998bbb1806307c26781e907f601e43e887cf0e9a1f840828f41027a04cc60c803b17aa30945f1818f1ff500f601e8c1f016e15ac5dd40b78046021e1d88bf0807b008c5f8803d17760eac601403d8812008c5f88007027e13cc2eb80e720be3e542f080f918062dcc00c85710ade00f461281f7088e2f545f182b9211a091412480b716b500f600c84cf165e15cc2b883ff02661fdc3cf83dd08523062011c007007a10246018043177604fc279805303b207d46128bd50046307c09987f90e9204f40774023800e008c80940438086300a011c0e9028203f402980d303b207d46128be300462f5203cc12d09f1010e0c08042807b300c01e8043875e2eea01ecc03000e03dc60f840b00f2010c01e8c25041207d45f18bd52026008e01585710ade021c01181010f4903de072813f1806306c09685750ae20fec07b80d3002a2f8c0ec81f903ea00ec6128bd5026600ac3fb87fd0fc201443a882030192071c5a08b5b048a440207bc3fb027e001c2b98571081a10046128c19026645543fb40ef8bc22dca003c0f717c6001c60f82d50aea15c460181df03921d4c3ca80ef02ca3052077c2d5180603dc5f181df0aea15c40e48753000e307c3ab87fd026630940778b73208e1d2409e8bd51cae163400f801b03ee064c5d0814d087e123a09ec5750ade0ae40cf40ef800e307c60182d50aea15c407b8be303be07243ab87fd0266309459780ef027a064460a8111081a410416481f70b1a1a642c4419185aa15d42b880f717c607243a98795000e307c0b2c5730ade04ee1fb83c4826715c42b786af03da0ffc2e140fb8ae615bc1e240f785da300c1cb8c12807b07c4021402389ce306401e812d010e0fcc0d14007965e001c5dd802309660bc407d8c0280473054011800717760b542ba85710ade300c07b813317c607243a98795041a2e8460c84e7224104ce17680fb872a304a07bcb2f03be06ea011c0fb09be4532003cb2f000e092c1844007965e0594612807917e2001c3c7813b182a12cc1788c030726304a003c165184a04cc5b9856f0e5e1d3c5d080f7182a008c5ea8007180503de07b844318322b3426785730ae204ec1f687a082cb06441188c1502761e4c3cf816484630b5459785750ae212cc60181ed039206ee5f182eb05e602fa0c8c13316e615bc3a987570e4e1d243ca87a702763054601800717aa008c6128165810e2b345d040878ae615c426784e718320fcc1ee4023881601e472b81bb03ee008c0c88087047e400209dc5730ade225c2b58c1a826705940998bbb05aa15d42b985710ade04ec5f181c90ea61e54260856b182a225c60d413b965e050409d41659806050459781df17c604ee179834a8267300c5978395182612d4178412d980604ec099812d183e2dcc11a8b8482b3351c0ac81651c4107ee0f28e0303d2077c70784a91c0d047e08f813902a3095c0a840b9817204641eb83a482a301fc08fd123042e02d619580b50792105c31586fd08b226142a586d91f3625a42f5861f12e61b04482856f050e047c49c835104aa4164144892f03f61fac118869b1131047e0fe91690f12286a05ac9930a82047c2af811f0866095c30b83c9082e0f0437a8975016a104424c85db164502d67c286b312ca19fc34a897b0b6a02d208fc11f10d611042b6411f8c3e047c14386f5120d047e30f83c10c2e16042b085ef0dea054421990670a8e25942d2914b0b72365c73d811f09a639da1e6c6f512d90f2637e89550dea095c4ac43c18906120437e895507821bd44ac43c190d611041bdc1070ad900164af837b07822594499850f12c2257c2a5895b0a8a09342a8894b10d6001431581070db2187c2f9890087831bd44af437b8df6258a1b1c569020d0d561a388be86a71bec54f42e3945a1bec519412585c604921a2c545195e1b7c00e86c5068213b40a181110cca16521a0ccaf003a0c0e7cd887285c7404c2f0907e84473f2411142b590de131a111c2b50a82152c2e086dd06aa088c267881706820b8c7cd834505c6205c1b183530dfa0c0a1a9c52d06a50d8e51a852d12550d161b1811906890d8e0a78d7a86a71bf454243458dfa28e2171c223102e28ec171873f06a50b8e2a58a87093a3cac7d98938856b152c15a83450446127440b82e3147a24ec296851706c31f7c3a282a685c71be415ac5510446133c40b86431476) (ReplayFast.packedGroup 6 0x22c04380050dba0d441598095029e1bf428c81830a5a371c1218caf229617541fe40958a961d7a045c087000a1b741a88fdd050e025437e808a812b0a1c04380050dba0cac1a885dd1f361b14055814f04ae01e40388095151628fc29683691bdd02ae002808f0db217bc36e832b06a23f742ee8f9b0d8a152c2a3807900e202545408a3f03060da408c90690bc23ccc2d283248117023c195808b0132152c04a8a9c81332a1c04ac36503fa1c1c28a408b8a2614b40a78c851316375a043c0871fba022c12686fd0dea358c564408b810e3f7404584591159022e04580871fba177400286d90be217ac36e832b06a23e6c362807900e21bd453689b5148a054c0c18f9102321a443c582e50e8606f48d781768117021c7ee85dd04d6001436e83511f361b1414882bd0dfa1bd4564838d030601c47078dd3148a175c0a785471b2a046412640879fba177413586dd010e1bf42a5832b06a2095c4f68ab314d2184454940879fba001436e8351102e153c12686fd04ae290c0f58a68800b1b6430286dd06560d447ee85dd1f3600144a1893712e2240c32f8087125a3e443c4808b12a602542a48966812b001436c86dd06a23e6c4b885dd1206021c496832b0c0a3f744a189370cbe3e443c4808b12a615444c0863903fa15bc362877d0c5e25dc34a8509056a0e24859408b83fa15bc36184170b2645fc4c089770a96025477140878dba0d4436c8005126e177448181fd1f3625c42b78fdd12861814195808712a6022c4c0854b05d202564b3849b234d022e19583671d55021e00286dd06a217747cd86c50aa2260422c808380f201c2002c0830dba3f7437a8257129202d4002854912d9001636e8fdd04ae252415991cb06a20cac20c893d03fa286c3c58d630e0633c400240838dba3f7422c86fd130a25142a880b480f31b141c5838d05461a647c9904f009e143412082d122f6173a039c2c305020b02038c699209e013c347406f877a005a029c15905b900ce36d803280a3233c4694035810600d2027c1450695012e2b2836280770b5c01d404384c6379a01ec53f079e3f8430c8a5500ad00a60148baf05f900a601491d31bbe0ebc6e3403b9caa0b5c6d782db1d1100e683f86b68053099c06c8189024e099c09f8d7b1a7a321401480ed0086046c39a87d3028e37f448781611bce00f401d80388087099c0a38dfd027e35ec03584cf09a611f46fb403b80d207a40f28dd70076372a01ec04b043d00e60938267027e35ec69e8c85005203b408d87330072051c6fe802701b2114488683fb07e237cc6fc8df708e23b7a01dc229224d00a601481030112099c06c82d50486062409f890f1af60b6c16c8dcf1bde09a43f940298206022413385631bf200a40168dd68053040c0448ceb019e05846f3826701ca4524093813f028e243c2e48dfd07f61ab401481df03ca373c6e5825d045246b2014c03700523d72016c08902060eb448740239b3e08bc6d3806900ca0e840c48d8c80170ea46d34007800e002c2b18006801700ec5dd400780462e840058bbb000e2e140b88c1301d6021a011c007170a002c0638bba8017002c2b08c1e8017306c0168c15000e2e1427b804f1776010c00580ed022e2dcc5d084c3007a308a005c4f7009e2eec0218c1b07f6001c5c280390aea15cc0118ba100a22d6c06480790f921f3c00587a3015a01cc2428b410866455a028cc1b009e2eec0118ba1025a01445b98b2f05fa2d042d3845f09ee010c0038b850072033c1fd85750ae613e4275874701161f22028c02d182a01442618c2280a313dc0218ba1007b050c1fd812d23ca0acc01e84f8808700b460a80290056009c5b98bd51682130c06f8ba123ca03c48ab80770fde01bc0d282948047013c5dd8c1b005a30540038b85099e134c0218c1916b6100479e847b08ee117c5d0855d1846008c014805316e5008e06483fb000e2e1401c812d165e008c5b982071682455c27d8433044e12ec7d081e317e1008e096814323ca0acc01e8023105100f61fd802d182a001c5c28039025a1f243e587cf0f3e1c5c3d1803d18321004028805511022d0406080e501b210e47a08bf116b6122c141809480a31f443a687d3000e2e1401c812d0aea15bc0ec8051033e03545ea81f517e1014e0278bbb004e2d0406f802b17aa050c27b802d182a001c5c284d3183222044ea81f5184a1aec0588bf0809f306c1fd804f16e6001c5c28029013205bc5ad8043025a4592027cc1b07f6001c5c28b2f02de05c45d08b5b182616dc0758c2317e20bf45a0802708721ef404c4043805a30540038b85099e134c8878c18807b15cc2b884d307b900b62b9856f005a00f409d8c1e807b00b42b9856f078a013c60d840f00a62eec0a380e7002a07640218b7307f20fb401e8c2518321d4c4ea8749180604f45ea4053809e306c01dc00700762e12027c5730ade00b444b4043805a15cc2b78043184a0fe41e24043805a15cc2b783c5082605142ba856f009e0fd41f68c1b1832014c5f88043177600f40738753002a27543a48bd5033e06741598213042a04745a0403b82de2e847318b5a805b00b40038b850f361e4c3aa803b177602ac1f5804f07ee0fd41fc83ed183e306c6128c1900e22dcc05b80dd018f05bc5ad4071800e2e1401c85750ae603b4005816f00e20f645ad40b7800e)))) (q (q (ReplayFast.packedGroup 6 0x10e019854b0aa22b5a019c0670dea00cc5398551153900ce03f8033008643bc2a889b880870cbc18887591fa6150404382550aa2086c56d403386ca1bd457280430f121e2c3ae870321de2774143832f03fa182c10e80890c3a2b2420c8cf10065010e78e902300862772033c07f0dea05ac10b80871f36095406f85451592019c2bd40df8aa2153c4dc8adb15a60a1c0cc858714920e0c82c82a9102e1a7c17b89f3052207bc1b58e4080ff1bec03f40d98f86136a060c6910d7a0a2c36680b680ff1bf43c180df0a9e205c3218af301b2297c34880e115c601fc79883850416152c34d80c102fa2c8424e841b09b611a43e1407f94be2a6c0f5807e81c315443c140df8f06037c2a88ae281bf1e0c06f854f15e5037e50380af06d612b43c184cf01be036407080e70ece1d0c0bf40e7815e0a1412783d302fa06f434d8fbe81c302bc1b591f50f69037e503836b0c5a12b426787830aa21a7c57180af01be1e243ed80e10c7605f4590868d01ce1ec43da8f210e0a168412981bd0b8a2a6a073c0af0c5a119c14286470ec63c8441640e18f06154457190590a962a6c23680c081bf02bc3b287b3050a093c1e987c502f9036637e84448183232412f40bf9eaa0f9205bc2a106e612742f18cf1093a46ca059d06100d20752051c17319b90276459816f06e101ce039870b0af1020e26f830080b33ef41c54055815e29c2021c6db04a900d63228034805f34ac0b78cc4805b42f434a85108043016416f401fa29232bc121818900aa007c010802d0086085c07385451f3602b43bf802f014500b6657802d0087008400f87828067153457a402d803a02fa010ccaf042e1584016854500420c0a016c5510a9e152c2b08217003e062407380d9018232bc1218055229200cc266907f1e7a00b40a7908f20c208dc7988ef7039e174c0ee802f043214f40e589190e32253c02180b702c6314404184dd1e223292021cd9f1d16024c746402d8086243c81a8a13114214bc0168dd68067158410b801f0312039c65782432292479408880f301ea00cc44588008067086426286c707123b8c37385d306460d6419f82fe803f3f240c480d9195e090c02a914915da158406a91e5022203cc07a801f0066027427684530d2a074c05f88ed01660e3a05fc541004100ce00f8a0f071600cc06f81cf1e1e074c13886950bfe02fa06fc18b1bc500ce19f8033044903562b090b10e9502ce1ac835d040a036416380b304de3af42ab85f52311034e2f586a280870d6419f8042805b32140168d3c81a3034456f86f515cd034637d86ef15c102de4af8ae90a5e2bba011c4cd094a4352005c00b1b5e369c1c88d9e801700fc6d380d101a634ac0058d9318e6058405b400b81a2034c6d38b8f0016363407280b701aa31cc119852704b20384011829681a7034c0058d8c81ab05840ad8d2b01a63632068c0d11b4d02de6cf8da71a563f6c15b80b681a7050c8a48d99075a367a068c3a71b31033e7488da702ea3452064cd1d1b59031e6298c6d02de3242007c509001d02c685b80b0816f248c05b86f51251004e009818c816f031c4918551023e247c7ee80b6818f248c2a8811f123e150c05bc6fb124d02d68068cf0816316c484b85ae815b434c03340a580d201ac05240ab800a1b1419d802108121c6a033c18300cd02963b885a8811700742b6401183020044426408398de32cc2698cb080cf10cc033808f0106022c00e8f9b012b21cc26684090ad9022e36e80051242022c4a08c8d072e3242045c005124231d2041c0050106479404a40839f3610cc03c40678866019c0418067000a022c77586dd01960c6c2e68120811710cc0339105000a234c1ab8051072e2372033c0670a5a14ec4e186fd0dea271412b89c880cf019c0458095800a1b741a280ca8117019c2198083800a47941a04079995e0074439406780ce01e436e832b231a0e5c70f407980f20224002802904ce43c44264021800a044401084a7026d01e62198079192e44146e34079a0ce452c65083ad194d019e2e080058dba17747ee8351000a021c03389a914ce023c0c1808b150a053c2968c8520ce371a033c067000a020c1b380790a2a0d2428986dd06a23f742ee814f012a09346b1845880f3020c1b386e1000a019c28980870dba0d447ee85dd1f3626c4296814f1bde01e422c408380ce00142ee8fdd010e020c4d8852d0a261b741a8814f0306371c8a580ab1bad020e0338513010e001436e832b06a23f742ee814f0106025405288170aa21e744f586111545029629e854f03d6093204ac08f0a5a0ce464280a501be0ec46e34083958a14b428d4067810e17741598067010627642a58a228107021c00286d90bd61b7419583511fba17747cd86c503fa022c558814f011e060c8d4878b0e7605a400e8103012a21cc657826680cf1b741a880830a8e053c03340838dba0d4400280870bba3e6c0458ae90dc21b140f58459010614f204ac4b9014a037c2b640878dea021a045c6dd06a215fc7ee8f9b003a128c37f813721aa32bc2b64087800a1b741a885dd1f361b140458095010e152c2a38079135626fc03881eb133d021e36e8351029e02b404a808b010e0014159852d04ae289a056c0050052025436e83510bba3e6c67580ab1bae095c2e6914900f221846f740ab875a377a04ac5dd1f36) (q (ReplayFast.packedGroup 6 0x40d401981931bdd00ce2a8854f1e32041c03e91450a96085c0279035007617ac31280550ac600cc368852f126e14bc161852f0aee254a019c5eb150a27dc56a803306ee02bc23d881f1a3e346c68b84351561015602a8def10c233aa02ac6cd0da61b4403f881f0066028c19987a900aa29c453d872b07ae1a34089843c81471cac08980a313fe27c44fa83d708361a3424e83751bd60c3418a40a381460ddc1d88dbc80672a1457489f715aa00cc57d407f8e56044c03f865d0cb6195c0568a8515d227dc56a8afb156207fc1eb859b01b102b629589eb01ea15dc551407f80fe2a144fb8ad515f62ac40ff8377061e15c443f407f8a5627ac07a8aa3157a06d4126404f80fa1a7c10b854b228a041c78c854f0aa21b1c83c8fd11fd6416c05a907309ee013c133896712ee257c056819100fd01f62a8807d01723f4482d800e817301f485486250aa2153c78c81070a7a152c0c5821702fe00ec05c8089024602f436983a71ce102f60bf853d017a2bac1288a7a817b127406081190f5229c40e180bc82470ccc06089f4817315442a78f19020e14f42a5818b042e05fc01d912d0172075c297805b13e227d41b091f280fb3c642a78551031e001201dc54f0076048c82f8f191daa15447a4810703123f2403e412381ca153c363869f201e38a4258880a8077041c2a88f49024614f40ad872b020e152c01d814e83270dac1b2833282b7152c01d814f0a9e43d410b854b007609dc2a8900f08f20ba40ad8041073e254c16189670c2224da091c10700763c642a7855105aa19242ac854b02463ccc87a83250171048e7a4814f0e5500ee78c854f0aa2152c10b900f024614f401d80b8824701942a782a920c640d201dd00f05aa05fc76a8123007614bc0c540b992a625dc4af80b90585041e12b80068167153c34f8f190166181a05ac0b520b6041a0c8c967027a14ac4a140a39ba6028c6db418b95d227dc56a80b915f505fe0c5812880cb1b9c0bf869f0d361a4c2a88065031f001c10c86f9031714f408e811f017203f20a9c30523a901f600382190a7a1be4182815323a901962a8869b0cce190c1058a150a96062c03e8fd704da019489681d08317152c896820b0c861a6c791827503e207420c4ca4b15a20a3c4fa417f8d3a1a4c00240b9838618cc05c40f594ce1bec07a4005800e086437c800482fb14243f784c6810315240408fd7097900de01b82ae82ef040c1508126800b00144434087800a021a039c00500e5003e002800e81a30014068412f800a04ba0bac00505c505ce002829c82df00142cc4031800a00c20b5c00506a904e6002813882d300141234167800a0cfa0b2c0051129058e00288c282c30014781415b800a0cda0acc0050645054e00289e082a300144c74141800a238209fc005163104f6002897e827700145154137800a298a099c00515ed04b60028b24825300145774127800a296a090c0051621047e0028ade823b0014501411b800a2b2a08bc0051655041600289de8207001454b4101800a2bfa07ec005163903ee00288e481f300141ae40f7800a2b0a07ac00514d503ce00289d681df00143114041800a0d6200bc0411b420aac194842d085e0ac400b40ed9b4a3a3c0ba8d1281d3001404387e481cf001427f40e1814e164205acfd120b615b2014c029109902c62a78005076902660028098815b24fc08f8952815700143c1409d865e07f450d4095840209bc76b823d129a25bc0e9408b900a2762044c3690a7901e61b4836f0d150186030843e80470f7c1e580b0803b02746c08cef02ea3862002c2170a8a00740028f9b00f100767cd80230a8a007404a40238a8a008c2a8808b003a03140554023804602247e980b4804715140258fd3003a02b401184c6815b007402586d90c3e1b742a28089015a144c87880ab0ac601a48e78bc108ea04847d885aa805b00b42d440cb97e63f1205ac541003a151403c856c815b022405685451fa601e62a09123019601e41a240ad815a00741bd40ad809602d42a280e1015a23ec55a40e1816a0f344b340dfa09e0e2a036c06d00ca1262062c145057502d67e98537000a00742a2853b0a921ffc03c8eeb239e022a03cd1e500f1026604c86f50df62c1a04ccb010dde2bfa043c6f506a501fe346886680cf0de443e40438a5e3c4c420403386ee0f5c0578d18800f1bf403f86f5016a021c37a803300fe001c2bd887b03061cdc2a28ac8800f026404480071fa60a1c021856f0bca15c432c8b090d363c64798835f0a0227f2021c0890c16117c2ce80670a8a010a033c25503061cdc2a289ed1576205c2a7867d14860314126400784aa0cf4305821306ae3b340038066813302244b4828704aa02642a28ab3015a14a4203827b13f102664b48343042602641ab8ebf1565021e37a803300fe021c06f90ef1389037e37a807f016b152c29b857b0a8a02b45644087810e022610b8004810f037c070808701123e6c05a8543080e088c53440e193ba05ac54e40df84aa0c2c1b290230f161c0c82485290b81021e12a8089016a205c2a7808702d626744de8587064102d64c6816b06650226877836b015e106c4828183016a153c4de406788360cf4315859d00ce205c2a7808706ca0c4a043ca3b151a161c53e4067865a0b844fe404382a22512019c033008621ec2a486f515c9) (ReplayFast.packedGroup 6 0x5400d853f07be06a413c90a4802b006c00a8fe307be3f540fb83cf0a7e113426685090a16231c02b80d680373cdc7ea801b0046104c29f803280470f7c00d81a91faa07dc1e7853f04f213140a2803b00e9006e7ea8015004a3f8c1e7853f003601ac2838411007a01d438d85fd02aa15b200dc53f07be3f540fb83cf0ba6006c38d81450eb5006e29f83df1faa07dc0d9801b079e008c06b823b092e3b62018c055000500961e7853f1075005629f83df03563f540fb83cf0c3200c485284cd094e104c0128fe108b6038c285801480630f7c0d5810d021e009401e4003816200c42a48002806300c40a780368063000c04681270062190405540318062040404685ed024d00c6001808d024e00c43208116806304f40c181290d96000c04681270dc21a241b780310a5214b407b848d08423f84090805f023a0a7c4198831106a1d743e0874302f6029c033863d08fe04d41e980f3104242d40de80d90275019e001848d0a2600dc1cc825b02fa02aa02fc381012e017c055403186de02340938129041e17a408e84030061000e094811f00ce045c3448003011a049c09e818306de0dfc821811d106a100c1c0874301fa05e435f8113037a0bd2033c003011a01fc09340038206047c01b808d024e04a41b2813d0fba45c4033811d0172426405680fd022e1a3431890430d7e000c41881bd02761f040668836806f02340938037022e01fc0028103070e154408e811f027a019e0c1833120d500de05985490202019c05981290d120234093803700fa0f4c74f80bd023a06f480d88f7083203dc20a85e7016618f409480af06921b8404e838d010604d40a8409d811a049c7d281cd02062e6c04e83e301e501f605b8129093a1a2426a84f70dc20234093904f015500de08080b702521274059845f015e1a240468127028203ec07e80310fd217a4419882f106a14a43fa8f2b0e8633c403e841901ee123405484d5100e168427b85b303c20ffc01b8df5103e18648ca8164806f00dc244817a815302cc0808129015e03f43f4882f1e5633c420c80f7091a107c2f388350e8601f420e88330fea019c22f8689011a049c0a080fb016a04740548eef103609f413f85b3090e37340b182ef1f0502d6046812702523e9405a8102815304a41ea80af0fd220d43a18141023a06fc0e080db1e5e02a40c3817a81b702bc0bc8183027902f631e8ee6816f02bc09486890f7e1f0479588312375019e0578129016e43d405e810300ce0d2418b813b1f9a0a6c19582ce817b0234093821108b102de057808d024e02dc08182a91f4a0ca4102829102a2374a05bc6e1011a049c094806702763bfc05540b38166047a057c6e1011a0d9c05740b59f1e04f2059c08d024e04a41b780b5016e047405981bd039a1afc07e40b3816a040c31a8129017a02cc09d40bd825218d4344836f0dc620bc79580b510621f0405b811d017202f467881010d921b84046812701b302ac066c2a30d32138424d887905f502f620b841b01ee3a9c08040b9811a049c09483d307ae3a7c07e40b7820618d4094868906de1b8c4178eb3085604f205ac63502521a241b786e3106a1d0c04681271f4a0474548813c815b023440b8126811b0b54056808d022d02ce001813c815b116409480ad0a12152408f903110661fd47b186950d7647fc07e40ad820204a409e8183054e176439f85df060d02362a8800506be14f40948119023e0234349869b00ca086407e817707ae18c418285bd015a1de435487f50d01023608f81290a7a02342a58100811b00141af8119093a106c04683850ff60472046c49d0d820464348810302ee02dc67890330fb21dd426b82650431020e08e8f45025100fe10b803e80e30a941664021804200140554021800a0da41b5836f06ca05bc074807100423e92038c53d0df604da010c00506ca0e741cd80e906d605bc1b7869908060aa4046802100e202c417b81bd016604e4297852d025a04cc097845d012e0342010c5c70d96001409c80210106026407c852d017102362e382a908061a643658005016a1e5c010808d029a0264042808301f202c405e834d05ee04b409980d1037a0afa041c6991dfe413c0418334817b001404c849b027205d407c88cb0173042409740b5800a02d458986fb027d02d634c82a9000a04e403880b105ee06f42e380f9080602d4097809701a202e437d8701163e1f8c57840b98c42045c096813302c245d41eb8099078e14d413080db1cf101c6365899b00e102d61548699000a05d433e80b5022e04b40b08627017202f40588132817b47c42cf40b98c4e183c3f88f210fce1ce440785830c9e05b205ac2a90d321c0441187d5031a3da404c40b3887e0262057c127015e3e9408140af822e0db408e40ad82321a443bd84d881470224082409b8286051c10b84c6812f1b2c2e383e301f1022616286ef0df6276203fc383000901f60c2811502f101561a3804e805700ac2e8404f82723f24073403b81360052019c3cf019a09e426240058066205c32190a9000e14f410c86c7042e153c092803b0112001408c8dad0d5a366a01dc033102e153c80986432152001c29e82190112054c00240339e32153c2a881070a9600cc08f8129023a03f4080841b012e0c1c3d74033806600ec03e854b0d3e0aa405982f880773ef4019c07d042e))) (q (q (ReplayFast.packedGroup 6 0xc6c02380a3025e023c2418c9f07362112006cfc5000d002610b80b10002002c847801703a639841d9838f02de009402d40018ac6012c2af8009000e003400a86cb0026000413380e30ffe131c2668017094a13942258473089212ba000c00d002a004c36580070022038c415801b032e12e4000809f0c3600640168110803700242fa8473097a005a008c04b0016157c004805d001a005400986cb000e02c407c87090d7623c40ac8411071e00441d688f280230a340cd8fad08d6109424c400d8abe001c392800d0016006c2f080108037002c004804b00f20e2c1924011801a157c00380110016002433082fd07161caa008c00b0012012c014800d00f20e2c0118dbc801b012c005855f0012001c3658013064e004413385e100190046004804b0972028423986b71d96005a006c009064e004c365804b001a12e422b8473002d00362af8013001a002402583270d96001c058805d0dca004416590b31ad6336c0158db5005e032c23780e103ca0124049400d88ea037404080168017000c57680068013002c006803d0abe002c35d855f0fba002c2b1800d006603c4208801b063a004c004904f11aa0e3c00e814d002e00d414c86b7014a162c038401d91aa03c41dc80b10a92148c79a835b00e21a541f385cf0356163403740098ac6003400580330abe085c775800900761bfc03185491fce118a00dc00d0016157c01b814e801b157c2b182170042006c00688d28037158c73180210fba12ac00d83a3003900863ee8e630abe158c10b80210956007401886ad007e0e5c013403f84b601dc3cc86fe8043157c006832b0ac6085c0108c62807b157c01e40338abe00cc01ecfb1063600de2a580de8067085c469855f001b01dc0e24009801a00cc00a80030026005c10b831d06361b2c01b848d007a3d9412d807709fa053407f80090086001a01ec0150006004c00b8037091a003410b831b115219340484037806605a400680150026005c10b831b06be423c8828051115243c40788f991dd60ee43a0806922a201cc2e3849f01a6002c077865303a5003601980150636452c0064033802a004c10b831b06be423c0058041007e0114075803d006e00cc012805121e24542022c0150016085c18d835f04720eec03481f71dd601442b086ba807f085c01f404383ce15b2020c0150016004c00b8217063e1b2c098848d20e600fe12d817c807b0054009803702d500ee0168eea806f1bd4001400d9b26085c2e6800c806745240a380e504e6085c01c800a801b0034775805c80631bdc064402785ce007409585ad018e009c0ae8cf3009a0b4c71781fb01863d72017c5bb05fa23c2012c0990a5e14b408d401b9a2224d401b401580360054027801f029e148c04d40158036053c0278041005e000c0b38521007600c42a4801521e203c42c7803314de22a415680250c9a03b201dc02f000a00ec00d814f009e010401781670a4a148c29091710fba15247ec801521e23bac7cc84f11a2201ac2e6807905ea0984262885b080a0f4201dc01b029e013c020802f02ce14848078eeb002a014c2aa810a802b053c29087dd12fa014c33782fd002a13bc01bc90d1b0500ce0278167005e010400d90f101e213c4537827102163442018c005005f000c00d814f005e01dc8b88031071601840034031803600bc0a785210e4603fc2c78553098d00be00d814f009e01044be80410036168c0a787dd1dd603c4278806b00d2052c0428033004a00bc018900b0a923b0a012c0030036053c078814b1dd615248e7851d004900ce00d814f0a423e642b64031845a088437484e8805f0ab401882388013235c004815f113e055c017400980121cc432580ba8063216c0db4025805a001a00dc0410035008e0ae84308037085c00d8173009e01741cf83b721e20bf4492401b809e007c005814301a9005e0588556802b3a446d380cf02e2169c71240138016000c22080650d6d002e003800380063f2401140038006002c01880130a5e006c4c040138036260400d801301622bc2009c1830016004c00d80032402010c3ef86730cf619e439e8219145a2c4c0b68509209e0054045853d0362030454c40138036000c309860d158a0054589400b804600ec01e85330026005c01f8319031a1a548a3842d0bea17bc005854b00660b541c78ea70a121bfc3ff854901f200940d78fc5006e474c139828d012900de062837b1dca0112012d12f21aa32bc00740138076152429985090ffe002c77591e5018a00ec29985090ffe002c01e8eeb002a0294009400b807a00ec251835b00ca00cc16a86c9006e14cc092800b069e009402a801500f600dc0198003027204bc047853118e604642cb4055807a002c01d85330a121ffc165810d0dfe128c1ad86950a921aec20685cf2156090c0f984bd06f606540a4829500d9002e01d8533094600f41ad8695006e15241f486c900660b54092806500aa0464005800301a21b4c6d183d70dde2c7a02ac0370b2e000a01ec03d0a9600ea01ec03305aa0df401d86c9006e000c1c580e90a66152428486ff024a3cf42cb82a100061af434881191b5a36a46d78b8709a21b4c36688150f0e405201dcfc9013100de2a3854f013100ce0198a4d00062bb446440338a7a152c05585090e1210fa012c0890005008e10c86f90005006e3778002802b) (ReplayFast.packedGroup 2 0x23c1438c76800b002c004800500260162004c0070002003c0788143229200240a78a6f0b4613c42a481810016090c1c5808701a20cc4264906b02dd002600385090d6e001c000800f16be00348e980b10dea32bc12191e5054a03c41dc81432292142410b86950e3602fc004854901a200742e7858d069e)) (q (ReplayFast.packedGroup 1 0x142401c8005000e000400781432292002c058905f0a12085c1218caf16be474c00f88010372041c1c582a5064e283c7b186950b9e3e7409786f50146) (ReplayFast.packedGroup 0 0x13c0018007042e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24039 : (runProg 6 (evenMask 217) (s24039,get4 s24039 0) p24039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h15 h32 h64 h78 h79 h92 h96 h106 h111 h112 h120 h122
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24039 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),(R Z5307 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),Z6486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7400 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4242,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),Z5558,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2030,(R Z6773 u13 13),Z2030,Z2030⟩,⟨(R u57 Z3001 57),(R Z7691 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z436,(R Z4759 u78 78),Z436,Z436⟩,⟨(R u32 Z1395 32),(R Z5834 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6962,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3331⟩,⟨⟨Z758,(R (R Z4900 u78 78) u120 120),Z758,Z758⟩,⟨Z1590,Z6182,Z1590,Z1590⟩,⟨Z2576,(R Z7191 u92 92),Z2576,Z2576⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5387,Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z6550,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),Z7444,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,Z4506,Z277,Z277⟩,⟨(R u57 Z1248 57),Z5655,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6825,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z541 u79 79),(R Z4794 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1495,Z5866,Z1495,Z1495⟩,⟨(R u111 Z2325 111),Z7007,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3384⟩,⟨⟨Z889,Z5103,Z889,Z889⟩,⟨(R u32 Z1618 32),(R Z6253 u13 13),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2639,Z7248,Z2639,Z2639⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R Z5450 u120 120),Z1127,Z1127⟩,⟨Z1948,Z6666,Z1948,Z1948⟩,⟨(R u117 Z2846 117),Z7503,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z334,(R Z4636 u120 120),Z334,Z334⟩,⟨Z1311,(R Z5702 u120 120),Z1311,Z1311⟩,⟨(R u106 Z2177 106),Z6892,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z4843 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1513 32),Z5989,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7070,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3463⟩,⟨⟨Z930,Z5166,Z930,Z930⟩,⟨(R Z1734 u42 42),Z6316,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2680,(R Z7300 u13 13),Z2680,Z2680⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4035 u78 78) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1162,Z5507,Z1162,Z1162⟩,⟨Z1984,Z6738,Z1984,Z1984⟩,⟨(R u121 Z2935 121),Z7643,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4713 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,(R Z5749 u120 120),Z1364,Z1364⟩,⟨(R u111 Z2220 111),(R Z6922 u13 13),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3211⟩,⟨⟨Z669,(R Z4873 u78 78),Z669,Z669⟩,⟨(R u32 Z1554 32),Z6074,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7135,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3538⟩,⟨⟨(R u4 Z980 4),Z5220,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R Z6406 u92 92),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R (R Z7351 u13 13) u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1062 117),Z5312,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z6506 u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z7417,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R Z4298 u120 120),Z228,Z228⟩,⟨Z1205,Z5564,Z1205,Z1205⟩,⟨(R Z2055 u48 48),Z6779,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3011 57),(R Z7701 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4768 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1418,Z5854,Z1418,Z1418⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6976,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3351⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5061,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6202,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2598,Z7196,Z2598,Z2598⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3878,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,(R Z5412 u120 120),Z1113,Z1113⟩,⟨(R u117 Z1911 117),Z6570,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2808 53),Z7453,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4538 u120 120),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1274 121),Z5662,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6842,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z548 4),(R Z4798 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R Z5870 u120 120),Z1499,Z1499⟩,⟨Z2348,Z7044,Z2348,Z2348⟩,Z3415⟩,⟨⟨Z897,(R Z5111 u120 120),Z897,Z897⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z6270 u13 13),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2649,Z7258,Z2649,Z2649⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4002 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z5461,Z1135,Z1135⟩,⟨Z1962,Z6713,Z1962,Z1962⟩,⟨(R u64 Z2877 64),Z7568,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4676,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,Z5706,Z1322,Z1322⟩,⟨(R (R u106 Z2186 106) u122 122),Z6902,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z645,(R Z4848 u78 78),Z645,Z645⟩,⟨Z1517,Z6006,Z1517,Z1517⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7076,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3489⟩,⟨⟨Z941,Z5171,Z941,Z941⟩,⟨(R u106 Z1743 106),Z6330,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2707,(R Z7305 u13 13),Z2707,Z2707⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4040 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,Z5529,Z1172,Z1172⟩,⟨(R Z2003 u47 47),(R Z6748 u13 13),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),Z7647,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4718 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1379,(R Z5792 u120 120),Z1379,Z1379⟩,⟨(R u111 Z2226 111),(R Z6926 u13 13),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z673 u13 13),(R Z4880 u78 78),(R Z673 u13 13),(R Z673 u13 13)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6094,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 Z2495 112),Z7168,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3543⟩,⟨⟨(R u4 Z987 4),Z5234,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z6426,Z1817,Z1817⟩,⟨(R u53 Z2736 53),(R Z7360 u13 13),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),Z5324,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z6526 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z7428,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,Z4314,Z249,Z249⟩,⟨(R (R Z1230 u96 96) u120 120),Z5579,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u112 Z2061 112),Z6784,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3015 57),Z7737,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4778 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1470 u13 13),(R Z5858 u120 120),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u112 Z2287 112),Z6992,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3357⟩,⟨⟨(R u65 Z843 65),Z5074,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1607 32),Z6226,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2608 u122 122),Z7223,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,Z5416,Z1117,Z1117⟩,⟨Z1919,Z6606,Z1919,Z1919⟩,⟨(R u53 Z2818 53),Z7457,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z304,Z4592,Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z5683 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3086⟩,⟨⟨(R u4 Z557 4),(R Z4812 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1503 32),Z5954,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2368,(R (R Z7057 u13 13) u92 92),Z2368,Z2368⟩,Z3422⟩,⟨⟨Z908,(R Z5134 u120 120),Z908,Z908⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6286 u13 13),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2665,Z7263,Z2665,Z2665⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4016 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z5487,Z1151,Z1151⟩,⟨Z1968,(R Z6720 u92 92),Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R Z7586 u92 92),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4682,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5721 u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2191,Z6908,Z2191,Z2191⟩,(R u64 Z3172 64)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4854 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1533,Z6034,Z1533,Z1533⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7112,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3498⟩,⟨⟨Z966,Z5181,Z966,Z966⟩,⟨Z1761,Z6354,Z1761,Z1761⟩,⟨Z2716,(R Z7333 u13 13),Z2716,Z2716⟩,Z3730⟩⟩,⟨⟨⟨Z175,(R Z4048 u78 78),Z175,Z175⟩,⟨Z1179,(R Z5538 u120 120),Z1179,Z1179⟩,⟨Z2010,Z6759,Z2010,Z2010⟩,⟨(R (R u121 Z2945 121) u122 122),Z7656,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4726,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5813 u120 120),Z1386,Z1386⟩,⟨(R u111 Z2233 111),Z6936,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u15 Z711 15),(R (R Z4890 u78 78) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1564,(R Z6126 u92 92),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7178 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩,⟨⟨(R u68 Z1002 68),(R Z5264 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6453,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z7368 u13 13),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,(R Z5359 u120 120),Z1097,Z1097⟩,⟨(R u53 Z1879 53),Z6541,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7435 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z264,(R Z4406 u120 120),Z264,Z264⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5583 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),Z6791,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3029 121),Z7785,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4782 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1474,Z5862,Z1474,Z1474⟩,⟨(R (R Z2319 u13 13) u47 47),Z7002,(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,Z3375⟩,⟨⟨Z882,Z5096,Z882,Z882⟩,⟨(R u32 Z1614 32),(R Z6242 u13 13),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,Z7234,Z2613,Z2613⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3980 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,(R Z5427 u120 120),Z1123,Z1123⟩,⟨Z1939,Z6634,Z1939,Z1939⟩,⟨(R u53 Z2822 53),Z7475,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4618,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R Z5694 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2169 106),Z6879,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u4 Z564 4),(R Z4823 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1508,Z5974,Z1508,Z1508⟩,⟨(R u106 Z2379 106),(R Z7062 u13 13),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3452⟩,⟨⟨Z915,Z5145,Z915,Z915⟩,⟨(R u65 Z1698 65),(R Z6306 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R (R Z7296 u13 13) u92 92),Z2670,Z2670⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4028 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1157,(R Z5503 u120 120),Z1157,Z1157⟩,⟨Z1974,(R Z6732 u13 13),Z1974,Z1974⟩,⟨(R u57 Z2926 57),(R Z7634 u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4696 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z5730,Z1347,Z1347⟩,⟨(R Z2214 u47 47),Z6915,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z665,(R Z4858 u78 78),Z665,Z665⟩,⟨(R (R Z1549 u78 78) u96 96),Z6050,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z7124 u92 92),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3527⟩,⟨⟨Z970,(R Z5189 u120 120),Z970,Z970⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨(R u53 Z2723 53),(R Z7341 u13 13),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4182,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),Z5554,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2018 111),(R (R Z6768 u13 13) u92 92),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2951 57),Z7669,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4751 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),Z5823,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6942,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u47 47),(R Z4895 u78 78),(R (R u15 (R Z728 u13 13) 15) u47 47),(R (R u15 (R Z728 u13 13) 15) u47 47)⟩,⟨(R u15 Z1569 15),Z6150,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7182 u13 13),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩,⟨⟨(R u68 Z1015 68),Z5289,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z6466,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z7384 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R Z5308 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R Z6493 u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z7402,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4246,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1195,Z5561,Z1195,Z1195⟩,⟨Z2033,(R Z6774 u13 13),Z2033,Z2033⟩,⟨(R u57 Z3002 57),(R Z7692 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R (R Z4764 u78 78) u120 120),Z440,Z440⟩,⟨Z1398,Z5835,Z1398,Z1398⟩,⟨(R u106 Z2271 106),Z6967,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3337⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4901 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1592,(R Z6190 u92 92),Z1592,Z1592⟩,⟨Z2581,Z7192,Z2581,Z2581⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R Z5393 u120 120),Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z6553,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2805 u120 120),Z7447,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4510,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1265 121),(R Z5659 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6827,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z4795 u78 78) u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1496,Z5867,Z1496,Z1496⟩,⟨(R u111 Z2334 111),Z7010,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3385⟩,⟨⟨Z890,Z5106,Z890,Z890⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z6256 u13 13),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2645,Z7250,Z2645,Z2645⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3992 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,Z5451,Z1128,Z1128⟩,⟨Z1951,Z6674,Z1951,Z1951⟩,⟨(R u117 Z2847 117),(R Z7512 u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4638,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1313,(R Z5703 u120 120),Z1313,Z1313⟩,⟨(R u106 Z2180 106),Z6895,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z4845 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1514 32),Z5990,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 Z2388 112),(R Z7071 u92 92),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩,⟨⟨Z935,(R Z5168 u120 120),Z935,Z935⟩,⟨Z1735,Z6318,Z1735,Z1735⟩,⟨Z2690,(R Z7301 u13 13),Z2690,Z2690⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4036 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,Z5508,Z1163,Z1163⟩,⟨(R Z1998 u47 47),Z6739,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2936 121),Z7644,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4714 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1366,Z5750,Z1366,Z1366⟩,⟨(R u111 Z2222 111),(R Z6923 u13 13),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3237 u47 47)⟩,⟨⟨Z670,(R Z4874 u78 78),Z670,Z670⟩,⟨(R u32 Z1555 32),Z6078,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7141,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3539⟩,⟨⟨(R u4 Z982 4),Z5223,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z6409,Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R Z7353 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z5313,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R Z6510 u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7423 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z237,Z4302,Z237,Z237⟩,⟨Z1209,Z5565,Z1209,Z1209⟩,⟨(R Z2056 u48 48),Z6781,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3012 57),(R Z7714 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4769 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6978,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3352⟩,⟨⟨Z811,Z5067,Z811,Z811⟩,⟨(R (R Z1602 u79 79) u96 96),Z6206,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2599,Z7197,Z2599,Z2599⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R Z5413 u120 120),Z1114,Z1114⟩,⟨(R u117 Z1913 117),Z6582,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),Z7454,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4540 u120 120),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1276 121),(R Z5676 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6844,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z551 4),(R Z4799 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R Z5871 u120 120),Z1500,Z1500⟩,⟨Z2356,Z7049,Z2356,Z2356⟩,Z3417⟩,⟨⟨Z899,Z5114,Z899,Z899⟩,⟨(R u32 Z1623 32),(R Z6274 u13 13),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,Z7259,Z2658,Z2658⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4004 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R Z5477 u120 120),Z1137,Z1137⟩,⟨Z1963,(R Z6715 u13 13),Z1963,Z1963⟩,⟨Z2878,Z7574,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),(R Z4678 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1331,Z5707,Z1331,Z1331⟩,⟨(R (R u106 Z2187 106) u122 122),Z6905,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4850 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7078,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3493⟩,⟨⟨Z954,Z5178,Z954,Z954⟩,⟨Z1744,Z6334,Z1744,Z1744⟩,⟨(R Z2713 u120 120),(R Z7316 u13 13),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4042 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,Z5530,Z1176,Z1176⟩,⟨(R u111 Z2005 111),Z6749,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2942 121),Z7648,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R Z4720 u120 120),Z387,Z387⟩,⟨Z1381,(R Z5807 u120 120),Z1381,Z1381⟩,⟨(R u111 Z2228 111),(R Z6928 u13 13),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z675 u13 13),(R Z4881 u78 78),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z6106 u13 13),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2498 112),(R Z7173 u13 13),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3550⟩,⟨⟨(R u4 Z989 4),(R Z5254 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R Z7363 u13 13),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z6533,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z7430,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,Z4358,Z250,Z250⟩,⟨(R Z1231 u120 120),Z5580,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u112 Z2065 112),Z6785,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3026 121),Z7755,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z493,(R Z4779 u78 78),Z493,Z493⟩,⟨(R Z1471 u13 13),(R Z5859 u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2295,Z6995,Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u65 Z845 65),Z5085,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),(R Z6234 u13 13),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,Z7228,Z2609,Z2609⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,Z5417,Z1118,Z1118⟩,⟨Z1924,Z6610,Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z7459,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z317,(R Z4606 u120 120),Z317,Z317⟩,⟨Z1288,Z5684,Z1288,Z1288⟩,⟨(R u106 Z2164 106),Z6869,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4817 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1504 32),Z5962,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z7058 u13 13),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3427⟩,⟨⟨Z911,Z5135,Z911,Z911⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z7281,Z2666,Z2666⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4018 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z5495 u120 120),Z1153,Z1153⟩,⟨Z1971,Z6722,Z1971,Z1971⟩,⟨(R u57 Z2917 57),Z7595,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4683,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1339 u122 122),Z5722,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z651 u79 79),(R (R Z4855 u78 78) u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1535,(R Z6038 u13 13),Z1535,Z1535⟩,⟨(R u111 Z2439 111),Z7114,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3500⟩,⟨⟨Z967,Z5182,Z967,Z967⟩,⟨Z1765,(R Z6358 u92 92),Z1765,Z1765⟩,⟨(R Z2717 u120 120),(R Z7334 u13 13),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,Z5539,Z1180,Z1180⟩,⟨(R u111 Z2011 111),Z6760,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2947 57),Z7661,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4728,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5814,Z1387,Z1387⟩,⟨Z2235,Z6937,Z2235,Z2235⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u15 Z713 15),(R Z4891 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),Z6129,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7179 u13 13),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3570⟩,⟨⟨(R u68 Z1006 68),Z5265,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z6454,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z7373 u13 13),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5360,Z1098,Z1098⟩,⟨(R u53 Z1885 53),Z6545,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z7438 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z270,Z4480,Z270,Z270⟩,⟨Z1235,Z5584,Z1235,Z1235⟩,⟨Z2083,Z6819,Z2083,Z2083⟩,⟨(R u121 Z3036 121),Z7838,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z517,(R Z4783 u78 78),Z517,Z517⟩,⟨Z1476,(R Z5863 u120 120),Z1476,Z1476⟩,⟨(R Z2320 u13 13),Z7003,(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3376⟩,⟨⟨Z885,(R Z5098 u120 120),Z885,Z885⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6244 u13 13),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2623,(R Z7239 u92 92),Z2623,Z2623⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,Z5428,Z1124,Z1124⟩,⟨Z1942,Z6646,Z1942,Z1942⟩,⟨(R u117 Z2843 117),Z7477,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z330,Z4620,Z330,Z330⟩,⟨Z1305,Z5695,Z1305,Z1305⟩,⟨(R u106 Z2171 106),Z6884,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z4824 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,Z5978,Z1510,Z1510⟩,⟨(R u106 Z2380 106),(R Z7063 u13 13),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3456⟩,⟨⟨Z916,Z5159,Z916,Z916⟩,⟨(R u65 Z1700 65),Z6309,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R Z7297 u13 13),Z2671,Z2671⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4031 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,(R Z5504 u120 120),Z1158,Z1158⟩,⟨Z1975,Z6733,Z1975,Z1975⟩,⟨(R u57 Z2927 57),(R Z7637 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4697,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z5740,Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R Z6917 u13 13),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z666,(R Z4868 u78 78),Z666,Z666⟩,⟨(R (R Z1550 u78 78) u96 96),Z6061,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z7126 u92 92),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3530⟩,⟨⟨(R u4 Z973 4),Z5190,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z6378,Z1788,Z1788⟩,⟨(R u53 Z2724 53),(R (R Z7343 u13 13) u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4206,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R Z5555 u120 120),Z1186,Z1186⟩,⟨(R u111 Z2020 111),(R Z6769 u13 13),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2953 57),Z7673,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4752 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),(R Z5828 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6944,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u47 47),(R Z4897 u78 78),(R (R u15 (R Z729 u13 13) 15) u47 47),(R (R u15 (R Z729 u13 13) 15) u47 47)⟩,⟨(R u15 Z1570 15),Z6162,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7184 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3579⟩,⟨⟨(R u53 Z1027 53),Z5290,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z6470,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z7386 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R Z5309 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z6494 u92 92),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z7405,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),Z4250,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),(R Z5562 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2052 u48 48),(R Z6775 u13 13),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3003 57),(R Z7695 u92 92),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z461,(R Z4765 u78 78),Z461,Z461⟩,⟨(R u32 Z1401 32),Z5836,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2274 112),Z6972,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3339⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4902 u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1594,Z6193,Z1594,Z1594⟩,⟨Z2582,Z7193,Z2582,Z2582⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5394,Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z6561,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,Z7449,Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),Z4520,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),Z5660,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6832 u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z545 u79 79),(R Z4796 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1497,Z5868,Z1497,Z1497⟩,⟨(R u111 Z2336 111),(R Z7037 u13 13),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3412⟩,⟨⟨Z892,Z5109,Z892,Z892⟩,⟨(R u32 Z1620 32),(R Z6262 u13 13),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2646,Z7251,Z2646,Z2646⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5453,Z1129,Z1129⟩,⟨Z1954,Z6682,Z1954,Z1954⟩,⟨(R u117 Z2848 117),Z7533,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4642,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,(R Z5704 u120 120),Z1319,Z1319⟩,⟨(R (R u106 Z2183 106) u122 122),Z6897,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z587 68),(R Z4846 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1515 32),Z5998,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u106 Z2391 106),Z7072,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3467⟩,⟨⟨Z938,Z5169,Z938,Z938⟩,⟨(R Z1736 u42 42),Z6322,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2692,(R Z7302 u13 13),Z2692,Z2692⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4038 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1164,Z5527,Z1164,Z1164⟩,⟨(R Z2001 u47 47),Z6744,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2937 121),Z7645,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4715 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,Z5751,Z1367,Z1367⟩,⟨Z2223,(R Z6924 u13 13),Z2223,Z2223⟩,(R u111 Z3254 111)⟩,⟨⟨Z671,(R Z4875 u78 78),Z671,Z671⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6082,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 Z2491 112),Z7161,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3540⟩,⟨⟨(R u4 Z984 4),(R Z5231 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6418,Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7356 u13 13),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),Z5319,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z6514 u92 92),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z7424,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z242,Z4306,Z242,Z242⟩,⟨Z1211,Z5574,Z1211,Z1211⟩,⟨(R u112 Z2058 112),(R Z6782 u92 92),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3013 57),(R Z7723 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4770 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1458,Z5856,Z1458,Z1458⟩,⟨(R u106 Z2282 106),Z6980,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3353⟩,⟨⟨(R u1 Z814 1),Z5070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6214,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2602,Z7198,Z2602,Z2602⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R Z5414 u120 120),Z1115,Z1115⟩,⟨(R u117 Z1914 117),Z6594,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z7455,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z296 15),Z4546,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u121 Z1277 121),Z5677,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z4809 u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),Z5872,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2357,(R Z7053 u13 13),Z2357,Z2357⟩,Z3418⟩,⟨⟨Z901,Z5130,Z901,Z901⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z6278 u13 13),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2660,Z7260,Z2660,Z2660⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4005 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1146,(R Z5484 u120 120),Z1146,Z1146⟩,⟨Z1965,Z6716,Z1965,Z1965⟩,⟨(R u64 Z2879 64),Z7576,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4680 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5719,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6906 u92 92),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u64 Z3170 64)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4851 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7080,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3495⟩,⟨⟨Z961,(R Z5179 u120 120),Z961,Z961⟩,⟨(R u106 Z1749 106),Z6342,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2714 u120 120),(R Z7326 u13 13),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4044 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,Z5531,Z1177,Z1177⟩,⟨Z2007,Z6755,Z2007,Z2007⟩,⟨(R u121 Z2943 121),Z7650,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4722,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5811 u120 120),Z1384,Z1384⟩,⟨Z2230,Z6934,Z2230,Z2230⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z676 u13 13),(R Z4882 u78 78),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u32 Z1562 32),Z6110,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z7176 u13 13),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3563⟩,⟨⟨(R u4 Z990 4),Z5255,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z6442,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),(R Z7364 u13 13),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5336 u120 120),Z1088,Z1088⟩,⟨Z1871,Z6537,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7432,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z4366,Z251,Z251⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5581 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u112 Z2067 112),Z6787,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3027 121),Z7761,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4780 u78 78) u120 120),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1472 u13 13),Z5860,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R Z2316 u47 47),Z6997,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3372⟩,⟨⟨Z859,Z5086,Z859,Z859⟩,⟨(R u32 Z1612 32),(R Z6236 u13 13),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2610 u122 122),Z7229,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,Z5423,Z1119,Z1119⟩,⟨Z1935,Z6614,Z1935,Z1935⟩,⟨(R u53 Z2820 53),Z7462,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z323,(R Z4608 u120 120),Z323,Z323⟩,⟨Z1299,Z5686,Z1299,Z1299⟩,⟨(R u106 Z2166 106),Z6870,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z4821 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R Z5966 u13 13),Z1506,Z1506⟩,⟨(R u112 Z2376 112),(R Z7059 u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3430⟩,⟨⟨Z913,Z5137,Z913,Z913⟩,⟨(R u65 Z1689 65),Z6298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z7293 u13 13),Z2667,Z2667⟩,Z3688⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4020 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1154,(R Z5499 u120 120),Z1154,Z1154⟩,⟨Z1972,Z6725,Z1972,Z1972⟩,⟨(R u57 Z2918 57),Z7601,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4686,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1341,(R Z5728 u120 120),Z1341,Z1341⟩,⟨(R Z2210 u47 47),Z6912,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3183⟩,⟨⟨Z663,(R Z4856 u78 78),Z663,Z663⟩,⟨Z1544,Z6042,Z1544,Z1544⟩,⟨(R u111 Z2441 111),Z7116,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3505⟩,⟨⟨Z968,(R Z5187 u120 120),Z968,Z968⟩,⟨Z1773,Z6361,Z1773,Z1773⟩,⟨(R Z2718 u120 120),(R Z7337 u13 13),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4174 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,Z5551,Z1181,Z1181⟩,⟨(R u111 Z2012 111),(R Z6764 u13 13),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2948 57),Z7663,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4730,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z5815,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2239,Z6940,Z2239,Z2239⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R u15 Z722 15),(R Z4893 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1566,Z6138,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7180 u13 13),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3574⟩,⟨⟨(R u68 Z1008 68),(R Z5281 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z6456,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z7377 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,Z5368,Z1100,Z1100⟩,⟨(R u53 Z1888 53),Z6546,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R Z7439 u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4498 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),Z5585,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121)⟩,⟨⟨Z535,(R Z4785 u78 78),Z535,Z535⟩,⟨Z1485,(R Z5864 u120 120),Z1485,Z1485⟩,⟨(R (R Z2321 u13 13) u47 47),Z7004,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,Z3380⟩,⟨⟨Z887,Z5099,Z887,Z887⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6246 u13 13),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2634,(R Z7243 u92 92),Z2634,Z2634⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,Z5429,Z1125,Z1125⟩,⟨Z1943,Z6654,Z1943,Z1943⟩,⟨(R u117 Z2844 117),Z7484,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4632,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1308,(R Z5698 u120 120),Z1308,Z1308⟩,⟨(R u106 Z2173 106),(R Z6885 u13 13),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z574 68),(R Z4825 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1511 32),Z5982,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2382,(R Z7064 u13 13),Z2382,Z2382⟩,Z3458⟩,⟨⟨Z917,Z5162,Z917,Z917⟩,⟨Z1706,Z6310,Z1706,Z1706⟩,⟨Z2675,(R Z7298 u13 13),Z2675,Z2675⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4032 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,(R Z5505 u120 120),Z1160,Z1160⟩,⟨Z1976,Z6736,Z1976,Z1976⟩,⟨(R u57 Z2928 57),(R Z7638 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4699,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,(R Z5747 u120 120),Z1358,Z1358⟩,⟨(R u111 Z2216 111),(R Z6920 u13 13),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z667,(R Z4871 u78 78),Z667,Z667⟩,⟨(R (R Z1552 u78 78) u96 96),Z6069,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7128,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3531⟩,⟨⟨(R u4 Z976 4),Z5191,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z6394,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R (R Z7344 u13 13) u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4222,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1187 32),Z5556,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2021 111),(R Z6770 u13 13),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2955 57),Z7674,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4754 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),(R Z5832 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2266 u42 42),Z6947,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4898 u78 78) u120 120),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1572 15),(R Z6170 u13 13),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7186 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3581⟩,⟨⟨(R u53 Z1032 53),Z5300,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z6474,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7388 u13 13),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),Z5310,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z6502 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z7414,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,Z4254,Z225,Z225⟩,⟨(R u32 Z1197 32),Z5563,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2053,(R Z6777 u13 13),Z2053,Z2053⟩,⟨(R u57 Z3010 57),(R Z7699 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4767 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u32 Z1407 32),Z5837,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6973,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3341⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4903 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1597,Z6197,Z1597,Z1597⟩,⟨Z2585,Z7194,Z2585,Z2585⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,Z5396,Z1108,Z1108⟩,⟨(R u117 Z1907 117),Z6562,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),Z7451,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z4524,Z281,Z281⟩,⟨(R u121 Z1271 121),Z5661,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6835 u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3052⟩,⟨⟨Z546,(R Z4797 u78 78),Z546,Z546⟩,⟨Z1498,(R Z5869 u120 120),Z1498,Z1498⟩,⟨Z2346,Z7038,Z2346,Z2346⟩,Z3413⟩,⟨⟨Z895,Z5110,Z895,Z895⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6266 u13 13),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2647,Z7253,Z2647,Z2647⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3996 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,(R Z5460 u120 120),Z1134,Z1134⟩,⟨Z1961,Z6694,Z1961,Z1961⟩,⟨(R u64 Z2876 64),(R Z7567 u92 92),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4646,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,Z5705,Z1320,Z1320⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6901 u13 13),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z590 68),(R Z4847 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1516 32),Z6002,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7073,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3488⟩,⟨⟨Z940,Z5170,Z940,Z940⟩,⟨(R Z1738 u42 42),Z6326,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,(R Z7303 u13 13),Z2694,Z2694⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4039 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1167,(R Z5528 u120 120),Z1167,Z1167⟩,⟨(R Z2002 u47 47),Z6746,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2938 121),Z7646,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4716 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1378,Z5752,Z1378,Z1378⟩,⟨Z2224,(R Z6925 u13 13),Z2224,Z2224⟩,(R u111 Z3256 111)⟩,⟨⟨Z672,(R (R Z4879 u78 78) u120 120),Z672,Z672⟩,⟨(R u32 Z1557 32),Z6086,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2493 112),Z7165,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3542⟩,⟨⟨(R u4 Z986 4),Z5232,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z6422,Z1816,Z1816⟩,⟨(R u53 Z2735 53),(R Z7358 u13 13),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5323 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z6518 u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z7425,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,Z4310,Z248,Z248⟩,⟨(R Z1229 u96 96),(R Z5577 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2060,Z6783,Z2060,Z2060⟩,⟨(R u57 Z3014 57),Z7735,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4773 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1469,(R Z5857 u120 120),Z1469,Z1469⟩,⟨(R u106 Z2284 106),(R Z6983 u92 92),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3355⟩,⟨⟨(R u65 Z840 65),Z5071,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6220,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2607 u122 122),Z7200,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,Z5415,Z1116,Z1116⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z7456,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4548,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),Z5679,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3072⟩,⟨⟨(R u4 Z555 4),(R Z4810 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1502 32),Z5914,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2358,(R Z7056 u13 13),Z2358,Z2358⟩,Z3420⟩,⟨⟨Z903,Z5132,Z903,Z903⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6280 u13 13),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2661,Z7261,Z2661,Z2661⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4008 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1150,Z5485,Z1150,Z1150⟩,⟨Z1966,Z6719,Z1966,Z1966⟩,⟨Z2882,(R Z7584 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z347 4),Z4681,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5720,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2189,Z6907,Z2189,Z2189⟩,(R u64 Z3171 64)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4853 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1531,Z6022,Z1531,Z1531⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7108,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3496⟩,⟨⟨Z964,Z5180,Z964,Z964⟩,⟨(R u106 Z1755 106),Z6350,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2715 u120 120),(R Z7328 u13 13),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4046 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,Z5537,Z1178,Z1178⟩,⟨(R u111 Z2008 111),Z6758,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2944 121),Z7654,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4724,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R Z5812 u120 120),Z1385,Z1385⟩,⟨(R u111 Z2232 111),(R Z6935 u92 92),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u15 Z710 15),(R Z4889 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6122,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7177 u13 13) u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩,⟨⟨(R u68 Z999 68),Z5257,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R Z6450 u92 92),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z7366 u13 13),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,Z5338,Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z6538,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R Z7434 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z254,Z4386,Z254,Z254⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5582 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u112 Z2071 112),Z6789,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3028 121),Z7764,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4781 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1473 u13 13),Z5861,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R Z2318 u13 13) u47 47),Z7001,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,Z3373⟩,⟨⟨Z877,Z5090,Z877,Z877⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z6238 u13 13),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R Z2611 u122 122),Z7232,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5425,Z1121,Z1121⟩,⟨Z1937,Z6622,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z7464,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4616,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1300,Z5693,Z1300,Z1300⟩,⟨(R u106 Z2167 106),Z6872,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4822 u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z5970,Z1507,Z1507⟩,⟨(R u112 Z2377 112),(R Z7061 u13 13),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3451⟩,⟨⟨Z914,Z5142,Z914,Z914⟩,⟨(R u65 Z1692 65),Z6302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z7295 u13 13),Z2668,Z2668⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4027 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z5500,Z1155,Z1155⟩,⟨Z1973,Z6727,Z1973,Z1973⟩,⟨(R u57 Z2922 57),(R Z7633 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4694 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,Z5729,Z1346,Z1346⟩,⟨(R Z2212 u47 47),Z6913,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3204⟩,⟨⟨Z664,(R Z4857 u78 78),Z664,Z664⟩,⟨(R (R Z1547 u78 78) u96 96),Z6046,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z7123 u92 92),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3506⟩,⟨⟨Z969,(R Z5188 u120 120),Z969,Z969⟩,⟨Z1782,Z6362,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z7339 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4178,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5553,Z1182,Z1182⟩,⟨(R u111 Z2014 111),(R Z6767 u13 13),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2950 57),Z7667,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),Z5816,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,(R u64 Z3275 64)⟩,⟨⟨(R u15 (R Z726 u13 13) 15),(R (R Z4894 u78 78) u120 120),(R u15 (R Z726 u13 13) 15),(R u15 (R Z726 u13 13) 15)⟩,⟨(R u15 Z1567 15),Z6142,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7181 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩,⟨⟨(R u68 Z1012 68),(R Z5288 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z6462,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z7379 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5370,Z1102,Z1102⟩,⟨(R u53 Z1891 53),Z6549,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),(R Z7440 u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4502,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),Z5586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z540 u79 79),(R Z4787 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,(R Z5865 u120 120),Z1487,Z1487⟩,⟨(R u111 Z2322 111),Z7005,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3382⟩,⟨⟨Z888,Z5101,Z888,Z888⟩,⟨(R u32 Z1617 32),(R (R Z6250 u13 13) u92 92),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2635,(R Z7244 u92 92),Z2635,Z2635⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,Z5430,Z1126,Z1126⟩,⟨Z1945,Z6658,Z1945,Z1945⟩,⟨(R u117 Z2845 117),Z7502,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4634 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1310,Z5699,Z1310,Z1310⟩,⟨(R u106 Z2175 106),Z6886,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z577 68),(R Z4838 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1512 32),(R Z5986 u92 92),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7066 u13 13),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3462⟩,⟨⟨Z924,Z5164,Z924,Z924⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨Z2677,(R Z7299 u13 13),Z2677,Z2677⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4034 u78 78) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,Z5506,Z1161,Z1161⟩,⟨Z1977,(R Z6737 u92 92),Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R Z7641 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4704,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,(R Z5748 u120 120),Z1363,Z1363⟩,⟨Z2219,(R (R Z6921 u13 13) u92 92),Z2219,Z2219⟩,(R Z3208 u128 128)⟩,⟨⟨Z668,(R (R Z4872 u78 78) u120 120),Z668,Z668⟩,⟨Z1553,Z6070,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7133,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3533⟩,⟨⟨(R u4 Z978 4),Z5192,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,Z6402,Z1790,Z1790⟩,⟨(R u53 Z2728 53),(R (R Z7349 u13 13) u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4238 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1190 32),Z5557,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2026,(R Z6772 u13 13),Z2026,Z2026⟩,⟨Z2999,Z7683,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),(R Z4756 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5833 u120 120),Z1393,Z1393⟩,⟨(R (R Z2268 u42 42) u48 48),Z6953,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3317⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R Z4899 u78 78) u120 120),(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨(R u15 Z1573 15),Z6174,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2560,Z7190,Z2560,Z2560⟩,Z3585⟩,⟨⟨(R u53 Z1038 53),(R Z5303 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z6478,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7393 u13 13),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24039 ok24039)
