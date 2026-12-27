import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s14310 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1044959919126413348) (lf 286739) (lf 286739)) (lf 8707709976289488486540) (lf 107598678076773038304280644) (lf 86869874556956)) (node (node (lf 112711552835723) (lf 120955674804236) (lf 112711552835723) (lf 112711552835723)) (lf 94905178115550791936065562) (lf 2007219) (lf 10604216350)) (node (node (lf 5972893719) (lf 990893083158052886) (lf 5972893719) (lf 5972893719)) (lf 7047028805) (lf 3178785) (lf 981902372551442486)) (node (node (lf 1351717) (lf 6789194542823244169252) (lf 1351717) (lf 1351717)) (lf 9002984002601856041108) (lf 3506559) (lf 1022395190134030348))) (node (node (node (lf 172037) (lf 124808529936444) (lf 172037) (lf 172037)) (lf 1071953480082833550) (lf 909387) (lf 119852807667740)) (node (node (lf 1140973581) (lf 990879888481452046) (lf 1140973581) (lf 1140973581)) (lf 68723570810909) (lf 16443416757) (lf 963864886579478572)) (node (node (lf 32437673631771) (lf 792724797103849498) (lf 32437673631771) (lf 32437673631771)) (lf 1679437) (lf 3178809) (lf 119859250413626)) (node (node (lf 1035923583015338118) (lf 990895283926171696) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12691760790363645214744) (lf 783720902088310828) (lf 1022413881966198798))) (node (node (node (lf 1187975) (lf 124809335472216) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 893029) (lf 117656200593436)) (node (node (lf 1812111379) (lf 6789122476433113088020) (lf 1812111379) (lf 1812111379)) (lf 12685090977) (lf 14020088513050675347516) (lf 981880384600621102)) (node (node (lf 10478020865789331144716) (lf 120960775290906) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8707854109071898083468) (lf 3391835) (lf 112158642765900)) (node (lf 11879653541) (lf 14832804045) (lf 112159112134710) (lf 1022405086409916438))) (node (node (node (lf 1006739467) (lf 720652908340920332) (lf 1006739467) (lf 1006739467)) (lf 9002857884217955877012) (lf 8523735087) (lf 98966650126366)) (node (node (lf 954862087250813060) (lf 120956211675156) (lf 954862087250813060) (lf 954862087250813060)) (lf 97926681079912863791333380) (lf 3227913) (lf 12080414772)) (node (node (lf 87971601760398) (lf 990893083829141536) (lf 87971601760398) (lf 87971601760398)) (lf 14698602707) (lf 3252619) (lf 14228111444)) (node (lf 11745452195) (lf 1810641) (lf 1089614) (lf 1130493677161185312)))) (node (node (node (node (lf 1335429) (lf 124808529756198) (lf 1335429) (lf 1335429)) (lf 34637904994343) (lf 9076870068535266394278) (lf 11543085084)) (node (node (lf 918828891447050372) (lf 122060555780108) (lf 918828891447050372) (lf 918828891447050372)) (lf 137451571470506) (lf 2023603) (lf 810742496161595436)) (node (node (lf 3825475609) (lf 120956345892886) (lf 3825475609) (lf 3825475609)) (lf 15638012103) (lf 3195173) (lf 1015862)) (node (node (lf 99517413499043) (lf 990895283120865316) (lf 99517413499043) (lf 99517413499043)) (lf 48934106488855) (lf 98965106622492) (lf 1022405085738827788))) (node (node (node (lf 1220741) (lf 16846143550) (lf 1220741) (lf 1220741)) (lf 11879702701) (lf 109412288176133264657432618) (lf 8456159260)) (node (node (lf 3288473613) (lf 990895281644470286) (lf 3288473613) (lf 3288473613)) (lf 12685058221) (lf 8523800663) (lf 11543740460)) (node (node (lf 50031738724379) (lf 120958090608666) (lf 50031738724379) (lf 50031738724379)) (lf 114912724082829) (lf 3359035) (lf 12483264570)) (node (node (lf 3825541159) (lf 1044949474571255856) (lf 3825541159) (lf 3825541159)) (lf 1558312547387064394) (lf 11543814188) (lf 1022425976594284558))) (node (node (node (lf 1187973) (lf 127558584336488) (lf 1187973) (lf 1187973)) (lf 33538930286613) (lf 8389501029) (lf 819228)) (node (node (lf 14161191059) (lf 990879888884105236) (lf 14161191059) (lf 14161191059)) (lf 1548449) (lf 1720444884832141422) (lf 12080037940)) (node (node (lf 34636831121435) (lf 936838893184253984) (lf 34636831121435) (lf 34636831121435)) (lf 14027432137) (lf 3514795) (lf 981902372551442510)) (node (lf 15637815465) (lf 14967038111) (lf 1089590) (lf 124809334931478))) (node (node (node (lf 13624254603) (lf 122055186137100) (lf 13624254603) (lf 13624254603)) (lf 31339772698647) (lf 202317522370608) (lf 837756400431480862)) (node (node (lf 84023517438318590189256710) (lf 720658405899059222) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 918844288368394372) (lf 3195149) (lf 98964503232564)) (node (node (lf 999887088878010510) (lf 999902482107170848) (lf 999887088878010510) (lf 999887088878010510)) (lf 14698569875) (lf 3375485) (lf 14362312790)) (node (lf 1417261) (lf 14564335777) (lf 14362386518) (lf 124808529707040)))) (node (node (node (node (lf 1204363) (lf 1022418282294476848) (lf 1204363) (lf 1204363)) (lf 91277957943850287122169870) (lf 15638249672) (lf 95665967710236)) (node (node (lf 81604190059559036492267526) (lf 675618013592076302) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 33539064504365) (lf 1859795) (lf 8043618180232095678508)) (node (node (lf 10805780631) (lf 122060555862038) (lf 10805780631) (lf 10805780631)) (lf 15638077641) (lf 3522861) (lf 12482887738)) (node (node (lf 810740302977712260) (lf 999895885439959078) (lf 810740302977712260) (lf 810740302977712260)) (lf 135804116066455) (lf 117656804573212) (lf 1022425976460066828))) (node (node (node (lf 188423) (lf 1022435875957178438) (lf 188423) (lf 188423)) (lf 3691421747) (lf 1941675) (lf 102263037575196)) (node (node (lf 11879456911) (lf 122059750490126) (lf 11879456911) (lf 11879456911)) (lf 69823216705591) (lf 16577781975) (lf 95664222945326)) (node (node (lf 33537319477275) (lf 120958896013338) (lf 33537319477275) (lf 33537319477275)) (lf 114912724033677) (lf 3547567) (lf 8043744298613848326220)) (node (node (lf 7046766629) (lf 122058139222072) (lf 7046766629) (lf 7046766629)) (lf 9224371956933029675210) (lf 918829990421299246) (lf 1044959917650018318))) (node (node (node (lf 1253521) (lf 6124985642184786214924) (lf 1253521) (lf 1253521)) (lf 103915996995733) (lf 8389500973) (lf 8456732700)) (node (node (lf 1220629) (lf 6494001592850987663380) (lf 1220629) (lf 1220629)) (lf 103366442483872) (lf 14093884496544902529086) (lf 102266661453876)) (node (node (lf 17044242358287) (lf 747685503234785312) (lf 17044242358287) (lf 17044242358287)) (lf 6107603027) (lf 3457387) (lf 119855223881806)) (node (lf 3959791659) (lf 1827037) (lf 981886982408585274) (lf 124806381305882))) (node (node (node (lf 1155085) (lf 999887087601975308) (lf 1155085) (lf 1155085)) (lf 1405154423445192728) (lf 958515) (lf 918821193858514974)) (node (node (lf 711652314142883974) (lf 122055857225750) (lf 711652314142883974) (lf 711652314142883974)) (lf 47834057990211) (lf 3277077) (lf 12482723894)) (node (node (lf 1297054836638023696) (lf 990899680899006496) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 121510599237829) (lf 3473789) (lf 14630748250)) (node (lf 90673421238059478307651596) (lf 827491) (lf 15435874311) (lf 124809469231136)))) (node (node (node (node (lf 1597587) (lf 124808529903672) (lf 1597587) (lf 1597587)) (lf 131403384938639) (lf 15638003880) (lf 102258474139676)) (node (node (lf 783705509597364358) (lf 78069486534670) (lf 783705509597364358) (lf 783705509597364358)) (lf 68723570860077) (lf 2007157) (lf 918828890305691692)) (node (node (lf 12416393365) (lf 120957016735770) (lf 12416393365) (lf 12416393365)) (lf 6107553867) (lf 3244337) (lf 954865383906115642)) (node (node (lf 127005338427555) (lf 990895283255083046) (lf 127005338427555) (lf 127005338427555)) (lf 9076770979996205891734) (lf 1089564) (lf 138003474382860))) (node (node (node (lf 1237127) (lf 124809066971224) (lf 1237127) (lf 1237127)) (lf 12550840499) (lf 1859787) (lf 8456355868)) (node (node (lf 14026940557) (lf 114359141613588) (lf 14026940557) (lf 14026940557)) (lf 34638307647519) (lf 1007675) (lf 11677581358)) (node (node (lf 18143888187405) (lf 120959432949786) (lf 18143888187405) (lf 18143888187405)) (lf 8707854109071898132676) (lf 3457359) (lf 981896877409255500)) (node (node (lf 11342766245) (lf 122060556173372) (lf 11342766245) (lf 11342766245)) (lf 1126021967331868874) (lf 918833288956182580) (lf 1022435872601735188))) (node (node (node (lf 1646745) (lf 999880490532110348) (lf 1646745) (lf 1646745)) (lf 6936804533563976614036) (lf 909391) (lf 94568603549726)) (node (node (lf 117110136316053) (lf 990893083023835156) (lf 117110136316053) (lf 117110136316053)) (lf 14161600707) (lf 3514795) (lf 98964368638004)) (node (node (lf 10551816850933027127310) (lf 6789194540624220913696) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 14430150867) (lf 3482023) (lf 119860995244116)) (node (lf 11745468587) (lf 1827025) (lf 981896877879017548) (lf 124809065988122))) (node (node (node (lf 80999653353768227677749252) (lf 990888684440387596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34638710399003) (lf 111830139851395718072385586) (lf 119857371365406)) (node (node (lf 963857191810515078) (lf 999887088273063958) (lf 963857191810515078) (lf 963857191810515078)) (lf 8486466154191170060422) (lf 3277079) (lf 117653516173366)) (node (node (lf 2617548835) (lf 122059750637600) (lf 2617548835) (lf 2617548835)) (lf 121510330671253) (lf 3383707) (lf 1032292)) (node (lf 103915460010125) (lf 1892579) (lf 1032199) (lf 1022418281489170468))))) (node (node (node (node (node (lf 548899) (lf 1022413883576811558) (lf 548899) (lf 548899)) (lf 8707709974640019669132) (lf 57731273252903) (lf 810742494416699420)) (node (node (lf 112711552868493) (lf 122055186432012) (lf 112711552868493) (lf 112711552868493)) (lf 94905178124557991190806554) (lf 2056439) (lf 10604232734)) (node (node (lf 2214797333) (lf 846759197478977558) (lf 2214797333) (lf 2214797333)) (lf 7047159881) (lf 3211553) (lf 14362001462)) (node (node (lf 55528894341157) (lf 8560081973902582349860) (lf 55528894341157) (lf 55528894341157)) (lf 9003002017000365523092) (lf 3539327) (lf 666609717308719116))) (node (node (node (lf 303109) (lf 1022435875286089788) (lf 303109) (lf 303109)) (lf 1450033) (lf 909355) (lf 126450682740764)) (node (node (lf 2214731791) (lf 999887087736193038) (lf 2214731791) (lf 2214731791)) (lf 68723570745373) (lf 16443408564) (lf 981879285088993324)) (node (node (lf 50029859676187) (lf 91263626166298) (lf 50029859676187) (lf 50029859676187)) (lf 1495254455082893380) (lf 3211577) (lf 981886981670387770)) (node (node (lf 1384489) (lf 120958090723376) (lf 1384489) (lf 1384489)) (lf 14564384981) (lf 810742499852582956) (lf 1022418280012775438))) (node (node (node (lf 1253511) (lf 124809469689944) (lf 1253511) (lf 1253511)) (lf 837768498751226002) (lf 1024109) (lf 14630469660)) (node (node (lf 1812127763) (lf 6936696429023057936404) (lf 1812127763) (lf 1812127763)) (lf 1548473) (lf 1711436586065756220) (lf 11677761582)) (node (node (lf 1302559) (lf 14899970074) (lf 1302559) (lf 1302559)) (lf 1504262753983479878) (lf 3473755) (lf 14227767374)) (node (lf 12416524453) (lf 121510666338508) (lf 8926117942) (lf 1022408384944848918))) (node (node (node (lf 1812045835) (lf 846753699786342412) (lf 1812045835) (lf 1812045835)) (lf 9002857885867424645268) (lf 7449731119) (lf 810734802667208734)) (node (node (lf 1237015) (lf 122055723302932) (lf 1237015) (lf 1237015)) (lf 117111747289283) (lf 3260681) (lf 126455917625396)) (node (node (lf 999887088878010510) (lf 999900283083882528) (lf 999887088878010510) (lf 999887088878010510)) (lf 14430134467) (lf 3449251) (lf 119861129461846)) (node (lf 12550791339) (lf 14832771233) (lf 116557158842452) (lf 1130500274231050272)))) (node (node (node (node (lf 1597573) (lf 1022435873809694758) (lf 1597573) (lf 1597573)) (lf 26941189316623) (lf 1908841) (lf 94566321848348)) (node (node (lf 918828891648401540) (lf 990873291411587086) (lf 918828891648401540) (lf 918828891648401540)) (lf 1126003273486450858) (lf 2056419) (lf 810742499248603180)) (node (node (lf 5972959257) (lf 122055857520662) (lf 5972959257) (lf 5972959257)) (lf 14027399365) (lf 3227941) (lf 1032246)) (node (node (lf 99517413531813) (lf 120957285416996) (lf 99517413531813) (lf 99517413531813)) (lf 119311441649815) (lf 8925921308) (lf 1022407284762116108))) (node (node (node (lf 1351813) (lf 124809335308356) (lf 1351813) (lf 1351813)) (lf 11879686313) (lf 1958125) (lf 981886979388424220)) (node (node (lf 3288604689) (lf 999902480899211278) (lf 3288604689) (lf 3288604689)) (lf 103916332548268) (lf 8523800631) (lf 11543756844)) (node (node (lf 50031738740763) (lf 120958627545114) (lf 50031738740763) (lf 50031738740763)) (lf 121509793849485) (lf 3391803) (lf 12483280954)) (node (node (lf 7046766631) (lf 122060556075056) (lf 7046766631) (lf 7046766631)) (lf 1558312547387064346) (lf 810743599364210734) (lf 124808529559566))) (node (node (node (lf 1253509) (lf 666609712409772044) (lf 1253509) (lf 1253509)) (lf 31339638464533) (lf 7315693645) (lf 15435874332)) (node (node (lf 12013723795) (lf 999887088138846228) (lf 12013723795) (lf 12013723795)) (lf 1515697) (lf 14093884496544902529086) (lf 98964502659124)) (node (node (lf 18144022421519) (lf 990882088712699936) (lf 18144022421519) (lf 18144022421519)) (lf 14027432081) (lf 3424613) (lf 14362001486)) (node (lf 15637881001) (lf 122610245099679) (lf 918836587491065914) (lf 124809469149206))) (node (node (node (lf 11476787339) (lf 6936696424625011425292) (lf 11476787339) (lf 11476787339)) (lf 34638307581975) (lf 974965) (lf 837756400565698590)) (node (node (lf 84023517546404981246148614) (lf 747680004065935382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 954873085387358340) (lf 3244301) (lf 102259816349750)) (node (node (lf 122056462221454) (lf 120957016981536) (lf 122056462221454) (lf 122056462221454)) (lf 1744981) (lf 3391869) (lf 14362329174)) (node (lf 26941055082509) (lf 1777825) (lf 14630821978) (lf 1022435873407041568)))) (node (node (node (node (lf 1335435) (lf 1022435874480783408) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 15638249640) (lf 837768490630152220)) (node (node (lf 96217938911371) (lf 990874390923231246) (lf 96217938911371) (lf 96217938911371)) (lf 33539064504349) (lf 1859763) (lf 102266124582956)) (node (node (lf 12416393367) (lf 846764694902669338) (lf 12416393367) (lf 12416393367)) (lf 1663051) (lf 3457327) (lf 102262903521338)) (node (node (lf 810742502000967812) (lf 8560081975002093977638) (lf 810742502000967812) (lf 810742502000967812)) (lf 9076798002144061571270) (lf 9060515868) (lf 124808529543180))) (node (node (node (lf 319495) (lf 124809335324742) (lf 319495) (lf 319495)) (lf 3959857203) (lf 1958115) (lf 13690830876)) (node (node (lf 14026940559) (lf 122060555796494) (lf 14026940559) (lf 14026940559)) (lf 34638576082975) (lf 1024123) (lf 11677384750)) (node (node (lf 15944730714125) (lf 122058407641114) (lf 15944730714125) (lf 15944730714125)) (lf 121510062301325) (lf 3227973) (lf 117661435084876)) (node (node (lf 3825606697) (lf 122060556140600) (lf 3825606697) (lf 3825606697)) (lf 1126021967399051474) (lf 954858787440328750) (lf 720657310883774484))) (node (node (node (lf 1384593) (lf 6936642381429482881036) (lf 1384593) (lf 1384593)) (lf 103916265447573) (lf 7315497005) (lf 6641602572536254922782)) (node (node (lf 46732801187861) (lf 936845489448812564) (lf 46732801187861) (lf 46732801187861)) (lf 13356277955) (lf 3162371) (lf 837768495059386420)) (node (node (lf 34636696870935) (lf 7231871362397781671968) (lf 34636696870935) (lf 34636696870935)) (lf 6107619411) (lf 3285391) (lf 1015886)) (node (lf 3959808043) (lf 14967087265) (lf 12483338298) (lf 138000520839194))) (node (node (node (lf 42333143932939) (lf 990882087370522636) (lf 42333143932939) (lf 42333143932939)) (lf 12416622761) (lf 974931) (lf 10603839518)) (node (node (lf 7895918115861830975622) (lf 6125039690877872898070) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 56630687948871) (lf 3162391) (lf 102263037575222)) (node (node (lf 10805829785) (lf 990900780410650656) (lf 10805829785) (lf 10805829785)) (lf 134705007239381) (lf 3506557) (lf 14630764634)) (node (lf 90673421238057828838834188) (lf 843875) (lf 1089660) (lf 138003608764448)))) (node (node (node (node (lf 1597603) (lf 1022435875017654328) (lf 1597603) (lf 1597603)) (lf 792729753094504590) (lf 909421) (lf 112155286749212)) (node (node (lf 783713206245908614) (lf 120955808727054) (lf 783713206245908614) (lf 783713206245908614)) (lf 68723570860061) (lf 8389566565) (lf 94566322126892)) (node (node (lf 14563877013) (lf 122056528363546) (lf 14563877013) (lf 14563877013)) (lf 14698520779) (lf 3260721) (lf 954865384040333370)) (node (node (lf 783718705347707014) (lf 120957419634726) (lf 783718705347707014) (lf 783718705347707014)) (lf 9076798002144061472918) (lf 229383) (lf 1022398488803180558))) (node (node (node (lf 1368199) (lf 15235514576) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 1859755) (lf 14227767324)) (node (node (lf 14027071633) (lf 120956211380244) (lf 14027071633) (lf 14027071633)) (lf 69823216672815) (lf 2056411) (lf 116559910174766)) (node (node (lf 33537319477269) (lf 120959567183898) (lf 33537319477269) (lf 33537319477269)) (lf 8117504253868195217548) (lf 3227993) (lf 126457528238156)) (node (node (lf 11879653543) (lf 14899970110) (lf 11879653543) (lf 11879653543)) (lf 14832853205) (lf 954862085975212084) (lf 124809334915092))) (node (node (node (lf 1646761) (lf 6124994649384040972300) (lf 1646761) (lf 1646761)) (lf 9002857885867424759972) (lf 909359) (lf 774706005648179230)) (node (node (lf 810731505810817156) (lf 936852086518677524) (lf 810731505810817156) (lf 810731505810817156)) (lf 8338874188302428700867) (lf 3383707) (lf 116560312827956)) (node (node (lf 88521357582479) (lf 990888685782564896) (lf 88521357582479) (lf 88521357582479)) (lf 14698586323) (lf 3539313) (lf 14227898452)) (node (lf 11611234467) (lf 1826977) (lf 112159112331340) (lf 15235514394))) (node (node (node (lf 81000833945388945089052676) (lf 990893082486964236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 94905178124558541550665770) (lf 2023669) (lf 981871588507598878)) (node (node (lf 1253401) (lf 990883187553255446) (lf 1253401) (lf 1253401)) (lf 5973286983) (lf 3293463) (lf 119852807864374)) (node (node (lf 11208532131) (lf 1044949473497514016) (lf 11208532131) (lf 11208532131)) (lf 9003002018649834406084) (lf 3408255) (lf 15436054630)) (node (lf 6936768500368374268044) (lf 1859779) (lf 1106046) (lf 124808529739812))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1022418281623388198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8707709976289488437388) (lf 131407277777095) (lf 837764092583575580)) (node (node (lf 774698310208405636) (lf 120960238845964) (lf 774698310208405636) (lf 774698310208405636)) (lf 1126003273486450858) (lf 2023651) (lf 86869875327006)) (node (node (lf 3825410069) (lf 990895282181341206) (lf 3825410069) (lf 3825410069)) (lf 13490512069) (lf 3244321) (lf 14630469686)) (node (node (lf 88253503491431971867082756) (lf 990893084097576996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9003002018649834291348) (lf 94566925828124) (lf 1022398488668962828))) (node (node (node (lf 565253) (lf 120958896332860) (lf 565253) (lf 565253)) (lf 3288719405) (lf 811051) (lf 442396)) (node (node (lf 3288473615) (lf 999890386271125518) (lf 3288473615) (lf 3288473615)) (lf 12685107381) (lf 2023543) (lf 981879285223211052)) (node (node (lf 32437539397651) (lf 120957419438106) (lf 32437539397651) (lf 32437539397651)) (lf 1495254455082893324) (lf 3227961) (lf 981886981804605498)) (node (node (lf 2751782949) (lf 122057602351152) (lf 2751782949) (lf 2751782949)) (lf 14564368585) (lf 94566925910060) (lf 1022420479036063758))) (node (node (node (lf 1384583) (lf 1044959922616074328) (lf 1384583) (lf 1384583)) (lf 1482805) (lf 893005) (lf 119855089664028)) (node (node (lf 10134659219) (lf 936836693355659284) (lf 10134659219) (lf 10134659219)) (lf 12685025441) (lf 1711436586065690684) (lf 11677958190)) (node (node (lf 18144022454295) (lf 6125057710773940551712) (lf 18144022454295) (lf 18144022454295)) (lf 12322920480632667160590) (lf 3490139) (lf 116556554731598)) (node (lf 15637749925) (lf 14967070935) (lf 116557158711350) (lf 1022425977131155478))) (node (node (node (lf 9597722763) (lf 114358604742668) (lf 9597722763) (lf 9597722763)) (lf 34638441930791) (lf 16040911023) (lf 10603642910)) (node (node (lf 47832447049751) (lf 120960238911508) (lf 47832447049751) (lf 47832447049751)) (lf 117111747322053) (lf 3293449) (lf 12080611380)) (node (node (lf 122056529404054) (lf 936852087323983904) (lf 122056529404054) (lf 122056529404054)) (lf 14430134419) (lf 3187075) (lf 981902374833176662)) (node (lf 12550758563) (lf 1810593) (lf 14228168788) (lf 1130511269347491872)))) (node (node (node (node (lf 1138823) (lf 124809335062566) (lf 1138823) (lf 1138823)) (lf 34637904994319) (lf 7047274597) (lf 95661135872028)) (node (node (lf 1171471) (lf 675618011176157198) (lf 1171471) (lf 1171471)) (lf 137451504287914) (lf 2056403) (lf 810742499382820908)) (node (node (lf 5973155865) (lf 120960238927894) (lf 5973155865) (lf 5973155865)) (lf 14564270277) (lf 3162407) (lf 112162668904506)) (node (node (lf 6641602578041397330052) (lf 122056797044772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 135804250415255) (lf 112159112134684) (lf 1022413881831981068))) (node (node (node (lf 1613957) (lf 124809469526084) (lf 1613957) (lf 1613957)) (lf 11879686289) (lf 1941731) (lf 12482723868)) (node (node (lf 9731956877) (lf 122055320649742) (lf 9731956877) (lf 9731956877)) (lf 34638576148527) (lf 7986798679) (lf 94566456721452)) (node (node (lf 18143888236565) (lf 122058139172890) (lf 18143888236565) (lf 18143888236565)) (lf 121510062301381) (lf 3506491) (lf 13690847308)) (node (node (lf 3288670245) (lf 990895284463042616) (lf 3288670245) (lf 3288670245)) (lf 1558312547386998810) (lf 95666437537838) (lf 1022435872199081998))) (node (node (node (lf 1384581) (lf 5903624713299868942348) (lf 1384581) (lf 1384581)) (lf 33538661720085) (lf 7315693613) (lf 1015836)) (node (node (lf 14161207443) (lf 7231862348601457147924) (lf 14161207443) (lf 14161207443)) (lf 1515681) (lf 1720444884832141374) (lf 837768491972378676)) (node (node (lf 34636831121431) (lf 999889287967440928) (lf 34636831121431) (lf 34636831121431)) (lf 114912656949392) (lf 3359083) (lf 14630469710)) (node (lf 1400875) (lf 122610177982622) (lf 954865384510095418) (lf 1044959918186889238))) (node (node (node (lf 13624270987) (lf 936836692818788364) (lf 13624270987) (lf 13624270987)) (lf 1515577) (lf 958563) (lf 918821190637289502)) (node (node (lf 118208171548823) (lf 82467533045782) (lf 118208171548823) (lf 118208171548823)) (lf 954875284410613892) (lf 3260685) (lf 954865381221548086)) (node (node (lf 1318945) (lf 122056528609312) (lf 1318945) (lf 1318945)) (lf 48933972254741) (lf 3416479) (lf 14630551642)) (node (lf 33538124849165) (lf 1712289) (lf 819207) (lf 124809335013408)))) (node (node (node (node (lf 1597579) (lf 124809335144496) (lf 1597579) (lf 1597579)) (lf 97318524477583) (lf 128108541313192) (lf 12080021532)) (node (node (lf 6420178585566483398790) (lf 999881590177972238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 68723570860085) (lf 1728691) (lf 837764097012875308)) (node (node (lf 14563877015) (lf 87965091233818) (lf 14563877015) (lf 14563877015)) (lf 5302231115) (lf 3178801) (lf 954865382295502906)) (node (node (lf 88858040197222780681601030) (lf 990893084231794726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8191327264458147414166) (lf 126452897726492) (lf 1022435872064864268))) (node (node (node (lf 581639) (lf 124809469542470) (lf 581639) (lf 581639)) (lf 3959873587) (lf 1958091) (lf 116553870327836)) (node (node (lf 10805715085) (lf 720657306387431444) (lf 10805715085) (lf 10805715085)) (lf 69823216705583) (lf 1040507) (lf 95665833558062)) (node (node (lf 33537051025429) (lf 14764458010) (lf 33537051025429) (lf 33537051025429)) (lf 130306155323533) (lf 3375437) (lf 119860458373196)) (node (node (lf 7046832169) (lf 120958896029756) (lf 7046832169) (lf 7046832169)) (lf 1126021967399051466) (lf 11678031918) (lf 1130500273425743892))) (node (node (node (lf 1646737) (lf 936830095748923404) (lf 1646737) (lf 1646737)) (lf 101716973625493) (lf 15906480301) (lf 6862963501421172195358)) (node (node (lf 83418980732527781374738436) (lf 990888684977258516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 13624713411) (lf 3195139) (lf 837768495193604148)) (node (node (lf 34636696870927) (lf 990883188224344096) (lf 34636696870927) (lf 34636696870927)) (lf 5839151171) (lf 3375473) (lf 1032270)) (node (lf 3959775267) (lf 14967054545) (lf 112159112151116) (lf 124807857881114))) (node (node (node (lf 42333143965709) (lf 747674508118507532) (lf 42333143965709) (lf 42333143965709)) (lf 12416622745) (lf 974899) (lf 116558836432926)) (node (node (lf 963853893275631750) (lf 720658407912374294) (lf 963853893275631750) (lf 963853893275631750)) (lf 963880284776317062) (lf 3211543) (lf 112155421147190)) (node (node (lf 1319071) (lf 972891879459455008) (lf 1319071) (lf 1319071)) (lf 119311307415701) (lf 3539325) (lf 119855224160346)) (node (lf 103915460059277) (lf 811075) (lf 1032197) (lf 1130531060557086752)))) (node (node (node (node (lf 7158066364012550996100) (lf 1044959920468590648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1071953480082866342) (lf 893003) (lf 116553870131228)) (node (node (lf 783713206178758790) (lf 122055320354830) (lf 783713206178758790) (lf 783713206178758790)) (lf 33538661785629) (lf 8389566549) (lf 8043744281021662281772)) (node (node (lf 14563942553) (lf 120957285203994) (lf 14563942553) (lf 14563942553)) (lf 14698504387) (lf 3309873) (lf 8043744288718243676218)) (node (node (lf 8486285992611741450374) (lf 122056931262502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9076798001593970114710) (lf 1105948) (lf 124804099424270))) (node (node (node (lf 1630343) (lf 15235530960) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 1663147) (lf 116556688949276)) (node (node (lf 14027202705) (lf 122055723008020) (lf 14027202705) (lf 14027202705)) (lf 69823216672799) (lf 2056379) (lf 117659421818926)) (node (node (lf 33537319477261) (lf 14765654042) (lf 33537319477261) (lf 33537319477261)) (lf 8707854109071898132620) (lf 3277145) (lf 13691224140)) (node (node (lf 12416524455) (lf 120960776274008) (lf 12416524455) (lf 12416524455)) (lf 14832853197) (lf 12080685108) (lf 138003474448404))) (node (node (node (lf 7379454317793767374980) (lf 675616914080448524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 9002857885867424759956) (lf 8523735143) (lf 774706005782396958)) (node (node (lf 954846693886673028) (lf 990895282047123476) (lf 954846693886673028) (lf 954846693886673028)) (lf 1613893) (lf 3178761) (lf 963869284625989684)) (node (node (lf 122606352326799) (lf 936849888300695584) (lf 122606352326799) (lf 122606352326799)) (lf 14295916739) (lf 3359091) (lf 126458065109076)) (node (lf 12550774955) (lf 14832836817) (lf 13691297868) (lf 16846127130))) (node (node (node (lf 81000834017446539126980612) (lf 990895281510252556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 94905178124558541550665754) (lf 2007267) (lf 981871588641816606)) (node (node (lf 2214797335) (lf 990888685111476246) (lf 2214797335) (lf 2214797335)) (lf 7047028807) (lf 3490077) (lf 639030)) (node (node (lf 12013838499) (lf 990910676015448096) (lf 12013838499) (lf 12013838499)) (lf 8117540287063797563540) (lf 3441023) (lf 15436071014)) (node (lf 8707709976289488486564) (lf 1859747) (lf 86865042718748) (lf 1022435873675477028))))) (node (node (node (node (node (lf 1204357) (lf 1022425978204897318) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 9076870068535266394310) (lf 1035922479140667420)) (node (node (lf 918813498284261508) (lf 990910674673270796) (lf 918813498284261508) (lf 918813498284261508)) (lf 137451571470514) (lf 2023635) (lf 6862999537914772619308)) (node (node (lf 5972893717) (lf 999902481436082198) (lf 5972893717) (lf 5972893717)) (lf 14027399367) (lf 3277089) (lf 819254)) (node (node (lf 88255274378863047984037892) (lf 8560118002699601379364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1761367) (lf 98964972404764) (lf 124803965206540))) (node (node (node (lf 1155205) (lf 124809335242812) (lf 1155205) (lf 1155205)) (lf 11215841098488869093392) (lf 614443) (lf 8321941532)) (node (node (lf 2214731789) (lf 999895883829346318) (lf 2214731789) (lf 2214731789)) (lf 12685107373) (lf 8523800679) (lf 11543543852)) (node (node (lf 32437539397643) (lf 114361020842010) (lf 32437539397643) (lf 32437539397643)) (lf 12249124496039062568972) (lf 3309881) (lf 12483067962)) (node (node (lf 3288670247) (lf 936856486444302384) (lf 3288670247) (lf 3288670247)) (lf 14564368537) (lf 954857687928700972) (lf 124804099719182))) (node (node (node (lf 1646727) (lf 15235530972) (lf 1646727) (lf 1646727)) (lf 33538930286629) (lf 892973) (lf 119855223881756)) (node (node (lf 12013707411) (lf 7969714097152671875092) (lf 12013707411) (lf 12013707411)) (lf 1548465) (lf 14020088513050675347516) (lf 11677974574)) (node (node (lf 18144022454287) (lf 6493992592248802672672) (lf 18144022454287) (lf 18144022454287)) (lf 1504262753983479822) (lf 3318163) (lf 116556688949326)) (node (lf 12416589993) (lf 14967070879) (lf 8926298166) (lf 1022435872735952918))) (node (node (node (lf 11476770955) (lf 120955674509324) (lf 11476770955) (lf 11476770955)) (lf 34638441930775) (lf 202317522370664) (lf 102265185058846)) (node (node (lf 84022336846697872777953286) (lf 122060555845652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7822338331541218279556) (lf 3178765) (lf 12080627764)) (node (node (lf 122056529404046) (lf 990895282852429856) (lf 122056529404046) (lf 122056529404046)) (lf 14698569923) (lf 3219847) (lf 14362116182)) (node (lf 12550758539) (lf 1777873) (lf 981902375571374166) (lf 1022425977802244128)))) (node (node (node (node (lf 1204359) (lf 1044959919260631078) (lf 1204359) (lf 1204359)) (lf 34637770711055) (lf 57731273498665) (lf 11677319196)) (node (node (lf 43433863667727) (lf 5903633721598635327502) (lf 43433863667727) (lf 43433863667727)) (lf 1548349) (lf 2056371) (lf 94563234922540)) (node (node (lf 10268893333) (lf 122059750555670) (lf 10268893333) (lf 10268893333)) (lf 15638012101) (lf 3457325) (lf 963872580610670650)) (node (node (lf 774711505958748292) (lf 6789194543922755797030) (lf 774711505958748292) (lf 774711505958748292)) (lf 118211661586583) (lf 116557158711324) (lf 1022418279878557708))) (node (node (node (lf 122887) (lf 124808530018374) (lf 122887) (lf 122887)) (lf 797232803100295312) (lf 1941707) (lf 102262903357468)) (node (node (lf 10805715087) (lf 120960238862350) (lf 10805715087) (lf 10805715087)) (lf 34638576148511) (lf 7986667575) (lf 95662746550318)) (node (node (lf 18143888236557) (lf 114361826246682) (lf 18143888236557) (lf 18143888236557)) (lf 130306155323589) (lf 3522875) (lf 112158508171340)) (node (node (lf 3825541157) (lf 120958627594296) (lf 3825541157) (lf 3825541157)) (lf 12765696388194831515674) (lf 837765197128482862) (lf 124809334865934))) (node (node (node (lf 1646725) (lf 6051198665889813790732) (lf 1646725) (lf 1646725)) (lf 93091568025198314593337380) (lf 8389501005) (lf 1032220)) (node (node (lf 945853788350218387) (lf 990882087907393556) (lf 945853788350218387) (lf 945853788350218387)) (lf 1450145) (lf 1720444884832075838) (lf 8043618184630142189620)) (node (node (lf 34636831121423) (lf 6494001599448057430048) (lf 34636831121423) (lf 34636831121423)) (lf 5839167571) (lf 3391851) (lf 119855089664078)) (node (lf 3154485291) (lf 14967087321) (lf 963872583899070522) (lf 124805575901210))) (node (node (node (lf 909820592747806859) (lf 990879888347234316) (lf 909820592747806859) (lf 909820592747806859)) (lf 11511025036863824265240) (lf 958547) (lf 112160789856286)) (node (node (lf 118208171532435) (lf 120956345597974) (lf 118208171532435) (lf 118208171532435)) (lf 1630279) (lf 3162383) (lf 981886979388424246)) (node (node (lf 10625473221738958618640) (lf 936856485370560544) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 119311307530389) (lf 3441021) (lf 126458467762266)) (node (lf 90673421238059478307651620) (lf 999920078052524192) (lf 15436128358) (lf 138003474546720)))) (node (node (node (node (lf 1335443) (lf 1044959919931719728) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 128108541313192) (lf 98964368424988)) (node (node (lf 711647915559436422) (lf 720654007852548110) (lf 711647915559436422) (lf 711647915559436422)) (lf 33539064438813) (lf 9224480056518695862450) (lf 112161729380396)) (node (node (lf 10805780629) (lf 114359946969114) (lf 10805780629) (lf 10805780629)) (lf 6107537483) (lf 3211569) (lf 116560715481146)) (node (node (lf 127005338443943) (lf 8560118003799113007142) (lf 127005338443943) (lf 127005338443943)) (lf 9076798002144061571222) (lf 229381) (lf 124809334849548))) (node (node (node (lf 1171591) (lf 1044959921408114758) (lf 1171591) (lf 1171591)) (lf 3691405347) (lf 1958059) (lf 639004)) (node (node (lf 11879456909) (lf 846758097832853524) (lf 11879456909) (lf 11879456909)) (lf 69823216705567) (lf 1007707) (lf 102266258800686)) (node (node (lf 33537051025421) (lf 14898675738) (lf 33537051025421) (lf 33537051025421)) (lf 121509793800333) (lf 3457357) (lf 981896877275037772)) (node (node (lf 7046897705) (lf 122058407657532) (lf 7046897705) (lf 7046897705)) (lf 1126020867820241098) (lf 98964972421172) (lf 124808529608724))) (node (node (node (lf 1384601) (lf 990873291277369356) (lf 1384601) (lf 1384601)) (lf 103915996881045) (lf 1040495) (lf 774706002561171486)) (node (node (lf 117110136283283) (lf 7969822183543728963604) (lf 117110136283283) (lf 117110136283283)) (lf 14161584323) (lf 3416479) (lf 8043699249423435006004)) (node (node (lf 34636696838159) (lf 8560036935707285307424) (lf 34636696838159) (lf 34636696838159)) (lf 5839151123) (lf 3457393) (lf 117661971955796)) (node (lf 3959775243) (lf 1827033) (lf 963882479369502796) (lf 15235416090))) (node (node (node (lf 42334217805837) (lf 990883186882166796) (lf 42334217805837) (lf 42334217805837)) (lf 101716906541208) (lf 679987) (lf 117658348077086)) (node (node (lf 963857191877664902) (lf 990879889018322966) (lf 963857191877664902) (lf 963857191877664902)) (lf 1035937878814244998) (lf 3227927) (lf 13690830902)) (node (node (lf 1319057) (lf 120960239009824) (lf 1319057) (lf 1319057)) (lf 134704738771093) (lf 3359103) (lf 1015908)) (node (lf 103915728511141) (lf 811043) (lf 1089662) (lf 1022408385884373028)))) (node (node (node (node (lf 106501) (lf 114361826566204) (lf 106501) (lf 106501)) (lf 1071953480082866318) (lf 892971) (lf 117653515976732)) (node (node (lf 1187857) (lf 720654009865863182) (lf 1187857) (lf 1187857)) (lf 68723570810925) (lf 8389566517) (lf 117659287601196)) (node (node (lf 7969822190145161576596) (lf 122056796831770) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 14698504331) (lf 3424565) (lf 117660227125306)) (node (node (lf 1035920284480454790) (lf 8560118009296671146032) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12691760790363645214744) (lf 10604306462) (lf 1022408384407977998))) (node (node (node (lf 79791760605869320014184452) (lf 127558584238184) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12550824099) (lf 9224444023323630321834) (lf 14362001436)) (node (node (lf 1204243) (lf 6493974571253223391252) (lf 1204243) (lf 1204243)) (lf 69823216607263) (lf 1711436586065756268) (lf 119858445107246)) (node (node (lf 33537050976269) (lf 14899871770) (lf 33537050976269) (lf 33537050976269)) (lf 8707854107422429315212) (lf 3359067) (lf 13691240524)) (node (node (lf 15637749927) (lf 14899970256) (lf 15637749927) (lf 15637749927)) (lf 121510733455565) (lf 102263507337270) (lf 124804636295190))) (node (node (node (lf 1138699) (lf 990874390789013516) (lf 1138699) (lf 1138699)) (lf 9002839869819446395028) (lf 8523735119) (lf 95668115193886)) (node (node (lf 954862087049461892) (lf 999902481301864468) (lf 954862087049461892) (lf 954862087049461892)) (lf 55531042086981) (lf 3211529) (lf 119858847760436)) (node (node (lf 122606218043535) (lf 7969822190140798730272) (lf 122606218043535) (lf 122606218043535)) (lf 14295916691) (lf 3424627) (lf 14228095060)) (node (lf 11611234443) (lf 1810649) (lf 112159112527948) (lf 16846143514))) (node (node (node (lf 81000834017453136398098436) (lf 999902480764993548) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 94905178124558541550600218) (lf 2007251) (lf 10604019742)) (node (node (lf 3825410071) (lf 999895884366217238) (lf 3825410071) (lf 3825410071)) (lf 5973286981) (lf 3408159) (lf 14227767350)) (node (node (lf 8338730055520019054755) (lf 122060555943968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9003002018649834406036) (lf 3473791) (lf 1032316)) (node (lf 8707655931444491223180) (lf 57731139018789) (lf 10603446300) (lf 124809335046180))))))
set_option maxRecDepth 524288 in
private def p14310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x155e01e89e28aa70a6c4e74529827614a22a4c4b91399151e25a89128a6700e44fd44cd896a133213fc4b904fd10061f88400830f008c0c3418580460612170c02505c101f600f807c80f3007c03c407b803e01ea075c03101d503a601880e881cf00c40734091805e02420cac0330329035601080d48a6312e44e444798af211e2276c55309d9146e2a9851a8a3f158429945118a62144227ec54909f910a62ac84288a3b15642ab450d8ac6147a272c5470a3900162b38004889b159422644df8aca143223cc55d08f100fe272803e89bb137c01f44d589ba00fa002c4d5000909ee25c827a850712e4141427d897209f2140c4b90501131625984c4875b12dc1d643a9896e0ea21d5c4b707550ebe25b83ae83df00dc0f74a37807228da4fcc1b913f127de01e89f693eb117c50e49ef897627d2142c4bd050927560dc89ee833700ec0cd419f8076067a0d0c03b03410be601e82f885ef00f417b42f5807a0bd20c7c02b031d0ed625d83b4876712ec1d943b989760ee21d8c4bb07610ede25d83b68113009c0444087804e021a0bfc3fd02fd0b6e1fd82da81bf00a406f40dd8052037206dc02901b5026601b8098813b00dc04e40f3807203ca07ac03901e903e601c80f881ef00e407b409b806e026a04ac0370129025e01b80968117009c04540f1807203c2070c02901c110261fc8408880f0fe4203418d805606320c8c02b0321064e015819285d300b417442e7805a0b9a176c02d05d90bae01682ea850f12f414349c189662752269c4bb1381067601d819c889b134c00243658876079c0f2849706c70d8c1b2801c80df10ec21c806f144107be0368096830711340c181ee94830d641c04a3f825a04e4433496391ce04e4444494d929a232c1258962947b246447b81511141131e25984c690d712cc43549ff89361124260c4b30981143e2ac850e938f0c644e344c38966130a4e6c1d31399244e1a983aa90d71304265c9ff099514e62ac853890c714a44358133122514a6096813910c5131e26385288487090c24b4a3b834a203a2a5ca3b007d01fe01f8a3b00fd13862b084e1007d138e01f84e3030914f62a585630add13ce2b284f289ef14f427b4a3b89d2137a51bc11501e1157e2b1855f08f114ee2b0853a89df1594277453d8ac21412274c56709d1142e05d805c89c7142426f44bf807e138c29e441d8ac2142a1c2c9c7093a107425f437d86fa11fc1c242d985b20b4c1bd4a0d89720ac4266452f8a6214ba2bbc4b905622832265c5770a5212d4265847504f528be4f08568943f088c10e46c9943e12d43644a25890208fc1bd82e30039270e187805c93830c6c1ad83bf076d0a2625e8288851712f44e0828b138608fc1208a24941f138c01f49c1897a10f40f281e7138114962b085248a4f151c29346db88ae14fa26dc4db0991154622b84c888531544214456b897a28da2a0c49d0db5135e26b856a89b712dc2bb857b09b6135c2b48541141e10742624a17896e0c5c2278a16944712f40f182888a7f12dc517853f14452816240849506fd14fe29f84c909b611ac5024a398af214fa511c4b7075a0eac2108a22946f125411f8241003a0c741dc4a3583ba28ce25e828a899f12d42674a31897a079c14546c98d92133625584cc945f12cc2bb857b09b6135c2b48541075a0eac20e846f097d287e15e86c886bf0d741af801c851b12f4146439b897a287a1cac39b090e0e52516c461096a12ac15d84ca894f12d4253845d099506761fc83fd0339153626d854d0851151621485690af2153226cc4d90a8928ae2278a29896a289c25f89d78ad2136c29f857713ad289e18c845f096a11ac23784c913be0ea22b6c56d0a81289618f831d0039277e4ef8540944711cc2644a2187f60ff400e4a1f86c20f2c1dc4a1d8952132250dc5710a6f156429b4a19888e0c5403b83248aab27142aa4a178af6135c2a0857709b615a425f846f0751285622b8a13896a132a508c9ff0aed150e21485430ab21542507c4b7075211bc2614a0d846a09ea505c443141312cc25f4a07881a1b82264c4b5099128162b484be94070ea4192853f0af214d2500c53f13ff15e42b445138ab2144a4fec5130ab215fa4fdc09d0136004402880f293f300ec0cd846513c9138e2a984e293ef0b4c17b4263805606e40bd819084b30964240826293eb0d841d9416f814e05ba063c0c9018e125a142c239050927ce183834c93e3122424a839292eb25d4181897a93df05ec0c749ed837606e40fe49eb836609ba4f4c1d908aa0c6c21f49e7810a021c22a81fc810b009c04245098ace14224f2c1b9007605ec0cf452b8692017227fc52b0ada13fa263c4db0ad2131a0acc2b3011e0562268c4b509560af426849e386c212ec1dc831d05ed27862bc852893bf135c2bd441388260ee24eec4bd03ba0a9c14441f388a607ca4edc23904c1276625d831b076d275e25a845f0632132423983a893ab127c228829f0981273e25a8121139e136c2b484c308d611c4266827d13a715ec4e8c56d0a55273e25a85290aee09f423a84cc83e701dc0f949cd846609ea20bc30f082d272e25a853f0a82136c26b85690af612fc20d84c88a9f10a42bd856d0a9d272611a8280938f12dc1a883a8938b15e42bb49c3876e125414549c1876e104e1b3836900391046208805b0825) (q (ReplayFast.packedGroup 6 0x1dc22981f095e307040c74aef88a610a21a8c35115db0c641d74aeb88b211a24b0c92b12c204bc43d4ae9862e0eba033c067010d0b5616a82ec91ab256c46a812d12512aee1008adb04352ac61008adb14f52ab601c803702d10e764f88a3707392aa61e381e4940728741a98a030af5293e0ed8a4e954f078c14240f3818a03ca089c11301ee043c12e43b389561bfa1b4c3b3076a0da418f801c86cf0d9c18e83b08a570d2c2954a9f86c22ac2288c29f039e08944e081830a2215d2524ca4914252a065538a2f15012a7611982911551158624a85608a9f12d42a74a4b8886292a2aec3170ab91fde07e87f694e70314539484b88be2ab213dc23504f503ae08080ea822300e40884801815220023aec10110950cd6085875c865f02e419a431186220cba27fc1a509fd01e60978078941f019450742138162084a4fcc305153927b605689ec86e30c341b8417b82f627e24fbc30513ed275601589d484f70744158827a8a9f0fcc2a784a69497292c55d4a69847a2a7a4fec9fd14d1107e09483ac8837106c20f8a98831b07040c640eb8712030c075451b885610dc0fe45078a36141a573c0b301312b9605c8ae4953f08ec00e450b82f62a7a191c44f062e0c8a088c1110a15296e25e8a5a84430c54191421b844210dc10d421188b608420cac19506710bae1fd82ea8193045c06e80c9076d065622a80850675061e03080a100f5000e001818682f305e40ca4ae58662021a199c0b906650816059809683f707ec218820495c7014413b4ae1860e0bd227bc4f702e10b9e19b808685a70b4c18282e695bf018c03d4add8a4e13ea56dc065015a021a56cc35b07652a8601a8aa0800f001c007805c818f031c06e4aa382062a8a033c06700d210fa55ec30f05d506e60dc8abc81ab008406a4a3b82b62a6a507c0ad01090b5e16b82ec90970e24074480183d601f23fbc1af04ce09ba109c06b042602623d5c02505fe283a294c529109604c4429475b87121f3239dc0a30f5513c61fc875b05be103439d41858fee28ec40040018002061206aca0f09e2035203cc0a700c601e21b6c36d0eb52b5e08780c501b91b8e1fc86e295ab0fe420843338666021a3fbc1b103561fda271c17909c52b4e0538792940f0de419b82ec906b095441a49ed80ca026240bc9ed033d200e4018817034e203a401c1b50356200a3dcc7e9025a1f5a3aec0fd02061f1c56287b88eb70fe43ad840d0eb91b8e50386e2958b043c5624ad189de024241ac3fd10692b3e0088086959b00d401887c49597121424883f907f60bdc1cc4ac987f20ff40cf4589884e0eba1b8c3fb06e20baa2c3c5870b120172196c32d06160ba2325c3f90c921034325451793a209f2002c0050a2d2b1e3cb812f0fb500fe01f82269087098c10e4835838606423e5c83510860e243e544bf86320eb21cfc4bf073d2b1606280da95870ffc2f64ac1837a067a55fc0c5021e03d255ec17b031915ae22a820282d700e401b816a83cb079c0f2441386360ef41da41e583ca0a320f3c4950ad5079621e81e503ce104a55dc4ab14252ae61fc84b1150b0d645424ab79492132200bc0170335044e08980f68ad70ee418f856a956b0d841c94ab3949627d21cdc39b087a0a32558c3c50af12abe509842304f5101e2588406955b0bcc4fa857f0a720d0a555c56709b215cc2624aa983a209ea504c44309891b0e2218a0909361b0a2adc5110ab5062610282010312077c00e4aa7893e0a5426045558aaa13221b2c4bd06c92a9624e8a08819b033406584968683119410e433b868210bc19d423f847e07945194a79843229e2197c32f05d12a8e060812d01a90efe18d83be94f3115453c4aa185fa138219ac335069905f60be8190953f06e40cd4a9d85a60baa54dc065015a025a54cca13152f274c13d49c3805a270a54ac8311016100c42242f9860a0be227fc1790309056615981d302b213fc13f4a9388a21312548c11b01c1284650884c4951f28442614a8d822203da44fc151113d2a2e146824101f1278e24e89e289db13b42784a8983c60a32193c317064d2a1e22784c4950b128424b4a83857a133253fc2bf14fd2a0614a854894ff11842674a35854e28d253ec1d9040129ee0ec821e94f3076421f4a7786a20eaa1b2c23906ca0a1253ac0650039134622f84d094e7043c0784a7183ce0a22111c22314d129be0f189ca94db0a84535c49f098529a604784630421299e23c856894cb10f41004a63846a09f208ac11501ed29861ac837e85c70b8c1bd4a5f8472097252ec11101e1154e15b855294b708e424b4a5989b2160450a4a578892126c5044a5580d60272529c1dd139529460338084949f06240fe438586a20e122bcc31b0af1272e1528284875328442644385893a0e144e583a90af610842644a4d88160bbc2034a4b8af6135c5044a4994221302523c465080d29160be818c94871304517827c944b11245144a038ada0ea24e7c49d139d280608980f0807f139401f49fb8232036a4f3c0c701b5278e22884c0870b15b426b838489ab13cc26a43bf877e0d6c1d849cf889e28224e6ca0114112726059809a92270c5c1d44579877a0ec22b3c31907511596116822b00b9158e058809a85f30b4c17c45618482289203fc01f00fd157625b8a02870b12cc1c244138976104a2acc02713cd) (ReplayFast.packedGroup 6 0xfec18583308803126c2004305860a1052415c82d10552aee2428491007200f41cc40e9818603a253ac03714e92abe0628a20905b0f44416419d837608540ce4a2f806606ac26e47cd89be148413742d5886610ec249847d05aa096c517821c8f8b0fe41fe81bb033d04ae0958abb0c011f0e1fc83fd037e067a201c7c30f9a100c3e24a97879229ca53fc83f060620e217ec2fd05f62112196c3fb065929661fc83fd158110561fc83fb05ed07260e48414945f0ff4578441787f2072c20b47d18f9e1f440f587868fff20543ff81eb0f2d0cc619882e886eb0dd44ef4a258552063a127c233052a093a4ffc1bf0339277e18682ea93b3031403741f787fa07dc57849d38872124421683fb08fa0c2c186833d06fe0bb24c4c249049626221b2c64f0dce034c3b0410f85be043c1b24587853e0a8c2c34369862a212a1b3c36706d10e76244839c938f0eec56c433f887a10c419f497992f20af415d865e92f31acc15f866488c31184389458985422ada211ca7101290ebe0a388ac85070d4c1d78589050615ec2118a1290d70d4c576455b888a116c112855b15e51dde2548a128ebf2a744e9840885af0fc416b454587e211242a289fe8e8715a4262441587f21052389c86b0e2611c454b4713942611ac435470789562aba37bc50f0ae2131235dc2df0a16066c0de825a8abb08e42ae45fd94b20eb2140c4c1145e0a02048c033012114f602980948803112429e84008af30a9451944e3938e277c56744c7862e280a25ac2bf057617f2250ca0d0c4911fe4e3875488eb1acc15886b68883183c5168624876715fc53f435185360ac426342df86a2128416f845708820ecc25087070ebe2c3c5094463853604845248475148511061a884a105be1bfc15d82b108c61aea16fc4b505be1dc41a884570e0e2c3c25a8351099212ac38242df86a2115c383844109321c4c16f847f0a6a138c55b84ab0dee2a7c38144e38e0e1c4c29a847f0af20a6c15184e314a61a5c54f869e8af318fc54f86328a6b11042bc44e38e3e2a7c386447f8e26138c38342df86a21c4c38382df0e7a11fc3bb42df88ae110416f82210a6a27144bc84c88e27115c389857b09ae1c1c52b87528e27132425586fc8a8712a41c244b586a21c1c250871306a21c1c25a84490a8628a41a8849908961bf22a1c4b50e0e11241a88a290e2229bc52b86b90ad2271451686fc896b0d4425a870707e21d4c220845906321d0c39489cb039a150c4e3497989561c223a1c74309b2160450687088e8725e432647138ebe28943a144cf88ae133a108c2250421118e537871686a31c1c25087610efe118c34187130ee6193c0918a570ad228e41a887548e2711fc3898777877a2762389c4a10ec21c1c39f82df0efe11043bb89ce88c7118c3bf45798e262a92231c5790ee612843b0870714ae15c4231872b0ad228e43aa89790c9d118e383844909660fc42408a6f054a28cc36381cd08c61d522bcc4a10ec21c1c224849908fe0f1c2bc873f14160b7c3bbc5710a6e08843aa47078e0e2c4c39382350eee12643bc84ab05622c0c3244b1389021572203c4ab080d2c4615d8b0095d7126450549cd88862a92265c46103a60ad414d84cb0a9d1576152828680d301a41dc4473889e11cc23589cd1225114e22980770ab92ba61ad83bb0761138e58789f481230694271406180c20242571c1f703712b46120828c946328c404449e98022014406d406980d202222b3c3530acd14f629e8a568a2b0eec28a42d589260b522a7c49d0a9d0b8618082e0881312a4204442184521082263c4c714c5258e4b1897e8e270b7c2b88537044101ce22c80728c73271c31c4699888a2baa2c4c9d10ada1622233c45708cd15de2228698897312ec1fc846513d1112e1588b0081b312841bd837f05ca0362214c3f1089612e423081d3085114b609e832481b3036402e441f8632107a210c1d903f90ebe29785830a5a13641a98a1308420eba28ac3c715b111e60948ae88813117c5094407846a0ac420d84c10aee2c421fbc4b108ca10221a2c05315c50bbe1f289ba846f0fdc11b847880eb271c3894073862a28645758467064a06d4205807500e6101c11382ef0a2a2b441a24b11883629222bbc569084627842bb440788ca101a587c57b09ae295a586c0cb01f12c2e028822e96130fc45338a56960f00e401b8160867f00b4013833e84f70a5c13d4ab184522ac2526c31508ce29341a14b058ad227142a84b0385362bf42a74b0188ae292a2c4c58905052bbe06f83cb84820a1a1cdc4b903a20c5457741e78796079c1cd45478a8e277c50e4aff88ae287254cc2b508c2074c54c44638632118a21bc43704012bf62b48afb938a27845574acf88be13222a7c29b09850b5e220842885ab11f44ea825a84c30b5416b83b8821f00ac014826081e7043c079445d88ba153a0acc12102b1218609f886087e71274259834f07e504ae09581210c8d0b861ff82e0937f04cc437446388c610a24bcc12906a112b625683e507c225e2256c9bf07da25fa1f9c3f30959090e09487730242104c1e386828037014456740198032006c1214af9878e104a13fc3af084e09fa57bc01101b9156e2ad8468957704a433e4ab183b22aec558817b03f912b6256855e83c307840cc817e95eb00ac01381fa8c8b0484095864495e7))) (q (q (ReplayFast.packedGroup 6 0xf408583fb00f600d4176836b00be1f5a01ac82b005e0cb4003810b066e00d43c9407b800e00ec415802f065a29fc1828061021609b41fd87b706f2281c17687d700f61e4c19084dd09d201fe0978ade80f70084011801f07421e12030ca590389017e0968060808b027c39d8ad300ca0b9a01ec82b005e0cb441f403b905600bc196883f105600bc1968045007a00ec003811d14fe017c017882b06f20dac196800702da1edc3c9833715b61ee43eb873b00c3030406a405f87f217b420685f0808b20ac017803b065a0fec17683370f2500f621d842d07f20ff40d1803d036a06dc0d881ab10221fe4402818f03ee205a01ec1a307f20ff440e81a9033e203a01dc007105600bc196883f00761edc08e8a7f103206dc01ac007027220ac017832d014e0fe43eb80bb0182018c00f83fb006a2a8406a84eb06d6033c03d403b800e029c00f811d105600bc19683fb06f20bb44fc83210fae018c097807b09d60cf4550882e805f001c17e8ac715aa20ec17e83f907fa00bc02980bd033e0112017c0070076042c1fd882b10760c2c174832105fa0fe41fe803d05aa01fc0cf81a30f2e20540178acb05f20924566816e805f001c17e883b07f620ac18582e9007611f403f879707f2279405f83fd033e068c02b81a1007a0b54085832109220bac1bf802d018a0c34078805f012601ec017806080ff00f417e80458f2e200c00382fd05aa00ec08583fb105620ec18582e90642124423e82eb06fe00b41fc83fd003e067456582f90492071426e807f09d207a403d818700be018c0228a2101ae064c3e84045806e1eba01ec03b05fa0fe43e28185007200f455d85950b26164420180450712103c0de8790830b1f14415883b06160bac1fd82e905fa00b40c28797037b1f14003803b02160fec415883b06160ba4190849108fa0bac1bf83f9003e029c0ce8acb05f209240e284dd09d201ec03187da833b001c053801f021620ac016830d00be01ec2748849101a0c0c517406180c2152a0c2c49107fa068c0c280d9032105be00f807f09c207a40f584eb13aa2b7c3e7402f87f200d401789f70f51018641583f913ee092201dc3fb105620ec18582e90642124423e82eb06fe0bf40038795014e06f427384ef00760724409816f0f5a029c3e1880b041601840a1814b033905be41d882b061600ec248847d05d60dfc1fd82e906420bf43ca8007014e06f42748503006e02cc3ec81ed02de03ec08e81cb138505be0b7800683db050c0a2819d94e61f1a01dc49108fa20ac41d830b05d60dfc1fd82e906420bf43ca8007014e06f42748305003e211401d8249152a202c0ce8a2e837b01ec03187d8833b1e5421d842d07f20cd408e8253106a080c41187fd03da181a01dc83b05fa1e541828249108a20c401a8007014e007c1fd882b06160ba4190849108fa0bac1bf802d00760f543d680b3033a1f644098063036a01ec10f84eb158a06f406c43d5814e007c1fc83fd030e13ac0cf81bd834606f408e8aa0860b0c1441543a18f1620d43c7433d836e06c440c88350ff50c3e3ed8131104d0c3601c8aae85fb20ac198883a85cb141c11342d58156029c3c6421f843e1374274807b0f2d092617e8831060620da10fc10b01fa1f1a0e2c0350066201a050c0a1106504760858109103502fe011801f0f150116422875b106d001e4158045000e02fc1f582c905ca02bc08e83ed059e0b3421c843b085a2a6c04d8097067a080416a801101b601ba08ec2c9090a10e424883f9076e056c0ae839705f21f2c249843b146618fc3b1871f02521f6a05fc3e50089001e05f8045000e20ac08e879b0f62124c23e82c9059a1e9412e87a304921b8a08ec7af0f620fec50387810f3a192c09b82c90f4902fe4158007017e0c3c0e487a1082e1e8c205843308761e9c10f89ff0f3e082413286b508021ac205fc82b061e07241fd82e9008a00b42198439087610b401b80af061a07141d08371023a0cf44e180bf00ca06fc10e8094874320ac022830d038a0fec55e849108fa0f941bf41c5815e00dc18781c907f60ba455e8439087610b408b837913860cf450781c5059207f2186c3ed008b011441540cf86420bb205fc3fd07f600dc032801d0922124c0ad80ce800f20ac00380bf07da0fe4208864b107d02fe1fc89f7005a0fec3f387e90fe20c2c196833105d60ba43c4836b0642061c275853b017e0dd43f582fb061a1f041c4810107410c36046803913b102fe248847d07aa0dfa05dc9f7105d028642083890f9101be24883fb08fa0bb4174830d06fd001e4158007008b1fb419687e8800f20ac20a8007065a0f4c41e4007811a00b41fc89f7000e011c187830d13a601bc05f80c500b60b3c564880301761f6a003c439085a0fec174833d07d20bac1b583f913ee1244017808d005a11f41bf8007008a068c03780bf018a02ec3ec87870faa1efc17d801f014204460808389073d02ee01788330f2e21043e4801f01420bec0a8810109aa1d72003c49105d610b421c83fb05d20cf405d82e507f227dc1db802d0222001c02e8acb0fb620cc42087c9071215e42f381290b9d0b96016849107f6016402b804300a2047417582e505d1105620a882a85cb0364003c49108fa0b941bf8117000e036a2bcc43b092615e220ac33107f61f5c1648821026a1edc503883a8663) (ReplayFast.packedGroup 6 0x225c0ab88e8835b05140a68936834f06d40d681b3034e261a0dbc1a7036d098e1fe8496834f098c0d341b7835e06dc4c1406f820e01ba058c03701610c064d48301134d0d8e0a38363029e053444642598382071c12c425f806e02b402e4111806204420d5c0c304bd069e1be81ab036a069c4cb41ab86fa263c0d5899e86fb06a40db81b313250dee10a819b8376066a000c1af04ce1fdc290852309e6142400080e686ef2b74137437594e200720dec24103790dce03d813d0a510dc64bc84ce86df01dc1934367826a04dc426407b90c601ea1b1c8ed122a052c44c4147828e05540a48153111d051e04f8147028a224205ec35f017a051444a435f923602f4451433d84720cf4316411f81da047a19fc0f502c10cf631282b10c9d0cee1548ab0855f0abc3144337847218b2025c1d100950cd64f089c5046a0ac438341cb863211640e54107820e042c08688c0817b051c05e433380ae2c2a198c4af0c51072609481c8865b115c16a430d92d623840968934860b0ab4314430381c628f40a2814b11350bf6095866a85f324b445e824b123d05ce11982350d95047e0b9811e816302c402e42f59112250c09988e685db04fc09e88ca85d70aec30742e990fe237c09c896885cb191c31582b10c4108be02a805b045d0b8632a86910246181216ac1290a8d0a2e478814b113908c637982310da9002e149800a84fb125c1bd82dd000d08ee0e7855a833f067c11d819a81d700c407582fb09a9043e152810e83e707040cf402588ee09f2011c44f05461bdc0f94021803e008c0128021119e213c19b88cc85070c2c1a6425f82a603fc13381dd15ba27aa004c00906cd036600480d883cb00240f241e78012079a12ec0091551096e004852a849f0024534418980120622124c00906c508860048564843f00242b0420380120a2a0fbc00906bd0076004801c80bb002402e41ed88ea0aec15a86f083bb03fc07340038362000a087c239021d072e2598544839312a414141c5878a271a0dec495073902460118090830f126c0c341a5893e093a0bcc1a502f1068e16f8a5e83430b7c52d419f85be096a0cec2df04b9064e16f84a2830f12cc584411385be044a0c2c4f1000d060e222822082f7095c571416f828e224a01dc2df04bd00d608d803500750476572833306f9035625e82391571034e24e8758818b127c2a040bf88b2147429c8a4c80930c5422c8342805b08a453d821b02f6146a015c2ad150100a61258946801317dc00485f2804f0b7c4ed400b84662a62004c0090052035400580270b5e112c2d64027818a002600480270016034c05f802d0b560a7c015402d8012009c06980bf005a002401380d3009202fe014844308ae002c2d085a50b4e168c25582bb093a02fc524402d805200b44f18569138a28b42db85110b8d00b62dd85110bc500ae014800b005616cc2d385bb093e00b2015c00b093a130c2b489c5005616d4016c4c30ad227142b8850f145a073c11285b70306171a015c00b030e1682013c02700560774153856a801300a40168185023a0aec2e285c1001227742d24009939e15c428780d30b6e0a7c004411d8b9200a458080d5893a1792016c029001603142d885b30b5e273c2b489c50059031601480c50b9a16fc24e8b10818b110c15a804d053600a42c78457093a292c2c5405f893a2c02026c2b5009900b650685ac805300a4013802d00be0df406281930bb9017e02f811d02de064c2218457078216342ec85d70a7e12a426d81290542172c06985b880bf064c02f83c106e603542ed405f85be12640c980270056017c0ce84c3051e17742de833f138215ac2d4419d8ad227140ce419383262bac22b811d033e131c2f5419f82de17a20c9c569138a064c2f583bb00be06762f489f50bc1064e0c98569138a002c51685b4832728ac2e14187945a16920c2c00b0b6901360e9846080970a643894009801616b40e7804d0012066c01480270b16012c03b8af304122142069c02900560b7c15289da809f115c15e8a4a8097162c06985b68093012c024804d009e161a05fc2a10b0901862218ab6801717cc00585f70bca12740c285a900c202fc14785d3098615a44e28a0d0b9106162f984510b9206141518598830b17dc25585f30016179424e8ab708be17820b7c029005a0d641d18380823b00a4016835b07760e0a067c35b07760f1c1d840c786b60eec1db400b818e17dc00583bb0bd6033c2f940bb88ae131a005c05f0bd202ec06385f70016013402784190bc20bd418a884b148e17ba063c029004e00b406385dc81ab00a4016837d077617642ef844914521752067ca2b0bc1031e1e0837d018b0f9c19d40c186a62aaa05fc2a700c102f60a888f8817700a4016847b090e0e0a04fc915113e23d2049c94912f60ffc4b7407f919226fc48c407b90a6230c09788b680df042446b406184522bd202fc029005a0e8c1be400387fe000c1704045816627ca01ec2e502e100ee54882df018d00d61b78377092d00be01383fd07f629d2003c03b105600bc1b8837500de0c844ef836b000e00d43cb80a70fb62a8c276807e807720ac198802f06e220ea01ac82b005e0dd41b887ba805f2b5401a803d035620ac017832d1012296401d4035905600bc1968839105600bc1968007008a001c01d882b005e0cb453f830500c2)) (q (ReplayFast.packedGroup 6 0x29b436b41c98dba0a7435041878eca1a74151818683331dd43a88739092a1a920b9c17304d612a422b8ab7093e1b7a0c3c7650e921a7424a8730824b1dbc09287750e9e0da439b4125830e04943a841878e9a0da439a41738d461b0411d873682d315ec26b877114da1b7a093c7690ed61d2c515873280c3111c11281cf03e10126255870280570a4c14b868a801700ac024877f0092002c395829b0eaa0184092c44301821dca030c77d0a2a01842b7876107e608d438540618a9e1d82024c0610e520184024875313ea15ec2b684930ee1012600580610ea61dec17983c713ea15fc29c804908261cf203cc49b0ed9018603c817500c101e614d81e104fe1bf2005c00b005704943b58769088600ac38e8a290e1d00ae14d8079051600ac380407985361be43a482b1095604a403c41258ed61da438f829b0a2a1d5c24e84070e0500ae15884ab005501e62218457142a29242bd84710a2d00ae11a829b0055008e2bd84d70d85002e011800b00f21dfc3948175046a0ac43a981c908121dc42bd83c713a225b413d86a9055226dc09e813b1106238c4dd8abf077a2b6c0b4407980f21cac03c829b046a12bc3aa844301821dcc28a8761069e061c3bc40cf94321aaa03cc4af02ea093c030c711088627d42bf857b0a6e15b426b85670e420184552871680c30f1c22183bb019e0efc189870d141214b44bf402b866a0662005c02302ea00ac3bf8729095e08d415887530dca07243af840905261dc4354857f0af6002c1e384b90a6e27444b6873d14c604bc18a8445064900ae01182d50e56008c16a817302ea0a6c25984af0bea17e43aa86e70886127c0158a6d01821b1c2b8856f0ad21dcc29b851d06aa27841e380610ec20d941a78341046e10942988127024a090c0b28167089a1cfc55f8adb09ce28643d980790f0501861e384650bf60eec06783bf001210f4030873e85ab09fc16a89f50af6135c53686d085ab1c4413fc4af049f08d414d83350562066620d874280171b9400586c48047008c38440618332287c34c402380c2008c385824f0dd627d42bd84d7139a1bb2127c29b0952110c22b8ab7093a1bfa011c70b0de20a6c2218457009a0b5401181e188c227d2011c6fb02ea0f1c57483bb077e2ab4217831f063a002435786f50676093c347802303c10186196870b018a01841fa827f08862aca1fac0c50e222a3c4fa4061853612a406286fd08be0182196c70b0de2145419687048757127424d871484ff0a8414d86cc804b009413f4281898215a451c8129075a0eac213847705010d561fa83550abd125650c85370ae22822171c35d05c505ae0b581e4817f111405f4493825221aa13ec48504f9123e19a8568868312cc24e834f14ce153a011c1d10302008a176c4af046a157a0d8c977036224f20cbc19706810ba617482ed10e204ec42c420d841a083c4c844618886284218dc28d0555019e25d842f086a0c6c033414588c205144b6427d88fa124c248827c8847288c211447b88f60ebc0a9889489070764421447b82aa0eba0a7c14f02aa2462230c14508c10ebe456893702a2242a0d6c1ad02920eba0d6c937029e22720a2c145035a23c20a2c149028a242a23ac26703b9118e19982d088c3246c0a988f8852318bc30b82910c15112e15e82b70c31112657f863e8617183c25a830a886f12a4219c4ab0c3d0c2e30082b90c510c1e185830705b510c6151868688570a64304440f85320a7c30941db83b60072125c8e31362092c4c6435f8fde04bc3cc41398272232c4388133123504e609c88bd025e216209cc139025a21a20cac19506be05340a2893486bf23bc0a4890881530d7c4ad80a910dd0d7e05580a710f10a2e51389d7098508c622186da829725fc488814b116502f605e828b06bd040e20787f2806b120401a406f820601ba0b9c173046101ce222807288330adc231440f905205243ef43678f7a103c3f742ad84ce099447d41bf890a120c1b38084806b123c2498034813310642088053037e0d0404c41ed83da10ac39582ad0e1510ae0f686c6882f2b140b2421d885610c410e44158156249a207c12d0fb906de20781b7119204c445d41b7881e04ec0db440f91ba259c0968930881b250c473812d12fd102e4448943025e25fa123c8dd11b2091c46744038aaa11a2200c3cb0aba036a1ffc9dd14a20a221f4c3ff12fd0e0e1c188b907d2245a1c1c38307d204bc42a4383870623121b3c45503ea10fa181c133026a21f20d8c12f110901fe1b3807e82df06c4181816f14790ffe4a1814512210fae4bb88e5027222121c0c9a10702256a1eac23914610ede1db83d510fa04bc49843d582620f521f4c12d0272219219cc42d08720ce21bac23f07960dd21c0c13d10f10dce0d589a0836f04d448c41b1860623ba0d3c1b7034e26040d8899e86cf28fc45d812f10ad01ee1b9807b06ce218445a4035806a09441c043d5827a219a1dbc96710de04dc48c43b18c9a18b414a8614832b23dc4b581531231021e0ca80868743236c096892e873b10bc5324389885610da1bec97706fa24f21c1c13310d90e0608d89e686fb04b4472436394ae1b82131c263118900a645f802912b109ae22184470aed098e4ae824b129105f60c8817d04c506de0d381b6828f099c1358994813f0d8c04f401987f6006204fc09f028e) (ReplayFast.packedGroup 6 0xfc1e3816b018a0d841cb864d094a017a062c16b086e193402fc17f0ad2271450a80498c5a0ac4312403f80362b5c013845707860f440248361007e0e5c25285ff00be284c2bd84d702fe193202fc44b14de0c2a024c3c30bfe19340bf856903ca271422581a6804f006c56b83d102ca009c00d83d115ae064a013c01b07a2009c56b8164804f006c1e88ad70786009c01f81450d0219d4332804900be29bc0be402780360f4456b81450d02009c1e140498cea19944bc805e804f051c0f280690ad22714010c17d1429006e00d864f00360084326817f0ad22714013802d894218b2010c01b0c9e0f0c00d864d018a189458082b1009e18b412e85fe80370f0c1e8801b00420974001877f005a0ba414782a9030e2822016c4430e7e01c43aa8315064a14dc2b880688043006c1e880490d05006e1e8801b005a000c01083c280d304b4504402186c201a41548020805b00b4024c185070500b600d802d07860d841c1806907722b6c114843514f500b608e80270d02027422b83a90359006e005801b031e1a0433b8049005a19641518a930ad227144fa8672805b0aa40168a9b070501260248457037e13220c7c11d03c2009e1528239004e06740e18a35047e063a0f0c049037e25e450a41bf8af6135c34081ad818a282a034c0690705069e22b8a150eee10ca0c9c1450d05061e2b88537019f1cfc0678754830b2b6c09a417f9416127431d417d8cce0ac433241738d8e0acc3954169856e0afc35b4147895219da00dc01b027104d609a81ad123605544514135835a25b208ec6670d0219d4265865e8227294c1ea41119426129c255862281f30abc318401b95b602f407b801b01f1000607e800081d72c3408940a1942e11cc2a84073840e01ca000c14d0001021e08080ea80b70bec088404b88a2012a003c169000e0fb441d4007800e05a41eb8846800f001c1ec8169108d001e0b9816907f21044424848b04fa001c16e8339030a05f405083fb0c960bdc08e805500b2016c1638087026a051a0bec48b02d209f456b40a182d21214248839901421d9a0b9c3f90822122c0b4827d000e2104424836d0f75047608e816987c205a20adc15b14e505a61e8883c828f10ec21681ff0ffe1a9a09ac4850922122c1fe847d144a05f2098ca97157d021e00382dd0872122c13e8af7010d04b614d83ab1415047618787ec820f0954168410582be29ca077c12f10ed038600880f8816f07dc1bf40ad853a198a01ac489006902ae055826704ca216c475812f11e502ae055826910ea25440978922815723d442e812f11d9027633284ab0d05026e15082a30ca5026602c805b04ed024e04e89e90135024624181b8807f2b1454880e100b200fa037c98b134607ac4404067828e0ab44804065935a24ac09b887a807b02ac01e403f86c20e541cb84b10aad00a621c8066800705d4001401990fa061c49840038006002c1e48019082e06da00cc00b0792105c001800b079201fc01483e7058e0b0c08f8165160e059c0778a0f00ca2b6c4ee81f503f22b941a4825b06522b9c0cb813507220e3c17b803f06ce006201fc07f00ca04740c9403392d604bc440402f910e04bc4be402980160f2400183ef07462a44206400387c20f940e48003020a00a416380b707fd00a601482c3068a0ffa014c2d1054e05ca001c3e5039205a408280030452083a001c00b03e20414076816907ca0724083800303f20b42010c13103c1000e00581c907ca05a40f8803901de03b40828107158a0f7c005814302ce0b44056806515b600bc0fa82e706560084107813500060c2404c4003834e000c01480ab082a04b446940298126098c3704003840e01bc0f48003007a05c4180850509c200cc0148a79124204b446840298fa604b43da4003840e0c8403781e912ea05fc53c8003129e251c01480908007089c01f85190066107428f894512ae000c4a9417f8fc61fd43f087e5158600fa09ac1f5005e01944f881bf02fe04d20dfcadb00ca02b410c8a79037e12341c9420f93da059a083c2c3068a09dc0b381c300ca15640ec89ec820b07c41f281c9041d01be03781070209083e562813882d30f940e4816902e7283c0b3416987ca0aac0f88ac503920ba2015c02b02e605a20f8c1c907ca0592082c95f020a042446341e1874225920e4c3c9001504d600e824905b504c609a8131027622e209ac917026a23120ccc999136a083c45441339266237c099887e830f04cc46e417385420a4c3944169853610c2015c12700561b4a093c29d05260a8434a4125858e268a060c12d111502fe4ad8929025e21e2024c4a90091022e1e3816a81132a4c54386968017002c2ae800b01122be44ee808b017e0304092831908b2049c50181c8824f1ba414e86ac824b1b6414e869a81830a8c15084430d1a28a434440bf81122be404580bf0ed21d2c145876a817f02fc3bf8aff0af615b42b38752817f110c50480c10ad2271457f875481171d8c3b9874d02d227d2044c00b0aba002c4ee81750112022c511807b08020464231408b82ea2774583825d0116049c0c3408b851e05d4583825d017e022c1a9826b0eaa030435684530e81022e254835308ae287426d857b0ada244c2b3872e811302240458a0f0022014419f40bf824a06640b98a8908ca12243a689f50afe15ec05f84d70e6e)))) (q (q (ReplayFast.packedGroup 6 0x86010881f02262092010c81f07ba2092002c637000a19343278a2b0c85001632681830c9e18dc22c8445000a050424f83bb038a035455b828f00720ec2002c05f0c12294c327805f0c6e18b40e2859b0b2e12cc18a8459088a035431f84c902fe15fc2be85390a3a0d0c1a380210c4a0bc405281b50c920fc424d82d708520bb40eb81d5044e0d5c002405f86b6193c25d863708b2062416f818700be129422c8445099205fc2bf857b044a135c3078a6f0c5a0a641cd846d098506263278637028227042b489c513ea071431f4187867a012c19b41838c6e18ec29a864882c700fc2a8410f821e27ba089c3e30035022e25b83190225008e0118afe80bb020402e402d8c9e00b40b1864d0306022c039c0730c85060e2ff81630c9a12740278624805b193c01681630c66193401f8a9f070a190a016c64d0c9e058c4e78569138a00b20b1c3a30c75055e1e8810f87c20f941ef8088801b00340874089801a0222062c00d0189033600680cc8037003400d4151801a0dd205bc00d016d0026006800881b3003406c414b801a079a05ec00d04b501760068188808f00341104041801a087a01cc00d040500de00681f6803b003400e400f80ba0036006859d0016003a006c00d0b3e05d401b83c90072058a007c59f001b003c00680370072060a007c3db001b011c020800d069a00e401b890f1162054449f400d807200dc0a5800d001e010e478889d02ae0eba007c59d024604842e8400d808216740218039006e02f4007800d0aba27741f280db010a0bd20a5c3bd029606160b684ac829700e401b814a83070f440b7417f88ae100a096c88110f2082443b408f88be023c09641418dce05042b483630dc9050630a8003138a1b24330413d94e6027a09dc91b126604ec09e88bd10d229cc54d80bc822b05041c6811482fb08f40ce416b83f60e24241414792860f6449e40a1805602820a0c075146d04760dd811c818b0f4c062412d868e14e41d94129857a27f4268408980360fba012c08900490476285819e822711642a640d5886e0cc432040d380462a0a066c1df03b502860508290804f04ac31880270e4903161e7801a815b02b430883050c6102b61758619056a183200dc3e10035026e09181290cd1001e00381a080f7001c5424075800e0332034c007087d017e00384968043110c233401b8036008402f83bd0c85017e010864d0042006c1e0805f00e601a402f4073807e0e12034c49d141615a451c863880bf18f42218a290c69008600d83bd00be00843b8405f80be0084039801b078201a403d857b0ada01d420f875280f71d4c03d870880d3008404d868080bf01cc091802100360f0402f806880eb01d438c407b89562b3a034c4bf14ee1d12010c07300360ef40108069015a026c33c406980360f04039802100f601a42218a29025a283437e407b80f6026e2ae800280d315ec26b806880f7110c5148672804301cc00d83bd078200840698021141615a44e28a830e0901ce3bf801b077a1dcc00d83c100f601cc001868280e701cc50585691472157423f844300e61c6c14d828080f70f040398a0b0ad228e40918a7700e6282c2b48a39097e1d1a039c49d0ec1008609182308037006c03982d30786008403d809b078a2ad4252864d160a05fa04dc0210c9a0084039807b02fe15a44e2844880f70084327407387760084062864c807f12ac312402180360f4406a814100360eec01f802100e60b7403d809b015b0474382409b888628a404d829b141215a419a86fc8137110c096408985360a8c349407b8e561cfc221829b098a15c429b81830ea9008634080210536199a010c2dd013615c42b48537138a01ec04e8020807f006c1dd8141007e022452980028113294c04486810542198204dca870cdd0226340809d05ba28242b885690a6e27142a8807b8ce20c8c33e4077854e288a01fc01b0776050416e8077000600fc03d80ad0cb501ee001809a807f000c01f86810006110c33c80890ae214dc001828b0cae0dbc336407780360de403d403f8ce21a1433e803f0cba113c03b8a1b064d01ee152811300f5050600d83d1028204d456d813882830de406ac2610785033e09186450e4502862078605052a180a01fca870e7d009639482970d51006e012864d004a00fc00d80738776002c00187710e7a1dfc3848317088a12ac039872902520ac42fe407381aa29bc4e5877b0d8a07340394025804a006c1dd864301420096012801b007e0eec005800308861cd43b987050e9a0c54067811d8e42047414d848e819f29bc4e580d50d7e07343b7807385761172012c01b007e002c22180250e7e28a4396402580060b7c52080d10886050c2ae811d0ae215a42b985370a72147451c89e109fa04b414d812908f200940a0846f03da01c40398a2906a21bf2039c0cf0eaa0aa419d822903f601cc4f2821c825b1cac5148710823b282452b829b0e4d00fe00d803f0c9a0eec062c643014318cc050864e807f006c1dd803f0ee21a04091877f0e7a0c5c1d6805f89b216045418708807f006c1dd803f0cf2006c01f83bb00be1dca03cc29b08320adc504846b08e22bf202fc70500f2013a01fc03f0cde1a0c5158672807f048c1188123007e126c3bc403f941615a451c84bf0ea9009e09182fc8037006c013864e8037009c00d8ad70786) (q (ReplayFast.packedGroup 6 0x8e411f86bb13420664117833300c602c2011c00303d2157401240098392020403d804f0012008c02d877f0e160a8c15c80e51206055c1ed8131036d016e03d80090046073c02781e906e225e42bf850f0a26084402d82cf066603dc046809e80b70894004807b02ae0f6c1c0807100c20a8c14e870902820394075806c809f0724040807b00120b1c0118225009d008e36380230d89013e062808107b6027407988d48017269416389b6801318fc00586770ed2110c004876b011e126c3b340098ed20a8415181410d3e00240ba867702da18fc3b4874b0ed6013c35e8a6f0aa61c7a027c6770c7e1da403780a28013002403b874a8013055c31f800b00121d8c31f82a90cee0f3402d400981520aa40538455149e002433b8769006e1d5c24e876b009e1c0a03bc7690e66113c31f800b0ed6115c33b807900fa1c7c03b86bc81530f5c20940a78c7e1dac3b4844304521af422d800b0cee01e4051ca530e3d02764ad88fd029a268a04dc0930519025e000809100fd024e0f18a548123050c539816e80130f1c004405980b2091a023c3a7074a011a047c4c10ad2271457f8a830e05021e0ab8942810302041ec83db018a25da040c3c9018a02041ec83db07ae0e1c0008147137a22bc1be810b014629cc48684f701d10206062800107b603141e4816f010629cc0404083914205bc44d8a73018102060a7830c80fb0c54047407b8d0201ec24d867e80f701ec341866500fa29bc4bc8b0080fb02742ff84430d06115c2c4814080f717fc34186670536101c332406f85360562036c8ff018a23f2032c3c5021d00f6032803c808711ec02140698c6e193c31d803f09c6190a033c27504e6003a032c20d114a08244534063838e07ca02fc44b01f1016e091813a80b326244c2824d135901162698642806f0b7c171845505be293c01b81df019a035c05b403788aa293c0fe820103160204041803701b100f64ce89a5041622b201ac06700dd00ce15f82b90e1500c6143824114b900be0b48172805729cc0be8a5c803f10ac3264005800a18ca00bc9071266054c4db400180022a6c0008a0f002e0aa400140178002005c00f89bb0002005c00f802b1285007e0ae801e8057000400b80030056091400f815d12220b3c16680d4803f000c5078adb08aa007a015ca0f15b6115451d801f836e27b411481070841005e54d80008027033c04d4001802e004c48c80190002000c1db82531256042412b891d035e219c05382450286007c13785250a0a05c200fc013076e000400180170032094c495893504ce23bc0828942802700040ae802a8003005c00083ed1279000600b801914e623bc4338919076e004c122825704a62474495801f005e02fc0f58001126900be10a8562803f005c00c83b70026094c4958257123a091453988ef124a09a40d7891901fa24f44e482070f9a05e2009c01710ce246405383b70032007c0178015002201b403589fb01b6037c495805902360dac4a08033002629cc47780fd012624f401887dd00b624ec57082f7070e0fdc202839f00d20bfc18889388027006400b83b7005e00444fd892b0066004c433891914e623bc07e837b017e024c1038219032a024448e81eb007900ce0d481af0366249448e817b125100be00b8205127900ae4a1801780be0b2400c801714e6057c205401780be0b240ca813f018600cc00b802f02020b0c4b0804508ea21bc279850102e20b1c05440178056017c164801905862584032802b00be0b2400c813f00660b1c05480bf006a046c061819512c211d40d584fb048a139400180db002e081c10b822703d20c6a00bc0110a7a005a022c05f058e00ac02f82c9003204fc018896101fe030c0ca803308ea13e427a84e900ca018c09781b100f605fc00f8267017e02a44008087064201144b9407b8166095c0bd81b9015207a43d5807d12e20c841414065835e06cc0bf817b017d017e00c83b7015e045c02f815b00f6000c06d80d100220f6c167809500ca05ac09389b880f7091402f802b00ca085408e405f859a0eda015c05f059a0064015805f02b6025c12282cf00cb0194064807b026e0dcc4da406f80de266a04bc2c900bd01be033890904d226ba02fc02b00320edc077825312c2017c132803280bf01bc077801900560edc12b817f04a625840d7825106be091404b813f15ae02ac02f802f021a09bc290852309be14240bc84ff058e02fc0f5812c81572afc00c409781c607240b2406f803200ac1db825312c2095c0bf81af048a29cc0ca813f0156044c037402b80322b1401580ef032a04fc061809701f604644b080ab0352077427d852704e2258204bc0190056036c04b80b30361025e0088003012d00ae00c8003015e045c06880db07b60b241678011012a087453e802b137101be00c8881025e25ac0ad8909026e26d412989af01fe095c4c581af048a030c06880c7058a0aa4137806f0a420b84279812101cd03be077895482ff252c0978872827f217c09788f68193032442f41138186099c07f837708e903564d581ab1365032609b8904818f02bc0f780c70191026e04d867a81a302bc08b855d01b600441208a89012902960918121057a1bba00cc07f014a0b2400c8303026e215a052c8bb10ce0344038813f00320b2403f407b90be21e44338881035621ea02fc38d00f5) (ReplayFast.packedGroup 5 0x4c007800300f600a401c81388053004c007800300f6031404b401387b6004c1648933001e000c03d89b7002e055456288ab153604ca009c03502ee0b3c050828f07b6004c0228029008101161ce80408027003c001808700f60484091801305421b3a020c157076900d601a828f001e010406283b6808300d4147800f000601ec54d80c5012206da01ac00300f6008c001807b006a00e65628144806b04e40074033826a01ea011ca9b02690086164891a801f00cc31681410466000c03d83b100be193424f844314d6290c2b4812b007e2bea001c00300160f24001800b004205d40a0828f0556008c30781d90452193431b800514d611642b489c5005a02241a4834b02ca03b400781970c9e012408840238c5a081c05685490a5e15d42c18a6b0ca213343134021806a008c01080030282002c00f817500ca193453584430ad20b4404c80410c1200e431b4041801605d4016864d14d615bc2868089003e18b40ba864d05a209b40d2818103f60cbc0ba864d003e18b4168826d034a06040b381fb084227b201cc9e10c5a074454e808b05c900d600183c9001500ce032800a80630b24018402380060ec200fc023002a00cc002862d0c120744022864d003e18dc0e58648806700cc511860e8067081c00a80098012182200ac023008e055c114860f045a08ac00a800b0c5a02b4326835908862a040a080d900090056011804702ae08a4165823f02a200cc51a8a53033600541ae8481091228140208ac505b20e6401a86290c3e188405d861a8067052c01940238596008a019c3cb059e00ca011c157004500ce4ee82890426078c0b0833301e9008e011800b079600e4019804f001608fc07a819b006a016a019c023001600cc0d18141047e08a40c68058809f008c0058033009d016e30e861f0c4e18842a18628809f015c00581a3028208fc0c8805880670f2c57780dd154e294c1994023859e00cc56b8022806700b41e482cf0112047c01980bd000900ce0e0825900b20502012c157004a0a3c54d83b6804b0f94000401182ea02bc52e80110129008e1e48164801718fc005864e803b1154527805d0039002e3268049095228542bd84d714ae1922004c00900160894307400b8012002c2bf851d0c9e111c22b8468801711043274009804601ec0278033044a0094011807b009e00cc112800900b6002c0e7822505461c24094875280b7008c03d804f00661dfc15181571369013e011807b0d8e1b1406986b28047008c112805a8047013c011805b8d8e1b1435986c3095615a44e28acf0d71013e00182a503da00960ab8124804707a40118157004a07b44da40258006))) (q (q (ReplayFast.packedGroup 4 0x27743044007800e005c539801100322a6c00d4019800e006403d802102aa0bba010c00707ca22ca008c0170032001c03d815713760554459801100f5005e03d80210046005a010c00700f6010c0578019051e108c012862d04f20bba00dc3e505e90046008805e8033001c03d801b0086006406881570042017c4dd40218086055c000401980f6006c0218a9b000e05dc0b689370042108c0ab801900bd006e003801b0062000a00dc007003629cc2ae82df00520b3c03d8a8d14ba032c03a84b1004e0b0401d89e5043600bc49b4029800e00440018023004f0b3401540238592001a008c01103c6008a00dc01b097a12ec03d88290fbe0294013401b897a18b425d807b10521f7c15b8026800f01ec081803300f6001c5398144800f2a6c01c8007000600d4001806505be006c530807f00d1003e32680730c75001e0078041007201ec4ee8007048208e40788a010282015c522824b129a052417c400793ba00a41c78391040a001c035831b1465010601c800f01120e2c01440398072000c0498a8b001d00e60078157153601fc0058a6f0a6500d60ab82df00f604541f44029837a026a011cad114b9004e15482a70005003e0a2816500f5000e001807b002600a4011802900062a6c00780c5002601ec04f8ac5061a01ec0a780828053) (ReplayFast.packedGroup 3 0x59c002c013141d000e002800b0012000a002c64f001a0124016800f0c9e000c01f800d0c5a115c0ab864d0886012c50986090af6004c00a84d7000a00dc552863a801b003c0018239079205d4016808914de0a94006860f003e08fc1428151090e0b4435d843d060e019c059803c801f000c007862d001327745378008801f00b4001806502ae01ec326864f08ae0adc02580110c1e0b7c0078609000a0d641bf82e301ae004c114801c8023000c32782b7099e15fc289864d08ae012c016806502ae110c02681d3051e003c3048637000a088c01b40038c9e19340a0800314d615a44e28162800719340a0829f0006)) (q (ReplayFast.packedGroup 2 0x1c0028009027a01ea004c0070392059a002c005000f0f6c0c240058012002c0ab81b700fe001c040800500f6004c04280e1013d00160ab807f000a06da004c157036e002403f400b82ae002c1f683d90172258a005c17702ae0fac028805300aa055c05a825f036e002403d8007010203dc04f40098392) (ReplayFast.packedGroup 0 0x181570002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14310 : (runProg 6 (evenMask 217) (s14310,get4 s14310 0) p14310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h40 h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have good : Claims4 f s14310 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6394,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1126,Z2581,(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z264,(R (R Z6852 u46 46) u95 95),Z264,Z264⟩,Z1472,(R u121 Z2934 121),(R (R (R Z5054 u60 60) u124 124) u126 126)⟩,⟨⟨(R u4 Z555 4),(R Z7244 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1834 4),Z3469,(R Z5473 u91 91)⟩,⟨⟨Z864,Z7501,Z864,Z864⟩,Z2186,Z3885,Z5954⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6546 u40 40),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1180 u95 95),(R u53 Z2728 53),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨(R u4 Z335 4),(R Z6942 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1519,(R u121 Z2982 121),(R Z5163 u126 126)⟩,⟨⟨Z602,(R Z7320 u77 77),Z602,Z602⟩,Z1924,Z3581,(R (R Z5563 u60 60) u124 124)⟩,⟨⟨(R Z969 u91 91),(R Z7648 u46 46),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z2266 u60 60),Z4122,Z6054⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6674 u46 46),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u121 Z1280 121),(R u56 (R u53 Z2754 53) 56),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u1 Z392 1),Z7071,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1644 96),(R Z3180 u64 64),(R Z5290 u126 126)⟩,⟨⟨(R Z677 u46 46),(R (R Z7388 u46 46) u77 77),(R Z677 u46 46),(R Z677 u46 46)⟩,Z1976,Z3735,(R (R Z5707 u126 126) u127 127)⟩,⟨(R u68 Z1008 68),(R u112 Z2385 112),(R Z4322 u91 91),Z6174⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6764 u77 77),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1339,(R u53 Z2821 53),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨(R Z492 u78 78),(R (R Z7141 u46 46) u95 95),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1735,Z3353,(R (R (R Z5405 u60 60) u114 114) u124 124)⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R Z7440 u46 46),(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,(R u121 Z2121 121),Z3854,(R (R (R Z5787 u60 60) u124 124) u127 127)⟩,⟨(R u117 Z1062 117),(R u128 (R u112 Z2494 112) 128),(R (R (R Z4542 u60 60) u103 103) u124 124),Z6296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6426 u40 40),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1134,Z2661,(R (R (R Z4765 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z279 u78 78),(R (R Z6878 u46 46) u47 47),(R Z279 u78 78),(R Z279 u78 78)⟩,(R (R Z1497 u77 77) u95 95),(R u121 Z2938 121),(R Z5077 u103 103)⟩,⟨⟨(R u4 Z563 4),(R (R Z7261 u46 46) u95 95),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1854 68),Z3489,(R (R (R (R Z5506 u60 60) u91 91) u124 124) u126 126)⟩,⟨⟨Z895,(R Z7527 u46 46),Z895,Z895⟩,Z2198,(R Z3988 u78 78),Z5970⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z6592 u47 47) u95 95),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u96 Z1210 96),(R u53 Z2736 53),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R u4 Z346 4),(R Z6997 u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u96 Z1537 96),(R u57 Z3011 57),(R (R (R Z5190 u60 60) u124 124) u126 126)⟩,⟨⟨Z609,(R (R Z7339 u46 46) u77 77),Z609,Z609⟩,Z1954,Z3589,(R (R (R Z5584 u60 60) u124 124) u126 126)⟩,⟨⟨(R u4 Z978 4),(R Z7676 u40 40),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2316 u46 46) u47 47),(R (R Z4178 u60 60) u124 124),Z6074⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z6694 u46 46),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1300,(R u53 Z2758 53),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z7078 u46 46),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u128 (R u96 Z1648 96) 128),(R (R Z3232 u47 47) u64 64),(R (R (R Z5324 u60 60) u91 91) u124 124)⟩,⟨⟨Z708,(R Z7405 u40 40),Z708,Z708⟩,(R u112 Z2067 112),Z3763,(R Z5717 u103 103)⟩,⟨(R u68 Z1015 68),(R u112 Z2434 112),(R (R (R Z4358 u60 60) u91 91) u124 124),(R Z6218 u46 46)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z6776 u47 47) u77 77),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1349,(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z4977 u126 126)⟩,⟨⟨Z515,(R Z7173 u77 77),Z515,Z515⟩,(R Z1761 u114 114),Z3373,(R (R Z5417 u126 126) u127 127)⟩,⟨⟨(R Z756 u95 95),(R Z7450 u47 47),(R Z756 u95 95),(R Z756 u95 95)⟩,(R u121 Z2128 121),Z3873,(R (R (R Z5814 u60 60) u124 124) u126 126)⟩,⟨Z1076,(R u112 Z2498 112),(R (R Z4610 u60 60) u124 124),(R Z6326 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6450,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1153,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z302,(R Z6908 u95 95),Z302,Z302⟩,Z1505,(R u121 Z2942 121),Z5107⟩,⟨⟨(R u68 Z577 68),(R (R Z7287 u46 46) u47 47),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1863 68),Z3534,(R (R (R Z5539 u60 60) u103 103) u124 124)⟩,⟨⟨(R Z914 u114 114),(R Z7575 u47 47),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2235,(R Z4016 u78 78),Z6002⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6634,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1239 57),(R u117 Z2741 117),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u68 Z366 68),(R (R Z7024 u40 40) u47 47),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1566,(R u121 Z3039 121),(R (R Z5216 u91 91) u114 114)⟩,⟨⟨Z655,(R (R Z7358 u46 46) u77 77),Z655,Z655⟩,Z1963,Z3620,Z5672⟩,⟨⟨(R u4 Z986 4),(R (R Z7702 u47 47) u95 95),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2342,Z4206,Z6094⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6735,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1320,(R u53 Z2762 53),(R (R (R Z4903 u78 78) u126 126) u127 127)⟩,⟨⟨Z440,Z7095,Z440,Z440⟩,(R u96 (R Z1653 u95 95) 96),(R Z3237 u47 47),(R (R Z5337 u60 60) u124 124)⟩,⟨⟨Z716,(R Z7414 u95 95),Z716,Z716⟩,(R u57 Z2089 57),Z3806,(R (R Z5731 u103 103) u127 127)⟩,⟨(R u53 Z1032 53),(R u128 (R u112 Z2483 112) 128),Z4392,(R Z6246 u77 77)⟩⟩,⟨⟨⟨Z228,(R Z6790 u47 47),Z228,Z228⟩,(R (R Z1419 u32 32) u60 60),(R u57 Z2918 57),(R Z5001 u127 127)⟩,⟨⟨(R Z540 u91 91),(R (R Z7185 u47 47) u77 77),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1776,Z3417,(R (R (R Z5428 u60 60) u91 91) u124 124)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z7464 u46 46),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z2173,Z3877,(R (R (R Z5835 u60 60) u124 124) u126 126)⟩,⟨Z1100,(R u57 (R u53 Z2512 53) 57),(R (R Z4699 u60 60) u124 124),(R Z6338 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6510 u40 40),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1174,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R Z330 u103 103),(R (R Z6923 u77 77) u95 95),(R Z330 u103 103),(R Z330 u103 103)⟩,Z1509,Z2946,(R Z5136 u126 126)⟩,⟨⟨(R u68 Z586 68),(R (R Z7303 u46 46) u77 77),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u53 Z1885 53),Z3547,(R Z5549 u126 126)⟩,⟨⟨Z956,(R Z7593 u46 46),Z956,Z956⟩,Z2239,(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z6016 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6654 u40 40),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 Z1268 121),(R u117 Z2747 117),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u68 Z373 68),(R (R Z7062 u40 40) u77 77),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1570,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5265 u60 60) u103 103) u124 124)⟩,⟨⟨Z663,(R (R Z7373 u46 46) u77 77),Z663,Z663⟩,Z1971,Z3684,(R Z5686 u127 127)⟩,⟨⟨(R u68 Z999 68),(R (R Z7763 u46 46) u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2347 u77 77),Z4266,Z6150⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6745 u47 47),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1335,(R u56 (R u53 Z2809 53) 56),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z482,(R Z7124 u46 46),Z482,Z482⟩,(R u65 Z1700 65),Z3337,(R (R Z5371 u103 103) u126 126)⟩,⟨⟨(R Z729 u47 47),Z7423,(R Z729 u47 47),(R Z729 u47 47)⟩,(R u121 Z2112 121),Z3830,(R (R Z5765 u60 60) u124 124)⟩,⟨(R u117 Z1053 117),(R u128 (R u112 Z2488 112) 128),Z4482,(R Z6274 u77 77)⟩⟩,⟨⟨⟨Z249,(R Z6825 u46 46),Z249,Z249⟩,Z1450,(R u57 Z2929 57),(R (R Z5033 u60 60) u124 124)⟩,⟨⟨(R Z545 u91 91),(R Z7199 u47 47),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1815,Z3427,(R (R Z5455 u91 91) u103 103)⟩,⟨⟨(R u1 Z814 1),(R (R Z7476 u40 40) u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2180,Z3881,(R (R (R (R Z5861 u60 60) u114 114) u124 124) u127 127)⟩,⟨Z1119,(R u121 (R u117 Z2544 117) 121),(R (R (R Z4727 u60 60) u124 124) u127 127),Z6358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6402,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1127,Z2623,(R Z4752 u78 78)⟩,⟨⟨Z270,(R (R Z6853 u47 47) u95 95),Z270,Z270⟩,Z1473,(R u121 Z2935 121),(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨⟨(R u4 Z557 4),(R Z7248 u95 95),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1838 4),Z3470,(R (R (R Z5478 u60 60) u91 91) u124 124)⟩,⟨⟨Z882,Z7510,Z882,Z882⟩,Z2187,Z3886,Z5957⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6550,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1182,(R u53 Z2729 53),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨(R u4 Z339 4),(R Z6943 u47 47),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1520,(R (R (R Z2998 u114 114) u124 124) u126 126),(R Z5170 u126 126)⟩,⟨⟨Z603,(R (R Z7323 u77 77) u95 95),Z603,Z603⟩,(R (R Z1945 u40 40) u46 46),Z3582,(R Z5564 u126 126)⟩,⟨⟨Z970,(R (R Z7656 u46 46) u95 95),Z970,Z970⟩,(R u112 Z2269 112),Z4126,Z6058⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6678 u47 47),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1282 u91 91),(R u56 (R u53 Z2755 53) 56),(R (R (R Z4880 u60 60) u78 78) u124 124)⟩,⟨⟨(R u1 Z398 1),Z7072,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u128 (R u96 Z1645 96) 128),(R (R Z3181 u46 46) u64 64),(R (R (R Z5300 u60 60) u114 114) u124 124)⟩,⟨⟨Z705,(R (R (R Z7392 u46 46) u47 47) u77 77),Z705,Z705⟩,(R (R Z1998 u40 40) u47 47),Z3738,(R (R (R Z5714 u60 60) u103 103) u124 124)⟩,⟨(R u68 Z1010 68),(R (R Z2399 u78 78) u126 126),(R (R Z4326 u91 91) u103 103),Z6182⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6769 u77 77),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1340,(R u53 Z2822 53),(R Z4950 u126 126)⟩,⟨⟨Z493,(R (R Z7142 u47 47) u95 95),Z493,Z493⟩,Z1743,Z3355,(R (R Z5409 u60 60) u124 124)⟩,⟨⟨(R Z753 u77 77),(R Z7441 u47 47),(R Z753 u77 77),(R Z753 u77 77)⟩,(R u121 Z2123 121),Z3861,(R (R Z5793 u60 60) u124 124)⟩,⟨(R u117 Z1064 117),(R u112 Z2495 112),(R Z4566 u114 114),Z6304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6430,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1135,Z2666,(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R Z280 u78 78),(R Z6897 u46 46),(R Z280 u78 78),(R Z280 u78 78)⟩,(R Z1498 u77 77),(R u121 Z2939 121),(R Z5086 u126 126)⟩,⟨⟨(R u4 Z564 4),(R (R Z7262 u47 47) u95 95),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1857 68),Z3491,(R (R (R (R Z5507 u60 60) u91 91) u124 124) u127 127)⟩,⟨⟨Z901,(R (R Z7535 u46 46) u95 95),Z901,Z901⟩,Z2224,(R (R Z3990 u78 78) u91 91),Z5974⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6614 u46 46),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1219 96),(R u117 Z2737 117),(R Z4818 u78 78)⟩,⟨⟨(R u4 Z351 4),(R Z6998 u47 47),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R Z1551 u78 78) u126 126),(R u57 Z3012 57),(R (R (R Z5191 u60 60) u124 124) u127 127)⟩,⟨⟨Z615,(R (R Z7349 u46 46) u77 77),Z615,Z615⟩,Z1959,Z3591,(R (R (R Z5585 u60 60) u124 124) u127 127)⟩,⟨⟨(R u4 Z980 4),(R (R Z7682 u46 46) u47 47),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2318 u46 46) u47 47),Z4190,(R Z6078 u40 40)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6732 u77 77),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1302,(R u53 Z2759 53),(R (R (R Z4895 u60 60) u78 78) u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z7079 u47 47),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u128 (R u96 Z1650 96) 128),(R Z3233 u64 64),(R (R Z5326 u91 91) u127 127)⟩,⟨⟨Z710,(R Z7407 u46 46),Z710,Z710⟩,(R u112 Z2071 112),Z3778,(R (R (R Z5722 u60 60) u103 103) u124 124)⟩,⟨(R u68 Z1016 68),Z2440,Z4374,(R Z6222 u47 47)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6783,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1358,(R u57 Z2914 57),(R Z4978 u127 127)⟩,⟨⟨Z517,(R Z7175 u77 77),Z517,Z517⟩,(R Z1762 u114 114),Z3375,(R (R Z5420 u91 91) u103 103)⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R (R Z7457 u46 46) u95 95),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,Z2136,Z3874,(R (R (R Z5815 u60 60) u124 124) u127 127)⟩,⟨Z1088,(R u128 (R u112 Z2499 112) 128),(R (R Z4638 u60 60) u124 124),Z6330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6474,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z4785 u78 78)⟩,⟨⟨Z321,(R Z6913 u46 46),Z321,Z321⟩,Z1506,(R u121 Z2943 121),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R u68 Z580 68),(R Z7297 u77 77),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1871,Z3540,(R (R Z5540 u103 103) u126 126)⟩,⟨⟨(R Z915 u114 114),Z7576,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2236,(R (R Z4028 u78 78) u114 114),(R Z6006 u40 40)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6638 u46 46),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u57 Z1242 57),(R u117 Z2742 117),(R (R (R Z4846 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z367 68),(R (R Z7031 u46 46) u47 47),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1567,(R u57 (R u53 Z3110 53) 57),(R (R (R Z5219 u60 60) u91 91) u124 124)⟩,⟨⟨Z657,(R (R Z7359 u47 47) u77 77),Z657,Z657⟩,Z1965,Z3635,(R (R Z5677 u60 60) u124 124)⟩,⟨⟨(R u4 Z987 4),(R (R Z7727 u46 46) u47 47),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2344 u77 77),Z4214,Z6109⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6738,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1326,(R u53 Z2763 53),Z4905⟩,⟨⟨Z459,(R Z7112 u40 40),Z459,Z459⟩,(R u65 Z1689 65),Z3317,(R Z5338 u126 126)⟩,⟨⟨Z717,Z7415,Z717,Z717⟩,(R u57 Z2095 57),Z3823,(R (R (R (R Z5750 u60 60) u103 103) u124 124) u126 126)⟩,⟨(R u53 Z1038 53),(R u112 Z2484 112),(R (R Z4410 u60 60) u124 124),(R Z6248 u77 77)⟩⟩,⟨⟨⟨Z237,(R Z6802 u46 46),Z237,Z237⟩,(R u96 Z1431 96),(R u57 Z2921 57),(R (R (R Z5009 u60 60) u103 103) u124 124)⟩,⟨⟨Z541,Z7189,Z541,Z541⟩,Z1782,Z3422,(R (R Z5430 u91 91) u127 127)⟩,⟨⟨(R u96 Z790 96),(R Z7470 u46 46),(R u96 Z790 96),(R u96 Z790 96)⟩,Z2174,Z3878,(R (R (R Z5836 u60 60) u124 124) u127 127)⟩,⟨Z1101,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4722 u60 60) u124 124) u126 126),(R Z6340 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6514,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1176 u95 95),(R u53 Z2721 53),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨(R Z332 u103 103),(R (R Z6928 u46 46) u77 77),(R Z332 u103 103),(R Z332 u103 103)⟩,Z1510,(R u57 Z2951 57),(R (R Z5146 u103 103) u126 126)⟩,⟨⟨(R u68 Z587 68),(R (R Z7304 u47 47) u77 77),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u117 Z1905 117),Z3548,(R Z5550 u127 127)⟩,⟨⟨(R Z964 u91 91),(R (R Z7601 u46 46) u95 95),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2240,(R (R (R Z4039 u60 60) u78 78) u124 124),Z6030⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z6658 u40 40) u46 46),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1270 121),(R u117 Z2748 117),(R (R (R Z4865 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z378 68),(R (R Z7064 u46 46) u77 77),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1571,(R u121 (R u117 Z3148 117) 121),(R (R Z5274 u60 60) u124 124)⟩,⟨⟨Z664,(R (R Z7379 u46 46) u77 77),Z664,Z664⟩,Z1972,Z3727,(R (R Z5699 u60 60) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u112 Z2375 112),Z4274,(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6751,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1336,(R u56 (R u53 Z2810 53) 56),(R Z4919 u126 126)⟩,⟨⟨(R Z487 u78 78),(R Z7131 u40 40),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1706,Z3341,(R (R Z5379 u60 60) u124 124)⟩,⟨⟨Z736,(R Z7430 u46 46),Z736,Z736⟩,(R u121 Z2115 121),Z3832,(R (R (R Z5776 u60 60) u114 114) u124 124)⟩,⟨(R u117 Z1056 117),(R u128 (R u112 Z2490 112) 128),(R Z4490 u114 114),(R (R Z6278 u46 46) u77 77)⟩⟩,⟨⟨⟨Z250,(R Z6835 u46 46),Z250,Z250⟩,Z1469,(R u121 Z2930 121),(R Z5034 u126 126)⟩,⟨⟨Z546,(R Z7223 u46 46),Z546,Z546⟩,(R u4 Z1827 4),Z3428,(R (R Z5456 u91 91) u103 103)⟩,⟨⟨(R u65 Z840 65),(R Z7477 u40 40),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2183,Z3882,(R (R (R Z5866 u60 60) u124 124) u126 126)⟩,⟨Z1123,(R u121 (R u117 Z2550 117) 121),(R (R (R Z4728 u60 60) u124 124) u127 127),(R Z6378 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6406,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1128,Z2645,(R Z4754 u78 78)⟩,⟨⟨(R Z275 u78 78),(R (R Z6870 u40 40) u46 46),(R Z275 u78 78),(R Z275 u78 78)⟩,(R Z1495 u95 95),(R u121 Z2936 121),(R (R Z5056 u126 126) u127 127)⟩,⟨⟨(R u4 Z560 4),(R Z7253 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1848 68),Z3471,(R (R (R Z5485 u60 60) u91 91) u124 124)⟩,⟨⟨Z885,(R Z7518 u46 46),Z885,Z885⟩,Z2188,(R Z3978 u78 78),Z5958⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6553 u46 46),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u56 Z1186 56),(R u53 Z2732 53),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124)⟩,⟨⟨(R u4 Z340 4),(R Z6968 u47 47),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u96 Z1527 96),Z2999,(R Z5171 u127 127)⟩,⟨⟨Z605,(R (R Z7328 u46 46) u77 77),Z605,Z605⟩,(R (R Z1948 u40 40) u46 46),Z3583,(R Z5565 u127 127)⟩,⟨⟨(R u4 Z973 4),(R (R Z7657 u47 47) u95 95),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u112 Z2279 112),(R Z4130 u91 91),Z6062⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6682,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1288,(R u56 (R u53 Z2756 53) 56),(R (R Z4881 u78 78) u126 126)⟩,⟨⟨(R u65 Z415 65),(R Z7076 u40 40),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 Z1646 96),(R (R Z3182 u46 46) u64 64),(R (R (R Z5310 u60 60) u124 124) u126 126)⟩,⟨⟨Z706,Z7398,Z706,Z706⟩,(R Z2000 u40 40),Z3739,(R (R Z5715 u103 103) u126 126)⟩,⟨(R u68 Z1012 68),(R u112 Z2428 112),(R Z4330 u91 91),Z6206⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6773 u40 40) u77 77),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1346,(R u117 Z2845 117),(R (R (R Z4963 u60 60) u91 91) u124 124)⟩,⟨⟨Z512,(R (R Z7159 u40 40) u46 46),Z512,Z512⟩,Z1749,Z3357,(R (R (R Z5415 u60 60) u124 124) u126 126)⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z7447 u40 40),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,(R u121 Z2125 121),Z3866,(R Z5794 u126 126)⟩,⟨(R u117 Z1067 117),(R u128 (R u112 Z2496 112) 128),(R (R Z4578 u60 60) u124 124),Z6320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6434 u46 46),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1137,(R u56 Z2667 56),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨Z281,(R Z6901 u77 77),Z281,Z281⟩,(R (R Z1499 u77 77) u95 95),(R u121 Z2940 121),(R Z5087 u127 127)⟩,⟨⟨(R u4 Z566 4),(R (R Z7279 u40 40) u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1859 68),Z3498,(R (R Z5529 u60 60) u124 124)⟩,⟨⟨Z911,(R (R Z7536 u47 47) u95 95),Z911,Z911⟩,Z2225,(R Z4002 u78 78),Z5982⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6618 u47 47),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 Z1222 96),(R u117 Z2738 117),(R (R (R Z4823 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z361 68),(R (R Z7006 u47 47) u95 95),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1564,(R u57 Z3013 57),(R (R Z5192 u126 126) u127 127)⟩,⟨⟨Z653,(R (R Z7350 u47 47) u77 77),Z653,Z653⟩,Z1961,Z3595,(R (R (R Z5660 u60 60) u103 103) u124 124)⟩,⟨⟨(R u4 Z982 4),(R Z7693 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R Z2319 u46 46) u47 47),(R Z4194 u91 91),Z6082⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6733,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1305,(R u53 Z2760 53),(R (R (R (R Z4901 u60 60) u78 78) u124 124) u126 126)⟩,⟨⟨(R u65 Z428 65),Z7087,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u128 (R u96 Z1651 96) 128),(R (R Z3234 u47 47) u64 64),(R Z5329 u103 103)⟩,⟨⟨Z711,(R Z7408 u47 47),Z711,Z711⟩,(R (R Z2079 u103 103) u120 120),Z3801,(R (R (R Z5729 u60 60) u103 103) u124 124)⟩,⟨Z1023,(R (R Z2453 u103 103) u127 127),Z4382,Z6226⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6787 u40 40),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1394,(R u57 Z2916 57),(R Z4991 u103 103)⟩,⟨⟨Z526,(R (R Z7179 u77 77) u95 95),Z526,Z526⟩,(R Z1763 u114 114),Z3376,(R Z5421 u91 91)⟩,⟨⟨Z758,(R (R Z7458 u47 47) u95 95),Z758,Z758⟩,Z2151,Z3875,(R (R (R Z5825 u60 60) u114 114) u124 124)⟩,⟨Z1093,(R u128 (R u112 Z2500 112) 128),(R (R (R Z4683 u60 60) u114 114) u124 124),(R Z6334 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6478 u46 46),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1161,(R (R Z2716 u114 114) u124 124),(R (R (R Z4796 u60 60) u78 78) u124 124)⟩,⟨⟨Z328,(R Z6914 u47 47),Z328,Z328⟩,Z1507,(R u121 Z2944 121),(R Z5113 u126 126)⟩,⟨⟨(R u68 Z581 68),(R (R Z7298 u77 77) u95 95),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u53 Z1874 53),Z3545,(R Z5545 u114 114)⟩,⟨⟨Z938,(R Z7584 u46 46),Z938,Z938⟩,Z2237,(R Z4032 u78 78),Z6010⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6642 u47 47),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u57 Z1248 57),(R u117 Z2744 117),(R (R Z4849 u78 78) u103 103)⟩,⟨⟨(R u68 Z371 68),(R Z7053 u77 77),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1568,(R u57 (R u53 Z3116 53) 57),(R (R Z5220 u91 91) u126 126)⟩,⟨⟨Z658,(R (R (R Z7366 u46 46) u77 77) u95 95),Z658,Z658⟩,Z1966,Z3671,(R (R Z5684 u60 60) u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R Z7737 u46 46) u95 95),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2345 u77 77),(R (R Z4242 u60 60) u124 124),Z6124⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6742 u40 40),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1328,(R u117 Z2789 117),Z4907⟩,⟨⟨Z462,(R Z7114 u46 46),Z462,Z462⟩,(R u65 Z1692 65),Z3319,(R Z5339 u127 127)⟩,⟨⟨Z719,(R Z7419 u46 46),Z719,Z719⟩,(R u57 Z2097 57),Z3826,(R (R (R (R Z5751 u60 60) u103 103) u124 124) u127 127)⟩,⟨(R u53 Z1041 53),(R u112 Z2485 112),(R Z4470 u103 103),(R Z6266 u77 77)⟩⟩,⟨⟨⟨Z243,(R Z6809 u95 95),Z243,Z243⟩,(R u96 Z1432 96),(R u57 Z2922 57),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R Z543 u91 91),(R Z7193 u95 95),(R Z543 u91 91),(R Z543 u91 91)⟩,(R Z1813 u103 103),Z3424,(R (R Z5443 u91 91) u103 103)⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z7474 u40 40),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,Z2177,Z3879,(R (R Z5837 u126 126) u127 127)⟩,⟨Z1110,(R u57 (R u53 Z2524 53) 57),(R (R (R Z4725 u60 60) u124 124) u127 127),Z6344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6526,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1177 u95 95),(R u53 Z2724 53),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨(R Z333 u103 103),(R (R Z6929 u47 47) u77 77),(R Z333 u103 103),(R Z333 u103 103)⟩,Z1517,(R u57 Z2952 57),Z5157⟩,⟨⟨(R u68 Z590 68),(R (R Z7316 u46 46) u77 77),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u117 Z1914 117),Z3550,Z5551⟩,⟨⟨Z966,(R (R Z7602 u47 47) u95 95),Z966,Z966⟩,Z2241,(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z6038 u77 77)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z6662 u40 40) u47 47),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u121 Z1271 121),(R u117 Z2751 117),(R (R Z4867 u78 78) u127 127)⟩,⟨⟨(R u68 Z379 68),(R (R Z7065 u47 47) u77 77),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1572,(R u121 (R u117 Z3149 117) 121),(R (R Z5282 u60 60) u124 124)⟩,⟨⟨Z666,(R (R (R Z7384 u40 40) u46 46) u77 77),Z666,Z666⟩,Z1974,Z3729,(R (R (R Z5705 u60 60) u124 124) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7833 u40 40) u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 Z2376 112),(R (R Z4302 u60 60) u124 124),(R Z6156 u46 46)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6755 u95 95),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1337,(R u53 Z2817 53),(R Z4920 u127 127)⟩,⟨⟨(R Z488 u78 78),(R Z7133 u46 46),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1712,Z3351,(R Z5388 u126 126)⟩,⟨⟨Z740,(R Z7438 u40 40),Z740,Z740⟩,(R u121 Z2117 121),Z3833,(R (R Z5780 u60 60) u124 124)⟩,⟨(R u117 Z1058 117),(R u112 Z2491 112),(R (R Z4502 u60 60) u124 124),(R (R Z6280 u46 46) u77 77)⟩⟩,⟨⟨⟨Z251,(R Z6844 u46 46),Z251,Z251⟩,Z1470,(R u121 Z2932 121),(R Z5035 u127 127)⟩,⟨⟨(R u4 Z551 4),(R Z7234 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1828 4),Z3456,(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z7479 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2184,Z3883,(R (R (R Z5867 u60 60) u124 124) u127 127)⟩,⟨Z1124,(R u121 (R u117 Z2551 117) 121),(R (R Z4736 u78 78) u91 91),Z6382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6422,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2660,(R Z4763 u78 78)⟩,⟨⟨(R Z276 u78 78),(R Z6874 u46 46),(R Z276 u78 78),(R Z276 u78 78)⟩,(R (R Z1496 u77 77) u95 95),(R u121 Z2937 121),Z5074⟩,⟨⟨(R u4 Z561 4),(R Z7254 u47 47),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1851 68),Z3472,(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124)⟩,⟨⟨Z887,Z7520,Z887,Z887⟩,Z2189,(R Z3986 u78 78),(R Z5966 u77 77)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6554 u46 46),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1203 u32 32),(R u53 Z2735 53),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨(R u4 Z345 4),(R Z6979 u47 47),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u96 Z1528 96),(R u57 Z3010 57),(R (R (R Z5180 u60 60) u114 114) u124 124)⟩,⟨⟨Z607,(R (R Z7337 u40 40) u77 77),Z607,Z607⟩,(R Z1949 u46 46),Z3586,(R (R (R Z5574 u60 60) u114 114) u124 124)⟩,⟨⟨(R u4 Z976 4),(R Z7661 u40 40),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u112 Z2281 112),Z4150,(R Z6066 u95 95)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z6690 u46 46) u47 47),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1299,(R u56 (R u53 Z2757 53) 56),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨(R u65 Z421 65),Z7077,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u128 (R u96 Z1647 96) 128),(R Z3183 u46 46),(R (R (R Z5311 u60 60) u124 124) u127 127)⟩,⟨⟨Z707,Z7399,Z707,Z707⟩,(R (R Z2001 u40 40) u47 47),Z3756,(R (R Z5716 u103 103) u127 127)⟩,⟨(R u68 Z1013 68),(R u112 Z2431 112),(R (R Z4346 u91 91) u114 114),Z6214⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z6775 u46 46) u77 77),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1347,(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨Z514,(R (R Z7167 u46 46) u47 47),Z514,Z514⟩,Z1760,Z3372,(R (R (R Z5416 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R Z7449 u46 46),(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,(R u121 Z2126 121),Z3868,(R (R (R Z5804 u60 60) u114 114) u124 124)⟩,⟨(R u117 Z1069 117),(R u128 (R u112 Z2497 112) 128),Z4592,Z6322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6442,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1146,Z2670,(R (R (R Z4781 u60 60) u78 78) u124 124)⟩,⟨⟨Z301,Z6902,Z301,Z301⟩,Z1500,(R u121 Z2941 121),(R (R Z5091 u91 91) u103 103)⟩,⟨⟨(R u68 Z574 68),(R (R Z7280 u40 40) u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1860 68),Z3531,(R Z5533 u103 103)⟩,⟨⟨(R Z913 u114 114),Z7567,(R Z913 u114 114),(R Z913 u114 114)⟩,Z2230,(R Z4010 u78 78),Z5986⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6630 u40 40),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1231 u120 120),(R u117 Z2740 117),(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R u68 Z365 68),(R (R Z7023 u40 40) u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1565,(R u57 Z3015 57),(R (R Z5211 u91 91) u103 103)⟩,⟨⟨Z654,(R (R Z7356 u40 40) u77 77),Z654,Z654⟩,Z1962,Z3596,(R (R Z5661 u103 103) u126 126)⟩,⟨⟨(R u4 Z984 4),(R (R Z7701 u46 46) u95 95),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2320 u46 46),Z4198,(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6734,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1310,(R u53 Z2761 53),(R (R (R (R Z4902 u60 60) u78 78) u124 124) u127 127)⟩,⟨⟨(R Z436 u77 77),(R Z7091 u46 46),(R Z436 u77 77),(R Z436 u77 77)⟩,(R u128 (R u96 Z1652 96) 128),(R (R Z3235 u47 47) u64 64),Z5332⟩,⟨⟨Z713,Z7411,Z713,Z713⟩,(R u57 Z2086 57),Z3803,(R (R Z5730 u103 103) u126 126)⟩,⟨(R u53 Z1027 53),(R u112 Z2481 112),Z4388,(R Z6238 u77 77)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z6789 u46 46),(R Z225 u77 77),(R Z225 u77 77)⟩,(R Z1415 u32 32),(R u57 Z2917 57),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨Z532,(R (R Z7184 u46 46) u77 77),Z532,Z532⟩,Z1765,Z3382,(R Z5423 u91 91)⟩,⟨⟨(R Z779 u32 32),(R Z7462 u40 40),(R Z779 u32 32),(R Z779 u32 32)⟩,Z2166,Z3876,(R (R Z5829 u60 60) u124 124)⟩,⟨Z1098,(R u112 Z2502 112),(R (R Z4698 u60 60) u124 124),(R Z6336 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6486,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,(R (R Z2717 u120 120) u124 124),(R (R Z4797 u78 78) u126 126)⟩,⟨⟨(R Z329 u103 103),(R Z6917 u77 77),(R Z329 u103 103),(R Z329 u103 103)⟩,Z1508,(R u121 Z2945 121),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R u68 Z583 68),(R (R Z7301 u40 40) u77 77),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u53 Z1879 53),Z3546,(R (R Z5548 u60 60) u124 124)⟩,⟨⟨Z950,Z7586,Z950,Z950⟩,Z2238,(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6646,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u57 Z1250 57),(R u117 Z2745 117),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124)⟩,⟨⟨(R u68 Z372 68),(R Z7058 u77 77),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1569,(R u57 (R u53 Z3122 53) 57),(R (R Z5232 u60 60) u124 124)⟩,⟨⟨Z660,(R (R (R Z7367 u47 47) u77 77) u95 95),Z660,Z660⟩,Z1968,Z3675,(R Z5685 u126 126)⟩,⟨⟨(R u4 Z990 4),(R (R Z7738 u47 47) u95 95),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2346 u77 77),(R Z4254 u91 91),(R Z6146 u40 40)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6744 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1331,(R u56 (R u53 Z2808 53) 56),(R Z4910 u103 103)⟩,⟨⟨Z476,Z7123,Z476,Z476⟩,(R u65 Z1694 65),Z3331,Z5355⟩,⟨⟨Z722,Z7421,Z722,Z722⟩,(R u57 Z2099 57),Z3829,(R (R Z5758 u60 60) u124 124)⟩,⟨(R u53 Z1043 53),(R u128 (R u112 Z2486 112) 128),Z4478,(R (R Z6270 u40 40) u77 77)⟩⟩,⟨⟨⟨Z248,(R Z6814 u46 46),Z248,Z248⟩,(R (R Z1444 u91 91) u124 124),(R u57 Z2928 57),(R (R Z5026 u60 60) u124 124)⟩,⟨⟨(R Z544 u91 91),(R Z7198 u46 46),(R Z544 u91 91),(R Z544 u91 91)⟩,(R Z1814 u103 103),Z3425,(R (R (R Z5451 u60 60) u91 91) u124 124)⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z7475 u40 40) u46 46),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,Z2178,Z3880,(R (R (R (R Z5860 u60 60) u114 114) u124 124) u126 126)⟩,⟨Z1113,(R u57 (R u53 Z2525 53) 57),(R (R (R Z4726 u60 60) u124 124) u127 127),Z6350⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6545 u40 40),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1179 u95 95),(R u53 Z2725 53),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z334,(R Z6937 u95 95),Z334,Z334⟩,Z1518,(R u57 Z2953 57),(R (R Z5162 u60 60) u124 124)⟩,⟨⟨Z595,(R (R Z7317 u47 47) u77 77),Z595,Z595⟩,(R u117 Z1917 117),Z3566,(R (R Z5556 u60 60) u124 124)⟩,⟨⟨(R Z967 u91 91),Z7641,(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2264 u48 48),(R (R Z4112 u60 60) u124 124),Z6050⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6666 u40 40),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u121 Z1279 121),(R u117 Z2752 117),(R (R (R Z4873 u60 60) u78 78) u124 124)⟩,⟨⟨Z387,Z7070,Z387,Z387⟩,Z1573,(R (R Z3179 u46 46) u64 64),(R (R Z5289 u60 60) u124 124)⟩,⟨⟨Z669,(R (R (R Z7385 u40 40) u47 47) u77 77),Z669,Z669⟩,Z1975,Z3733,(R (R (R Z5706 u60 60) u124 124) u127 127)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z7837 u40 40) u46 46) u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2379,(R Z4314 u91 91),(R Z6170 u77 77)⟩⟩,⟨⟨⟨Z175,(R Z6760 u46 46),Z175,Z175⟩,Z1338,(R u53 Z2820 53),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R Z491 u78 78),(R Z7134 u47 47),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1729,Z3352,(R (R Z5394 u60 60) u124 124)⟩,⟨⟨Z749,Z7439,Z749,Z749⟩,(R u121 Z2119 121),Z3837,(R (R (R Z5786 u60 60) u124 124) u126 126)⟩,⟨(R u117 Z1059 117),(R u128 (R u112 Z2492 112) 128),(R Z4506 u126 126),(R (R Z6284 u47 47) u77 77)⟩⟩,⟨⟨⟨Z254,(R Z6845 u47 47),Z254,Z254⟩,Z1471,(R u121 Z2933 121),(R (R (R Z5044 u60 60) u114 114) u124 124)⟩,⟨⟨(R u4 Z554 4),(R Z7235 u47 47),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1833 4),Z3462,(R (R (R Z5470 u60 60) u91 91) u124 124)⟩,⟨⟨Z859,(R (R Z7483 u46 46) u47 47),Z859,Z859⟩,Z2185,Z3884,(R (R (R (R Z5872 u60 60) u124 124) u126 126) u127 127)⟩,⟨Z1125,Z2576,(R (R (R Z4748 u60 60) u78 78) u124 124),(R Z6386 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14310 ok14310)
