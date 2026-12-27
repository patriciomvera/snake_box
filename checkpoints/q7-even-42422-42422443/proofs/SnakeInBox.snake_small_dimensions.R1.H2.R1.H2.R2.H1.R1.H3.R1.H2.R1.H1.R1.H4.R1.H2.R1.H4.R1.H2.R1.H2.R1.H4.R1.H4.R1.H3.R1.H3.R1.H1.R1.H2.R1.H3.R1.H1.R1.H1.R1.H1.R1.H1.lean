import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30827 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408225) (lf 891795194289274902) (lf 286725)) (node (lf 1035920284480454790) (lf 126454441230366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 9371927869829187059758) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 1022418280012775438) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 13691314252) (lf 7969849211738563002400) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 119859250413626) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 125351037141046) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 1022425977802244128) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 131953073365038) (lf 1044957171152650288) (lf 1812127763)) (node (lf 34638441930803) (lf 1966200) (lf 34638441930803) (lf 34638441930803)) (node (lf 50033349713947) (lf 963882476215369804) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783967) (lf 972881979761164350) (lf 17114783967) (lf 17114783967))) (node (node (lf 17044242358287) (lf 1135019265344110668) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 837764096744439852) (lf 12819325103) (lf 12819325103)) (node (lf 64328208785445) (lf 1080987070233313366) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260711) (lf 855761998686928910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3285391) (lf 999900282412793878) (lf 1335431)) (node (lf 12416524455) (lf 126455380754476) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 98961684086836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 1022420479438716948) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 1966085) (lf 122060555943968) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 138552156323916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1144039658134208566) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 124809335046180) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 999903583497863228) (lf 810731505810817156)) (node (lf 31339772813337) (lf 9371756724247253647390) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520908) (lf 1135039061183922252) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3416479) (lf 124809335324742) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 123154362794068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819243169) (lf 9371954890327439704108) (lf 12819243169) (lf 12819243169)) (node (lf 135805324288167) (lf 1144046261378203738) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 6789149494732342476814) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 3416479) (lf 120957016735770) (lf 122887)) (node (lf 11611234443) (lf 139649654702126) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386380) (lf 98964100251700) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144046262788341934) (lf 1022421579084578838) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911371) (lf 86870478733342) (lf 122060555976740) (lf 96217938911371)) (node (lf 16174686353) (lf 1966164) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 131953878220858) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 1022420481317765168) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 125353251864630) (lf 122060556255302) (lf 1253401)) (node (lf 1126004373065261234) (lf 1008893184392724510) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 139654083887182) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244303) (lf 127558584352872) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 131956428505093) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 95662746550318) (lf 13356277955) (lf 13356277955)) (node (lf 13282196222757233557544) (lf 1135039062928752742) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293509) (lf 999903580410855438) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598057) (lf 11543814188) (lf 999889287967440928) (lf 598057)) (node (lf 103915728511117) (lf 13690830902) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1144013269855305780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 124807723647002) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 918828890909671468) (lf 6936804530807277813808) (lf 5436219409)) (node (lf 31339638464533) (lf 139652607492186) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 8486511182484352008250) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 1022435875017654328) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 963872580610506759) (lf 12416393365) (lf 12416393365)) (node (lf 103916399665325) (lf 1135039058096914462) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101304993) (lf 131956696973396) (lf 15101304993) (lf 15101304993)) (node (lf 3277083) (lf 8560172032700990390284) (lf 3277083) (lf 3277083))) (node (node (lf 125905692598437) (lf 138554572316796) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 981880382318821422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909355) (lf 1022420478901846028) (lf 909355) (lf 909355)) (node (lf 3359063) (lf 7231952420594004721684) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3424613) (lf 7010483406417541988374) (lf 548871)) (node (lf 2751782949) (lf 139648580960286) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 9371954891426951331886) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 1022425976594284558) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 1106004) (lf 7674728328156437577760) (lf 1812045835)) (node (lf 97318524510375) (lf 16107651130) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353681) (lf 1008923970718318646) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 124809469231136) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1144009971319816199) (lf 990895284463042616) (lf 12013707411)) (node (lf 34638441930775) (lf 17046683768) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 131955086229580) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089213) (lf 138003474792510) (lf 2089213) (lf 2089213))) (node (node (lf 88521357582479) (lf 117656804573262) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325167) (lf 1008900880974069804) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 1026938370838528086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178801) (lf 120955808727054) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3424627) (lf 999903580947726358) (lf 1597579)) (node (lf 15637749925) (lf 139649520484396) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 8412553066105004310580) (lf 5302214723) (lf 5302214723)) (node (lf 1957999) (lf 1022431474555158548) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 983045) (lf 999895885305741348) (lf 112711552868493)) (node (lf 26941189365777) (lf 15033172046) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698569923) (lf 1144040757645852726) (lf 14698569923) (lf 14698569923)) (node (lf 138554908639412) (lf 1022418281623388198) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 47832447049751) (lf 1135006071070359604) (lf 990900782423916606) (lf 47832447049751)) (node (lf 66524279119897) (lf 1144001175226859550) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295948) (lf 16106815566) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 120960238510160) (lf 3178761) (lf 3178761))) (node (node (lf 53328528793617) (lf 8926462036) (lf 53328528793617) (lf 53328528793617)) (node (lf 12685090977) (lf 1080990365949673516) (lf 12685090977) (lf 12685090977)) (node (lf 8781695141208057757862) (lf 9298194964217533874272) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 6789194530728616263694) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3539325) (lf 792724797103849498) (lf 1171591)) (node (lf 12550758563) (lf 12080234548) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 8412724202890844700724) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177961) (lf 1022435872735952918) (lf 16175177961) (lf 16175177961))) (node (node (lf 783713206245908614) (lf 86870478979102) (lf 999895885439959078) (lf 783713206245908614)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 1026922976333430842) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164312) (lf 1022431476434206768) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 16107216950) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 8412679154799943008286) (lf 1548349) (lf 1548349)) (node (lf 193520556769312) (lf 1035945568885194836) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227925) (lf 7010402336126691033100) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 1135030259721961477) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 95665565122606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461640) (lf 1144052859924365436) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260743) (lf 999917874062229518) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 12080685108) (lf 6789194540624220913696) (lf 1253511)) (node (lf 8707655931444491223180) (lf 14630469686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 102262634922038) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 15235514394) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 1026915281966759980) (lf 990895283926171696) (lf 14026940559)) (node (lf 101716973740197) (lf 15033368672) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865689) (lf 1080989267377553466) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436586065756220) (lf 1044959920468590648) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14564139161) (lf 1026922976333217799) (lf 14564139161) (lf 14564139161)) (node (lf 1135011022429913260) (lf 6862972516317008347180) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101206689) (lf 131956831207508) (lf 15101206689) (lf 15101206689)) (node (lf 3277089) (lf 5903633721598635327502) (lf 3277089) (lf 3277089))) (node (node (lf 8412490009117514285188) (lf 1144052852273938437) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 131953072914478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1022431474018287628) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490135) (lf 7969840197942238478356) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 999887088273063958) (lf 286739)) (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1080990366083891246) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 124809469083662) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 15033171975) (lf 7674737335355692335136) (lf 11476770955)) (node (lf 105015240155279) (lf 13690847308) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080987069898653840) (lf 1026940568519524406) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121131109) (lf 1022413883442593828) (lf 8121131109) (lf 8121131109))) (node (node (lf 945853788350218387) (lf 918833288956182580) (lf 990899682509619256) (lf 945853788350218387)) (node (lf 30239992635415) (lf 9297933719155262193694) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 8265105227498765598796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072817) (lf 1022425980218163268) (lf 2072817) (lf 2072817))) (node (node (lf 122608365609119) (lf 16106766343) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200551866527) (lf 131952938745900) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 1144031961552978006) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 6936696425724523053070) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106501) (lf 3408249) (lf 999917874599100438) (lf 106501)) (node (lf 8560118009301034123428) (lf 112161863598126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 9371783757939645825076) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 1044959918052671508) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891648401540) (lf 16912523388) (lf 7969822192339821985828) (lf 918828891648401540)) (node (lf 1369121227708629008) (lf 983118) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48933972254741) (lf 139646433427510) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 1022425978204897318) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 102263507337270) (lf 999917877283455038) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 837756400163045406) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 1144034160575987790) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 120960775381080) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884619280) (lf 1026940568519524357) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548449) (lf 9372080991117006307372) (lf 1548449) (lf 1548449)) (node (lf 66527500755045) (lf 1144037459111116896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195197) (lf 999895883829346318) (lf 3195197) (lf 3195197)))) (node (node (node (lf 57349) (lf 3441023) (lf 122058407641114) (lf 57349)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 8486529193584326639668) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145137) (lf 1044959918186889238) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731791) (lf 1134993975837704197) (lf 8560118003799113007142) (lf 2214731791)) (node (lf 12148170915) (lf 14362280022) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 8486466146488078221370) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496542763149099064) (lf 124809469362224) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825475609) (lf 138546787041287) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 1080987066475216926) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 131956025802836) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162391) (lf 999887087601975308) (lf 3162391) (lf 3162391))) (node (node (lf 88253503491431971867082756) (lf 1144037459715145824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 8486340039101441851438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110232232) (lf 1022398488668962828) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457359) (lf 999887088138846228) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 1089590) (lf 7969822190140798730272) (lf 1253509)) (node (lf 1433647) (lf 1966134) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 5637783606) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056437) (lf 1022407286104293408) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 95666437537838) (lf 7305793455477668479024) (lf 11879587985)) (node (lf 134702591025301) (lf 16107995236) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048106303450790821912) (lf 9298194943326812946490) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980353213) (lf 1022431477239513148) (lf 16980353213) (lf 16980353213))) (node (node (lf 85232590957989897410068490) (lf 102263507845178) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 8264952087519248678956) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 138554572243028) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 7231799294908138962958) (lf 3178789) (lf 3178789))) (node (node (lf 30239724199971) (lf 98966650126366) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035937878814244998) (lf 131953072963630) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1044959917515800588) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 990906277163565076) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 7010555464011580047382) (lf 1204357)) (node (lf 7046832169) (lf 117659287601196) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1135039059170656302) (lf 15638012101) (lf 15638012101)) (node (lf 16175177933) (lf 1022407285298987028) (lf 16175177933) (lf 16175177933))) (node (node (lf 909820592747806859) (lf 15301927012) (lf 8560181050895361425440) (lf 909820592747806859)) (node (lf 131403384938639) (lf 125358016593996) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1135030259721961526) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1022424878559035428) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 98965106884660) (lf 8560262128882793775160) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 8264925058224903012382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126021967331868874) (lf 9298167931624653324364) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162371) (lf 124809469526084) (lf 3162371) (lf 3162371))) (node (node (lf 122608365592719) (lf 138547525812302) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564861) (lf 8265123224305089069100) (lf 1564861) (lf 1564861)) (node (lf 108203214782563847118798886) (lf 1080989269525037146) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 7969714093854136991758) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155205) (lf 3187075) (lf 828750296124751898) (lf 1155205)) (node (lf 3959808043) (lf 125356003328046) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 131953475567668) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1022408384944848918) (lf 16175194287) (lf 16175194287))) (node (node (lf 43433863667727) (lf 17046757502) (lf 7969840206738331500580) (lf 43433863667727)) (node (lf 11879686313) (lf 14630469716) (lf 11879686313) (lf 11879686313)) (node (lf 12544308436063486509076) (lf 9371864826031473524794) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800631) (lf 124809335062566) (lf 8523800631) (lf 8523800631))) (node (node (lf 7895918115861830975622) (lf 8926167094) (lf 990910678431367236) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 1026907583170592798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479638) (lf 131956696973390) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260685) (lf 1044959922616074328) (lf 3260685) (lf 3260685))) (node (node (lf 15100813471) (lf 131956026155098) (lf 15100813471) (lf 15100813471)) (node (lf 1450145) (lf 1080962878292787246) (lf 1450145) (lf 1450145)) (node (lf 66527500754985) (lf 1135039062794535012) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 7010609502809062080526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 10603446277) (lf 120960775290906) (lf 335889)) (node (lf 33538124849165) (lf 12080578612) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 1080990366486544436) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 124806381305882) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 783720902088310828) (lf 999903582021468198) (lf 3288473613)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1080983769819332666) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 882806688678707256) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 139647037456438) (lf 10805780631) (lf 10805780631)) (node (lf 1423205656064065580) (lf 9371972897029367824414) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 123709890961617) (lf 131956428505172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 7231952416195958210572) (lf 3293463) (lf 3293463))) (node (node (lf 99517413499043) (lf 125352379449351) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 9371783754641110941742) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 1022407284762116108) (lf 893003) (lf 893003)) (node (lf 3260753) (lf 990882087907393556) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384593) (lf 12483338298) (lf 990895282852429856) (lf 1384593)) (node (lf 61026184060967) (lf 112162668904506) (lf 61026184060967) (lf 61026184060967)) (node (lf 101553310987325458780586000) (lf 16106766390) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 1022418281220735008) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 95666437734446) (lf 990906279042613296) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 16108011622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 1144016568390189114) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 1044959920737026108) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121435) (lf 112159112200268) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638307647519) (lf 1144008871808253996) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859779) (lf 1144052852273938516) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 720654007852548110) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 10603839518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1080981569990737966) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1022405085873045518) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 792716001010728982) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 120956345597974) (lf 90119)) (node (lf 1035923583082487942) (lf 16107421726) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 8486511175887282241582) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1022420479036063758) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 638981) (lf 990896382364074016) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 123157785346106) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 16106815542) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056371) (lf 1022431475360464928) (lf 2056371) (lf 2056371))) (node (node (lf 3422740499) (lf 95666438078510) (lf 7010609525898806263864) (lf 3422740499)) (node (lf 31339772796967) (lf 16913399932) (lf 31339772796967) (lf 31339772796967)) (node (lf 1558312547387064394) (lf 1008918473160163404) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114718431) (lf 1022435875420307518) (lf 17114718431) (lf 17114718431))) (node (node (lf 34636696870935) (lf 1144026464598868044) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325087) (lf 9371783753541599313964) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 9298167937122211463254) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 882783596853805070) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3482023) (lf 7010609507207108591638) (lf 1597575)) (node (lf 15637749927) (lf 16107536428) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1035926877187260468) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 1022421578950361108) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270329483268) (lf 1966213) (lf 1044957170078908448) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 139651667968076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 131956831207478) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 124809469263908) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966046916740) (lf 1035926879268028468) (lf 990906279847919676) (lf 98966046916740)) (node (lf 66524279136309) (lf 837756396002263070) (lf 66524279136309) (lf 66524279136309)) (node (lf 123160135155916) (lf 1144046260438679628) (lf 123160135155916) (lf 123160135155916)) (node (lf 3514795) (lf 124809469542470) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552427150) (lf 125353251864660) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564849) (lf 1080989266438029356) (lf 1564849) (lf 1564849)) (node (lf 128108608413863) (lf 1080989269927690336) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 6936723447322287325198) (lf 3309881) (lf 3309881)))) (node (node (node (lf 188423) (lf 3441021) (lf 122056528363546) (lf 188423)) (node (lf 11745452195) (lf 12080037940) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 1135006070466052148) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194345) (lf 1022424877619511318) (lf 16175194345) (lf 16175194345))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 6789194543922755797030) (lf 6420178585566483398790)) (node (lf 8855234388183685070992) (lf 983124) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511405016791359471638) (lf 1135009369000886330) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 1022421580829409328) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 125351036895239) (lf 999917878491414608) (lf 1677910037)) (node (lf 1126004373065261226) (lf 1026907583170641950) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1843297) (lf 1144052852273938510) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 5903597691702104670220) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 131956428808288) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 95663149203502) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 1144046262183510118) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 990906276760911886) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869320014184452) (lf 11543085063) (lf 6789149504627947126816) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 639030) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 9372080995515052818484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 124808529051674) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 94566926155820) (lf 7010591507102250238000) (lf 9731956877)) (node (lf 33538661720085) (lf 125359358771296) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 1080987068354265146) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 124809335210040) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 981886982274367546) (lf 14563877013) (lf 14563877013)) (node (lf 12685058221) (lf 1144046257351671838) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 125352379449428) (lf 15101272273) (lf 15101272273)) (node (lf 3178785) (lf 122060555780108) (lf 3178785) (lf 3178785))) (node (node (lf 125906229469349) (lf 138554572333180) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1008901980485697582) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 1022421578413490188) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 990893083023835156) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 7231844335302459260950) (lf 155659)) (node (lf 3288670247) (lf 95669054717996) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 8486529190285791756334) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 1022431474152505358) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 14362402902) (lf 990899680899006496) (lf 1812062219)) (node (lf 97318524510351) (lf 12483231802) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080987069898653896) (lf 1035945568885194806) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056518695862450) (lf 138003608764448) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 1144009971924451374) (lf 999902483717783608) (lf 14161191059)) (node (lf 31339772698647) (lf 139654889193596) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350227) (lf 112158239785036) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089201) (lf 122058542178366) (lf 2089201) (lf 2089201))) (node (node (lf 105014166282391) (lf 119852807864327) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325151) (lf 131952938696748) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 1080990368768245846) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211569) (lf 122055320354830) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3506547) (lf 7969885235038023893014) (lf 1597587)) (node (lf 12416589993) (lf 98967723868206) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1080966177230372916) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 1022435872601735188) (lf 8523735143) (lf 8523735143))) (node (node (lf 774698310208405636) (lf 1089656) (lf 8560081973902582349860) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 15301640270) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 16107110454) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1022420480646676518) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 1135006071204577332) (lf 990906279982137406) (lf 84022336846697872777953286)) (node (lf 11511025036863824265240) (lf 837756397344473118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025195735) (lf 138546787287118) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 124809335406672) (lf 3211529) (lf 3211529))) (node (node (lf 1297054836638023696) (lf 138547391594580) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1548473) (lf 9371981911925203976236) (lf 1548473) (lf 1548473)) (node (lf 9076843046387410583718) (lf 9371981940512506298464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 6936768483318561112078) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3359103) (lf 855775192826560538) (lf 1237127)) (node (lf 12550758539) (lf 12080283700) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1080987067951611956) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177937) (lf 124809334931478) (lf 16175177937) (lf 16175177937))) (node (node (lf 783713206178758790) (lf 1026907585519583262) (lf 8560081975002093977638) (lf 783713206178758790)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1035930175722389562) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164280) (lf 1022435874480783408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 16106569735) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504365) (lf 963857189729648670) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556703776) (lf 117655797940308) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277077) (lf 999877191997177868) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 1135030260326170720) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1135002771930923054) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 1144052852273938552) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342663) (lf 122060555796494) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 12080021511) (lf 7674638256163890004000) (lf 1384583)) (node (lf 8707709976289488486540) (lf 15033172022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182758551622) (lf 1135009369000722486) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 16846127130) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 94566926450732) (lf 999902483180912688) (lf 10805715085)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 9371972912422530613306) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065690684) (lf 1022421581634715708) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738740763) (lf 1035930175722176517) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 1135033558256894036) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326241) (lf 6124994650483552600078) (lf 3326241) (lf 3326241))) (node (node (lf 8412526037914533249156) (lf 1144052852273938439) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1135002771931119662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 1022435872064864268) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 990895282047123476) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 8560009908611962896406) (lf 548899)) (node (lf 3825541157) (lf 112161729380396) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9298194936729743179822) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 1044959917650018318) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 15033491552) (lf 7969885240535582031904) (lf 13624254603)) (node (lf 131403519221903) (lf 13690896460) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898621072) (lf 131956025802806) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121131093) (lf 1022418281489170468) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 98964972617780) (lf 990900782021263416) (lf 1220629)) (node (lf 34638307581975) (lf 9371720695450234617886) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967399051474) (lf 8486466156383682871372) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2072801) (lf 1022431477776384068) (lf 2072801) (lf 2072801))) (node (node (lf 105014031999119) (lf 9060679758) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 1135001672419541036) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 8486511200076538052698) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 7010483402019495477262) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3424633) (lf 8560262110191096102934) (lf 172037)) (node (lf 1400875) (lf 11677581358) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 124804636295190) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 16912539772) (lf 990893084097576996) (lf 1171471)) (node (lf 11879702701) (lf 16912449614) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486623812) (lf 1144052852273938486) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 1022431475763118118) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171548823) (lf 112159112134710) (lf 122060556189758) (lf 118208171548823)) (node (lf 101716906541208) (lf 9297996769550045495326) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245099679) (lf 1026943867054456910) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 124809335472216) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455625232) (lf 1026940570734198874) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 6862999539014284247086) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498697) (lf 1035953266674679908) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244349) (lf 6936804512115580141582) (lf 3244349) (lf 3244349)))) (node (node (node (lf 139271) (lf 3473791) (lf 972881979022753818) (lf 139271)) (node (lf 33538393350181) (lf 125356405981236) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1080989266974900276) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789224625) (lf 124805307432986) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 1134993975837704199) (lf 7010609516003201613862) (lf 3288473615)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1080981570796044346) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1044959919931719728) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 138547525812278) (lf 5972959257) (lf 5972959257)) (node (lf 1423171021246464044) (lf 9298167906335885885470) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025179345) (lf 1144034160575987796) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 999889286625263628) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 1035953267547095140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1080966176827719726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992018976014504) (lf 1022399588180606988) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490127) (lf 6493992585651732906004) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 442375) (lf 999900283083882528) (lf 1384581)) (node (lf 26941189349415) (lf 983094) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 119852807864374) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1022408385615937568) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 95661135872007) (lf 990899681972748336) (lf 14027071633)) (node (lf 103915996881045) (lf 15301804132) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 9371981919621785370682) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9335178535360133824700) (lf 1022435875286089788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 1135009369605242938) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 1080962878158569516) (lf 34638576082975) (lf 34638576082975)) (node (lf 811043) (lf 139654083887188) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 7305586271203111387150) (lf 3195173) (lf 3195173))) (node (node (lf 56628540203047) (lf 10603642910) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1135002771931168814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 1022398488803180558) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 999913476418306068) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 7010591492808599076886) (lf 1597573)) (node (lf 7046897705) (lf 119858310889516) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1144046258425413678) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 1022408384810631188) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 15435874309) (lf 990906277968871456) (lf 1155085)) (node (lf 7010555477762724118670) (lf 126457528238156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 1144037459110920246) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 1022425978070679588) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645284720644) (lf 963869285229969460) (lf 122060556140600) (lf 10182981059645284720644)) (node (lf 93696104730988573316399126) (lf 9297942726354516951070) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977997) (lf 1080989268585513036) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195139) (lf 1044959921273897028) (lf 3195139) (lf 3195139))) (node (node (lf 855771900802154638) (lf 139647037456462) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819308721) (lf 1080983768879808556) (lf 12819308721) (lf 12819308721)) (node (lf 108203214755541699262988326) (lf 1080990369036681306) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178809) (lf 990879888481452046) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1220741) (lf 3219847) (lf 855771894291628058) (lf 1220741)) (node (lf 11745468587) (lf 16107552814) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1135006070466002996) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 1022413882503069718) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 810734803405406238) (lf 990895283120865316) (lf 81604190059559036492267526)) (node (lf 16174686381) (lf 15033172052) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 102260219166778) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 124809469280294) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 9060384822) (lf 999917877686108228) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 86869472296990) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008928926708973726) (lf 1135032458745249870) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293453) (lf 15235530972) (lf 3293453) (lf 3293453))) (node (node (lf 1008894837821472912) (lf 119855693889626) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 855787295642878112) (lf 9297969756748374245422) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66527500738633) (lf 1144046262049292388) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 990895281644470286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 10603446279) (lf 14899970074) (lf 598033)) (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9371981916323250487348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 124806918242330) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 810742499852582956) (lf 8560262118987189125158) (lf 5435957261)) (node (lf 31339638579221) (lf 16107913306) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 9298140900131284402234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 1022424879901212728) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 102263507501114) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 1080990365010149406) (lf 12685107381) (lf 12685107381)) (node (lf 15101305049) (lf 1135030259721961556) (lf 15101305049) (lf 15101305049)) (node (lf 3326231) (lf 999902480764993548) (lf 3326231) (lf 3326231))) (node (node (lf 125905692565667) (lf 1135033558256893959) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 8265060175009817395246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892971) (lf 1022408384273760268) (lf 892971) (lf 892971)) (node (lf 3342673) (lf 6789194534027151147028) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 12482723847) (lf 999902482107170848) (lf 1646737)) (node (lf 34637904994319) (lf 12482887738) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 138546787237942) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 1022420480244023328) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 95666437783598) (lf 999913478297354288) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 15436021862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 9372080998813587701818) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141374) (lf 1022424880303865918) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18144022421519) (lf 1026932874152804428) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 8264979109117012951084) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 8265123247394833252438) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 747675606019424270) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427555) (lf 10603888670) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 8265123225404600696878) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 1022407284896333838) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 828744798566563862) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 122055857225750) (lf 155655)) (node (lf 1035923583015338118) (lf 10604183582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1080987067548958766) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 1022421578547707918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 1105998) (lf 999903581618815008) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 125356808634426) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579089) (lf 138546787287094) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 1022435873407041568) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 1135002772669693998) (lf 7231970454783723536440) (lf 5570224147)) (node (lf 31339772796951) (lf 17047617662) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558312547387064346) (lf 1026932871938080844) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114587327) (lf 120959030550590) (lf 17114587327) (lf 17114587327))) (node (node (lf 34636696870927) (lf 9060384846) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 8265060173910305767468) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 8486529212276024311894) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 891790796242763790) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3359091) (lf 990895282181341206) (lf 1204363)) (node (lf 11879653541) (lf 11543707692) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 131953475371060) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 1022424877485293588) (lf 16980484269) (lf 16980484269))) (node (node (lf 95117487743115) (lf 1966087) (lf 6789194542823244169252) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 14362001486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 126451891093558) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 1044959919126413348) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966248267908) (lf 131953476018228) (lf 990910677894496316) (lf 98966248267908)) (node (lf 66524279136297) (lf 86867056181278) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499295962) (lf 123151745450062) (lf 138553499295962) (lf 138553499295962)) (node (lf 3547567) (lf 1044959921408114758) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 126452763508820) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 9298185928430976794668) (lf 1564833) (lf 1564833)) (node (lf 9076870068535266394310) (lf 9298185957018279116896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326265) (lf 990883187016384526) (lf 3326265) (lf 3326265)))) (node (node (node (lf 319495) (lf 3473789) (lf 1044923081459761178) (lf 319495)) (node (lf 12550791339) (lf 102266661453876) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 8265105214304626065460) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194321) (lf 1022425977131155478) (lf 16175194321) (lf 16175194321))) (node (node (lf 711647915559436422) (lf 918821194462494750) (lf 6936768496512700645414) (lf 711647915559436422)) (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1144016568389845050) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 1022424879364341808) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 126452763508790) (lf 122060556337232) (lf 2214797335)) (node (lf 1126003273486450858) (lf 86869472346142) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332287299617) (lf 1008923970718318676) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 6124958620587021942796) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 131956428505095) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1008901980485500974) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 1144040757646000230) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 999913476015652878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1106053) (lf 11543830572) (lf 999890387479085088) (lf 1106053)) (node (lf 6936768500368374268044) (lf 688182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 102259816349750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 118753900298266) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 981879285692973100) (lf 8560118009296671146032) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 126458870415456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 9298167921729048674362) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756268) (lf 138003474743352) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416458905) (lf 1026922976333217797) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 1144001175227400222) (lf 16980091061) (lf 16980091061)) (node (lf 123709622460577) (lf 1135032458745249876) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 5903624714399380570126) (lf 3211553) (lf 3211553))) (node (node (lf 125906229502117) (lf 138547391594616) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1026916379263615022) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 1022424876948422668) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 7010609506107596963860) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 7969714098252183502870) (lf 286731)) (node (lf 3825541159) (lf 98967589650476) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1080989266572247086) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 1022435872199081998) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033287691) (lf 14630838362) (lf 999906880153747488) (lf 5033287691)) (node (lf 105015240155303) (lf 138550948364346) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 131955757334582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 1044959918857977888) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 98964972421172) (lf 990896383974686776) (lf 12013723795)) (node (lf 34638307680295) (lf 6641602572536254922782) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610379350219) (lf 1135019264605585484) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089185) (lf 138003609010238) (lf 2089185) (lf 2089185))) (node (node (lf 122606352326807) (lf 125351037091847) (lf 122606352326807) (lf 122606352326807)) (node (lf 105015911243935) (lf 1135001672419491884) (lf 105015911243935) (lf 105015911243935)) (node (lf 8707908163813707907236) (lf 1135039061855010902) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244337) (lf 6493974567954688507918) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3252619) (lf 990900779739562006) (lf 1597603)) (node (lf 15637815465) (lf 11677384750) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 837768494790950964) (lf 5302214667) (lf 5302214667)) (node (lf 7449927759) (lf 124809334915092) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 983047) (lf 7010591500505180471332) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 15435874382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 138554572242998) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 1022421580158320678) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 1144013269854748677) (lf 999913479236878398) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 8412553054010376405022) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025195679) (lf 1008923970718318670) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227913) (lf 124809469624400) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884619280) (lf 117655797940229) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685025441) (lf 1144046258291195948) (lf 12685025441) (lf 12685025441)) (node (lf 9076870067985174806694) (lf 131956428701792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 7674638246268285353998) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3383707) (lf 855780690384781338) (lf 1368199)) (node (lf 6862972516324592599178) (lf 117659824472116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 9298167918430513791028) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177905) (lf 138003474464790) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187857) (lf 86869471903749) (lf 7010591501604692099110) (lf 1187857)) (node (lf 3691405331) (lf 126458199326806) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 131953878270010) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 124809335144496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 8926462006) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 1080983767940284446) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401054597152) (lf 1144031961552699476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 999881590043754508) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 1135030259721961479) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1144009971319881774) (lf 55531042054213) (lf 55531042054213)) (node (lf 8855486620552901755048) (lf 124807724097604) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457357) (lf 1044957168870948878) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 12080701492) (lf 999895885037305888) (lf 1646727)) (node (lf 8707709974640019669132) (lf 15301640246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551566) (lf 1144016568389681206) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111830139851395718072385586) (lf 16846143514) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 990896383437815856) (lf 11879456909)) (node (lf 101716973625493) (lf 139653010145376) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 1080990366889197626) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020088513050675347516) (lf 1022424880169648188) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738707979) (lf 1035930175722176519) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148527) (lf 9371729710346070769708) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 1144040757645852756) (lf 827491) (lf 827491)) (node (lf 3424547) (lf 6789077437138304417806) (lf 3424547) (lf 3424547))) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1008901980485746734) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 124809334849548) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 999902481301864468) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 990883187553255446) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 11543363628) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 9371981913024715604014) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 1022399588717477908) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 15301910628) (lf 990900780410650656) (lf 11476787339)) (node (lf 105015105904783) (lf 119860458373196) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609772716176) (lf 1135026961187029046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131061) (lf 1022420480512458788) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 98965106835508) (lf 999913478834225208) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 783713201815928862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967399051466) (lf 963882478497087564) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1974497) (lf 1022435875822960708) (lf 1974497) (lf 1974497))) (node (node (lf 122606218043535) (lf 138547391594574) (lf 122606218043535) (lf 122606218043535)) (node (lf 1144019321196232862) (lf 8265105209906579554348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 9298167939321234718810) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 7231844330904412749838) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3449251) (lf 122060555862038) (lf 303109)) (node (lf 3154485291) (lf 11677630510) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 98961684283444) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 1022405086409916438) (lf 7449731119) (lf 7449731119))) (node (node (lf 25840603766799) (lf 17046683653) (lf 8560118002699601379364) (lf 25840603766799)) (node (lf 132503030849709) (lf 17046683726) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623764) (lf 1080976073237823546) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 972868785621631014) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171532435) (lf 8926117942) (lf 1044957172092174398) (lf 118208171532435)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 131956428505166) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 122060287008856) (lf 3195149) (lf 3195149))) (node (node (lf 10805829785) (lf 1026940568519524359) (lf 10805829785) (lf 10805829785)) (node (lf 1515697) (lf 8264952088618760306734) (lf 1515697) (lf 1515697)) (node (lf 57731273498665) (lf 9298194966416557129828) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277117) (lf 7010591488410552565774) (lf 3277117) (lf 3277117)))) (node (node (node (lf 204807) (lf 3506559) (lf 122058541875226) (lf 204807)) (node (lf 26941055082509) (lf 126455917625396) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1026919679140855860) (lf 130306155323533) (lf 130306155323533)) (node (lf 16174948529) (lf 124805575901210) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957263) (lf 1134993976576671774) (lf 990895283255083046) (lf 5435957263)) (node (lf 12550824099) (lf 139652339056726) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 9298122885732774887482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 1022420481854636088) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 139646432886789) (lf 5973155865) (lf 5973155865)) (node (lf 11658900734477227950124) (lf 8486529181489698734110) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123710025113761) (lf 1026943867054456916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 7010510422517748121612) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414891845003001860) (lf 1035953267681312868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 837765196256067630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 124803965206540) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 7010501419716539875348) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646725) (lf 1105974) (lf 8560118000500578123808) (lf 1646725)) (node (lf 34637904994343) (lf 16912449590) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 123151745400886) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 1022413883174158368) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 837765197128482862) (lf 8560172052492199690288) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 138553766936676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687688) (lf 1135039059975962682) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089087) (lf 124809335242812) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454295) (lf 1135009369739460666) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705583) (lf 9371756731943835041836) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 138546787582036) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 990874390923231246) (lf 3227941) (lf 3227941))) (node (node (lf 88858040197222780681601030) (lf 102265185058846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 8265105211006091182126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 1022399588314824718) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 122060555845652) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 7969822184643240591382) (lf 1138823)) (node (lf 11342766245) (lf 123156845821996) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1144009971320422446) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 1022413882368851988) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 15435874311) (lf 999913477223612448) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 16107798604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 1035953265466703926) (lf 5704933443) (lf 5704933443)) (node (lf 7852564565) (lf 1022431475628900388) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 981883683739484212) (lf 1044957171689521208) (lf 99516071190675)) (node (lf 1515577) (lf 9371729702649489375262) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 1080990368097157196) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 1022431477910601798) (lf 3227907) (lf 3227907))) (node (node (lf 999887088878010510) (lf 123151745449989) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819308705) (lf 9371927868729675431980) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563297027211302) (lf 9371981937213971415130) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 999887087736193038) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1351813) (lf 3375485) (lf 882793492458504218) (lf 1351813)) (node (lf 11611234467) (lf 11677925422) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1144013269854961716) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1022418280549646358) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370651179753903570950) (lf 86865042718725) (lf 999902482375606308) (lf 81605370651179753903570950)) (node (lf 132503030833297) (lf 15301640276) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 963872580610670650) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1044959919260631078) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191877664902) (lf 119855693643830) (lf 122060556238916) (lf 963857191877664902)) (node (lf 94905178124557991190806554) (lf 1134993975838097438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621479582) (lf 1144040757645852750) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162383) (lf 16846143708) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1144034160575987717) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9371756733043346669614) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 1144039658134372452) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 7969849201842958352398) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335897) (lf 10604306462) (lf 6789140497428692369440) (lf 335897)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 131953475911732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 124807186710554) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 94566925910060) (lf 122060555993126) (lf 3288604689)) (node (lf 33538930286629) (lf 14630715482) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 9371927876426256826426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1022425979412856888) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 102259816349703) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 1035914783767707678) (lf 12685107373) (lf 12685107373)) (node (lf 15101305041) (lf 1144037459110920276) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 999903580276637708) (lf 3162395) (lf 3162395))) (node (node (lf 125906229436579) (lf 1135033558995271782) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 8412634127599762243630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909411) (lf 1022413881831981068) (lf 909411) (lf 909411)) (node (lf 3375445) (lf 6936768486617095995412) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384601) (lf 12483354682) (lf 7305766425083811184672) (lf 1384601)) (node (lf 34637770743823) (lf 12482936890) (lf 34637770743823) (lf 34637770743823)) (node (lf 12396644407632502259728) (lf 139646433083446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 1022421579755667488) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 981880385204600878) (lf 990910677089189936) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 138553901154406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866572952) (lf 981896874993238092) (lf 123159866572952) (lf 123159866572952)) (node (lf 1720444884832075838) (lf 1022425979815510078) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 34636831121431) (lf 1135019265209892940) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672799) (lf 8412553061706957799468) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1080983771698380886) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 792711602964217870) (lf 3211559) (lf 3211559))) (node (node (lf 783718705347707014) (lf 123155906297886) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 8412697177994545545262) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1022408384407977998) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 855766396733440022) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 6789122477532624715798) (lf 286727)) (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 9298167915131978907694) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1022424877082640398) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 1089620) (lf 7305793446681575456800) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 126456320278586) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353737) (lf 139646433132598) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 124809335013408) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1144009971319816197) (lf 7969840217733447778360) (lf 10134659219)) (node (lf 34638441930791) (lf 16912449656) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547386998810) (lf 1035940071327039564) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 9408965512754617893054) (lf 124809335259198) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 34636696838159) (lf 117653516173319) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9298077842039919706156) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076771388835266596) (lf 1080989269256601686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 972855590743392270) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3391859) (lf 990896381692985366) (lf 1335435)) (node (lf 12416524453) (lf 138550008840236) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1144013269854765108) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 1022425976996937748) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 1966215) (lf 6936768495413189017636) (lf 112711552835723)) (node (lf 1450033) (lf 14630469710) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1135033558256894006) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1022413883576811558) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 98964972961844) (lf 122060556173372) (lf 1237015)) (node (lf 66524279136281) (lf 1134993975837900830) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520908) (lf 125351037141070) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3383707) (lf 1022435876628267088) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793625) (lf 16107216980) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685090993) (lf 9371972904725949218860) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394278) (lf 1080990369439334496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 999890386271125518) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3506557) (lf 122056796831770) (lf 581639)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 9371909858729212428340) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194289) (lf 1022431474689376278) (lf 16175194289) (lf 16175194289))) (node (node (lf 783705509597364358) (lf 86870478929950) (lf 990888686185218086) (lf 783705509597364358)) (node (lf 3691421747) (lf 17046683732) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1008908577555513402) (lf 122610110881991) (lf 122610110881991)) (node (lf 66527500640313) (lf 1022425978875985968) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 16106569733) (lf 122060556402776) (lf 3825410071)) (node (lf 1126004372998078634) (lf 1134993975838146590) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556769360) (lf 1026938369496236116) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195157) (lf 6493893502061884063756) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 131956428824672) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 131953072717870) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 9372081023002843512934) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 990910674807488526) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187975) (lf 12080021509) (lf 8560036935707285307424) (lf 1187975)) (node (lf 8707709976289488486564) (lf 14362001462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139599) (lf 1008908577555300406) (lf 44535523139599) (lf 44535523139599)) (node (lf 811091) (lf 124809065988122) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 1008900883591462956) (lf 7010609521500759752752) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 16107962464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 9371954898024021098554) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 124809469427768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563942553) (lf 1026922978548154426) (lf 14563942553) (lf 14563942553)) (node (lf 16980091053) (lf 783720896786710572) (lf 16980091053) (lf 16980091053)) (node (lf 15101272225) (lf 1144039658134208596) (lf 15101272225) (lf 15101272225)) (node (lf 3244321) (lf 675618011176157198) (lf 3244321) (lf 3244321))) (node (node (lf 6641602578041397330052) (lf 138547525812344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1035923578652573742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1022425976460066828) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 7231970434992514236436) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 990879889018322966) (lf 548875)) (node (lf 7046766631) (lf 11543167020) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 9371972905825460846638) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 124809334865934) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 15033171973) (lf 8560172043696106668064) (lf 9597722763)) (node (lf 97318524477583) (lf 139650460008506) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823225868432) (lf 1135024762163740726) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 1022408385884373028) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 837768495663366196) (lf 999903583229427768) (lf 14161207443)) (node (lf 34638307680279) (lf 6862963501421172195358) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 1144026463994544204) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980517089) (lf 1044959920871243838) (lf 16980517089) (lf 16980517089))) (node (node (lf 122606352326799) (lf 16106766341) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866543) (lf 1026915279752036396) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 1144046261109768278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 6789122473134578204686) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 990906277297782806) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 102266258800686) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 9297996781644673400884) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 124809469132820) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891447050372) (lf 1106040) (lf 7231952429390097743908) (lf 918828891447050372)) (node (lf 1369121227842846736) (lf 1966158) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48933972369429) (lf 139654083887158) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1022424878693253158) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 1144013269854748679) (lf 990910678028714046) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 1080966175753977886) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 131956025802830) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260681) (lf 1044959922079203408) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455674392) (lf 1135024762902249558) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1548465) (lf 1144008871808794668) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 1144046261780856928) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 990888684574605326) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3408255) (lf 122058139172890) (lf 1630343)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 9371954894725486215220) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145169) (lf 124809469149206) (lf 16175145169) (lf 16175145169))) (node (node (lf 1140973581) (lf 86870479274014) (lf 990893084231794726) (lf 1140973581)) (node (lf 12550840499) (lf 16107880534) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 1135009369000935482) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 138003474677808) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893717) (lf 138547391594550) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 9298140884738121613342) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 1008926169741606996) (lf 15101321437) (lf 15101321437)) (node (lf 3326229) (lf 6493974566855176880140) (lf 3326229) (lf 3326229))) (node (node (lf 55528894341157) (lf 1135030260460388448) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 8264979110216524578862) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 1022395190134030348) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359055) (lf 122055723008020) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187973) (lf 442373) (lf 8560081971703559094304) (lf 1187973)) (node (lf 8707709976289488437388) (lf 15435874358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758518798) (lf 1144026463994478646) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2023669) (lf 127558583386138) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 810743599364210734) (lf 999903582692556848) (lf 14026940557)) (node (lf 134702591025317) (lf 126459138850916) (lf 134702591025317) (lf 134702591025317)) (node (lf 103971162662587912732344344) (lf 1035930176930496570) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549853) (lf 1022425979681292348) (lf 16980549853) (lf 16980549853))) (node (node (lf 10404369013426299748362) (lf 131953878671418) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638576148511) (lf 810742496564248620) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 16107110484) (lf 843875) (lf 843875)) (node (lf 3522851) (lf 7010438366023221690382) (lf 3522851) (lf 3522851))) (node (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1026916379263664174) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 124809469067276) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 999903580813508628) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 6936768487716607623190) (lf 1138821)) (node (lf 3825606697) (lf 11543412780) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 131953073258542) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 1022405086275698708) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 15301640199) (lf 999907979665391648) (lf 13624270987)) (node (lf 105015105872015) (lf 123158993305676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1144034160575987766) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1022421580024102948) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981044251920580612) (lf 98964972666932) (lf 990910677626060856) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 783713202218582046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241098) (lf 1080987069562224716) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139654890127584) (lf 124809335308356) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 122608365592727) (lf 138546787237895) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819341473) (lf 8412679162496524402732) (lf 12819341473) (lf 12819341473)) (node (lf 108203214782563847118798918) (lf 8486529214475047567450) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 7674566188674247294990) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3473785) (lf 1044957169407819798) (lf 565253)) (node (lf 3959791659) (lf 123156980039726) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1008905279020580916) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 1022407285433204758) (lf 16175194343) (lf 16175194343))) (node (node (lf 43433863553039) (lf 17046741118) (lf 7010609514903689986084) (lf 43433863553039)) (node (lf 16174686383) (lf 14362001492) (lf 16174686383) (lf 16174686383)) (node (lf 12544308434414017740820) (lf 9298077849736501100602) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 1022435873809694758) (lf 8523800663) (lf 8523800663))) (node (node (lf 711652314142883974) (lf 9060335670) (lf 990906280384790596) (lf 711652314142883974)) (node (lf 34638710399003) (lf 9298077834343338311710) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 1135030259721961550) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244301) (lf 124809469689944) (lf 3244301) (lf 3244301))) (node (node (lf 10805829777) (lf 1026940570868416602) (lf 10805829777) (lf 10805829777)) (node (lf 1515681) (lf 8412526041208705155118) (lf 1515681) (lf 1515681)) (node (lf 66527500755017) (lf 9371981942711529554020) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309885) (lf 999900281875922958) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204817) (lf 3539327) (lf 120960238354458) (lf 204817)) (node (lf 33538393350157) (lf 16107601972) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 9371972909123995729972) (lf 121509793800333) (lf 121509793800333)) (node (lf 8892402629997261095088) (lf 124805710135322) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 1144001175831429150) (lf 990896382766727206) (lf 2214731789)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 8265123232001670463546) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 1022421581366280248) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 139646432886791) (lf 10268893333) (lf 10268893333)) (node (lf 1423205656064114732) (lf 1080989265498505246) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101321377) (lf 1035951066443415636) (lf 15101321377) (lf 15101321377)) (node (lf 3277079) (lf 999895883695128588) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044227608580) (lf 125353252028516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 112713432342723) (lf 9297996778346138517550) (lf 112713432342723) (lf 112713432342723)) (node (lf 893027) (lf 1022405085738827788) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 7969732111551181389844) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253521) (lf 12482723845) (lf 7010609512704666730528) (lf 1253521)) (node (lf 26941189316623) (lf 17046683702) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 126450682937398) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 1130500274231050272) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 837765192095219719) (lf 8560181059691454447664) (lf 1204243)) (node (lf 9002857885867424759972) (lf 139653278580836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 1144046259230720058) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 124809469460540) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022454287) (lf 112155421147143) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705567) (lf 837764092583657516) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 139646433427540) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 999881590177972238) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 8412679163596036030510) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 124804099424270) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 720658405899059222) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 990893083158052886) (lf 1204359)) (node (lf 11879653543) (lf 125355869110316) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 9372080992216517935150) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 1022418280415428628) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 15436144742) (lf 999917875270189088) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 13691191372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 131956696973366) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 1022435873675477028) (lf 7852564533) (lf 7852564533))) (node (node (lf 83572884127876) (lf 1008905281503756340) (lf 7674701321951836094524) (lf 83572884127876)) (node (lf 31339772813353) (lf 6862999530218191224862) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218701) (lf 9371981929517390020684) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326211) (lf 1022435875957178438) (lf 3326211) (lf 3326211))) (node (node (lf 999903581619609750) (lf 123151745449991) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564857) (lf 9298167914032467279916) (lf 1564857) (lf 1564857)) (node (lf 131407277777095) (lf 1135039062123446362) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 8560009904213916385294) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1613957) (lf 3391869) (lf 972865486348091418) (lf 1613957)) (node (lf 12550774955) (lf 138550143057966) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386436) (lf 131953475616820) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 1022420479572934678) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 86865042718727) (lf 999903581887250468) (lf 96217938927759)) (node (lf 16174686377) (lf 15435874388) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788998) (lf 1035930175722340410) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 1022418282294476848) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191810515078) (lf 125351036895237) (lf 999917877820325958) (lf 963857191810515078)) (node (lf 9224227824150620029098) (lf 963857187447930910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465621446814) (lf 138554572243022) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211535) (lf 127558584336488) (lf 3211535) (lf 3211535))) (node (node (lf 87650737709102135901454371) (lf 1144034160575987719) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033746499) (lf 837765192095285294) (lf 5033746499) (lf 5033746499)) (node (lf 13282128667113555558440) (lf 9372081021903331885156) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 990896381156114446) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598041) (lf 11543085061) (lf 990882088712699936) (lf 598041)) (node (lf 97318390243469) (lf 12482723894) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1144046258828066868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 124807320944666) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 837764097616855084) (lf 1044957170481561638) (lf 5436088337)) (node (lf 33538930286613) (lf 138553095848026) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 8412724206189379584058) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 1022431476971077688) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 102263507550266) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 9298194927933650157598) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 1035953265466703956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 7969876222341210996748) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 1144040758250029158) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 95663149400110) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909387) (lf 1022418279878557708) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 7010591491709087449108) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646745) (lf 13691297868) (lf 7674701306558673305632) (lf 1646745)) (node (lf 34637770711055) (lf 117660227125306) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 123151745450038) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 1022424878290599968) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1026916381478387758) (lf 122060556075056) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 139653412798566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 131955086180428) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 1022431477373730878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121423) (lf 1135019264605519879) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 1080966176693501996) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 8486511197877514797142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 828740400520052750) (lf 3227943) (lf 3227943))) (node (node (lf 8486285992611741450374) (lf 125354929586206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1080983769014026286) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 1022413881966198798) (lf 2056395) (lf 2056395)) (node (lf 3375457) (lf 882787994900316182) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p30827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ba933c6330df31b4c37c52658d2e1824373c6d30dcd46ce15d823f04d1456e21591528dd31b4c37447d18472456a153c1ef054e0a0237cc6e723661be23d3c8230fa11bb637687a6a4c700e401e82b5047609a28c3d1870cd949860e78e94a4bf082475e5251a4a2018a92ec28b05220d1a92dc06324a2028a92cc6370b4d202e411880a88fb1dac23e472d905a1cb4031476b8fb606b43dc876aa4af11f43ebc7d700c5495634b86090ada0bec17c81cd069216143738841901220d4421475190721d42413c841104e19b2921c1ad232b490c3aa474790761d1a39ac735232a0ac2929cb75069a2e0a928d23f0e55493e3b381b2a49b03e4096524b82ba04da635c79f0f1912262448082979731ac5e58cb2a49321443cbc8350f2d20a641a88290cd91fb641687eca48f1d8c39ec8390e7949160d687ed248720b43b3524186da32ca91fc83b0e6948f61b88bcb86ea2f2a91dc34f069a236a91cc0f3010526de1e584b2936726dc4d98082a46f1f7425a472f80c61cbc3f7523580c611fc3ebc72d105a1f5a3bac82d0ee948ce0b48082a4630b0415f8082a45f0ad4916c63905411b968a986990bb21b92915c4a3078e0fba914d2150a2e181425584a9048208f4017522785ae0b548ee52258db20dc48fe52138d7e484a3f2c8350fc9488e07a8082a4431eec3d748139046204a8ddc6d906e246ea425c6d905960dbc19c46f990961e9c36a86f90cca0ce290fc8010a9148768be883c8a0f1b640b58506a437210440047cf907a21343e751c18ade470290cc6b50c561bda90bc0e7018948562fd86850a2d484e094831aa3b320148ec521183e60a1a8a5c6e122920d148a582d505ae4782907c4a10a051d7641c875ca41b1da4905c72f00c5452637086030492092c8a4479f905a1e7a3d1c7fd0f45482625084c0903f0c4414345a38b46173a393c7270ded17a640f85e8a3bf18e414e51bd8dc21a2416a82d723be1462620c6e10a261a241a347f38d323102390c721107d1c9e36b884b109e1c9c390883d0fe646f42ec86eaa3971b5c213860f2395481e370824507020d0a902c2450c091fc642687f0a3b31b5c28385050bbe476237ec6d50df9480e03d807f037548061d29132a3ff18c437e43418dc20d028fec6b90df52016369884b109e1c9c390883d0fe647f2391c723100946ae03191ab065947f628385050bb2197437251fb8dea1c5a8f8c4e1098113e630891f10ded13d627a807f09f1475637091d489b71b848e944d589b619f426a51f98c661b5435c837b0df147de36a86e50f0e47d636a86b50c561be28f9c22d0b9d16762b7859ca3e31e1c37551ef844608742c551ed8aee15ec0ff481b8e4e206c2f451eb8bd220f4426881a8ff31c8c3fc51e98c1e479e36a91e50dca45b641e87270fe2212c8b651e5885618c436a86590cba1bdc2488502a3c721043f951e1886e477e21a802ea3bb10cc217802ea3b71bdc248c4910fe520464088850a3b3198c37b51d78af215ec01751d587060d1a8e9c4a30a6614628e8c6b70ded1f3641187cca39f086c10a90aca39b189c8d051cb909e1c843f9884b0e4e20f4372865d0a05472636a86f8a38f15d4351861d0b1547160e48204a38709141504787a366212a392c7250f0d204641a8810a3830f942ce47e79026208c3f351bf8bd21fdc411881ea37b1b5c281865d0dd146ee1658338a373126425f51b78da61b9237bc6d50ded46d63f891b3909a20f23c2c8230f0946c63c2882310a546be0fe863d040146b602681fd0c7a462a8d5c7a10e5f208439742ff87820fc217ac03d043a07040f5426185ea19dc17f40ab8072098405541af829603ec08a81af23531d1c41d87648217128c28941098216042434551a7859e0cfa83ad07520d2086c8375075842e086483a51a5807605840415099838207a40f386a705f142460e081e8a113087c10e8266a10f421c1fd83f92111421e8488401210d423e8d2909907f2423a8d2c3ff080a421a8d1c40d081e116a82ec219042a41a412f905ca3431b8411f8604a33f01341108082a33b085c195519b8dbe463405691998476189c8cbc4310c09465641d878aa327013c2098082a3234634056862704cd463e20e864f0ba1463601c80aa8ee720ec3b9518b843a01340e08200851b0a34026821f04051f1641c87c48ddb1c9c41e86ec8f5b1b4c3d387ad0e4e1c8c41e87f90a0a141c32e85d90dd9462636a86b906fa1bfa8c3c829106a1eaa8c2c38322ed460e0838122a30301dc27b517f8932138425f517d909a1e9a8bdd1670a8d1246390884e8917122c03d8490888311d421284408b97172c28c517988ea152a8bbc6e1047e0d741a151598ada1a7c3069158a2eb0b3c17e517388ea45c627085468b1315d42c4434186820d0c33b85f30de545be36f84310a2d45b636a863108561bdc3318502a2d71b6c31184310de619d428b516982d60cf28b3d1510ffd459637585db0671458e1ec802ea2c31a6c30883510dcd457e36a86fb0dfa19642ea86e6a2bb213c3d4c8410f51456e1648338a2b3073c2c3515788ea151a8aac6d50fe21fcc3938721107a213c37285d50ded207636a8633046a1be42f4884f108220728a9c6d70936140a8a8c84d1095453e3708340a29b1c8c42a514b8a2e1a241a251498a2e172e25484ab005d17262e480810b95) (ReplayFast.packedGroup 6 0x20a425a82db0d994bb6204821b0faf1f5c23d52eb8d5a1a3c2ef52e98c121a5c8db52e7847e4b72972c09123194b8e0ec8266a5c3126c9675279886249e296fd2d50a914b761ad91a6a5b70f141ed52d987024a5a2efd1550a0617642ef92caa5af1e1c37b46a18d4220a2967c6990dca4554281884f259d4b5640087ff0e424544969d1b70baa1bda968d1510a064b3e2ef86f6a59b16bc1f185a4a5971bdc964c84f258f1c848db52c58c1246da95dd1ef257607f2961c72b25831ec42df52bf8f0e1b9a95ec63d0b494aee0e0858a87df0f041f752b9a50e11d493fd27f108d19b63f4866ca56f088c0fe52b5908e46da959d1e30a054ac634c9286a55f0f443dc8062a55b1b24955c7e1105d4aa618e82f6a54f1fe433652898c3a4a22937c3cf24dd4a963908830a547056c09b52a1845e173294fc6910b621b2a94ec4e1243f1b9490f529b8d1e139c37288310d994a6615082a30486080294bc245067d4a5606e92938e561e0c15752298c1648a2937d26f22c94a460f282f6a51f1844373528d843608343e946e5a3c61c84372528b825e1d4438f52898d461622943c60f236d49f6307927d250b46d48db527781d203228a9c42b24ee454a941c4e70a8d4a0607981baa4ff1c8c2a3527d894249ee2138502a4f3146c28852778fee1e9c2365275845a1732938c42b0a0549be25992698fbe1fd292ec61123ed496e34984e70d91495639587830561493630791f6a4530f3c2c1520f89ca1b228fec22d0ba146ce07380c8a33708d42f4519187820fca8b4c4e30d9145962139152a133011c938505f8062496a82ec6d324a9213636f922889f31b4c27c483b8da6459241cc04924dd1b9636986e48b971b7c2e54835807a4262419c039233520b601c919090570de482f482584364172411c6d922d11f4e2b787d290431b8492e47d18db21f4240cc0432499205e30d9268901b186c8d948098dae483a403c6d523f9166e2b7859a8b0715b42c14115806604522cbc56f0b2d074e01a81d283ab00d40ea41d1806a07421e9c03707a50f4601b83d087ab00dc1ea40a18062028204ec0310139027e018809e814700c4051412f808604ba096c043025904c602181308257010c09541198066046205dc041017502f602080bc83ef01140fb41f9808a07e20fac04503e9046e019811a83af00d40eb41178066045a1f3c04707cd0fa602383e88df71b5437d45998ade1662399c84d0e651f86426880c8fb321343f047bf90421efa3c0c8210f011dde41087768e73208439c478f90421e3a3a1c8210e851f2641087d88f7b20843e4471d905a1c723ddc82d0f791dfe416877e8eab20b43aa4749905a1d22398c7bb0e611e663dd87988fd3201c3f445e9904617a20dfc835037d1ff641a88328f2720d43c947df906a1f7a3e1c83510111ee63dc87c28fb71ee440c47cb8f721f6a3dbc7b90f951ec63fe88168f231ff43db47838ffa1e423bdc7fd0f051de63fe87788e3720ec38d476f90761ec238cc8390e311db641c877a8cdb20ac3364733904a19b20dfc76d037d1cc63b781be80c71ccc031472b8e62018a394c72b00c51c7e3948062802b1c7c00a471d8e3a005238dc71b0029026e1e7860b0d3a110c04d826d039a161a3d7c7af0f76215c8e451ff8daa47fa19cc6d906710cf636c833c86771b6419d46eb8da61baa281c6d70a05141636b85048a131b5c28445858ada16122c3c56d0b0d41fe024907ea497012c92552178092485a92cc57724b148ae027922aa45f08ec91751c5809a47128d6c21d235946be02691ae815703b405551ef8aea47ba17fc04f05fd49ce31891d0a3a71b7c8e9410b8dbe042a8d3c6e1234d424610e9090a31f08bc8c741fd809a07f20ffc04d03fd08060268200840b013410243f3809e0fca1fac04f07e90fc602783f087df013c1f747078dba1c1a101c04d040507a601e81e88a2b1b7c28a45138dbe144a1a3c6e1068d146636f85188a231b7c28845178dbe145a8b5c51d22d502be01c80ae815b00e405641cb8af6072a1e4c5790791048e01d8122823f00ec08f40c78092031a065c049019516b62bb85aca30700ec8c14139809604e209dc04b027504fe025813e827b012c09e40c980920322061c0490185031602480c4816300e405841218076048209bc04b026d049601d81248b1715d42c5458f8aea163a2d5c5770b5516a62bb85a88b4f15dc2d345a58aee16920f3c03d03cd07ae01e81ea83db00f40f643dd807e0f721edc03f07b50f8601f83e087bf00fc1ef433f8dc20cfa1a1c6e106850d163708344a2c31b4c8b0458d8aea16322c8c5750b211bce36d86f2a117012484552638c36498a90ac6df242947b602691ec8e331c6400a527181c20fec92b526f81860254936c0970c090f1e1f98579078e1a2a04cc68b022202628d8c5fd04960924345914d894a129c01740998bfa17ec04c91d68fa718ac2cc46ff8daa18c423686ff229a1f4a845c0e920ff025c062507d8092013414f505f8c6602e48c491b1050d36d62b6856f1b694106212847508d940f6845857f20bd402e83e8f9308d241fa7cacf952016060481e4f9ba082403c0c08f9a8ddb1b4c376526b91ba23641b688dea4cf15bc31786bd24d5486e1ba9266907f486c41f526b83e6166291dc039007a0d24934923b121e0d4446f52698576)) (q (ReplayFast.packedGroup 6 0x28aca108a4127de28fc9f88a3d0d5a46dca0185d5266f4f7c41752c5907a4544a174a0b947a508452093ef147e28ec9f886ad27da1c849888a310c32282c2d792c510a21ff4a1886c8a58b5084a168a4094174fb43908a3527e24f64962861114724cdc50553ed8d5a213c9f6527fa4fe4f62a01d3f114764584505861b0d5a4b1451c940b280650c62738a34a55318242d892a8a85f28f4a16c6ad27db4fb437b542b8c32195a90fc4e7243d50a641786cca84f1adc25085dea84b0e0c9985423a57e1bdaa10c70b1475142e344850b22920d1aa0fd1b7236a49c2a0ed1b7254a1b22a0dc5310e0d50660ad813c8fc31f8441e541787320d1a8dec519086e46f2927c72d249d5056310826aa8274b24939541189b6180c1a3540f8ffa1b22a06c43123a5502e15d823f06ba099c51681e514560c8c51e540986c60bdaa03c52b021550162959278a8074fc436654018e6e02729ffc0d90556027491f878a8b2f1b249558596a7fb47242f08338a7f71e4c3fe882905ce12bc36653f98d8e12ca9fbcd3523914fd64018546a7e708dc19c53f1947a1a3c51f93ef8e2228ea9f6c63114654fae35686f6a553214c428880b0ffa161436581cd25514fa633f82f6a7cf14ac26953e58cfe0d129f1c1e50c42099a9f0d15123914f7e8a886f6a7bb1a6c1a686e6a7b7459c37b53358c424cd29acc6e126b14f6634c91b68f33499c0f988150f320c6a3b5c10927a5119606881770355117609d810f821e0434345445988ca17c422e444d88b21134302447981be1dac23c53d785aa09241a253d5822a0cac3d1874c8e9f0fe41de81170e9e0f429e9c15f023d1de63bc87c0a7a316540fb53cf81be1d9c0d68173274d07e6189859503f14f363a8876d025607d40b9827101854f2e2f9860308c14f2607d81168ba3107c2e785910ba218542e748f78d4e16423adc7b70eb51e0e31d8706855b1cac3c182ac91e7242447b837111e512562298494802304ac00881f4a78f17ac2fb8460a6c7189c9b1474f8f721d3a9e2c16709f54f0e040807909254f061ff872ca77f17c43018266a77b0cbc1dd53bb8d4a1bca22ac44908aa18129dcc14f01f212f409753b781f2045a39dc1c503d5018610e81fc80bf017c02d806103a21de43a6873b276b0454005809ca767017c02d800d00224eca2b1c56309f94ece04e9389022d4ec618581bd03f11cfe91f873ea75f04549ca812ca74f023c07180c48cd3198433493a1a39245768ae8338a73b08940f5537b844e07a299fc17b028a4cfc08087410eaa04b29a8c5d5239119963328338a0d7034c068906aa67f022c05e531b81be03547c651918962292a87ec4071e5d1ec678f8eb70b2a3ce22e0c72b0f62170287cd0fd0a8a43e26d7d2a50dd136b620691909a6b1ff44284d17837a0742625c25f03d1301671882e31d492e5e34b91f6938f18243088b969387459c2a546efa6f6142c99f854f274e1bc4377851d274236bc6ac8d17240e36b45388c050d5a1a4c1be93770c66214c42887a70f2e1f943fe938d1b0234d421280b908e20f8c4e182c50cfe0b3c6258323062e4c6c36649c3938e270c370834526a208cc362939d1a694eb60f9882aa7432c14538937710a61e9c90393a0a757126456753a98c221baa9d3c54f267e1c5a9d2c16302494e8e11f8342a7432abc54e931314754e7e16b8344a73b20ac0f98da6a737126425a539981d602c29cbc115272b1d1c3a9537b8a9e4cfc9bd53938c66472299fc709267d3e4e0c08f92a7231e4c173533fa67e14c43828b03159e45dc5118b010c221a3c8db88430fca2b043588499267a29c29c2c4e1270a47c29c7c68f0dd14e3624c933ca51f1a64947538b8c164d6a9c4c7390e954e1e122834689e3482c3f784f0a70b15243ec87fea70718249a95381858e0c5a9bfc855108e1bf437d85d50cb246da9bec6ad26a54dee0b9853ca6f3073c34f8584a6ef0df4403537386fe4dca967c49b259d4dd61a687d0a6e718cc37e537186ba4be29b7c6990dd14db63578828a6d70d3452b5369847609aa9b3c23b05414d960d283baa6c708ec302433b82d60cea9b0c1cf05c94d7e304861117454d7624d8504a6b70f3c2c35359859e46c48d353578c1e4d4a948c6a725214d563479353a36e1e1c37d5351a3620d129a7c6c50d154d363538588a697178c2815349811e00ba1c4c63f07114d1e30891b6a68b18cc608532987024ca29a1c68f236d4d063189188a67f153c292533d82524cee27184c0a2ab1a6c8aa91d8a673055c09b53378d4e4cd60f2858aa66720449335331859e453a997c8050df5466e31a919aa65b092c1a1532b8d9a0c8c52b5329848a4b72993c69b0dd14c963fe86cca64702e431a8282a643175c8db531f8f661d2408a531d8e6620f298dc12709be1362906d20d0355484e1659212a633020498bc07d09f94c56359929aa62702e431a9040a3e312648f853118d1e4a1a987c60304d54c360ae813ca61703ac22f53098442080a983c07900fa06ea982c5af0b154b2e31892ca98d70cac63582b0a6070b3c17c530187461c1a818d03102f63f221c4c3890e0d4bde31891ff08ea4bdc82052ff8e8e1ca297ec1e50c42164297dc699250e46d48b252cf8d5a4b3a97cc23f067d4bde0bf854aa5eb0b3c34552f38d32138437492f1907e1522977c7df0ffa) (ReplayFast.packedGroup 6 0x1a1c2fe833f1df23b4c7878ebd1cde09d41838bbe86ab1a1c2fe8367067e1894133826b0aee15d42e482ed0ce61bcc2bd824f06aa0be40f582f50102081c24a879b11e62fb4a378ee897db2fb42bb85750b920554a5d8045187e38a47188e1d0812038492a4c3f8aee15d42e482df1df23bb436384b11add23ce7708ef305be38aa3cdcbed0aee15d42e4879b1dc23c9c79c8e2b1d6e3b2c781840901c20534022830728891e6e5f6879b1db6387c2588c3e8f3717f42fa829d0aee15d42e48155297e3c6c7698f0f1d7a3cbc201827511e60c1ca6443558c4a17f41b3826b01d600e413382ed0ce61bcc2bb857b049e1b8ca5b94c302be52449e981bb05b2007c01280f7040205cc04180ad07ee114c1aa879b1c7a39443638e488f3717f42fa829d29461a1c19f94c70f363b5475f8ea91dae396c13a8313177f0cdc5df479b8292010ca5186c71e363b4c75e879b1e5d53260709444a98f010c7708f271e2a3adc76581470f37038401b830b28890d56a51879b06aa3c9c78a8eb71d9639240708037008a53160a392548f3717f42fa829d1d7e3aa476b8e3d04ea0c4c5e4435582aa0cb43cd879d0ea21dbc1aa812b06120c2c75643559c7e38cc720833706a931562bb857506ce1c442e482ed0af639e47428e7f1d1a1b1c62a8d6f28c6385ca5b94c3040232aaa61c157020e047a655ce731cf238d41858caaa983063c15254bf8d8e3172610c30b184152f6a5e8e2105ba3862a5ec2df05c23a52a5dceab05be386a62ace7b1cf21a1c2ba86731ce20bdc16e8c54a97349540238e80a96f01f40ef8124892b157424a54b59de2151477942ed85da52ce2bb857529631c442e454af88a602b2a3fc5750aee51fc52c54ad842a083c74754ab806e00d474c54a78812101478942ed876e1c44176411b82361ca2a50c0d701be37a2a43d48715d1527e39687290e6e4ed63a393b482371d1c08d54978aea15dc7468dd71d0639fc21e8a9f29272a6c2d88a9885db18941b385fd05da0ed4133519188ae0f826a3cd471a95147e602919085db189433983670de60bb42ae851f08a6122a5f6c033006e389228fc5fd076a09aa176c3b5289a0bb416c82270a3e0d9c2bb857b049e08042bb86e317da3a347408e730b2a2be25f6d4a3293e2fb4a49946f1c61524e022946f029600cc06f8f2529420fec3c8872a938351bc737451f8c4a19cc1b386f30bfa270428f83b504ce5146176944c9a933cbc2a28f389383013c2fe85770af2157420783f3092a09b4135803d044e03d4a288d490105147e2bb857b0af20fc404082010c4a17f41b383b504d615dc2bc83f1081a10441fb807f00f60fd433986f30bea093ca5394a90a3e009405389c097db51bc75e49c5808a01046fe49c1a94612ec2fd8713073e148c8e98137295652944e289c08a3f15dc2bc83f100f617f42fa94a72952528c208840d07ea12ec1fb80ad0a3e1474384839f295a3a244e289c11c2e39cc73e94631cea09d45f649c1a93e2704a4b80df0066052c397872d0962524c3b38e6102f206b2a56d4a30aee15e41f8841107ee0fd429e84d102e652aca4f94a51382037c4e28033029606c2a55d4a31c2e3a0c7398e7d1c6a37e473a8033008a09d40a180d5055952a604780c6a94f0e7c14e5089a1120802a52d49f0a8a525aa51d4a31da6082c75e54a38432083c75354a186b23be24e0c0df1c5652840a989c50f1a2704396486d882221b2a50c0df05623872a4fd46f1e5d3a26744949d9e5a151479b549b9c561514714549999fe0f3c69452a18ca64a82713ce27097a3852a4bd46f1e7152562bb8d8aa927388c2588efaa923057c092548f9a16341c2d88d04a91b1654754546fa8de2c0262cc5b118b131562bf8c54a9171cf405d54898ec61d44095544d8aea15eca2654878aea15dca42cae50b622b8a6d3cee30d8e3cca6d1cda70b62368aa41cedf1db610f46ef5481804a02b2a3fca550b62294aa3ec57f1cfd51ee0a2812ca8f3011c0218e44a8ef037492a5475804a0482a39cabf0b622af26a4c15b28e1351e2ba85771a9216c46a354718cf61a142bb857907e21362a37c5750aee51b657c85b115e151ae2bb857b040151a674394679e56151479954658aea15ec11481eaa8c739fc2588e84a8c31284282545f8aea15e41ef486d8aee15e426383f290d321a44368082a8bb113c20a83dca8b70c2c71a54599d4a38c41708ee8a8af058409254559e46292a24ac0ef092906c639681b0a8a305a4041822b28a1514e17a829ca8a3089c134544f81de1232a26c22703d5512e42891f49e4739e473882e11c2d393e7918f37097a393aa24c0f50925511e35186f2a66b1a9c99a45a38826168a397c72f09dd511639587a32339510e2f585f30541510617a9437287f18842c445a38446168a4ecc6c70afe2762a1ec3c107bd06c63b381b0a87708841005439820e055c09d54378382079aa1ac0ed2319431613f90c4a8670b54124833ea86316b495b85a4a85f16441148588a85b04dc26d813aa817187c1ec8590a1d7189c1364f5b9eb642f412a90eaa61703cc98554038c3212041eb845ea7e319541dd53db89ce1ab49ed8548a7df012c02481a2a7db46f49efc5cb068d46f634491bc8b97180c124824b0b9528ee9928850941728ec5058715146d4b1635c91c89417508452092c51416))) (q (q (ReplayFast.packedGroup 6 0xbbaa87c3db2a1e0f7aa9dc0ef016149de0ca9276aa73010c0a4872ca69b079c9a681e8a94f039c06394a724d90a66123829924d954de0aa872ca767186c32b47bb806e1eec396800907a1017e9d9805eaa6b05dca4b55338bd617e413355318f1e1da2a97c2d1005d01860e08060aa5b03a4246552b8c32181291cc15924714bd637092f4aa53109421f552789ce1b3433184b28547103c1f8429b854617e414d54478c3a511aa92c8570df9548e28a8517094614faa8cd51908b554861a78a828b0f21144058586aa3f0adc916551d8952145aa8dc3b90cad4f7e344850b27bd44fe34794229f933f248a18469227d5466313918d08b1545e31b85a4a76f050c9db47efa4161fbc27955158c2a162aa89c5b10659544604380cf013d543e30f858aaa1b06f40fa550b88aa02b2a84c4110105534604594d0aa0f00c406f94db828a536aa82c047249d540e0c681baaa0306549d354ffa1ce0c2487054af81de52baa73c0e9018909be04494e684cb09942f9826ea9fb01dc19954fb8eb60fa2a7cd3a726cd53de0d993b50ec953d6012918ca9e710641ef54f188260fcaa1fc1e7287e07aaa77c45701595226a4481aaa9db04548d481aaa9d7039406254e981d646321e0c3c1081a0f6aa73c0db087a027aa72c089013d490e0a28175248604b23acc7a30eb1538e04780e3015953861149192a9bf106c2b284faa783011c9e042ef8212047a174c2ef05d21a2a9dad23f2769537603b807b09f9536e02181752419536602383bd255d535e17481eaa79308bc2e7409382964f22048c09101261812a6ac41b29a7057426584f6a86f0874a1b54d188d202f208bc033022d533e5428a53069a2bd21f3c3bd0b2a0f9aa66c0e323190a4e35884990d261b3441787d909850a2e14582930c09532e25e812ca99303ec17081148143095405047b3841a1ecaa63c72b0f460caaa62c07b00f20f7c01681eaa97f058c08f518180f646020eac209037a07520d8c0dd036152ee249848d295b186423154a7812a0a2c06343ef881a0fbaa4bc08b0175523625e8e50a90f37a42a28deaa8ff3c0c2a28efea67f034499f54459cce1514731539d8a8a3b8298bd4bd1d263b541718e1ea4bf03447055075a2a21bea715c4b11581314e70b814f1d09028e21e80db014523ce16f814d02291ed60a180f902551ece183832a8ef315d4629470fa94e3c6c2008f2e86b352b492f8ea486ab0b8c68b42ed8ca2172215cc153029638aa08bd20b0e96045a000c62506ce17f412786e305da0004a59870f0572099c3bc81510f660d547698e6f042e03744798e5120ea0d643da876f0f1e1d941558465035609c4709817301c6023c061507585b20b7c8c18e3091e705442bb810102ea06ac3b1875102560c2c8c58ebc8f670d5477c42b985da52cc3bc82b911e51c3e3d994b300020bb4312867306ce17f4343826d04d608945df82f911e64c5c38781f920e94c5e31283670bfa09b4135822529660bb4a3788f31dd147ce01e803904d941d67748ee128de521c32a85451dbd3156012811e987f482c36387a106591ece04094b305da1ecc3bc88f386ce52cc00082ed049e1b8c1aa86870bfa0d142ba857b1df239bc47981eb1d4a0b7452283a3066e3c3a479cef90d0e15d42bd867305b20bdc1ac8c4b0f6a37c439c889d81ae2096044809c8f671a1c2fe8367068a0fdc04094b300020bb431286730de615d42bb857b049e1b8c13388f303d60b643bc81510e2251bc77c8f1b1da639bc01b821701ba0d643d987b50f3e1cb43c7832d233a010c43d889d05561abc16583370f311de677483558e2251ba000c5750aee000441291f305da1894339836706aa1bcc2ad8825000207e41dc8778977f15d42bd939c904b15d4312867306ce1bcc1aa855b000207e434382ed05f217f42bd8267262e07aa3bcc6870ce60be473c8e7b1d1a385c16f947e83f3058c27e40018af215d4312867306ce0d5461f82ed0bfa1a1c2bd807b00fe020400081f904d6099c05681eb004a047c17c41f98836107c04085750af60ee474681f91896525a0fcce7b1cf21a1c33982f71ce20b74a3f400186aa106c208841f07ee02042bc85750c4a19cc1b38c3f05da17ec2fe86870af610e422f800105f207ac13383b91cfe3a047918e71077a3a3412788250afe075c3bc83d2800301b403a85790aea189433983670de60d5461f85fb0836117c05391d701ee156c27a8411083e0fdc040807f00f60bb42fa86870aee15ec12793a529860bdc625865700023ba476e8af904025232000c67b0d0a1374a3c84bb0bea17f42bb857b18aa080414e94a30f3617f42fa829d0d0e0d141dd81bb031e05cc0008ec11d8637fc7538e59060e09fc5df4001a8f232ac83a8147025a49543ac803700021dec7888efb03f23aba83ac6870bfa0d142bb8e3f1c6638e47208e45066e16546764cab81c2034c7054c55874a39fc73a90751d0638d401b80e1298930fe20b83de86ab15e42ba86250ce60d9c379835507be020417688f30aee15ec1008c3f077239e261fc62506ce19cc37982ed06aa23cc2fe86870aea15ec61f826d18aa089417c81ea98ab15d42bc94c307be106438883b919563a143638e8c987f0d9c31286730de60d545f6c5750af24642479c5fd0aea15e48c8826a86ab1c4c388870918aa0ee41d283548f37) (ReplayFast.packedGroup 6 0x5ac3fd55c38dae1bdc42895c3109d56863fe87df0d2612e4ad086c8ab5b1ccc3ee882f2b59571631195c4a46f1ac491b55ed85921ab49d0c3750c6608e49d052378d2612642718733246d57ae3e487a0a4d312d49348502abd3180c15055e782ee483240dc635084a206aaf2c21b2419578e2fc826aabc318542c45351a6a246da274c3d907910ca634984e906521b32aefd1b70c222872aeec6310ded576e2d887d2abb3186c13553798b624de22cec62b0b39486e1a782370c22486aaa8c377069a0b24aa5955127b94b363089352897f1ac427184990fca1ff425f92cd22d14a3e1a7928eaaa70d34aa9535fa6be46daaebc6730aea424417b4c4f986631349ab8c4eabab214440347c38c161f0aae9c6c30d155746299810a909708dc4254ba1970a2e7c5d0860f26f90776ac781dcab9f530c26c541b807a00ec17e535b8d86506a3e1c31d079e1a4c3e187df26b648a40e686c704c2044c25c413982ae04e2ae6c6330911553e31b954ea2cb476c8b2554f8b86553c2c455cb8ff24592ae4c23b0c36571e15a957cab8b147437955c39052478c9a55597a42a565c28b4be38c662f8a9f0d3e110794ff657592e915c51eae36f8639233119a63d5885127f917962f2866897c718c45f15553aaa61f42672c6392409335e66b8ce5259e339aaadc6392ab5570620b84fcab7f112c4215285a50a456a9c3c53507224e1aacbc4a90956565c3025305839a1a8c982539781f2050c9cb55b589c656d2adec3ed286156ee31d85a487271b0c31f8392ab7314dc38343938a6e0e4aac7c03f007a16420eec1dd2b1d56be1e595aeab6f18fc1c9c3930e0d26de34987df0ffa1b4436685af0cc626dc2c4526f893649baadac3e5097d4cee24c933aab6710c423055b18b5e45a2ad7c7df09654fe691483cf27f14db62b7936cab5b45a4ad5d5a1096556a62e19334ab4f0f042c451b5a36a4ba2ad2c5fb0d15478616891e0ab4754bc3455577848a0d1c16a82d72af217dc21b84352aee013401755a18b5e0f2c2c44781809a013c2d641f583ea1e043ab559d8d665672acfca9d257e2b3aacec2c70895566e0bb85030bce0a0a0ffc1c103fd4276acd85610aba4272acdd1450ad24282923d2470359566607d8114a72f4e5c09544b7806600dc25b41098212048aacbc247048600baacac60d0b0520d641a8260ab23128c345402d805a0f64a1751698d2645a2ac1c6932b0545a63589168aaff037c92153fb847655fcabe91ad04cd1fee36c87f50ff620a491085e50679112e34993fa878708ec1e18627047615d497e81e508950f0e2ba862125fa0f0cac841cb848607ec0e55593807a00e4132558f91ee563c2c5533b8d624ceaac8d2fd266a563e20c83daa32f18648cb558d87821632ac5c6c524b1555630985e8a04341ccaaa902086c308fc1678361068955b612283428b97172c8de83449b831a9cab64db99b7216c46e05387868e17e430187070cfa14621c7c38f270d0f0e1e18604ab130f0c1f0556d8c3e1624ab6858a83bb07740175587a85e55cc1ed558587860f6aac1c6b109c61b321f6c04f07da00baac0c5f70a31444688b8fe309624442abfc26b29c60a6aabec26b29c64d9a0d0c04b00920682620cc410c061452abdc0f5278d55e63448516aaef0a7490b82a48b4350dc2d0858aaaeb0b541a35573a85e020420c81e70b1555c6015950eaadf1b5c24d8826aadb07748b1542f8b2250bc0f34d4b8d5a1adc6a553e9848a0e341a352b3a3a21284959884e854f18dc32b82a724b14b8e33793e8847b08f497151a7848a469a065c0cb012a0d1209cc10702715066a0c813d02ae0be2ab5c6090d2e16128f0c68905a6478428c55698a2614542558437005d559e25484350a21559621891cc90971b9c90e884aaac70d3c50b55618c3608fc1334d758d221a5c6ba555f8b62499aaaec63904760ad430d829d05ea099aaa8c489107a1784aa8555b8476186c30255578dce1e1c9bb5405a2c21e1c9b952bf89465012244d2bf2391121e2438488a7e70b241a593f2aa8b0c8c35986caa9b30fe4a6c53d5829a4f5299ec6bf267946c637091b0878f013c1e347af8d721eba875c6a721d5490e0809242a27f1ab489f429389c60a4a232c15108c91e6608393388ba308bc2e846bd8d7a1e62334c5dd0cd14e3635f938ca4df1a7493741af806606ba41ac21d106954761659556a473012c91c54c9829a5322a68c0d529a1028606c80a087cf10141f354cb8292532a9e8c4352a390d561048354a53f083c9e845738d5e4a7a0dfc573037d1cc62b98730a9bf1b04aa254d782ce537aa6ac22729ad522e2a994d49a2f082468b5403885e500a625c225189541ae06a906aa637038498d528d8d6a4a323e9c6b50fa520660a188188f13034c157948b0f1128be5058a2ea99b023ca66543d881a50f2a54c0e32951556620b945e8f071b043c152fd8d4e4bf28d6c1c123590bfe20682fea12300f484847af86e21ebc8dd5557846e0dc419c555582f63edaa97c2d32a5d43ae0f292fd08ae43aa225d363089609a29b4c2b526d1554e91088490dd155468be8338aa9f0f042d2554d889e1622aa5c5d50bb64e82aa4c0b90c6a0dfc8e488530f0a1e9caa3c2870bce11c2aa2c5370f05550e20f84fca46708ac9195541844a079aa9fc22d0ba554f60b0812505e2)) (q (ReplayFast.packedGroup 6 0x7c608483c307060e041cc856d0dc2186421c86b302120dac3498cdf139a27244e58c0716a636544e78633285a10c4429880b0f0a1e9c409955f1b5215dc31b86c52342465c69b8b9f27ae08cc12580b910564c8c306881d286256f40f781f1055210a421683e301ee496438c846f0b5e1f54aca83cd08fd337e30486b302120dac3499352946f213c39092e88787338c1e18ad708622bac37a8109072a28dc5414b7baa96444251bc2cb02120dacaf886b3143a28dc571942d274221441a687fd14a2474c99a95b115910f0e6718109070e0adc56b8aeb0d6604241b5869316f618e416595f119be1b7c57183c31439337e36f89fd2aa231245b8857523312dee1b58cdf0aea1eac9668b7aa22312242f086ec99c715f4359810906d6338c37d450985961b5c284413f821a04fa376c6ed06713c161a7884a989f4cf42eb85dd27c246da5d0c5f7053d273e084836b139e2e82601c29f03de0c525d0cb53271a360a58cd38d139f1f94aea491f8f260b92473c637097d208e3f8915a82130424535466d8bd64f1c2318415092504269ad81088b4308ac8d243d780ee0b0a084c1090e222b9a1e0c48107ae116a16ac56d263a4ba2084caed02121acc0f0d2e115d504260848ad70e2e19b41e082d515da07841ae85a10daa13d4359869317c6213c39095df180e360c69b837b1e09168630a85750dc2091467295f32aea10d412295870cee0d1a0f0c71707820b5430a85750cda1b8499685a1047e46149b882bb04d607848cb86770d1202a429f84310c861624a7785108b4319b438b83c105aa2c64a198aed0c2a239c2d08823229d168630a8637139e19bc2d0891e939f170c31b86152862300c92c48e78cda2c6499694330daa18543598693229e19dc16282d72b1e00b45d0802f189e273c473837b25992e8630a86370b862e8433785a12b1e00b42d4804f005d2e863c085a700c207f42c6807322c52c66a1986150aea1b841228ce525b21fecaf984350cee561a48fc6150b864b1a1e0c7170c2a19b448f82d515da0f041d7835d174214a4ae88b190c6e170c36292590b4a300e030958c9743128c30a843109b62c6431b85c30d8a496432b80610a2e113c2c64b198d661a4c58c837b285a214442787212bbe313419182c728952dae9c88842878319b49968b6b0a5207841e08019003e452a0f0c615047e0aec133826b03c202b403b80eb06660eea1e0c66d0a525744a19891f0c2a1acc349914f0cee19fcac3954f086a2c641e0942c96d719b49969433123e128c30a91770686453c2fc86770cfe0b5cac7942f2ae600b4ade82ff005e012c03484fd09b12c666038b1916d6300c1be925c923f18542ba86e1048a0adc31c82a119ca465c29495d12aed042656b810915da1accad6866c85ab30cc336410997421c5c33682b72be614a4122863926521aa483e84f50dc257d41d59215068e19fc16b82d52af2042421b84352b1200bc8888323123d57ce30c84312be557d6903866c97432e845764c3386b64cc25d0c6b30cda1a4c5d085292bea0d6c1d595f714160deca16910d109e0c8c3908c32abef1c5c5d095f5075e14a433695d1048a18e415095f72aef41fc0379576abef14a4ae89522abeb19b429495d12a465676301834297431b5438b86b30cda1a4c30c843117420d241ad95f3141650b4428884f0e421ba46d28c4d0ada0c8cace55f38dc2091467295c38d0e0d1a5d0c4310c321acc3368ba12b5b282ca168ce3909e1c849fe4ba18dc24b643438ce4904719dc162866d22ee13d435986930daa2e841918c4f06f650b46718822989f2fd460184990ade56a25d0cbb506f6313a411cba110a2567441183511b0550b61bd939297c72f8c37b43c1a85e0f04251869310a2213c3fe872118660c8caa289b70b5e137c2c584d903ce01f4a164c33989a4a1c61955a989c61a4cad64d7f856635faad3c49b05961b64ae1534f89464d3a2f2c32306e20b2c35686d90cd21794ace53fb85664fea336c66d15cd512e3cb831515ca07cc51b52c7ab4e16a266bc133036a067a336c7110cda2a0c9ad8a6b06e22bb2085c4a30a324b1c085466d9506335c336935b8e162b9a41dc4a326b614c4ac0466d8cda29ac41d8aed05961acc36c84f515922b94411944a907720ec5755555a316099a41dc83b15d94b1e218852890770b2caf884a30e2e19b43498a1d15ca47d442787a90e424a1c54b843127fa20ec1a4834d14a24bf40f295550a2d19b6963870b0f0614d4298866d14d54b1e575871714d61a4c3598aed059657c4963863115514b1e8e495a9109e176c96355a9a3921ebc427834d0e42294450e95a927f9555622b88169e0b138c24c86b324e621443f287fd104655542604d81846a4eb25a8c0d324a9208e34988228cdb13d436c8d810cda2d426bfc23b27c5338e27a856f1e02138c6bf4cd78d2614947828cd715ae126c53586b315d64cf4573870b15d9335e53582cb19ae1c2c67155c3a44a570c42885dd10514d2e8db8843107a20a43f8934aabe308dc1a7928f243a0ce2671c2cb19c557be09195c785ae453aaaac3052b05461e2129554904712642718f0110511fee31c91992b8d14260b587fb0a12179c2f19187104546f629991bd28214cf636988271052213c42193508cdb0b2c27184990d661a4c1b7933d1e0219b23fdc36f0596) (ReplayFast.packedGroup 6 0x551436681ef0b5e13945698a3f03e6218e57e958b1605217e2f28d7f092e33fc52d8497034233fc1b886b306461a5442f87fd0d9a139c562485f90a247243188ab2892f06841b886b30d1e4e4424b8a9b1436217c9ab8a1290bf4e445b7886310be0d34506868f06e21acc1658431189e4d449a986070baa1824ab191c9143e139c24f849910a2215435395a10d921b3450c8723064e0c948e9811513da4f6c2a3874b035210249054a9b892e2dbc9c6956294631acc36495310d99125e5b7834d0d1e17941b886b3092e43ac8d293530baa183c8fe91c9266a35fc42985af0b8628c44098a9aa3fb183c3048a98a34b4d5c52350eba6ae2a7224bd44b0dbe50bc34785e506e21acc165862726d6125c99a86a703ca4bf40f090eb2b1e502c20c82bb23fa09044538ac1234a54bc0f8449785960dc4359868f189e125ca25843126a6175428c860926a206842f286f5066a4e0c15d94fd157a139c24c86cd159614cc18e9364a9fb189c15d863904761eac133826b0aee1fec8c58387274e0a7a9c1c6b306e21a3ca7e536ba89610c416583710d661a3c627935116de0d340d085e50dea0cd49b58a4b0576139c24c86cd149a0c749c18a530aea1eac515863323a64d961ca936527b54e0e3479382a89750bc0d0854319fe1492a17c68f06e21acc9ab868f03420dc4359942f28962a4c27393510d9216bc99a93831531512eaa584310d1e0dc435982cb2895553e15d84310c4e1b7c31c823b20fa565a8fdc1a10a8633fc8fd554ba85e1a3c0d083710d664d44aa58ab909ce1b242d7933527062b62aa5c68f0bca0dc4359938d26a62b04912860910a62af440993351afe16bc2e18a3524ce2afa54dd267153554c636385490a8e037c204932aa9fb4e0c578542f96de0d3434783710d660b2c523942f149e10c4a25cc4f092e145aa17cb6f069a4e34525542da5aa151a9a8c831105e1c848a89350a82b11cc2a353e3aa6206aa9f0c481010536a62d793b28ff708ec30d86df186a1fec2bb918a83434f840d083710d660b2c34989c91b51068667f85e5066a06849f0cabb275b1c545604da999fe36a45725391869e2dba9c6c6b30d26569a9c0c6952a894cae1938325241933fe99586b30d26569c67f871115b5338e87581e503c20904a0583b519c54cf63188d2e9d6b0c2c75a4cff99fe4cae3888ac099ff1c4438985e519fe1a8c9c04cff95ca179499586a52b8a139c34985e50d66489442888550ffa1c8c366933d19fe1f0c69c532b89ce1a4c359922510a21ff49955381ab8a2b942738aaf06e247fc42a8723267b151c23a8a9ca38f18c49ed460b847655f22c2c6910c161612334c23b04cd17961a48b6f0cd217945624c3b88161cb261ac23b0c720ad414e4b91870e0a725b9c7151ae12dbe359868f0fa919a61a4836706ca19a434a8b6e9397272ca8e4b6f8e222dbc11b8b7296df4e343d7466986920d941b385e516de0d9c1a4837105961acc33487fd0f261794191954505ca16bc0e68711238e2e440e78d6096df30d461d8b6e9397488442b92249067024441945e58dea4e444e585e50e2d2eee3188d3e8bcb4e441a485e506c62eea61dc2370c621eba5ddc6932702489442787a92a3a289a2f2d39113960424359869309ce0d241b882cb0cd21ff436485af0bca4e045dd8639056e4cf49d98473073248bc0598c3b06e218c43d785e70dfd4e461a4836706ca1c442f283710d664e4442787a92a3a2dca9c8d1c9271b18c461c53818d661f529a7c63123914cf619a836897771acc16593a10bca2eea5f5c63317d5272e38987150d660d243498b030fab0b2c1b8954b0dce1f544e5531d864630ea963c23b053d4a46a71829ea4bb01e4a7e4beb8c622faa2d4c6370b5120de41b881324cd17162e286c50c6e0fac2d241a195ca06845a9c71515b5068657286f503422d4c6d48ae505960dc438a86b30d2646969d58c4ea2c718c4557511186e24fcc52d4da98e2a2c0a5a9c71516061acc3498b5299c754bc9484b5386e2444258cc37d163106860d08ae516a62b9438a8cf696a71c543598cd925c233d24f1c61f23ba2d4c01741a195ca0684671452b847e50520d0c7150a562c141b5871506fa278c0d08a0293c71c54501959d09b514ae38a8b050e2a14ac4f181a1870614b40dc81a12b8e4fb40cf80710275278e6d48ace8a571c54295916313c2278c2e551638e2a1acc349911189764d5cacf4da99632280a671cae519bf1c545444b5387b2116a573c70b14e12b960848a6a939f0c8c9c049cd8c2a077635381dc9397552c24449c98936313a3eac83d0bc245f48dd44298a661b7c8f081f08787044c130432985764f8a084cae70e16042457641f18aee4d3a0f0c1e525fa115c132410995ce1c4437a871715d60784084836b0d2607c441e9151100d07c69438a9683c31acc0f081f102120f0c1c183810dc21acc1b58429139a27246038b531b2a273c6d28633285a214c42887850f4e204c3fe87d51b5207cc93385af0b6e16e469b80b91b0220ac1428b9f0bce4cd42368c4d01c20ca492a47d58aea18dc36285c3232e34dc92c823303de20aa214cad7078610a4359942d109e1c8434987d513952aa634385fd0689272e359942d109e1c8408483830d2646dc2ed89fd15524eb457247d58aee18dcab295de88530f0c08483811415)))) (q (q (q (ReplayFast.packedGroup 6 0x1ff417293050d9d1f0636095ba8db30dbc1b68b1c8b131844782450986962ec2247c07f091d04262c4870b0a124eac08443d386c6338a084c5890d2628c41e989eb0212139c43185718e16295a1e9c6930d661b641658a3105aa1b8c2c4850913d6042427a84e710be15bc2eb85711e6246dc294884308721f7c3fe84b324b61b34202832507a64b043e0485f8d261b6416a8829108646dc303885f0e162bc2518c5890e1616243848b0293d71c342c4c5090342162424c8ad48b132e4c34981a10d660b2c36c89eb180628c416a88631872210c3ef87fd09661b241e585af15ee18542c486a714b930e69438aa293d72e4c34981a10d660b2c36c8619180627ac51888630d260b5452e8af70d4e56a42b785d715fe4f642e188432b5e1622518ca3103422c2a609c5770c6e195c04882bb2869300e5c984e717e71c545724b878a3a188c4f4485f8d4e139c349882710bd27ae28481a115a9130e0238043098517964f592e88a132e1c2f285090a621c340854b878e12179241bc61d2b1d208e1e788228bcb28c45c9869303421c5408484e717e617945c9871502122e1c51881a10d660b2c5858a0906de57c45148363266a35fc2d785c31482496c41b8afe8bcb2e4c38a810909ce2e1c518869303421acc5858af7141218249748f051086211c51487fd0e460aec92d86cd0b622bfc31b85e4970f2e4c38a8b8697e72c2c4318a5c97d7170c2c64b878a1214cc518810a947f01dc2464a318e222e4a4f5c5b1170d02be057843723a527a61b293ba904711d4a94448f80ee123a284c8230e162b6c411870b104628c4359882313d20424349849b0a121c244f58a0693d31c34411c1a115c21a4c0d086b305961b6424d882305aa2bdc5c986150e2a04245f986a7147e27a2411cb9317d60424388882297e7139c34986b314ba0c8c366883123c62e2a5f5c71517252e961b68bbc972706845824b8da2b635025c5d15b15692e1e952925a8fc34ba43f0955e96df0e2ca6f4a9ba556496a518c6930d66126c36c82cb0e1a04242738863146228fe2eb934a9463126c16a88290e661fd442187dd22b64d1c25983cb1a7230e497e8b8a93d71b0c35982cb071614dc1c987830e0e17ac4f58a310ade304c1b68f0a9463139c24d86930d660b2c36c956f105227a441887f50d4e1b348ad931c93d71a4c6da956f106236e492d49e989ce126c349956f10bd218e3598323069a36bc36648238d661a4c24d85090342218c4118d428a130dbc284486393d227ac27386930ffe20bc518485f8e6620c43ee8613ab56496a2c5c0f9275d161611c8338892f0644a6041a199fe125c0d08adf271a2b12235c4730cad068624b8cff06e21acc3098b6f0c26161424b81a119fe0dc435982cb0db2214c42888550f0a204c3fe872308d615b43488829144e08dc5818a3f0c66557c57e8ab30ff62a8430c8ac509ce496c24c85470b5e2b4c23986c5054d11ae24b8cff1566184c35981a110a21ff467f8585092e11ac562925b0b5e139c34986cd0646313c5138af50c3e1a9c2c5806108621f942a182cb0db2217c56984f5093247c475a882890bf28fc8e98a071b02218a235c49719fe1614309884f0f52214c0d086d9144e08dc8888af50d4e28fc3198aa10f4e2acc5f587fb08ea109430a856f08d62bf41f185c3257616a2309d2250c26214435988550e461ff424b81a119fe2b14273925b0a8e2c0c2d784730c720adca1546138b0a125c67f8a9b0db2184c2b688530b0a125c67f8a2715421fec559461390a21ff424b81a119fe1acc309885e953708dc5134613909e1ea42d791fb0c720adc30986190cae10c436f8585092e33fc5139111116222cc57a86a72a9a565a309d1fb153647ec15b86390b5e213c3d488510fbe161424b81a119fe2b1434984e7144e444457a8aa10d4e18542c483cb09660dc442787a90b5e215439188530f9a161424b81a119fe1b645c68b870c26175421f83cb250635945c9861527e616243538c42971b11cc23a86570c2a34ea309c66710aa1c8c4298b870bd2184c9418b92970f10942a384e71a552a6e15b86390b5e215439188510f2e214c3d38585092e068467f83710d660b2c11985e1046e2e945c386150cae2e3423990410a8e02cc3638c028ff718c48c345858b0a125c67f83710d662dbc24b81a119fe1acc42887fd0ff6217e92d8ac48ff71fec2d888510d221acc42a87230ffa125c0d08cff158a2c0c57e84e7057618dc2f286cc8ff7217c24b8cff15e916163598cff092e217c2c28af50d222b14ad38ade8bcb16bc36394152765161691285e5056608ec42f8497034233fc35988510ffa16143138d6b04d6099c8c580a9014e2a6c92d8d710c721fec14f8abd870e031254dc2b30476189c1358d6b2b2616bc6dc86392a9e114c9d9458597e6217c42887fd10a6202c36f82b30476125c0d0854319fe17943598267039a2a6c92d8abd0b0a343254dc2b3047609ac13386f50b5e2a6c38b4d6b8dbe15dc31e919897d71bd45f54bf38c3647ea5f5c5430e2d2a6ea7186390cae0a7c077918b015a15dc048485f90be2fac42887fd10a6204c24b81a119fe1acc54d8c4f266a16bc92d8bf324ce35ac2e18ac0989f125c67f8a5a97d7125c67f83710d662dbe5f591c895371a541918497034233fc1b886b3059621443cb87fd062a) (ReplayFast.packedGroup 6 0x2bbe5e486331685112651c82a70c122a649ec883d22a22bbc5ea409b8cca2a2c51c834f160218e4153860915864f6442287cd10160d243398671056e289430d955b0476108c9df826b0136073454f956b089236a2332cac314722a64153860927b220f48a893290cca282a5c7c7870df92d5e30493d896a313849cd4a9995322c223eac34f0fa92d0e1ba86fc95eb2f241b88bd484a31f3421282510ff52bc638a8b0095df47e46344969947a19968fc8a7288d71bf437d85e10cc910fe21185f10c120f3c4b4843f0b5e11aa4dac52913692a663858b0094731a9458349b5879e44f24d8c6b725c126368df915a92d32ec442086e692cb03ec49fc14b29d91f6eac08706854f0a9c3538af28b6f1ae497045938d721f52153c2a70d4e32042c98bef15ea1a342db8d67034247e4664884f0e4224fc5a1838325ce1f6a49fc2a70d4e16dc6b38d27054e1a9c2c98bef017232048fc88530f4e18cc3378d61127e176c2ec882b08e207bc0f983e31abe18dc2d6493f8d4e0a9c57a868d1902164c5f792c923f11f6e9a38b8e8f4b18e46274593854e1a9c64086a7054e16dc2c98d668b6f1a9c153870b1ac1164e0d0932919910a9e15386a714722bd4888893f15ca164c9ec85d50c0e16dc35382a70f4a18dc35684e70d1a1bdc96a854710a211cc3fe925b0b5e3cc22dfc21b09ce151c2048db48b271a3488886ad15ea24fc57284e710861ff4366925b04361f7c4a188470e4620f48a885b70d4e164c66886f70a8e054431880df081216fc3ed898d00c51e9660693291b5d0a9e57a9111127e2b9431986ad0f4a4724427872127b2181c2ed936f0d1a4d1c42a872310a61e1427393510d9a496c10d85af0b6e1a9c16c866f12ca042457882a724b211cc0f7854d0502054406e8c6a92cb086c2d786a705b219bc4b282a724b211cc0f7854d05020374158878b0ede0d4a4b2cba306c233a23d2d1110c6624fc57284e715ea1ab42db859305b21a341bd8cd10dee4b5442885470ffa496c366821b081205442df832b0fb61e9249fcbe50d4e259449f883d22a2444435686330ded259638a8c0c927f2bd495886a715321a9c57a91110d5a4b8456c867524f24afc2968cee8fa7104c11485d28b7310c428c45b78d4e2bbc49f8bf717ba2bd4353868d13621c5457284e70b6e1a9c53645b78c5e1abc08481f319da25944b487d306f647e49a885b90b6e47dc42986cd0bb618443c28b50936324fc3538dae927f2f7457a86a70d1a3c2c88886ad0c6624fc6cb89b1136a32441bd91f903e6214c428884f0f0a204c3fe872124ce36642dc85b70e2a2b9427393d9268e1b342ed8b51864e0a1c5a88280927f44441ad8bf717ba2bd435386a50cee461c49f8717193e47e4427872125622d5c68d8b19257e361a49fc6a715de1c5457284e715ea0d6c5ee91110c661ab435382d90d1a465c1b591c926a247dc429885110aa496c36685db0c221e143ef87230b7216dc49f81f3064e0a1c140804101a649544a1c033006e12e249fc943127e36d28cbc677229d461e1c1914ea2232fdc3538af69e172fdc3538af7259e2bd26dac5490a8e054406f94c697ef2fdc19a86a71b693c16353868d070a1c2c97392f126bd2fde3538bf71adf19dc1c28cf298170e1496e85f90e0d2fde3858ce897bb1a9c6b78ae517ba2fdc3868c0e97fb18646724bdd97ba2fde6b78ae517cb4ca435387151b5d2f7657a8d6f15ca1a9c60586ad25c248645fe8851109e1f9439092b117ba4afc5fb8be5093256d26b7cd6f0d4e28e26b7cd6f1e163c123e9c6af255a1f4a785c68d15ea139c35786a71e1618ac37b92d50a8e214442784730ffa1c8492d91b70b5e181c9948daf21d718e4798c2b70cad3c2e9948cec9e0b1a9c64e810926522a1a6b7c6a71ade4ca46dac70b1b5f33a40848c9e9adf1c2c6064d69870633ce1ad914e95eb1a9c3528af499df2b2c4ff8b1914d933b6650810919d533866b08d6f0b6235a2221ca81021229a2128c2510885334634c84e70d5a4b7a65fc2bb2bb12f46949821704321b2a4b6d1cb26fe1bec3fc866324f5201640291d9265e1bf43fc86590baa4ad24b5cdaf1b6a33846658cd112d61394677496b99e236d46708ced19e6332c66886b702e625b44b58bd10a8e152406f8cbf105e33bc34786c90d9a102410d8151241932fe6768cbf19e52f465e892d4997f45446658cd124e632fa75ac52d24f136e631892b29997332c6da8ce099971dfc6d78cf08eff33bc6768cf3197e1dfc4b6896b0d5a1a3c37b8851109e21543fe87210e46332c27393db24b61b342a392e901be086c0a88477258533b63858cec9b6b1c546764daf8e2233b25e8c68f19dd1dfe676877f17a218cc3858cf28eff0e4c6798631197d185e30b8619196d0a2610f81c7051207f2008c7550efe00426bfc087017535d620b803f0092039c91946478c8e02426b5c4e5257135960768458923f45841a881cf123e210a6a1d56b10824ba2082c10526d934ee928889c9a5718e411d82b5252209aa1e0c42f07813436306937899ff1a1caeb4ce58dc23392016c61f0059338e1249574989f1b7c8cb4c4386c635fa61cc6b7269d07c636f81f098071a749c5459d8d6a16725d8c69d24512c7634e8d7494630714a6a49eb8d2e4aa2431c69525dd19a6159866890bf16c46dd46cf8f26)) (q (ReplayFast.packedGroup 6 0x1864339866f0c6e496462782890cad12de04d82850d4a19dc64a81a11ad2336a174c28501361a9433b8d6905d1124625b849112a112de248849b09fe06c421c809b0d5a0a9c352868d0ce2186438a8ae505e2149429087dd0ffe20bc25b84b509664a0c2a4941524b60f2c1e680df029611642d785b10b7a304c4ed87d68a431fc496844918c62026c35691db22b511268ad84912bb906c60d88715050a026c35682a70d4a19dc224846725d220f48a886f70c6218cc5ef932908e1119e6b4846688e3026c35686f70c6232ec0d08c7088930a1404d86ad054e0b64346867715ca0bc42388b5719a22114421883d25aa202c3ef87e50ffa45442a3894324b61b3437b80df0b7616f40a886310a4235a4224849909864fe43eb44498d5a1bdc3188cbd130e1122290c09b0d5a2b94153847116ae20f48a886f70c6618c43148cd10d1a0bc442187fd0d9a054496a854701be2c5497081b1050a148433b809b1ad21dfc0d08c768a43026c1538ae50ffa496c2de85bb0b5e1a3417887df12861a9c352866f0b4a50f42908533136a25dc3eb45218a42262c67e8be125260f3c15b90f288e31a9414286771ad2026c57282f1054e0b643468471198611f60d08c7a88e31ab431886f710a221543ef87fd0e46250c92d86cd22ae16ec2de897f196e06846da4449834216fa0d8c6f50d4a06c438b42f189ce2b920d8c1b105e1109e21392b285e30bc42248d091aa247a4694444981360a9c35692e125d220f48a8933d0ded0bc604d86ad0d4a367c6b88d21177645920d8c28501361a9433b8d6903620ba667a81a1195906c6142852d01361ab415386a70362157422441b18d4e0a9c04d828508e2182429681b90a8605cc356868d25d22114421883d10161ff48a886f70c62156c0d894990b0506c62a1809b054e16ec2de86c705d2427488a815305e20ed47f990fb006622940d842e981361b1c15385bd0b761a9c33a86730ce219bc23e907305e20ba41da8fd120c241b4019814f0afe4264846943d212d11f60a980df08f9156e84f91430d9a1b2406f81510b7611f2238c52d0d5a156c224d3d107c24ba489e883d14725262142c09b050a1124572871511a222fc3528cf511a2026c35686a5132e112423888d1109e478c8ad89518d4a34fa238c8d1117e1a944a88cf5162e4ca42384b178d4a026c45f88d112a233d435689978df62d841bf9329183111c646886a518320d6c31988510ffa214c3d388d101360a142248ae50d5a0a9c352868d162e1f0c5b08d9f1a7e560c36684250172363426f847107c6265a58bcb6114e2367c6908b19257e363258aca372431234604d82a70c121ab434688d126a52c4638a8cd895df2fe49948cd291a30a9c51b88d095330dfc1bd89f291a3026c35688bf0dee18c431988d106fa31949948bc08bab18dcac585a503de175251cd1512bb9265e33a866f27cd254604d8449050a2fca45fc09b050a11245728715117d234e0d08a74917f026c0d08a70917b1c545014449813611240d08a64889311246668449050a1c546634617869e29f2233cccf03423212224c4490d4a0a146ad86a516e5112604d86ad054e185c974883d22a21bdc31988d2850b112423382850c2e1a94562461781361ab4153868d0c124d4c1bf837d0c1b4ca45e1428588ce112404d86ad054e1a34142860926a60dfc9948a0a850b0a143528a74850b119c14284488bab0f8caa4428581361ab49bb88510ffa0a9c92d85b1109e1c845ab86a515fa19bc352809b0d1a139c35682a726ee21443fe884f0e422d5c92d85af10aa1c8c2a385492652037c3ef89430d9a0c9c2de85bb10a61e1440582d90baa282c14281ef24b22c0a142c0b90c620df4aa4882b050a011c11a94768bab250c4cb87290fae1d1c1e793f90972127c08a44678892026c35682a70d4a19bc23393770342214442788550ffa1c8439185d509ce2d5c92d8cf50b5e16c4543863724b216940f78cc307c655245eb82b70a8e455c23986170cad1756224809b08ce4ddc427872103420a9c35292e9199d119e22482a708ce213c39092e90baa1a9464245d58892119c42a8723109e1c8442882a716ae026c15387fd0d5a496c2de85bb0d1a139c36687df0d4a0b644a189511b69119e04d86ad0df657741bb8c648893026c3568467117e119c45e809b0d5a1a9437b85d50c662c94306844927b1119e45e809b0d5a119c37b91f90c622342469d329162d234658a93291655183659993291635119e45e809b0d5a0a9c2b686a50d1a19cc337885310a2213c42a87850ffa478c390872311a2139c92d86cd0b5e16c45ab8b3316c22d7c994835b0c6e496458d87c303de18cc1bd8b37167a456c5a78c4f2aca08cc58882870c1a2074233854691a34ba45a348bd81361ab40d088bd117f214442788550e421c8c15388bf0c12199245fc7fd01360a9c35282d90d1a2d1c46888d309ce496c36685bb0b7a36d245ec09b03421a94593809b0d5a068437b85d5089219969ec89fa8893026c16c868d108e1c8c42187fd0d5a2c9445e88bf09ce496c2df86cc813728e41538a990136182434684492aae29ca224ca050cee28e454c82a70136499441e844927d22a2c8a8922514e5112651c82a71532026c932883d22a225a204dca390cca2b0c04d8449054e182454c93d9107a454457791f91479) (ReplayFast.packedGroup 6 0x6c435285050bcb1c2c65645838a6e302a282c289036219bc282853718160a240d88505054e026c19385970ab62b942df86a516de33c2282c09b064e06c435285050b0516fe35985b11536557a282c5050b2e09c40d886a50cee19bc3858c0b070a0d6c5b086ef01960de405c8fbe8a0b06c4352870b1a7d0f0e31a80b92a8d0a26282832701360a242df8c8c851306c41c285e50b2e09c419381b101360a9c346866f06b6302c96e94330e061c3457282f1078612742d78d8b1e0a169c0d28289277a07f22f2c6a50a0a36322dfc10919a516ee0848a708b2f06c438683270362026c2cb85bb02121c2c64645bb8b2e06c43858aee8b2f06c433785970a620e240d885bb0e162f1a2ddc1b10a620c9c04d866f0212302c3858bd28b2f165c2dd82a7064e026c5728b57107a1fc442182d90d1a16fc23dd15b08f516fe0d88327013616fc3858c928b7f04243858cd88b774ca4153832716ae20f43f8850517fe456c5f4459783621a942cb870b1831165e0d8832701361a9499485838e1632b40848cf483a30844155878d0eea1cb400381d089670f342dd858288f7139c24d87df09660f3425a926f25d2487c372883d029620043f8928326ba037c07d81150e961f2423d45058e1606c219dc16b067619ac282455b8e1a06c2233c6b107ca18b4233432783621c2c56041b183620c9c563454d839a350a288c6b1241d127e31b9430887f104c1f8442d8c364da2193c1b10d4a10fc6e482a725d210fc04d83270d661442193c09b10861ff4346842d0d920bc41939169107a1fc421f81b1093d14460d88cae893f363c95f8b8d1b410c9e153842d064e10fc0d88d22893b1abc2f2424d8386093221fc6a503621a34153809b085a10fc38a8b0b07870bc4572860927b22114421880b0fbe1ff4ab5925b0da20734331831d078612d2248c6190906124221fc6a503622c2c38a843e892310c428d845a887f10b404d82a70692499434682f110861ff436486b3036229da193c327176110b604d82a7036210fc2df842d1a4635cc30492b1108a1f346a088230b2e2b9221fc1b10b7e10fc216849125f62b1a21fc42d054e16fc304809b0b6206c421f8d1f1ada1c546d593d9108a1f344118d3c887f1c5421f81b1158d10fe2df842d0922026c153860915ca4f64421868d0ffa0f3c3ef95270f860d2442287cd10460bc4353866f0c6e16bc2d2943d03621a9433a83af087e14a489c84f5098e1444698442d854e16fc304809b0b6216bc0d886a70d4a19bc2ad842d093a186424f8d531b3a18dc92c85a5287a1c5457282f127b2211c391854d08e6195c1dc82bb2122149481e449f893a1c5424e88350efd12760d88d730ab636846a0915b054e46d42df442d8ab60a9c2df81b1085a35cc6d08b57107a1fc45c6442d813622fc35986190b2e06942ad82a70b7e182436985bd0b6216ec2d781b10ada1a3433986710cde20d44df8d53137a367417881090c6e49649ec8cdd03de2114421884906b64ca43c287df0ffa300403086cd063a054413081131a6212d425c86350cd6127424f857f11a22e748cd8235084610b439886050e320a2438f83bb01a20dac14348d185764efc8e6483583622b1c04d86b3054e16fc30485b10b5e06c434686770cde0bc424d810927b2210c41e87df0ffa1fc425a86cd22b6044c18e8d3d198a49641ad8361106922fe2ad81b1192e1dfe15385bf0c1206c464393d9107a1fc48ad8c7c8ab70a9c04d85b10362156c57f460d995e042467b455b813606c42ad8d73195e042467b8431036219dc33a916f0a321bbc6b48b628ab716bc2ad85bf036211cc2418ac7054e182404d8ae505e249fa2dfc6a503622c2a2cbc1b1096f1c545824491836212dc687809b092232e40848c6e896f12dc3858d08896f124404d8ae702121c2c65a4491836235bc551447d86ea2c6a238c8451086204c3fe95db060e15ca233c5b10b2d0c9e42092b085d345448fc4285998e068463f41b181360ba435682a7036218c451b86f68363026c35682e9054e06c4142868d0c124d4c0d0836b0cee33cc65d428585d20a9c974883d22a2026c35686f70c6606c430684710363026c17482a70c1206c421c86ad05b21a3419384670dee18c41428ae505e24f64668884325aa151c3fe80df0d9a1b240a885bb0b7a0cacaf5847a850b026c35682e908ce1bdc318832725c206c414286751d6a31ca233c2a7146e0ba2193c675050a06c4233847d0136068417486ad054e18240d88439050a1a3433b8ae505e24f646688843107a4d4c96a85470fbe1f943fe915101be250c92d86cd0dee16ec2de8327061218c499d87d71ad2258223ec09b03420ba435692e10d1a0a9c30481b108720a1433b847d15ca0bc49ec8cd1108620f49a992d50a8e1f7c3fe915106d6037c4a1925b0d9a1bdc2dd85bd064e18c43eb898b2822257223ec675050a06c4233ceb50136068417486ad25c21a34153860925d24d4c41e837b22a21bdc588863126522f82174c2e9050a026c352867708cd0ba617482850cee35a43528cc301361a9423e42e985d21244142809b0d5a0a9c35286770cde18c438a8ae505e21bdc42888550ffa1c8c92d85af0b6212dc6b485bf117e06843bf48bf99aa239c4b5477f994e239c64745bf836219dc1428d6901361a942a384730ab6332c0d08ca68ab7))) (q (q (ReplayFast.packedGroup 6 0x38fc1858eaa896715dc2ba8db70bfa1a1c2bd92dd26e2316c5d581ed0965203e2fe868707460ebc19f472587320d1235ec5770af609c410285750e22217c2e48ebd03e6370a19ecc6f18c208e416583350aee15ec13882050b7e18bc0f986bd24ce3af47548ead101e20541d183a5072a1ea43928ea71ce605cc19e828701ba0404232808b0ec61cf43a880bd28f60f9421f8eb098df15dc57f4c618aea15dc4bf45bf97ee0e7c6378c730b7e0db46308eac8b7f16fc2fa83b50bfa2fdc1cf829d0aea15dc63ecc15181e31de2d88c1c98e716fc34383ab0bfa0e7c19f85750aee33ac5438c718b6233e2630cc6f0d0e0eac2fe839f067e17d41da8bf7053a15dc6308c6b1dd616fc42f839f0aee17d41da85fd17ee0a7434383ab067e31846378c6b1d8609dc70281f318ca17b43888dc7069e2eaca54826a98df16fc2ba8577194232a42d88cb098d70db46324c618b7e17d41da85fd17ee0e7c14e85750aee305460785b118c1319654381f317b116fe34383ab0bfa0e7c19f85f5076a2fdc14e85bf1d7a3be47698f0f04ea2f6419b8e6e98c3371465881f31839317e8c18e50981b303478e4c0398063a0242fc5750aee2c0442f8dc29833306420584091e4d306687e8f38982715d42bc945c981b3cbc2ca8eb2980739cc2ca8e8c8b0f182434b858725d13006202840b1e292ffe74c81d51d5d2fde2bb857b28752fce2bb857907e12d362bf89df9d3e12c470c49599bca37ac2588dd0857b17b42fe91f30bea020c15e93b3169a099a485c95913be07cc4854be5a8c6385a597cb2f1d192c5658a8eca947336ec51c8c5e974b2e946184bc18aea15dc20e92a08b7f15dc2bd822f040216bc2fa85fd0d0e15d42e485cf13162f041fb8413083e1c441d583b50e2a0edc1cf833f053a2f944b585bf14522f4c0e68d431b7a33b46b34be58aea15ec127850517ca2f8459545bf8aea15dc6df8dc71966372c60f85bf1af12f965f28bef94522f865f08a8e97cb52ac73d8ef31de23a547558eef02a6037c022820900c6495c3e5846908fe380ca668bc297c30d3c5854bdf883e2e9e1168658966f15d42bb8b37174d2a6e2ba857b15352f7674e8dd9087a3a625eace7504a639ea5e4cbc924a52f4e2fe85ed0576099a5e4c351069e30c25e3c07b090202b25e0c5750aee08bc5e04bc39bc23bb421e8ef0978310642e74bbba54a15ca5d8cdd71cea09547384baf83d20bac1354bad9c6637dc0bd8e529747395472c82551ba92e767388e7905ba39ea5cbc41f0cb12e3610f91ec96bf17b42fe826716be3b4a5bac07b00f219625b9cebf1d2609546ef4b638426085c7484b619d2e3b5c1708e2296bf19cc34382f71dd23a9477c82dd04a62dd25a7c21701ba0ac25a6c03d0bfa17b413581df01de020a5a3c45107b92d0e2bb8579099a0fca59ec35124c12cde5d785b117552cbea3e8e70965752d473d4b27806a084c9274b2585c23a7a58dc36303d12c5e78e8f11087a379a58ace1d09623b12588c22323d92bbe2ba857700f601e42e6443f8aee15e421f425d8aea15ec12e8a9b844a07a251cc1cf1759276e750857f1e2d26fe23083e0937b39fc6f28e6101ae052c69d49b59d363c942bf8f10932f0b7c17090ba92d725ac574498b883a19624c3cc6118ae16c462d497f96122bdc2d88afe92ef026ca0d935892d72b946ae44878836121c27e496195ca2ba2434c35110d12576356869305e21484a14495185e21b324a1c4a125d5239e8a28fcb08d24502468d1e30e4249ec32e9286917f18c49f5484982f64254234909a906b559cab44833807a5382411c2cf1ad11f6e15982688fa74e1c33f86890fb51f0e05680b10c3602423e0c04f2a111dfe072925d07751cc61af95c50cee0cfa38ec21728ed1c0e1a7823706ea1be631985bc8dcf0dbc90946d18d3649f2353d32d01851a960bb8fc08d43103c1f9447b8d7611ea338c09b0dbe17ec21b95a28cdf1b7cad28518836312a425585f1036119ae24d86a08cbf15b430491eb24c919662bb85750b9d18b636f883285d30ba441e45e5a562210460145bd8df216f432f915c8b7b472432c86f88b4f0d3ca8e45978cbe1b9a2adc09b00c207f411082f68a0b08a40f444e383d20bda261c42f17f912ce0e78e9688f718b48e043c3a73e048a193c609172d0b5636f9590854f0bc46d884e11b210a2604d803d00760bea0eec09b05ee54f417e41b1886e10c40ee40cb8b5a1f4c2d3409b854e06c4346809b064e0b6406582890ab62b920d8c1b10e161a9458140558e921c7402a81148513126435884e30da618245ab82d5108a210c423880b0fbe1f943fe87230966250c26184c122d2560c2de83051b69032e19381b101360a9c33782890ab62b94282849d0bca0424065858316de332a065c09b054e0c9c2ad8ae50a0a2d5c42187fd0d1a0bc42f286b30d9216bc08488450f4e1e1424e82890b2e06c433780cb0a62302c3858a87165e18ec3e085a706f20f8c0f783c31981032e23d809b054e0c9c2ad8ae50a0a2d5c42187fd0d1a0bc42f286b30d9216bc084849d0512165c13881b10cee19bc335870b19b22d346cd83790172302c1c2835b0f82131c0658fbc8cd71c2c697447b854e026c193855b15ca14145ab883d0fe2210c16c868d08f5179657381b08a0b026c19381b10d4a141408485e48a0b) (ReplayFast.packedGroup 6 0x475c04282f70bfa0dac96e8c6506de0d8c6358b6d046216bc2cc8209075e3afc5b98789299a3802497c5bf02320744339868705f615dc2bd8495040a0c2418394c31c7108c62df85fd02320dac96e85770af6125410281d10b3624bc118885e925f16fc08c81d10aee15ec102859b0aea3aa46358c7c846319cc2df868705ee0d8c17d85770af61254102828903a204642fa85ed06120c1c71c8e8f0096055c1d782310cae24bc6ed953b01de4f82497c5bf023207442cd8ea704aa2cda24ac1d102320dac2df85f50bfa1a1c2bb857b0ce609c424a829d054208048c5828d040e0bdc1b194cd18c23b4c2cc8e6f1be2022412a93fe892b04641b585bf05660ebc24a492d9dd251641848c5e89672e0c2ba8ceb0b7e15ec0f684b318611d262fa85fd0e920a8224ac5f50bfa1a1c3398cff05ee2a6c14e43658002074408c85bf0aea15dc24a871106ca172442f8cff0b373ba41838ebc8b333a4c7528307051a3a3a24ac57b000215d40f681d1023216fc2bb87110b92217c77483071d7a212c5af86f11e7d07462df86870ce607442cc800116f22a6c1d7880f05ee1254636834b184d166665981d1075e203c6368caf05762de454d834f092b15d465085bf0d0e19cc17b892e83a312542bb8ca912aa255c2ba8ca10b7e15ec2cc8cb30d2e32c42d886af1dd23b4c49681ef040a462c13881d106920ec49328e8d108a210c0a880dd10261ff45e8859b07fa1b22496c4951da604641b585f50bfa0a7475e8275179916663888cae892b15d42bb8495296232ca24ac5af0b321252317c5750aee1c542e445998aea328434b85f502320dac2fe828d053a2f342bb8ca90c5e16bc1a483b124ca211442188130ffa24b438a864f193632c435786c90b3209d476485451ce924b62bb85750b911536a3f8e7c892b15340e841198aea0464650849519661a5c2bb8ca9196216c4357892d05da172438a864f193615340e8834907320ec49328e7d1dfe210c2a2940e83a315d465085bf0bfa1a1c2f6867303a124be9308c268a9b15d42a68ca0925b15dc08c8ca90aea32842d8849519663c3c1cc854d18fd125608c85bf0d0e15d42f685770af619cc00087110e262de442f85c919363c3c1cc83a3074a31fc3798c811df23b4c74681e905f2095c04081f91be212546a441d184ce0bdc5bc8b3d184d046608c83af03a1212e2bb857b043e080235ec6bd1cf11d26a668b72867b212c753431f8d0e4fa20e8c31f125a046419e85bf0bea17f42bb857b0af21d241c38abd1dae0a847618a390402462c0408e9707e20ec401a8efd1cfa0ffc0a880dd03a2093ca668c6e8e930c7c4968119067a16fc6398c871dae3b0c51c8e97239e00d41d88e7d02a20374497932906c61d22497c5750aee316c62b892f192d321e4968381190e1d263a48575151e2bdc5048a290d2e1622643c119063e0d8c52e4c738bea17f42bb918b07320a723a4c749161531be2bb8387157a3b0c6f1918b04aa3a5a631ce35030237e218fc11907320c7c2df85fd0d0e3b5c1a38aa9864633e218fc92d02320c7c1cc8a398bea17f414e828d1e1d0c7e19a874902320b641b4824f125a0cf42df85f50bfa15dc2bd857907320ec476b829d1d8639f418f83210402462c06e808100fa2d8474b82ab2306048401a878d1cbe390407b8755278205d40968efd09760fca496c33d14810b2e16582370dd9212e1858e3a8e9304641b28748902b064c088479f981e073c5b647498af600042ba81ed0e923a5c3888a388e930e6408c428d8aee15ec111820082330cf42df8c6f18e63bac08c800119021a1c2ba85770af615e433982f719fe14140f48c911d55046655485bf1daa20543438673051a38fc08c828905f21e6408381730316064c8eb8e7b1c0602140a880d1190e02ea08ccc95177a0e1c1d18ec10232034c06c8e03274e378208cc5bf1daa32545de828d1c7e0e8c7608217070e2c84631857518ae182434b8c3102321e3442582aa823316fc76a8bbd07463b0410b83870f3238840a6892f125a15d43cf8749194e1cb41968ef907ee042432c811900fa03dc6474ca7925a315c2d9872c851b32542df8ed50d0e15d42bb857b0ce6010c18581471d5608041028297051a462c10382231c063b0417b8ef901a624b462b8c978b664a4a64ac5bf1daa15dc2bd831f064232547558201040a0a5c146918b00fa380c7609317192e38fc72e808b03021e2264bc107191d32562df8ed506420b642ba857b061638fc64a8c8f00fa055c0f594bc992b0b642df8ed50aea15dc2bd8579020e52f4a3281eb19233be4040859507e23bba647c13702e6062c0c98e5d1cf6380c0689497190f1cf43b181aa902b012c026881498e731cc19e86871902290496c8c8594ba2c2c1a68a8e97931a1c28492d9141514265e48cfb0a12318a63fc5bf18fd32062df85750aee15ec000871103da172442f8c7f9e1e0e8c5af4c73867a1f8634387e1151e4b645204b919c7239442ca8e44957b17d42fe8b908fc31f8455e8c1b96162eae3888b04957b0d3c51447e18aee19cc2df868705ee462c2fa85fd0bda1c941358a41053e0a7404780e315791c9615982bb18351af6a2d8e728967073c749433d867a15dc2bd8271040a15d435e84b303e63ab41cc8aa919d633ec3f08cf889670cf42bb85fd0d0e2a1c39284b2902b)) (q (ReplayFast.packedGroup 6 0x312c2d98eed1d32093c1aa40b587ee241a009cbf700663abc02287891c86050c42f890b0e52004c3e38f128027004c75787891c86050c42f8033008a242c39480f9073a09c406687530836103c78a8f11299605cc05a80c91c0d004e75787891c86050c42f8033008a242c39487c700263c4a3e3c0e101be3b141e3c3b31cfd004e3c4890b1c863abc3be87c7073a106c207841d1e2a3c4478d84bd253e165400983e8873b3abc3c48e430286217c01980450ea6242c394867b0d0e1a042bb8673125e3c54a3883c71e220e749dc492f9d5e1e24721814310be00cc022875312161ca40b4892f09763c642a984fa925f03e40a1812f073b0c4c77d839b073a3b12485c5770af20fdc483890b1e360ffc496c3f11e21242e117898a920f15d42bb890a8f13241c77d878907363b123c4c9071df61e241cec0dd07391e26757820b120e3bec7578045006615d42bb892d0e520fdc3c493c91e3524b60a5839d873a39fa485d3c90e1d24261cd8efa920f3abc4838275076a3b12483ceaf0f160ed4762820b120e3c4c07082ae920f3abc1da8ec5041601140198577231e3c6c3c489090e52037448349098296241e1db8e7e90bf082c1078ec50db23c6a3f0c045041e1ca23cfc3b91cfd1e261fb8c0107fe1d265a18f108e4b1a1c339825d05f22efa36cc5750aee0bb22dfc3f7174e1c3a2d9c08f2869166604780aa89672a6c127809c892b15dc2bd827104fe081475742ab81ba4f8c15543659dd23a9416e8ef88643034406e8dfe852f18ac5d442318b622c0209ac5fd0d0e1ae409a823103a215d42bb8a87185218ac8e4884f0e4249946158711185d08c64258bf70aea42441908365052e0e1c11883991d2908c62bb8a870c560b1c35c85750462125498b83971e4612cc0bd918924920c6a259ce0105c237ca24ac799092a38fc70181811cb912561cb8451975a318c0ba81771be90d9619085f50bfa0a8474b8eeb16c2397c1b28369299a1c446378b7e86cb15d43cc8e41046205d41d88e7c864317f434381d187020d1a09ac5fd0d0e0dac09a834703a108c658781cf165907462bb8a8717ee0a34774857503a22df42d88b8083a3212c1b58bf70aea42443a441358bfa0dac343834706fa04d458f8323166104d62bb8a87061217d42fe884b06d60a841468bf70aea16cc09a8c29185a16c472881951e8104d62bb857b040202042bc85f50bfa212c1b582a107e2013403980c1005e0c241be820717ee15d48488321026a0b841b283b10aea42445fb884b0aee15ec100820706fa17d42fe836b054201342bc8073018200bc04083f1026a074411843659c76041c70e42319e46041c71a41d18aee15ec10082070aea03740d587690f1e0aac0e78a84826b16647488e9b1c6e011c1ff8189020e39c470c80dd0066483208cc6d908a216fc08c8135092a0a3418f8788826b1144138813504620d941a48bc8823316fc09a823103a204641b585fd0d0e0c1c1a384b28b7f114409a823106ca074408c836b0b7e17d42fe83350a121c940f78307053a0ebc76a47258db208c41b28135066a16fc08c81d10a12125442585f508a217f41b582a106d216ce1b583bb1daa06241848e3e892b114408c836b0bea17f42d9829c88a315ec1188575026a07b40e881190aee081424a8e8f08a20cd41b6879f174912562bd82310aea04d40f681d1023216fc1838e930fc215dc0e8811906d617f4343834718d511462bb857b040a08c42ba813503da074408c836b0bfa1a1c7478347174a11440e78b82826b08c40e8811906d616fc34385770af64dc409a8205174a12545ec8c651d520c2471c890b0e4a3a3c16e85b3875e3aaa24ac11903a204d41b6849504620dac3439371174a0d9460f834d0aea114493288430ffa4e0460e4495826a15dc60a8575023207441b5868726e231dc228cceb06da303a09ac11906d61b6411885f50bfa15d42f685770af615e424a85b305664d9c14e826901820804146803929c600bc04083f1026a114457b41358db208c40e881190b7e15dc62d8c3d10be3ba4792830907ca394409a8c4690bf08c42ba8577130d11462fa811906d617f414e828d046212540e885bf125a217c2df811903a208c449685f50bda195c228845313b51e2608c836b046212540e885bf0aea15dc6188a8719d631c449646d98aea04640e88907121208c41b585bf125e2c8459a86d9092a1e2408c836b04620744483892f166a1b6424a85f50bfa17b44aa492f82320744483823106d617d42fe85ed06de0de45ec8495125e255615994f904d124be08c8231120e07441b78c31155212ca484cceb06de2d62483c11906d617f4ae147e18f3e2ef23c4cb13039e3a4c1918b648b6717d42fe8049009a0a9224ac5f50bfa15dc8c58bbf053908c62bb857b092a08142df836503a204641b585fd0aea4b74118878906120c1c71c87251d4e242c60a8907181e242460f85b3092a15dc2bd82050bfa04641b592dd03a21e2418383091c7208c4392890b0fc23aaa2d9c2170d0e19cc17983b11c364174739814d0b664a52485cea703a204641b6837904f62cd46fe81951d751c960e8811915360aec392836d19ed1e262bb84950af608142df8ea90bfa04641b592dd03a231ac52042318aee12542bd82050b7e24bc754890b0d0e0a2433982fb023207441898e3d020e) (q (ReplayFast.packedGroup 6 0x5c4703474382c6125620d84fa82e30f8c09c8f190026389429f81711e2612543cc8e42892b004c712867b0d0a049c0eb84d882e304e478c853f097603c473f846900263894a618e43267e3982078c4b3002638942fa85750bda15dc0af81710376480c98380f101e603945f985cf1e26381c7888f1b0cae11a457c82311a7105c627f8f190aee15e40b9818f0322063429983f51c0e398477d8e431e22022c08083b11dda0cdc0b8875f0ec21d543a194cb29a23c54a6b8f1282733c6425985310aee004c71285350272390c3828efb092a39fc0be87490e162d6a3a4c5771e3212cc29885350af20fd478887051df6004c71281391c86125473f817d0ea615d43c78b490b621d2478d478f8aee15e41fa8f110ea6004c71281391c8615d425e83e51e2a2ce40b184fb0b62107c78d475396ba2d2c1f28b3a892b3c643828efb096614c40098e250a6a17d42fe815f077206ec38583b715de03948c08edb1e36381c1508f15092a1b1c60b47498e16172239cc5750aee368a259c4b30d4315dc2ba85c928de3c6a32fc10723ad17362ba8577292516ce62a918c89671c4425944f3866e0c4c52f44b38a4a3c5a21dc2d923050fee32785c887ef114ca9d43f381d6463401293d2873b19cc1d886f284e715dc2bc86a083af106c0fc414384b2095c74c8a9b1d8902f627782f109e5004e00980bc825f153c78c401380263b6c089821704263b143928e98817b02f478980131db605340a18e4301f2075c6f28273022a1d2c0978777073909ce0098edb0aea15ec16c82e105be3a64776826303d9075e0a18e4301f2010c05e8f1300263b6c0a68113006637342fa85750bda15ec06d812f022a0b6417082df1d321c9417a946503da3b14757870f0cae093c000830b20be327c1568cad087609e4139865e825f03e40218f1300263b6c0a680330aee15e43a2874b0ea2482c1fb870f07f63c441f984bb025e0c2c1468eae828702f478984b303ae1d2c0a180131db6053401985750af6173476285b31d32398407d811505b20b7c17a946503da3bb47578f1b049e098c3f08de5247e0d522d9c1d70e96004c2d98eda8b9b004c76d81130e4a3a642d9d4c91cc112ce07080df0f3e3b120ebc0bd1e261ddc0eb839d81c203541ce8ec51c0e3abc1e3c21f051f0a3c8f642af8cae2c020ebc033017a3c4c0a180131db6053490580451d5e004c76d857503ae0bd474c82e110d5075e08986870aee19cc8c582fa82870fdc20383fb0e923c5205ece6101f6004c76d814d017a0b6408a874d0f46044c343867305f60be42bb918b1d5e1ecc77d8143072e39fa0a1ce6101f6004c76d80bd05b2050c9ea81130d0e19cc17d857723163abc1858e43008a053408a874d0f460cb43a387650e4a3b143a5803301ba06cc905854307ee13ac78c94d31e2902f673080fb00263b6c0a1814d017a04543a587470f1e1d940eb8e7f078e3b1406e81ab02ea05dc78c8e431c0e49dc13882ae878f004c08987251cc203ec76d814d017a04543a687a30e961ddc0a18577065a1b644258f1b17fe195462c41d787720f1c74c8e6101f6004c76d814d017a04543a587391d8a075c6f2825506a9075e0eb953b08a63c5a0ebc3c71d32398407d80131db6053405e81150e9a1e8c3a58777028615dc12781d71a2e3abc52a84b3051a3c6a259c0131db60534a8943c79cc203ec0098edb029a02f408a874d0f46044c2ba872505ea3b14757919d060e0e9477d43558112036404e40bd9cc2004c76d8143029a044c01985750aee15ec2bc82e105be3a64776872503d651940f682631d8a020478d824f1bca036441280bd0e6d050e2ba8577040e086c10b8f1b1d8a194c20e85cc817b4f0449640b58aea15ec282836328c9004e05e8e7f002648fc73080b51bca050c1d98ec4828703641e38824817b398405a8de5002648fc0a5889d06aa0f1c3a98eec816b398407d84b3016a004c3a381431cfe052c08a82d9289a3a6448580bd042208547628bc11e3512ce02285b282870ecc762814309660d5607d80130e8e045416c82e3289a3a620a1c165016a03bc01c80130ee6053c0a18f151c86106c8cf92391d5e089c74c83a91dda094c1aa40bd9cc203ec00987471cfe052c08a82d9289a3a641718eed017a1d4e1d38ec4817b39fc0a58e61006603743968741017a381ca9a82770b672fdc75740bd8072044c34286870af615e4024808f005e0444a808f18816b004c3b9811300661a14343857b0af202d45fb8eaf008a0e7405e8ec504160edc73f814b0b663bec3a9827104ee381c02487c70072038c047802f102a030a3e3c3b717ee3abc05e8ec50416011405a80331bca0f1c4de4753816a4a4a2d9c20b008a09d494944b387523bb21e3c5750af6093c12a937b1d3102f61e385b31c0e1d4c6f2808700261dcc5fb8eaf073a011405a8f13247e00cc0a584b31d325444104872d0ece1d0405e817f121102f605e847503591d4e1d3857b0aea312c74c80130e8e3bb41718e6101f604540a583c68b67004c3b98bf71d5e0e743a380490ea63a641d98e7f029616cc01c808f23ae03dc2cc8eed0f130b8c08a45b397ee3abc0098773073a1d4c74c8de50b660e9c77647538456004c91f85750af607a4625824f1bca209473045b384b20d521cecf130aea15ec07080d501b63b147038de50b32) (ReplayFast.packedGroup 6 0x4e721fdc5750aee0fea210c2190422085c75294511dd102ae009878f01550a3e04f80891ccd08ae20680128157004c2ba85790bda02ac2fd89be835b3764a288dde820f086c10a8edf28a23a72055c0a100261a7405580df1e5502ae1478f3f1cd215d400980ab287a3c8434e8f2b0d4210e405082b90e7e0a3c60c94670456041c25d8f3b035a383c0ca813c835b05dc23c41078142004c34e9467051e306405582b91e5615d4342943d1e4210840238e2d00663ccc33d85f50bda15ec08384d3017a14bc9d3946f1c1e195c62581ac88431fac3f6873d279e227470741078aea15dc5668107159508ae72587552485041e2da85b10fdd02ae2f680ab28a2004c34e828f18320284a3385f5020e195c2d0822b02a63cca115c5f50bda004c34e865728a202840d6822b06b21084a6682b5295110866fd84211bf908ae115946a8b4308ac2bb857b1cde399c72a8153042a10841008e56884300d42104107851e041c4e04421808a493a083c0ab28a2004c34e828f0142519ca378106845b012c32f410780261a7460c80a1007e15ec2bc8f390b42054c0258107035a00bc0478e128157241c14780130d3a17d434385750bda15ec339822d0cae312c17b80ab004a1082116c28f045a3cfa483c73f0249168605080130aee39442d09243097636b239fc73f002522760bb94d087fb0ff4927485f81ba035c6ee47e1808e0114758477b82a61de60a88ee0835b010405080130aee05dc3bc81ad04e21d8c3b4873d05fe1dec90580351d3a534474d477b840e47b41ac477982ee491ca9a477581be497a23cc46908f116867378f2f1ca255fc21dcf39291a3c92116cda71601028600980a1051e08b421d85a08ebf02040f445a1aab21cfc07285a1037615a42fd85ed274e1d7a2d0c67b0d0a15dc0c4818f09ae36b472783b715a2369c79f44e39cce39bc3638e5a8967299c0d08a7e88770284116828f002612cc1d8843a8967304c3a4443b8ac20edc1dc8673007e17f434385750bda15ec2bc843b2322517ca48826b0102138a21dc6870ce60be40f59317055e10ea0f5c5fd0aea17b42bd81eb03da4c1c39c826a88773be476985fd0bda099c75282eb84a62832157c5770ef2316462e422d851e028411680131c1e384c609885e851f12cc00940a1802608b46fc85790aea53cc2d08e8d051e39c410a8035009200fc2bb857b1d06102417595591d0a1dec73a82af01c202843ba95391c6a041c8eb808f176250ec739843b1a2d028672987371d0e15d42bc919107c2375c21c808901411dee74185750af21dec06d8dd723223a1a3bdc28f078e0bac73980451d1a3a0c2048e71042a00d43f0872b0ef60ed473c8e731d1a08542ba943d2986300c9d88e348fc355647428149298638d2175ce8d1d06102470b82eb1bae036c3f0889d029a053c73c8d751d0922761478e71078e39cc0228e8d042a00d42ba85790e5248fc729841929c91f86175828f0bea17f42f68657176209a4511441988720f82175c41929c50abe73c8e8d0d8e0aba147ce8d051e39e410d85a11d0610242ba857b0af2556474281550d8e0abc6258a9b1bae093c1f0943d01b610e4740804720bd0abe2fa85ed055d0a3e74685a11d0615d42bd8227289a51440f482d905d6385caac8e85029e3a1c147845729c50a3e019824f081217f42f68dd704d6036c9da87e1051e39ca40ac2f328c91ce62bd85790092023c01786850d0e062408843e38e722ba2116c013045a0f8c009945f082a15dc17f85790aea53cc40a485f8e9251ba40ac74928de3cbc2348f248f3f21f445781a110e90f8e2bb82ff1d0211a43cf422d87c608b220cc4571d0d08b6009857705fe15d40098815083215dc2e780b30bea17f411682231d8e3ac414f8277146520562068f250aea15dc5568aab0b622ac23b0c2ff1e390f8e00987610f3e12cc3c783e30bea02cc2fe8577074a3bfc40a884b181a3acc152827f17cd205677f80b30bea17f42f686571d920a8413d8be8874306141d08de28ca715d42bb86528f8f0ff4a9b479f9d061e3e20a945e8ca7194c93a476188e61d8400983e30aea15e4a798577155a17d42f68c03155e212c32b4761802612cc2398749155d1d7e23086a08eab3ccc25e8e4a8ea71544a8147498bea17b4a8d473f80fe517a350c5750af20f8234ec5750af210545a345a198263a1a2c3c167037510362068bf2897303ac0dd44b38aea15e4a794421a8be01fc08f417184023ae20a1c70b023104be39f809c80273c5c0978012827319ec342804b009e1362078c0492691004e2598139023203c473f817115d215dc57d921910a2213c3ef872100263c4c78b857515e64ba458380010a3a1bc4a9d8a251dda050c6f240138aea2bcc009854515861a7425c41718e923c440b884b31e3214cc27a8f1505e2004c71294c31c8612f455b42ed88a614a20b8c7491e22004c712817105da07e4a5f807b004a0312176c7491e2205c40098e2502723c6433d868505da03a429f80c509b2009499c42ed9e2a1d2478881710092004c71285f50bda1a841768f1b0842195c36380e70b423b6a176c0f11cfe3c4c2a286a101be1d2478883fd02a6011c2ba857705da3b143888ae3111e2bac92782110b0d1d260788e7f1e3217d42f68bf310da104c2078f151e363c4c2a287390d8e195c1da8eda82e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c068828f018652846e783e1078e37c46ed82a31bce0ef42ca80f71ba637540808175022a05b41f4875b28f505b61518de7097612f46f78deb0aa61d0a08ac0c301ae03dc6e9805b294203446e7828f078e376c1f08df10546379c2ca8dd502ea045400983bd0092033434385770ce637440b684bd1bd6106c91987251bbe0bec6ec82e10616308a0b6d4fb1031045600985750aee00f44e9857f1bb103de06b80c31baa0a3c0688dcf294203dc12e80c301ae0a3c0688dcf078e376c6ec801329420f846f8857f0546379c2ca85750aee04546f1817916aa06546f740f79baa0f1c6ed83e11be217f43438de1068a03dc6f18115852249dc6f740f78aee0cdc54385950546379a061c28f01be015c0668013079617f434385750aee15ec3398039189604543ba85991d3a012404783c71de2475c75980f702da15fc7978e63068a075411680c303260bf47148eff0e9a0b8c19b81790f4606bc58f87b3032a3b7c2e8949c83ab037c08a8e47051e1dd41e38eb30b323bc42fe86871cc60d140ea84f31dfd075614894a883273bc401c81d482db037c2bd828f0aea312c08a8e9d0eea0f1c75981bd009200e404791d701ee1664778805702da3bfc0c987710eee1d2c0e98e4703ab08b43c48e2883a7015c02c80cd06264f320c9c1bd00b2074c127943482db0a3c1cd811501be0a3c3ba83c71d661664778857b0aea312c74e805700b21a1c2bb86731dbe0bdc16e8c5103aa1dcc3ce832b0f6607cc77f8291176d0456147884b01a204540b682a31c12004c14783e11c2615ec2ba8c4b1bf615fc6fe8595076a383470985750aee38043638db282db034408a82a31c12004c14783e11c2615ec2ba8c4b1bf615fc01c80cd0aee106c0b68df5109637f42ca89d5246638041858c9c82db034408a948b1c2104560248039011e475c14783c707c215ec2ba8c4b00a6033434385770642031c13882911042064c151816d022a3a3c72a8e9b1d2e16545438337075e3a520b6c0f7002617ec34285771c6638dc71c8e45172252bc0de83bd253e2a1c28b816d0ef90a8e2bb8579054504560c9808f051e00e411695011c5e023c009857f009200e48eb80f7078e045417185991ded045602b81150e961ddc0ea8eba83270a3c04780cd018e0a441388321009200e48eb80f7078e0f842bd85751896015c02c8e511d7a3a94787822d1c62064c08a87450eda54341da859a832738c42bd857518963a941719459074e3be2061c1930522030a0b6c013006e15d42bb81bd0afe1c6c0b68d9687c310743294321851e023c024803923ae15ec2ba8c4b01ee52bc14783c700ae01640668ea11d7239a40de8175018e09c41488f07062607d60fa812a851f037406f832110be3b2404794af1d9908ae1038219043608541f08ebe835b15dc2bd82070402528a083c0d701264e24a7240ab8caa124a02ec84b1bb5004e0099559002615d42bc94f300b90226a0b836880bb0224083805d1e72083c5fb8eb680bb041c044828f00b902862ba857b2946312c1ac405d820e06b4107822b0112004c0558c1301421064759854500b910665fb808887c317f42ba85ed0af63a445d7944c80bb017402c82070aea15ec5fb8e1b1bb60d64a2681e905b2093ca7b41ad8456041c02e8059040e022400980ab182602842ba857b1a9238c40d6944d03d20b6412783e129ee37c21f0c089020e0a3e0d685750af6312c5fb94a28457041c0449451035b2fdc1ac4107802615d4a1e8089063a041c0d6822b1bd6028400980ab18263c9c06f8c19081a0a3c21c8e672a0e539472487370e5a530c15c428f8d42004a115c0130156304c050828f014210642a28089002602ac6098c19045610340a9831d0aea15e48c883e11cc606b46f4843908af1ca491f94e48833004c2ba85790832004c0558c1301420a3c055801318263064044822b081a02840a9831d08f206b422b872900c648fc3e594e5182611fc7314457881a02840a9831d035a018c3e5845688f32fb400944578026304c23f8de8835b00cc01a8031035a3742206cbf70fc10a3e06687752942023ca77410780262fb40554089802602ac2ba8579020e022414791911be1045e07d8116851f004c0558107011202843bd8c13183215d42bc83e1287a10e422b8de71bd637a46ef80470d8e151406f828f298637440199234851f379c0238deb0cf61a1426c8dd3097a26b43f741078bfa15d42f685770af6081c0838219043608541078ebf1d263aa40f4825d2111041e10385770af63ba410682011d79022604480a10ef6004c0558c131832041c05080d70062004c2ba943d2a0a3c92083c0130156304c08380890142035c018877b18321034a828edc820f022405080d700621dec00980ab182630642ba8579020e0f84a1e84391e3e4f0439b828e820f028406b80310d8e0284456924e811302843bd80130156304c60c85751a92041ca4d80891dc211e4a1e8f1e88f3086c05080d70062004c02393c10e6e00c439487470aea15ec2bc945f07c2020421c809f20be002c127811503d22c92044c0a1002602ac6098d490ef6151476f821b0142004c0558c1301ae15dca228761011200c42ba857927821cdc20c809e820f028406b80310ef6004c0558c130aea15e41f0943d08725114044809f0e6e041c9e08f1f0a8a3c72083c1070436) (ReplayFast.packedGroup 6 0x21441d0412f8ffa014c4d589e50656064c3568693025e1b341cd82f0874322fc4ca41bd8c4600e401f84310a3a118a029c3a70742014c4eb897b00a6268c1d48921032601c4037807300ea25040de8323048a0e0439889b30e26126c4ae43a9a65206f21d0c8ab07520e841d681d38e224ca40e943a9910e0ea438981cf05b222ac0388073066601c401d803d00ea13f41788fd721720b7c85843a99156064c1af8879034221c21d3c8b1075222ac02883a1079e01c401d803d007e01cc1d388dd0212237c994835f0666236c1918fe1215e0b8c88243a7874e1c444a443a7874204241d393290e2225ba1d3c3a1079e01c40398333074e0eb63888924874f00f401f8323074d0ea6458805311290e9e0e790ae87431c444d3439d896244f2195c32b03250e6e38a89e085cb0c8c16382e486cf010c945433b917e1e1c988432b929e068499489728643455c8b388be854b18c4a114291858e0c8c48f428f84ae42a202ac35d00a9097628385e7067507de0c0901083d740ec7c9900880a30d9c02841d587ca46e20e9c96f021225220dec1bd0212259c0298972837b2504029894e8327064c45b41af8c12184447441938e16228a0b6c93d123a0c8c4dd412f929e24a419189e4810f021c067812f1afd0156159959280a71a8c41b4051847618948f94007809a012430185f7054900160288009000e0014001805305c60154a00416585ae4fa2096d3a501360bba078c07d0102049408f809b2ae103560ba8145291103368ca81aa816f258455d405980b229ea056d2e91509016654580ad01562a3c04d8a450d1a1ab445f88510ffa016436640ad9516337c1788a7c81571c2c544405b86464c5202cc32314bd015e29485b90a49005606180151c6a015c72380e1077238ea02bc0590186005471a805700b6114c9cc94e31bea034c71d82bb0915022e2f6839c80b7005472540598186005471a805700260f2c2fd85ed0ad2391c06a8df529c6158422d4015802a01642b4805700b2022ca9d8453299a016c02e408b802a033404581670376016420d80ab0cf61a1427b83b900ba0a8c0c784dc811702ac0458059002a015c34385750af619cc07b8273015a3ccc7908755016e312c1f082f71e7e52440968d46816f005405580ad0116015c066805d0bda17f413380390d0e19cc05b82f903d502de0af94b7037651ac55e94a8815b0ec400a40ab80020164176805681170edc00a405d9d9a034c707405980b2016e1dc801480b3016400a80570072017439c93a680b3005402b80cd0d0e19cc02c805b004a4634a48940900ae005402c805b019a00948c680010bda17ec00983cb015a116c0af85750af6312c02e85610cf61a1434386730a4a06ec0c7866e80b7057c34385750af619cc02d812100ba312c1d682f680b3005402b805900b60ecc02eccab1bfe03547644059a8a2005402b80cd0bfa00941d483b31059005602b80c30d0a1a1c2ba857b1ca6040400a8e8301aa03846fc8e75011e0f1c02d94cd18961664088824f00ba515c5ce86bd148500560618e530202015c05580c31ca6015c2ba857b00b637e4069808b1cea312c1f08e7110960a8c00980c31d020ef4746805300b200dc7398c03037a005438d87b70efa0f9c05b81f681570094a578e8680bb030c73883c71ce606f4343867305b20bdc68b877103a60e6c73e405b807215ec2bc80f080af017406c805700b602ac07b827302ca3b1c71d80d91d9612f40678dff018639d4066816d02be06ec0c78ed082db036400983cb162a2ada0b2c0ab00b603dc13980c30aee0f840b2884b076638d47428c031d0212f4566416581560f8402d80f704e6030c4258165077239e42bb8e851d1a300c3638ca482cb212c1dc86bc81ef19ec34280f709b104b6009857513be12c41788e311c4e15fc6c440ab8156017202dc05d00b602ae06d80c31d0603641dc8ec880b7015c02e80d9019e033420d805b015637fc15181670cf61a149e284dd031e06ea055c3b900b7106c02b805d01b2030c06680ab1ce9015e02e80c300ae016c2b285591d0d016e06d80c30ace3a0a02bc05d01b6030c33d868500ae136426b82a30aae3a0a02bc05d018604b40b2805b02da015c71a855f1c9505b6742855f1e65016e00983cb0bf617b42ae846280af150c06c80cf0186015c02d80130aea15dc2b48df91cea3a041f083c7077a12f460183e91a2636143e283cf0fd613ba0b2c05d01b6030c7418f2b0aa23cb2096c5770af20fd207bc40f28e1017602e8de70186375c15180f6822b057c0dd405d80ba030c6eb8def022a373c0c7812d1bd203846ee83c71bb605940b685511bd905966e88dd300260f2c343867302ca059c3928ddf12b2376417d82e1184105b60618dd7019a06ea096cdef0186375c08a8dcf031e017402b80cd0aaa04b421c85871ba6374407c8013079625643a7412d8aaa063c901952c822b01746e981150186375c0698ddd1ba2015c1d68dd51bc20e842c582d905c62efc6ec411581aa37a46f780c31bae155425d84bd1bd6059c24a405d9ba601740618dd702da03de6f480e10772377202ec05d1bd203846ee80c30772375a02ec0c31bae004c1de8dd300ae016c07b8dcf01a637741f08df11baa04041d0812d0eae1ef41f4859500b903de0618dd7019a37bc0af818f0aaa06ea061c05b0026)) (q (ReplayFast.packedGroup 6 0x4e0449d43a192c226821cdc15302a21b321aac53d0656012402588c71f9640d40bd818724024282195c04f0092239a17dc09b05f50c0601980dd059705e490640bda48a02f2144c28905e22ba42708b4a85132d0459f84e51689094612b83548473422c06480c50926123404a86392a5508ce018845683a7058cae041d18d1e1a6c3f941cfa2523efc234912a825b058c09641318eb204c20d7c27b04ee435a0c9cfaf1f4a09d47df416d85664d9c14d91ad2a6504d600b8683244e4812097c2c7064600e203ac5610a4501c60a48147222d01be122829c80cb3e3c831827720d1014601880d729b500fe01b843d08024aba01ecf9f04ee419a00bc017114500ee7da82772199005e00b870b116d00e634f9360803710ac4c6401791461c4400b88b080330b249d04017832601bc307812f00a200e400b81cf122e26a447d88e306a21ab4319848906f624e200bc03900de10e402880170076006403a88d8803300e40378439002e00ec3078633003223a44b38235069e04d200cc06f0872005c01d816d0d2e486c43c401780ca006400b801b139900e61278039007e4bf40b64039807200f40388349102d01c609781cf035e18cc038806f0c1e122435686b91299073e34d8916835f01c4037805111de1a6c30d860f007200f440682bb247623d413482c904661bb2038c12f039d01be097806f00e2064c47181af039f014401c803d11f60dd4406895e835f0944028803d007e06bc30488fb134616340e985af134a47d4429881324ce24e20d7c9170d3606bc96482ca835f1ab44d44193825e269a038c06f007a00fc038825111ee05b6028803b02da0d241b181d1035e236493582390df105b601c803d102e073c46e407180de073c4a4406f825e01c4037413586ea16f203ac8ff11ea23c434b819280e70d3c2de40718136014447d8979026a268c34b803b2436257a037c12f00e201440379161107a45448fc88fa80e304bc49c406f8c220144038806f00e601d447789270c6621a489f412f825e05b414442cb80a24e4c8e4863111f10a4679a886282db0a440b6894c852325343568039007e213c42a87210e464ac4499861925c224f4248843105210a264a4812f9146014435c86d5025e240c0d088f500a2240c34c8071007200f401f8073101a236401d833311de45841a8832310860e6c992403b807600f404d835b22e9074e01e803f17d504be09781d323f2213c39092b110aa1c8c01c803f0512244449384310c321244148c45f12c20bc4a0a42898d324d1c0e741d3a3f2213c3d4837b0d724dd40e942518c32186c47041d3909e1c848b08039007a074c4b8880d11d5074e4278721256221443fe8699007e0c8c36682f1092221fa097c051007200f409781d30b6e23f448e89bb23f2068442789630e4220348b088e483a704bc35c869900a224044dc892506f60b1c4e4412f8d32073c308812f0d721a6402881d306920d6c47a837b2b99074e04d86b90d32014401d803d283645d416288f512c60dec4e441cf813600ec01c803d039e06840e8917511be205c4b741d186c60d6c46f41cf807200f458088eb06c6205a0ded17d22a20ddc23541938d721f5209ac03d007e187c2c8412f86e20d3c1654055a2c221048ac40538d2e4a1a028c19300a222ac347805300aa04bc49c81a112be4ca41488916825f01440298193115604bc09a8931251e20f48a8816d917e24d209ac12f00aa014c0c9805111561ab41229329121a45840e788450bca202c4998d0d128a15dc31e8949189e074a097c05300a201c4037807300ea04bc43493291156064c0d08878825f064c02888ab00aa0684932883d22a204bc99488bf12b504be02888ab0d1e064c35680550ada1b549328843037a0744414849b108a014c09781a10c22093c138890f124a05b4122863907020adc14e81ef026a313c48883cf0bca094448941d191560c7402a805103261b5435680530ada04bc308868f058a0c0414484890c62244a0dec8ab00aa01440c9926510861ff436a86ad00a615b4097857d0d1e1b8c2b986cd2b0606f441482c503a20a243548923123607c4970891c83a301c4039833301360eaca0d41bd807600fc25784ad1fc20eac7f3412fa2c20d4419182c72b7d0156029819300a222ac34786ad0daa01c401f8073025e210c3fe81bd066601544d1894112420c8c1a8839b0d99015602a8193115607440d08945065607444558193034200f401f858d0c2a25220e9d2e1127907460de803d007e074c2c7858d0cee17cc30a89a7124a04bc42187fd03260144455868f0d5a0e84366832303a224c21d0c05100a60d440398071037a0ccc0978843032622ac34786ad0daa00fc4a4839b8f260c8c163844b05ce12c476c41d3825e210c3fe805111561a3c0c986ad0b5e1b2c02a81d306462514195c5c31291074e0de80551246170c49241bd832622ac01e803f265206f447b861512de06844a441bd934625040848966825f01440298611268622aa02ac05100a61844455868f259248640c9405380a60154430405380a6237c931896e80a7064c45581a111ba498c4a4405180a604bc0de805111d506f60978053074e014447188e1037a074c46d41bd80a2238c0de88e50936064c46e871306462572097c053074e00e401e897d11da08ec31387da80a7014c4f28193025e) (ReplayFast.packedGroup 6 0x20f48a887cf0f8e1db23e7d1d314ce49cc53147c7a3ce298a3e2c71114e1165e2cb87c50f8e0ddc1b7c36f14ed1f1e504837113e51f162cb87c106de2b9a3e0c70b14051ef63de837306de28b23dec9ef06da27ca2cbc2cf13ea297c1be80ab151d0ce61a782370c22165c19c46e38dc622fa3ddc55f2399188611d85750c42181209ac687026901ce11b80728e07184438147af846e0d3c3d741e7a66647e20e1c1c303cd1ece019949e8c271a4c309479d94e20c8c58041f782ee07da1ebc07d07ad1e3e35f8a768f1315bc35d84e109321bf61f288270fc646e237cc6f90df907260e482008f032984551837114f11dfe1b68a76824f049c7cd817502f63e223bed04f1f9e0b84823477b8d721ad435b8c8a8dfb1bf45c1477793fa2a0c0b58ad6887f10fc26c47758ffe15223b0c04d0446020a0e2c1c503d90a3e7ad828f04a609647ab428f851e3d4a311cfef224242fc31187608dff02e437f477388ea2aba3b8c37b145d1db65708a8106e229a23b0c2e314191d6e12c87598afe287a37ecb6906f62dda37cc6f90df91d5e3ab8ce719360db460447578eae2f3c1bd8c668eaf0dd41b88bc48eab1d54636837f16451d561ba836d06e62ca23a9c1a50a911d3e35c83148e8f40140bd8f8a8e8718c48e48c3923ea1ae464547418afe10142e0473f852a422c3024739961e0dfc5b4471b97660dfc58f46fd96f20db45b646f986ea0dc45b346ed8bb2197428146e390aa1c8c8bc46cf8d360d342c946bda16e440c1708fe48d530ddc0b58804897b12f43fa45d1886a1742351c54b107e1baa350c69312a11a7e996802e8d3b3fb417090bc8d1b0c8c35986cc898f131c27a46718e222c02336d1ef03f919ae3848baa8ca70e7c17b422f845208bc17d44958c564d12174c2f705a207f212dc0ef04b60244a8541f5869a0ba205dc0df0d9a1b241cd92ec8023572c329400d86b61252005c20b00221d0405d800b001a07d2329c8550df6215437e86310d724dfc3298c788cbf103ca96465390aa1bf438888550c62201c63d46239eba096485f461389ce184a30fc031006e3d847ac86c71ebd03b607682c28a3b0dec28e461da6221f3c989412b8306051c184812b0eb24672116c20b06160b7c9ea4017802e08b2243c017090d179600b87388ba3005c33845cb802e1f022dec017106916e600b95bc8853005c21445b5802e278a2d0c01727d9166600b85ca87a7005c1e94595802e46f22c8c0172b2d0fb600b83ec8b1f005c6e0458b802e47822c1c0172a5d15f600b93de8a17005c2854573802e45322b6c0172361026600b80988ad3005c8a44567802e21322b2c0172461158600b914a8abf005c8ee455d802e475a2acc017233d155600b9192805f005c0174083802e020a28ec1f30a39154e10582171f41154657a837b06ea31a2238c6090d224ba423891f68a5f1b74ae9451d88f6204461c45078bb617845c791b689ef18c435b86f722ce45ca1efc0170836488a095c147025503c6078807d0102047c092802b03c60f7a279c0e70efd130e3618582897b1b5c33540d582020352257c0470f8d12b65a68012892b0b3c4bb44678d22119a142cae50509124e34d891e89231a6494244898c3634aa23cce2b0025115e0ac8752889703ec479400584b20012212c57909850e461c887d2878318641e0441981364c0a1fac09b25e90bde04d82f685fb026c17e42f981360be21f3c2bb06ba55821eec1792b350f6e04d89ea875b1a644e443a98bee19b21d3c09b28310e8636a87fa86ab1a6caa9403f806e5362007c43d0f761cdc04f8003001e00fa195c35114b90ba639087a905924f742ed833885ab0ba494341cf82ee3dd2011c6c50f01007600e802305aa260a011c01d1336235c0e789d0803b00741d0802300da22141d388cb05aa23141ee847511920f3c89b41cf88ea012402581ce85ab0cac1aa401d910a007416a41cfa05e073c7e14021894645ba00ec3a1003a0084024804b08ea40bc7e181cf11761a6c943883d22a222fc46741cf809e073a00ec01d074e230c46081a1119d0e9e1d383a1009e0124025888508ea40bc7e181cf839e21221d3c2d511090cae218952285ab0d5419584a305a9073e027804900960e9c23481cf20590e9e0278049009640bc0e7c187074a073a16ad16f1101007600e8881059e00842ba83550096183c1d388c705aa14fc4c49035025224da16ac09b05aa24dc355837d26a61a3c4c943a7874201a4033804f0092012c23a902f1f8606ec424885c804315d41d083550092008404d83a7133223541d482cf003a260423a8425265224141bf80b91f8a1bfc29f86ab05a900761aa8067003a187cad9836123190ea601083a712ea254c0d089e6874f18744f44021915e00844638999122a511c1d382f113090e9e1a489370d2a1874356937706460b1c36788508043008445d8695117e21443fe86ad074e1b3419188c0874f0bc44644021874222fc42887fd0f2e1ab41aa8069009e012c035802112560e9c25183a909b21b144a9833313ba0df41919381058e0c542ca911287531a5426f86cd0646254a1d3c069009e0124036853f135e13ec2728fc880430e840108354865714fc1954021917e21443fe86ad004216bc92d83a712310086a23861d0d460084011806b00da4a24a8783db03ce098cad943a7a4b6))) (q (q (ReplayFast.packedGroup 6 0x23567fd8f7f02f640e2467c41f0836195a2e3c6370b8e169206bc0dd01ae3d5a465c41b2a590dce009840507f23c921aac37306a92326356869526ee0c8c51d43ad858e0eb2463d2212a49231624d926891873f2c0bb905a9183183c23a86a28ddb18ac6c946eb8dd61bb437440bf8c7202fc9b348bba78e195a45bd1e522da1ba245ac5210ffd22c634c92b88e0729f451a8703142d22ae00983cb0e1e3a347978df11cde541c728428ba0fe0a2a405c80b1cdd2206440852891472ba45728d02912b2ad45588a7b0342298a3a3c437018d06fe0df8f8502f640020dfc17702ea3dca082c1bf0e8e0412443c10b0a492206a06852490ff16ac320487990f23a2a43dcae915ca2d0206dca05141227d40d089f2801f036c007485fa612217a3dfc0eb0f7d12e60af84b889d310bc27443918a6a0e422eac6c50ba90f6e35783da8467035c11945b98d8a16e21e9c09b07a5164636f85908853026c21448799e1a05e47364877944a28440d08a0e8127415c7f880932135203636195b8850b2ba4142896a8e9720343a5430786120c1c80a487184ee3d52434d5e90b21154645a886f034221da1b6c55110d233e41b68cb090d3154460e479f8f3e22e22f5c5eb0be60a72430c151028a407a056c0ad05f1217e030820505a20bda424cfeb1fc60b747ec482dab8e30cc09041c7804e071c4164841a2ee4b941a1481190be42823dfd48127a5102e20590a28e7f1cfc41c40cf8f7e033a405c1771f99201e40588411fb60b747e947ed8ce61a1c34280988f7f03743df41f783ee1fb231fcf9f208a060480941cf8c7e03220d7cf95100e05dc0ba8f70824f204409381cf1f35064e0d78193109243b242fd05b02ea40d2116c0f90459002e0a3800a909b092c063445b8bda17ec22d44638bda17ec231469fa866571c34f484984fe431a088c6870d0a04422c1c58305f107268c581c905ed210640582e305be4292005c30b0015204609390028e971d2c40890a5042a43922cdc59b298d20fe5838a8b069a29620d7c1af032520de05380a92a3120d60a891aa84db17b42fe826c904317b42fe826a903b17c498748198bd6578a01dc3230076438a405d0a721c20b847ee47d3a9fe405a049c7d32352024a345d43f0e761a2a0bec17d02f205d480c417da09a05f47fc440b88163f323a5c811101515765978bb1143d0c4e00982651bba3b04769875b1d210a061848313219d061e1408186822304442ae40e381c6023c3a593a68ff7010c3fd48079f0605ec7ff47f7806e037c40341f781ba1fda0f5c7830c7e4a620c3c1eb03ee3de40c38ff68fdb1fb43fb481782ea05f482a47ed81c21fb2408c2190422085c40690b487ff0ffc87a83f921ed0ffe20283ff21e1202e406880a838b07140f6868b8af61a2a406c20728821d32405c213043642aa403c401249d20161298a1e8ff701140208f6a823700cc08d45ff84360272140c1f7050205fc0be8f66819f17fc7c680cf1e9d1fde835931b1f5917fe06b80d11e8d17be2f785ff08c11fce0c584dc8fdf091c936829e8fdb034c7cb47db8392462c17e47d582fa48323e9c14b03551d6612a87588f7f034c06c8f428e9756dc063440b82f640da1e8c583005e070417e412b82f63d3204ec40b187d000e91f80030139045e080812a8013052c04981170e9600243df83d08f9f20649ca93b68f8b057427d43b387660bdc625825f004e53a23cec5430f3a3cf237cc28f0df11e7636f86db0a491e462f685fb08bd1d3638c874d0432082c868474d8e32430c10790e48e33083410d8217219519b616f82e32159199e0a88b268cbb172c20f92bc8bd3087c0fe45c1ab320cdc3a6879106a516763ce8a56877f1ab492d9075105d0c6e4b08d5885530c8c0f9874e85033ff481d817b1f0107de0fb818502f2060c7b441f783d605dc0ba8f6e801709dc00541bf820a07dc0ba8f76820b410c0fb8f9c801f100400740ad811a1c443358a7103422c02046c2cf011a02ae54687111511023604682cf0742297c0558a8f100e213c39086b9015a310c508861126aa2a2a046c2cf14be02ac5478a2f0bd22a14544808d0b5e170c0f38a86811b0b3c2f48a850cee0b440558a8f0742297c4038853145e2a2430a866d0c6621443cb88130f0a1ae4369887710f619fc1629259266a54545438a11039a15bc0f992670b3a184411a81bf103a0c6c18a8281050e0ffc1df928d028e0aa404685c10e3e1c6434781048bd30b3c1d08a5f01562a3c51b88068b17184411a86d3085618d42c585e90fee2114938865d268d162e333865b283d02ae16780aa87430b3c1d0858b1511165e45f8a7a8b170b3c1d08a8b07420b3c1b5887d14be1c2c547837b145e1f145088711151a162c2cb876c8f8b0d8c3e245978c22479c53d458b87420b3c2cb8a5f0e162a3c3888a8d0e2a2a0c3e78a7f10fa14cc2c547878f0e4d1a3e7c68f09ca1ae443b887b02e64b542a4854701be29ec45f847710a24cac99243a187421c2c3e3ca711602042456047c585a20b4c34386830c36556c2af93fa87430e841b88b0902122b1a1d0ca710f8a29d453b8375145a0dac3e38a6114c608dc507861b06c64fea11bc6310c1e0d3c11b84f90dd619841d088448f8f29dc1ba8a2d0f8a29d4538863910ea165c16882d3059e1a1c341855f26c6283c1a786110dd6) (ReplayFast.packedGroup 6 0xe2249cd37186e31d46998323092517de5cf8b890bee0a92323cbe3109e1c845748961271e356a310c437086a001c01746178d36509a306d3ef0b41182e1c192e6884f1c9c21345ff9a5a22dc6bd45f78d361a5c6244447888e235a2f8d185070630cc25545e78cfe11722e8c69d2215112e7e0910f21de40a486c800b81a6002a1a5c27b04fe4322094c34b02524212019c03325fe112a28bc01307961e42285c50b0a2d16963438a9b05f90f761ee8d0109ce34522c8d56d0d4d1546310823b28a505be07d844b066e1d143ae816e81bb03742a890808b07105496d4567882a56122a8c0dd207e06147cc451584ae1cd412845138be217dc32b434b82520d2a0c1d05b206a060c89945098c3222ea27bc3790ea90ab613a820b055913163ce844c82ff05fc0bc86a482ff41540bf8f8a825304a440b900487fb17cc2fc865687bb13942708d0a825305e40ba902881bb037482981771f7903760bc817f1f0d014e02980dd0a723cea06ed21500a713dc28480530ac2481c5768ac91122223c5358ad714161adc250863306f647244298851109e1e143f291e320b642848a391330a06054c1c185e713fa04a40bb83dd098a0a1c06e820b07f912ae2558aea8a1f08fc65f412b9ea204ac7a5450980a60a142b0853889ef014c1424193840a064a213c4271a3112ce5759521143912ae52883511439014e029914707b6139c254c4e115a10f6e1ed8ac289030524240448584364f021edc4e5156d03be07783db2a7512060aa900688cf05440a2901c88ab0e8417c43dba5ca11521e8c37b2ada282a1a5d0430306404206ac0df01a90cce32a944880a714e4029856111bd0cae5468a5b0696289a153c37d06ee297a126c69911f902463de80908483183458041f789662b42048ca2f153202420f2ca1106e2283a0eec6b70d72299a0eccb0b065628a20d8c1550bfd065e0a3900c81271dec37d409194120de453b40538ac2014a038c2450702547a029c05311ce024c21886192b6645bc33a86890cfa065c29f86df01220ccc03881b08123191ca1a407191da185c34c871117de533403881dd012218dc0ec83bb03360cc422e41d986d61dec9668876832f024c8b784a9095619f434484310c320ccc02995b311da239c38886df0576159c05480a70a7e090431b9533005e076c0ec94cf107e01c45698ab308ce2bf2049c05311ce024c0cb88ed0e222fbc0f283871202185c4798699112a1e041e88877046e23f454541e580a614fc47341978c720adc30d860b070e14fa049c05311da1c440498bef120213dc0cb834f142611d450a419794f211d453d409391ce23b438882bb120614fc48094e300e2024c1538ac7154622c455a409383ee05cc0cb819b11e6530c1b683d10d1e23f4049419786d60e7c44a824d23fe079442791fd0e424f641ed4071907e32140e881f711ce23ec66884e721f241647e3804100e223cc19b827b145d01c62738cd111fa1ab40b9836b032e0e7c9a888950aa201c488b925b08ee57921e8c89508ea1e020d8c7110865014e02984310c3206c4199c6390b2106c60298333090245bc915867d0d121c4436f83d1036207749f8864f06d610cc46c806110ee1c0c2d486110d321dec9a943d18e2210c4240916f245612a433e86750dbe0f44a5686450c9e235c2d2950f0386089c9f8836b0866225446c81d10e861e1c43b43d1890a10c436f92e511ad0cce02984310c3219142b341b186620cbc475405388e61c4436f88e90666559c28a91270a261954322864f0c0610dc33a86890cfa12ac47f82ef1206240430b850903620f442c191fd24b20e7c029829d11ee2362199c8e908e61b7c29f87c3056e18e41c3864b0c9e4fc4305859110d2143ca968081082a1c44480833301361744af0889511b221dc355863109f21bdc47c86168f8711cc38886df12021f0c48184f7054e28a45f0912489ef1c0c34c88fd153e2b4427b8ab08f8703bc32287c29207186c15d881d1032159a284c6990a1223f441f46178c2e285a480cb0b15a62acc56284f7154123fe5e3944e91fb1ab4273942c91f7352c51a8a4b14fa0d3400c43c9882a103c1e4424d85ee4b8c34485d10a2d02463028091049923de3bd88f683f707ec14f43db91ea4ba46b14053909e1c849ec83db2622014c6b148f990aa1c8c427872127b245c44e343db9a0a342c1ed8d0691ef1bdc90c86310c662f9a39cc34f10ed1c6e1a78351148910ce5468433160d11f623e88f70e360d4439c48f7869a0d3c1bb8b0c91e744bc8958545210511f623e88f3166523d6347937c91e70dfc5eb447d86ee11f2478c6ad266e1b2a233c4e508cd23be35b86b919110c862738320854f0a9c6a684e509c235da430c7a90e420ce2038c86100e2403a476d12520f2151489148e791ce4282475c4850902020a474c07f147d1d06112934c842b08543a048e7a28a15148a341d983b20772472d1e5284d235e32288d68c1b18346b948d991b22c223f9c5370fe61c1a471c5fd0d0e4752470cc1f248233ea46fcb0115122e4c53848d3834229a2219c8d31615090631380c72952090421984608ee71dcc54e487190e209d413d8f4490e321c47a448dd91ba09d413d8f7a91bb3e0413b904a91b3236456348db99320c8c62648d9951e042453b446188c21914302423981d208e246bc64b0c09)) (q (ReplayFast.packedGroup 6 0x1f2e009803700c6493c3e5847f1d05236e2ba857719c1235634382fd262e23365228a4b1486042452c48979dee1d6e00985751e8237bc3ad8ea28fdb19ec340818f031a1fb241bc0131d2a15fc77c420f906e086c1078ea8906f3ba41068ebc87bf058c34385750af64e9417b8c4b044a2a6c1ef8001106b145c294411b8426046a402c5fd0bda099c00983cb0aea3bd47668f3f1d42276c40247bd802600dc74388351dc5155600980370aa91d8e92a825384a6095c6ec47518296051470a468b80260f2c2ba8047136a225a0e5c2fb039515560ab920c878f213c42a87210e46151c9fe426384c60fda0abc14b02ad05d600983cb0cf61a1434085750af619cc58d868a82af054470f41018186493a054c7c5078e1f82053cae31a862baa028c401288a01448c188c6803f029400f8e79042e39d200fd4450452519400085770af615e4a61801f0a52231c05380a9020205d401781ab023a1d8c8c585550ea21ef2052c20d04163afa00bc401002600dca2294db118e005c0ab808f014a155441b87c52bcd231e72385451c9122ee2ba857714a629541938a5a9163030ca4d944501f605e449f47a38d0e0bec3d19454911f39c45978bd5143d1f0e13680130aea1f0a434c013079617ec2f6845f152e12cc5e148259d3e151474e4759802615d46f08e950eb23be223ec06d00ce12321acc0c31cea03646eb423386b2004c01b83cb0bea17f42ba855d0186483414e817308fa378c1198e5e820f004c73d8ef31c4239746f084b1020d028e00988250146398a426d4871bad20de6fc8e0b0a8a383240bc013079617b42bd8227269903860618e8301c239d2240c48100251ef675894cb1d6d09be00980370e52493c91f8e831ca609bc6eb42099ce2082473944799de611e471047798f7a2d8c1088e9282ab05543bc8e848f8b011c0208e088803004c20084031e4d0ae615c8c528f47004c1e58be48e57004c01b872b0f460cb475f8b7324a910fe33d8685087d1f0e7388e7b1bae1d6c74642ed85da00041fb415582aa054c73c47bd96c63afa3c8c045008638e23c3ceb304123a72058c00101611e06a428ae8807b00f483781b120d100f63a69293007a06c4032401f803e01a408f477b89ea014a3bad1b3030d080604185c5040101ae0359307031e02623aec1950f3106062fa85ed03011d56036806b0cb11d1e3a38e79028e38d23a3c14502a238f23a2c8cf03f11d0e0b195428e6b530c27e80f68e3318e494c45e78136179a1ffc71907fe531a018c03103611cbe227852887f306bc20183f9037e424a0c0c4cb030104c6098919c8e4f08fc1e14289851214c42924181919e1f120bbc8d502ee3e3c0c0900682ef05dc0ba8f6c8e071c141dd448187f2100c78f446788a6513a0cbc48108ce065c838461f8c3e2332244c61b091208ecaaa46eda3460fc230bd4dd0b0d161630b85848da31ab49fb86cc8d4f08fc97242838c660a0a183c7110a49048e092812300ee53d2140c281060e407a13dd00b210e09ea352d22f25ca48b216ac75705aa152a34bc53323a61d1c0d1461784ea185a310d1030c42439a276c29b186a533216ac7ff0d2e0db48a8868f05a905260aa814909da0db480d41c7a56e01840e340afa81a02ba34ed08f24aa39dc73a88d68d2f20043ff872122a21ba416acbcb05aa23848fc8bd684f709ec949439d9fea0e748a3445988b2157c41b468da1da3efc88690270016435a203cae915ca26744cf84068ceb4044836907320ca002c7ce42c3a52e4be416143ed87da0812240c153090119b642683428c8f01848d691c28c4b19b47ea82dd1fbd18867dc90230016434a30bc27b1f4518363638b00838307040e345ff8bfe441a2f8c0010be1167e2cf8640880f101c3974607808a01047d045ff9fd20b8485c45f7a632172a2f8c23f0c4a206440e86048b0b43147d545398c725722212c63904760ad4212431b8636456a0eac6bb03a914b62908774898b139434644bd897a456a255c21b298d12863478d6a89270dd4463858488bb1a54346442787061832212c627098a09aa1c6cfbb204a4424874800b21a90c7e1c1852d0c190c6e3fc8855117d07ee12181fa85ab48f447042c58d1e1b220adc15b08b9072e134836882cb22fc4278721271d04d60d08c7880734d6c01c40c1870e05b201cc96b050a208c01c4007863e05941c68bfd2866001c2af403986361c4418d828500720b1425580c10bfe360a060c285063600e4162842705aa1864255838309260c7c12281650c7201c415b842517fa41f409a829d018200bc211943703962ba42508d951b7234da250c61112861bb489f4493850a0c6c01c82c5084e12ac249883d2752301c6ca8633256610ac69b44938d6e454437b863317f612842904427973e2e645ca861716e10b561628285063600e41c1852709260b54122863900e20adc14e94cd0a7250dc87f8f6304aa430216ac285063600e416284271b0631146888bf50d360b546444427892612ac213863317f62ed460386d117b5124e5cf8b99172a2dc43688b84884f1adc37b8427109e365439093a8858b46141424039a30a17c401c8d83188a2e5469686110d3618c4477942280731adc1c18ce30be246143708647063e09140b2863927d2188430282c50c0e18542fb8ae9092618c4939913f10a2313446d8da50f26) (ReplayFast.packedGroup 6 0xc4c3b18758811317b42fa8657002600dc1e585fb0bfa15dc127882104ce52bc229808f0f8a122404c80891cea37e4069869c813315dc10381ff014102260618013006e51dc3968ebf1cb237fc3b38464810b005c03580090bfa15d42f68577063a5144133801f010a0fdc189875904a6287c5138a2514422eec97440858a9e17d42fe86870bda195c38b8705067e51bc77c8d490965007e2fe85ed04ce004c1e58575111d005e0358009002600dc34385750aee15ec2e483fb080203840428155002e141417b877923060a3404c8791173a040446394db2889005e0aa80e10aee15d42e485af0a9e20845e981cd0452029c00f85750aee173c209824f01c210040098037002e52e473a408587f6153c41a85fd0012514403585750aee4f2403d85ed04ce05842d9406b8012153c2fa85ed010a1d142a78009010a17d42f680a30cae0a8c24083ab0732055403583f706b205542408013006e0f2c2fe86870aea022416c82f30d161de4395855d09c648340bc8f0f1e061b1c76b406b87320eac2f685f50cae004c01b83cb0bf617f4339824f06c6460c3a5801528f21a7492a8ec300d638ea051c54f0012021440a83fb08020eac385839902aa1de408c80af022253343ae85fd0d0e0e641a383ab0ef205541fd80e10802004c01b828d10ee1e445d88ba301460b2ca3f41118bfa1a1c1a380e1002600dc1e585f505422c444e281110f3250e40b984d1241a225473a827b1bf104462fe8687068e11440cd80da815f20541d5877907320fec0708013006e093c1b19183051a1e4492a8e7502fa4832042c013079615d42bb85c928de3b4c746871708421c141d58f0f1dd20544042870f05460dca042c0c3002600dc0358e511cde05e4906804110b60654709406b80861f52004c00900d6000438885750aee172404f811080d71bc4004c143001202140b3854f0bea17b40b788cf03024f1403586572502119c3f6406b8cf617d434285fd0d0e1a042ba85ed0aee19cc32c93c9045e08a4111930700d64c5c1338497015e296c5068a2b1492162c527416f82860024042854f0aea15dc2e48111013e20840758587029b149429a871682870ec4042409f8d0e15d42bd862f03d90216004886d013e0dcc04284df0a9e004c1e585f50d0e15d42f6857b0ce6053417c80b50e96233c32b818128f2050c0f68467104105362a78009010a027c436837309be17d42f68169081a0534467818117ee528c0a18817289a089c15e4143802a17b42fa865708e6004c01b85fd0aea099c1fb83c70f860c4c3a89293241a4dcc0a1414d90da10341b98013006e15dc38b87050222205ca268227049e1f6ca378e311da63a347878ebd0296030c15641118bfa1a1c2f682fd04ce51bc083ced31df23a9460282ea813f021400486870aea15dc20f85c90cb24f241178229262e02662ba857714b629645298a5514861c2c2388118810b153c0048107075621b41b98013006e19ec2fa86850d0e1a042f6867302de053432b818104c600543a394790222026404288cb035a10e4394923f013e375c6ea94db1ba50536a37839902ea38c47698e8d1dd239bc7878207114a0534180416f8a9e00242fa85fd0d0e17b417d808904d205bc46784670cad05be34382fb28de516452b41078a9e002420f93190cb102d63818716801300242a786870aea15ec05a810702de00041db81ca82df041c05a80090a9e004c1e585f50bf617b42948525261613fc1db8457022202141d2816f0cae1c2c17680f70fda14fa0b7c47928de38c47878ee902de39ba083c0b50012153c34385750af6041c00081b303970be40f693171496296452982f1095a3ce20d9c107000202d400480130d0e205c17e871108f251bc79c851f1c61041e05a80090a9e17d42fe86870aea17b42bd810707760be41b5870502321c5c45d8657262e0bb413581ec820f153c00480b50bfa1a1c1a2852908720ae42fa85ed0aee15ec1cf81b30cae1c2c15182ed02321204206826b020e205ca1d82fd046506ce292871728de14d479c8e8d1cde3c3c0bc8288816b00242a785750aee172405a87110d0e15d42bb83b705f2519405b93171496296c52c81b314a502d62bb85750b921c441fd80090a9e17f434385750aee0d1405b8b2b016a0be4a3294cf107e4c5c5258a5b0367127452a40b587f602dc0d98b2b0bfa1a1c1a282b90aee15d42e485af0af60c74385839f0232153405a8505289a093c16c85c11162394a05ac6870aea15dc17e94cf107e2c74478862b0c622ab2004c0090de2153c29480b505da0ec405a82a3090211cc21c8349002600dc2fa85fd0d0e0ae41ac83ab07320d1c0e58175040e08743f0829d0e5248fc9e1870b04120b5404881730aa908266f194e51cbd072e2fe86870bda072a05ac0b70bea17b432b946f0762352474640098a9e1bc429483b1087202dc1fd8401002603840d983ab016a0e643bc87a30a9a5114458882500120b842588ee08367526c70b40a384de08342ba857b036608243b28505247e093c051420d9bbe08346ed420980260f2c061820917ba199ca414045802615d40228ebd1d523a3c4ec8eb68c5f205c17c4101802600dc080400f80263cbc0078df08a9f153c31787150f0d1f261da88d48f0f51bc7a04769a8de22aa23fc71514ad08263e5820903661da43e4847f0f0d)))) (q (q (q (ReplayFast.packedGroup 6 0x153c27e8001000704e43aa804f009615d42bb888b115e226444f85b10875000600283b9007200f40028009002e000454d800307ee225a001c005002e000454d8039007a014400180090a9e1a1c744801f02aa0bdc091884b041e1c445748ae507c6003a00fc3b50009005e00280090a9e19ec2fa80170caa007a00bc03900a20014004854f1d120114385880f07460adc15d84b30eae3baa002c0030012153c00983cb0aea17b42bd80330002005c0af8051007a00e40029281076e1c441d2805f269a42440408abd29861cd4042827311b6393c568949505e21ec2002c0330002000c00b83f3000a145c03a405f8072005c01980090002000c01e83f3112d005e019871100661bc4000805f07ee0d64028803d0006002400983cb0aea17b42bd806b28a24d340f6909102aa081c16c94c30f22005a035c57506263bdc0448f4080bf014401e80030012153c2fa85ed0cae3a241f1806b1d19014600180090a9e19ec34284f503f21044a6184dc800b00240024017802600dc7a08ee7013a3cda002c5fb0d0a1462001c0030772000c0048575000a00cc0008017007a027c189875b0eb1005e2f680010bea1a1c2ba857b07ee0edc17c81ed262e52cc32b82af020d00161d880038012153c001801700a2001402f8001153616941da93170aea15dc5298a5514b2283441b85b10131017e00b80050a9e002400180510d0e15d42bb805f0e4a0be498b826d14a6295452c8a0d14b620dc2d880931a85017e1da800280a3004c1e5867b0d0a15dc5ef83e1174e3a2428b841315d22b946ab88a309a62c5c6a283e51a49005e00185750af6312c00286d90d0e0bf400983cb0aee01441fb85bf076a4c5c5298a5514b221ac2d8801680a3153c004800300020aec022c67b0bea007e9808716800b0ebc001c013006e17f42ba85ed007a00e4022826b06b2027c00f83130eb2094c50f8005080a08ac2bf8dd91c320ac40a5878b000651da002c25300263a947188df1180a0844002814b0f660f3402f4045807a00e4022809f000200ca022c039007a00242fa85fd0bda099c00f83f7299a030c32b946f1df238c4737880b180a259201ec5770aea1724004854f0cf61a1434386730cde0c1a01cc6f1006700242a7868500ad005e77c8e8d1dd23a947188e6f0186055c1098032801300241dc8009002e01442a7803d0072028c0228a9b03ae0a8c0548045177e0b640aa8373002600dc32a83a328de0acc7468ee91e1e2e34061820f0b35011632a80a0802f014401e80390012153c00983cb0d0e1c3c00b80011536028c1ef82f702aa048c3e1884b041e011438894a50201005e028803d007200242a785750af6028c1ef8017189620d200bc5fd0d0e0d1417b884b041e028415d81230f86005c43440a18d0e0bdc05040a3876a002204ccea5012709646f8405180a2002401e86870caa0ed417c8725262e295a028c009007a01440008a9b0bfa1a1c1a287c880a3153c004803d007201441da872480a3004c1e5870f0d0e15d42bb82fd076a4c5c4358a5114b629645298a55165e16c424e80c302ae38c4752811b1dd100f61d7800880731b64004401780a22132004c0170012153c2fa85fd0aee024c0d2815f007a11cc0eb80f32502115c0c8818f0e121c4407b82a10232077401c849513861bda01ec017000200f437880930bda17d42ba857b0cae0edc04c81ed0143295ca3783648133005c000854f007a1bc404985ed0e1204641d283b70bea195c0d285fd0aee33fc14e8495010a0f8c46d93db1601022612980888127005c2a78009007a024c388800107ee0d6415181d70de2004c01b870902320264a378ed31df23ce47748df11e4a39bc21084af0e6e094204cc0130aea15dc18e945106261d641298a1f052e0224752858111e22892049c54f0012005c01e86f10002004c1e585f50aea17b42bd8657012607e40b194c300f602042d9934d062610843b44093812601ac2f685f50cae3a3473c860d1d09024ea28801f00d717b42fa8657002651bc7698f2f1e723524210815311221fda01ed4b3002f00242a785f50bfa1a1c2bb8017034a057c01e806b013211cc0eb80f32502115c1db8191068a063c07b82a10072152c3ff915101421c2c08c921901262a1c16a836d066e138a050c54f02990266035803d002e153c2fa85ed0cae1c5c1db83a5014217b42fa86570bfa145c2938535260e51ac14e80988143005c2a785ed0bea01ac32b83a5076e002401e85fd0972063c1508099a8de0212044c5750aee287c1188ba8810b15dc2bd82050f363ba2035c03d0012005c2a7874307f620d42bb85750b920fec20083b70bfa1a1c1a285f50af615e407584b908ae05cc0c8818f0e1610fc01c8015054253c4146947900d61414a32824f05b2022404281491d96399c7818ee1022e3922044c0a51d4e085c7544085802600dc38f92550e7a3b247638e5929a237fa035c5fd0d0e17b413382f7024500f61d880178012153c2fa85ed002e13d40fc85250a62233c38b401780d600242a785f50aea17b42bd8017010a02d40aa86570546120404483f706b202640f681e921220b6410387e127e21c2c050803d0bfa1a1c1a28394807b0554009803702e60664906803d1d0902863f08013006e0f2c2fa85fd04e20a7c949875d1d7e0cf41ff4099802600dc2ba87790d16) (ReplayFast.packedGroup 6 0x16a431b85af115e008c347887511164ddc69a8510803b1c54024804b030e0dac10b88b92432213c39087a902e614f429f86df09460074286821510fa0ce40b78864842b085c45c832711321854442921910a61e143158123036602e444486990a0e0854143401da2de007210bc70b114d08560f98874842744cc86e827521fd084617884a8810f183c31886d3250e211441e88470f9a1e9c8a88723088241048ff92f70dee021c13e8661103502be05c8635264602bc143420f8fbe2d42106c71111bd007623e801c81ef03dc267930c819b03343da415382a630ea104c265103220742a841ff90ee28a209fc415027d07ee53a8b0b15a62acc28e8afc81ef03dc92541ed8d3207b20d6c21f035907e620d856283db10ac46240d181a2037c23641d780be15aa0dec377069a06f40fa883d109e457a0eac49b0a59072e1918a7681ab1fe439187e928c215242a380d5241106cea108a41145e28b40d08a3c835b018417441998d3645841a88b6a832b07743c78ad4811f023c19541918d1e50720b8c79702e106063f381d482ff05f4520877f151d05f604f8a5f06ea28b205fc61b017d05d6a1c82f882e31acc4e740a1814229e2035c06b1601017e389805e82df04541ca416786fe1bfa000c0010bcd0586000844682bf0004212415b8002056a0aec0010f4903be00080ee82af000446b4155800211820a7c0010e7d053600087ba829300043f741438002096a0a0c00117f904fe000823882730004297412d800204b209ac0010c59048e0008ce4823700043d541198002313a08ac0012ab504460009564821f000414c41078002529a080c00107e903e600082ee81ef000408740f380021daa075c001089903860008838818700048e640bf8002468205ec0010c0902d609a8cc080bf017c05a851b16a502d638680b481772b1c042c085158502d605a8b0b158a2c1c3568449156502d638a8ac1160a027497040b1813e29ca057c20b28ed02a641780ba814f183c54e40a58e2a237a051c8d315b9028653081a1153d027e1b88770813b1ab435c8a7281330d6c20c40938c22183c509408f8e3628441a68a0c80bf1c5402f408ba3660004073828a80bf2a7402f80898e1a2c1202fcac116062c04958883d22a2017a042ca65034229f203aca8b06e229ca039c6f5054e4ca4048406b99062e4c6664063a062427a02fc8bf155d01762cc83990b410146028817f208606147ce405182fe4212023c36f151d011631984928087142c6204009858e002201ec13f074d00e60b984f680670ad405f400580fe001200fc63d03f5005e1ae850e802b11142b34013870620b2004c37b05510016040865c800718440394001801200140018167000219ec2fa868529ba4c6427e954309ea185c2e5841b01161fcc3a48716801f036428a400580023ccc0018013006e0f2c2fd86870aea17b400784632616007c79f800527a6524408e94c30b660b6400a8e4b06c6010c0d883b3100a5144771400580023cfc00983cb08c6116c21c8f33000617ec2f685770af238b400284b1029e1bb47908655002e01742f2808f29d5007e00983cb000200ca007c0011e66000c0098037003e3cfc01c949129860b6400a8e4b008606c4007403980023cfc0098f33000638b425883b71b4e2b0a00fc0011e66002400180130aea15dc2e48b75003e37b401c8e2d022a530c38588e3050a10fc01e83dc8073000400f8ded002600e401ec43d07f63caa01cc0011e66004c2588a92803f15dc2ba85c9002600047998403000600dc9cc94e30f7e093c15d8e0f00ba38b47668041029e495410b800f876e3b8a001c00f00d201b400484fd0005003e0008e870186003c0048013079613d4a6e93190976007c01e80830836116c00485770aea000498c8b971e7e1e047958013007217341e78475155500f60098001172e3cfc20280370aee15ec0a0816302d205747168ee31c9603e410d8367061605c201cc0130aea00e454f401f801e2b0c004800126322e5c79f85750aee51ca007c0130002003c21c80090aee15d400f878128d23a1c79980c302a60a8c790801709c212c41788e2d298603dc56840178002004c46d803f0caa0864766400f803e005c0074039879e2bca00bc001001215dc2ba801f0f0251a479982a3002619ec342801709c212c417883cf1c5a573c6c440178026000400485770aea007c3c094691d0e3ccc1518f21077a011c0a980c3080a00dc46d86551d9a086403187b70f720f5400b84bb09e216c41f44017803e000400485770aea1e047998d4709ca2b0a007c001001215dc2ba878128d23a1c79982a31e42011c0a980c30026101401b867b0d0a005c00783dd0caa12c417884d91d9a38b410a821923063a8416c94510f79007e00f80011e7d007e00080130796007c019c3fb08b5007e1fd8009000251a445184010aee15d400985791d0e3ccc79580c302a610f46f68033003e53c420985a309762e9c9e48eb9014a101a019cb750161007e000801300122ba45728e871e66054c790843d1bda030c00f84ef0fd61cf405e8e69113a05cc9d38e0e803f00245748ae50002356c2ba8d550d22485493e8d4e802f15dc2ba8d1b04623472007c5750aee523a004c715000215dc2ba85c928de3cfa002c5770aea172400080131e663cfc71684b111b50006000806900da)) (q (ReplayFast.packedGroup 6 0x193c1cf841905ee1e64093934d0e5e548a01bc081083a10549a68652805700ac04d9425048a01ec167816f0d8a1aac124855b002e058c23982d900ce081c197841905ee193c3cc81e301e21fec0cb80b7091a0fc421c8009036605dc0d783f9006e531c90587a1065a012431f815f037e0bc401f404992fe06c431980488287092412581870c06005c01783c900ce0cbc08f8418824f149c093411d86963e9c13a8fb0802f0cc403e82cf08320bdc08e81690c96191437081430c9e195404d80170de609cc0b040178906192c32286e10286193c32a801727ae07a49a682150e5e092c0aa41698e2a23a20b0c161089e09249a64163859e058c17c816905fa089c118416382c607e2110c221043a0bda023c2a7008d091e3ee87df22a2210c969414988aa0932087c2470292043c150412b932e42cc171910880c7449c7fa82df223500c6810840b00c600c409540cb847e4f941b087270195002e88e9101206e437c0058fcc81970a2420c82650a56206411f95d905ea032c1464297874a4e8a146c23f2bb214ac2e4828908320a342ce911c851b51b4580428b80be1c5a144c23f0a560994518839f067d0a1e1a18c3303850a1630c845e8503221c27a404f809e4212050c0a11545097698f8352822f045c78440d590861ff442386b109ca117406a425982d64e3c3d6883d0fe20972126c24d149e29242b88a5d14b20c6c525424d849a296c3888a56849b29242b88a5d14ae0a04526828508624afc05b8a59117e093426d8a4504b2292a126d2bf016e15c452e8a59117e213c39088510ffa214c3c2868f0d5a10c4318886710d60024466814103660dfc52593d927b609342ed8611073611dc057428594b215c452e8a490c621ab434792d7250e291a140ca4908fe02dc1408a4709422962140c2810d1e2962140c57114ba292423f80b724e6215439188510fca214c3c286b714ae18c436a82810bb6175c3088a0d023606cc5259171093245fc8f8882908d2290c187881e850315c452e941314910966084884f0e424f642ec869910a21ff442987a70a8618c4433886b0d5a0bc4668824d24b609641cd80d108ee12aa093c127001109de86c90ef04ee3f0213dc69505c909ce37085f081871cc4008407b8c02030a000c6830001001603d80048287050c077426f86a2283a136ca5f14ea0d3c507426b94be290c1a68a7484c70a0413142698c4a1af2133c4330e722fba09ec137027a129c0868138822f39ac7678e4d022e3b920e9c1d309a9098e86b8281204e0c2c886421b85a60bda0fbc6cf14c501ce0398008839700240e586111452461446c41cb958e12642a184bb09ea1a3c36984e50d6246dc0c88843107a1f7c3fe84b50d9a044c18e821b0396297404c8a8f02124f5407e80fb1cca1cca0e5c4e50d1e46dc42186b10ffa072c36641d583ee2b543858ace80371b5c00d415582aa111428440a98346067c07280c68023004438984390cd602dc388804b96022b0456d88a511421ab427384490d26126c02581d480231c4c388866b00220d7c291834080230dac5608adb00222a72025c5210152012a12dc4990ade1aec37e42598d421b3434a8a4a842302dc10883da82bf446486d830b2065053e331850281c303a40a7408981c21c5404440e18e2a1c4c58180e1257e2bc49d680a70d5a1a4c9658aae81c32b6c3898b03275a4b3c57840d988862b7206bc0d720da03647a840c38bf217cc07480e0801327cc0618a070f822824004883d22a21ae437b863113f1036e1c09329056605b49d3820881871c4450140099406036c4fc8a050f82282445e887b01864ba44ff885910b61a3c35688bf10a21e5c3fe938f268e27b415d800921fe27ec1268cd10d4211dc1cd871c80130d243e08a0902be08640d989f1069a27d4370823f002e03ac4f9863700122802061ca0301861f0438a853c8187030c06dc9f726222812061c0c3271e2812061c25b04c628043e08a09243221443cb80c313e2096431c81b313e6002450240c38692096c06185f901b60d3c19489ec81b717e44fa808d0689030e21880c313da184433240c38f82030c06d42638c6e170c4fd869926de09649a389f1266a27b212dd2e913fd09661a6835113ea04444f6425389ea239a00ec01d0d3d017600e805c801b00740064251803a1dea100c01d040108e600e8458808700740214053803a014a119c01d11d5053600e814c84630074243422f803a1682115c01d0b7908a600e8428844700742da421f803a166210cc01d07a5085e00e8594842b00742c7419d803a15f20c3c01d0ae505be00e856c820b00742b44083803a1592036c01d0ac101a600e855e805f00740174067803a020a027d1310a8a44b2026c6a72795012e45a8546809345ec37b40238d5a2dea00ec8a7003a1c44459401d914e00740118049074a4fba024c023003a0124025819c80471c5400e806900ce0124025885d0376041200ec01d0aae00740348067004606ea00ec715003a2174011c893042e22e4011889f24322214457868f10a21ff442988130d6a21d40268533111a4b84444404d915e224c034804f009601b444584fb09ca0f9423d86cd061640aa011c2171172013c02685a90c6e16b42d7879f115e008c33f868f10ea222c288882f27d245448fc81b2803b085c45c804f009a1c54449801d113e) (ReplayFast.packedGroup 6 0xd612f80ec8063017ca03402d843e0e5c117402782d62ae200fc0110e2d005e0a580cc80271494008c66b0022005c3888013049a2e1c389804b016d004e388866b002606cc31986710d5a1c4c37b88510ffa007c1918a70803f1ab43508ac08027004c00bc0110e222a72009c013048a0e0406140138cd61bd410640118e221c4c338866b155e02dc1908ac0801f1e5c18c40078d7e4a9ca3040058ee602da000c3a5076206e40d28017049a009c00f8533000201040028a9f15462a845488a9502ca479c1a6809322ee29e2002c0b7000e2c2c55a800511824e8c0ec4007800e2acc553889514c60f444b64007a2f21b8c4008add11a22c1a002cc851616230455a4001803e14cc01383a50002004401f40018372009c38b801f031e005c12683b7074a0ec400083b9036a06dc0b980310dc20074a1995c7000e4e8c009914f0686210401484a5280606cc33b867f0bf2019c01685b9040e07148e28269100e21c42c2800f000900c605b83b9034a00c40d9817f006a1884135803b107d00d60bf8061292209a2018c433006a0a6c0b6922d0ec207fc04783fd0c2211cc351401f804e06e400b824d074a0ec40da81b70062007c0298717000e186444a84330d3600dc0ff808f0c22012446c4037aaba30d433481db006d014e1d883a5004e00c4008916b007f225446c8085013a112406c401f836e06d41dc81b900020ec41d283b7002e009c0d9824d02e6007c01f817f0cda047201fd0d92242443c814844b21de08b406394751fdd007e030801f2242443c16e90be803f05fc00f801d2866571c38b8029040a07f41f686c50b8d00c60138017049a0edc1d283b1000206e41dc81b5007e014c008803080a702dc46f88950e2214e4219808f03fe1a6c0499161108a210c3e6879300922a8c5848a770fa609ec12a844080930274152403f804e0e9401f80418e22237c008c217002100fe0dc83a5000206dc01f86970a4d00fe0da81b907620e941db8017004e00c40bf913280630934ae382170242149c0314027874a000429b8393015214dc38581b900621c241d2878307260edc00080270a5208141318a7080630e4c0d983a5000200c436183a5101a1c2429b87830e160e4c0dc83b9036e009ca0685250752038c0c940318a6e0e4c0544017876e0ec400081b9036a06dc00b86dd0a6e1b0c04d80f905f21a2426e85f709ad005e0dc81a5002e1c4405b8823160201ac12091c70169005e1d883a5002e4cc40c78533076e00040dc83b902e6149401892e30d8a462c14d817f0d1900c61d280010372005c299852507720edc1d89331031e1c5c0da81b702e600c4130803f00ce08740ef826304da0e3201fc2f905a20b640b9808104020524346401783720edc1d88001036a005c17c867f0d12135c26e841109f9005e000803f0372005c018c09b05b20edc1d283b90a4a045c0794017874a00040dc8717076e0ec41dc81b5036e4b8c362918b0082005c276842d23be17ac121803109aa074caa19319269900c68c585eb09da20cc17f90eb081e2204a5d4017836e0ee400083a503721c5c1d883b725c61b148c58041034605cc00b80950151005e36292e30cf21c5c04d82d9002e00c426a80c729520bfc01480272bb257843af83f0806312ec14080308083068c301809723be02a201fc1b9021500de10e8200806340d4899911b21fe0c240a38130803f1c240bf84270021001646e904904fe3df2000c18903160ee4000829b0062063408e81b280030ec40c5818d077206dc0008061000a1e0c984820510be0704671824d23061c24132803e800b0004018818b031a0ee40da81b7000a08140bf83432b8e17e412585b90275001603081c119c6099437c40018062062c0c4818d077206d40db800500ce156410e8001072608740b6956d003e00dc1d08220806f09348c1956d0efa174414783370d4a2a22000c18b031205b4ab68031031a0ee40da943902760004012824d29d200dc384803f811e174201bc28f003d00160c5818902da0ee4a21956d006206340dc81b5036e02040f583b7000a09348c1801f286e1df42e8828f066e023c0e0939925ca016436d86f3235e03aa00fc1e51451001604081eb000200d438b86db0392510c31e801f0d8a0fac0878005030e134a01ac0810b8a1c62018c031076e0ec40c5818d036a443c8908035049a00060008174806b0b6416f91831fdd00c601883b70762062c0c4818d077206dc7e090ef221e448402080d3006e05b403090bf04ca54cc01a82dd0382071c1268205226a4b8c0d89431099a44c201bc1b7036a0ee40c6818903160ec4018803722420edc01f94c3015a0be4130867f011a01841c48266807f09348c1943704d100de41191850026191c42086228063062c0c4818d07720a6c13b81b2805708dc04340178c86192405e400b80160e94998400b8e2a192c32786550c8a4ca4388870b002e058c16782d90dc2014c01b841905ee4fc41c180e1287201843fd81970e9a00fc2a08527089e114c06b8031001619d430f802a807f017401b93f107061c5438580170a7d00de1cf9330802f1c2c16783450caa4cc41d28715002d00ae0d5876702a64834202913a802f0914a12807b0bf21b8411f80ef019e0b3c00b85f304924cc401b803f00f200ac0a1403f847e17cc124824500f6180c1198711059e))) (q (q (ReplayFast.packedGroup 6 0x571c0028069003a00a400880c30446006c1e28101009e093401c804d067e00fc03a40398e1a01dca6283b50071006e6b29518800b0e8c01a80110722000c56d956d00062abc1d1870d09160014794912b00a6029c0d986351582006c13e9152806b00443868003015614dc01a80430e1a00142459144806b00441d180ab0a6e0ed4001839319ae2034386803d007200d4abd83a8807b0044055853707461c3402b4011876a000c00883a3007a02acae3806d009601f405583a3286604ec2f482630111012e01e80ab009e106412683a328660accaa0804a80fb000c01e80ab00da0f5c1d194330bd24dc433f804f003a00a4ae3808300fa2b6c0298aaf1582029c248407d80fa01fc11c8223029a0fbc2e9887e81132994533807914d226c453b4083874602aca1985e900060f5c9b886890cfe19dc03e807f091e053432080830b5613a4a9f408381561064126943307de167ca1f804a809f0e8cae380032bde047c8d3860b07ad00f601e8089016d00f62a18003003d00e6073824d024a012a001c65507461c2c1dc8715075e000c0218251016e00e415d82b7007a239c899819f19ae0ed4328864d2986020c0a4817f082e012ca198740807b19541d1870b07721c541d780030086094415d80b7056e0afc1da8651009e23b4479808b2986023c0d680b104c600f4532408fabde023a045c14908aa012c143808e809f010c05b84c709961324a8b820304c62994539803d94ee29841908a62800719541d1870b075e00e415b81b3057600f4027808b0266020c1e0801d00b2000c46c408b811600e415d83a3077253340cd408b80720ee41d182b7009e18642f793c7020e066a03ac3b50095013e01e8715012a00e201ec715075e00e41d1870b056e06cc15d82bf05820ee410880ab09ea1b84a19801d005210bc1a19187104650d40638285038619dc33f824d2bde066c1e583ef07b2056c24f803d04d217fc054809f04dd00e638a865501da004c36f8075298603ac05b83af00120adc0d982bb057e0e8c1dc80430c32022c06e870b076a00e41438091016900e602c8039015a013a076c0eb016e0adc1d183b911e61c2c04840eb89ea03ac265807481d70e8c1d780090772009203ac3a3056e01d4004409981320e52074c335015900d6112803481cf0ed4130821b023e01fc17b868325c604b41d183b9074202dc19988f2816b09a4130824c80af004c05a8057033a02aa072c3c92891038e00080aa805b038c0ac81bb01ca0e9401691331f96416c0c2800881c70e940168183001100b605a8013005a02aa06cd13f14e5000e1ba863310ee000c04b40d397f230445f4825b17e1033e3018ba081831ab436a84992676560c1828826815700cc0ea40a59186428203ac3b90ee900ce01980d311b100ce06980a501b202ac15d80b70d6e016401981b306ea18cc8e488550e46213c39080d30976025c0fa824d06c6084405d875316ae4ac4128807503c2028203aca6d03422bca019c0d3012e00cc06c86b701a6016407186fb019e2144427824d0f2e1c841b1807500121aa400f800901b208ec15980d300b218e4aec93a7258e07bc3738a7314d24c44073407581b2016401980e3016e033c12683630d6e1bec42987a701a6030444a80b311ca18c482080a1003e046c051403381b208ec159805906d60ddc00480ab0c3618e401980e100ea09341b195d9026a01641b880d314c623943b6407581c202ac07180b701b201641b8823b01a61a6ca13807514c61db425080e782ba0282071c0d30149036606c805301c6288c02c86b722c60d3c27c40d98e2a0362071c0d3096e0362070c0d3012d036606c8a2501a60164056805901b2034c58489cb14e503660698059012e07fc056868f0c22036405b80bd0b1229da06cc68f0d6206841528a6281af196c99040d38e1602ae3e3805980b2337c05b4059951201643858a8e80b32a2c0558a7d0d3229ec19d88bf14f2213c02c8721268e284202cca8b01560164542860901a501660558a7d0c4e093c02c8a7b0a860bc4356868f117e05948e38851048e1ff44db95a10c260e6c07f82df04b9034e53e80ab27b220f48a88596819f07d4427834d08d648748af40cd8a86007a058c0b1161103264b48b08818b478c39086ea81871c341c28701018619fc360838f229e338c10283af042606ca061c7010cfa015a007c2c722c2066442187cf001d02f660d81cb16110046008828a816b004444340ad8022099a054c01103f5025e0088432811f004404740958022220202bc01100ad024e008810a810b0044583408180222b7a03dc011144d01e60088a7480d70044569406780222b12031c01115f9017e0088ab280ab0044550405380222c0a028c01106d1010e0088528805f04146718043068e10d421b82d7005d013e83b8545223d00f60088b0b15ee01545144025809e0144094817300a6009404d803d027a1b0c03b81cf0e0d014e43c805102e64e9c02984f30191014e0089207011e0acc104404f80a64482012c05102e604a403180e7242e16440128047026e492c03f804f00be44ca027c0b70666013a031c05102e604a443c83bb2546009408680c5229e13cc0748047013603dc0eb804f016d014e828817920f5012e0958848809321440bd817080831abc350403f844a1cea01dc18108f500de66c81091571) (ReplayFast.packedGroup 6 0x24012836b0746004c05293a721fe42847fa905b224e032c7b1814b01f6095c507807b142e286c514825d0d720eb200fc6e100321e743bb8e6c80370064004802d0026204200cc05d012602aa00bc035001a0a5c11f8361049a00a48c2801b0366016c030800d00d24e9c00c80030122002405b801f0046005c7c882df07863d9200bc1b306c2093412781a7002e0c8c04288a901922c244568ab103a2214c04e87850a0e20ac05781f308ee2bec0b3803b0846022a00bc1a7035201e4531887310de29cc53b81d10c6a02749b9885310a21e143d387fd002e141c1414017969e005c3c684eb08ee1b24242846e80470d8412680b700524614004800d047e006c04881b30006016c0308069274e006400f8335049e181c7d48f8f1f6e3e847d985530352069c29e853f04f20ac43c5876f06ae0744011886f14e629dc92a84eb0da1008e1b081d104f2093411f824f03e6008c5848ab115f6021c01d8111153d008e0d482b10f1a069c011861d00562bfc551803b008100ae35981a9119223c42d7815300a6226a011c883156a495427588c8803f02e45318ab515620c8c9b9804900c900661cf9176801b0d8c1ae8005800a002402c824d0592006401480e10d360d3400681bd04b22c22006cadd001a2b8200cc02900b2093400280e1001200641aa81b280330934002800900b203840de800316121a6c36f8059059200240238a7703ea162435983230f2a20c451483150d9600fc0f785af086e033ca73807e801b0ddc0114005800a09341a48051005200340d9838700b200cc0278097112a07bc00c8843107a1e4c3cb9151003e29dc45f8a72803f1a6c16485931612042435983230632007c1734019a64e025a006c05904e205fc3e8922110ae0324af688d8800b0064002800d003b00d405b4019849a01641a680e0801b00a404b800d112a2364126869b00b21b3c01580ab281a2982006c059049a003455a81f700bd00360718059059205cc00e8c1b00320eec18e804500f20dc435c800d062e1d3c4e5907721ce051410582aa80330e1c03c81b30d72006200ec01d15c24c9c41e87f122b62b1a00ec8b70d9e29a2005c35b0016000c18e839f0d96007496e40958d1e0d6c0059329000618449a38191108616bc3ef87fd00fa12d436692dd02260c7404c408f864600d4350401d8b5e01f2003c01d000d002e0058006811702fc00340038006001a044c539000d020e875800680ff144c003407d87fa001a038c071000d01de0ae800680eb52b4003406d82ae001a034ccbf000d016e1f3800680af050400340538baa001a027cc35000d013609180068097046c00340418232001a01fc115000d00f631c8006807718dc00340398c36001a01bc615000d00d638a800680531c2c003400d86e2003200dc6e10035007e0b987ce803b0d6c005401782a21c72003c0071581004699380c5107a213c3f8814f0ded00363ca87970f5221448dd85e12589001e00e8543001a2c04178805302e61a6400b86e5243e4bec40088310a8e037c00386b300b64a6c162839b064a10240088991131e1f5a008c6e51002151c06f849b0d321b4c8ad81ed283e1fd42eb8829059a24fa003c007191a0074008800d1602014c00b921f0a860bc437288010a8e037c4188b6f003e0b6463c894b128e328c0f684770d5e01040a584ab0589007e006801116de00745808053002e1b94418854305e231e46518c2503da15bc357804105b612f200bc0171926001c646800d00220e2c41d4017800e0044006838b1602042400b83911076334a00bc007002200345808d7d006e130c0144007802200341c58b0100a600740b985430d321b4c25d803509ea005c00f80071a5e00e401b8d9b018618ec25f8843268e2e6c3058028807313843c4803b07ca0c0c1888292800f138424c86990da64a74372805b25361f8c40084c122e20c2418280df1e0248dc4b28006803f0044006838b1602005c08484bb003a150c27a84e100a61a6436983910a6a33043c19131150e1e24186803a802f00440068035003e005c1c88032802f00e40068b0100a600740b98699108603543ef87fd1a5e2d44ac182df002d00e601a801d09c2126458080530d321b4c06b91b710c617643fa880915b500d63588b00803f00742708499001a05cc0298699003e00d45a880390fc64e5c26040398da61c8406b8826806b1b4c3ee87df0e66210c06b401f803a138424c800d02e6014c34c801f006a2d443ee87df0fb2200c2609171028a040c06f9488806b13849cb80fd23e224fc3f280df27e9007e2708549270a200c9cb820e8023033400e400d803a150c00f8b010b762a2400e854305e200241c28a71001a13d400880c3070a014c34c86d307121e0c605913106f2034c1638bb8801b0e1441d8a71070a030c0068029803a014c56d805b0ae1005e35884e109321a6436986e925e6211442187a70fbe1f9443184b523e2178c2ee80d1002d007601a8029003a2c145388b19160100d6567896100622b6c00e8a71005200d48ad87f910aa4d04582403594e200a402985b71a8100a63868960803b2584004870d11be1c34582831f15b62c04967805280370d7406d40118a761bbc017400580221c3401a839100260e8c01a95c7003a50cc00180110e1a0014034801b01ea4f0c07286890585006e1d180352866)) (q (ReplayFast.packedGroup 5 0x213c39088510ffa1f9400080ab002e285c51280d70181000600d86f50002000c04e92e10175000e00e800109fe150c00d80030dea001e29e80188007000c002c8230499000e000801b013a4b8400b800306a2285a001c0010036027434d85df002e455428092e1070605cc00184bb116e00443148633036601bc0f78a63142a2ac4191800e8003001c00080050706085c534800b049a006c00b8add143645841a88843107a1e4c3fe9151025e09ec9c091f915b207342d781b3006e163402680150105002e00d86b90706000c994835b15ba027c1dd868f26a2002a002c00700361bd402c80a3000a03a40ff8611112a18c43d780d8800b14cc00280590006006c01c800d006a08f411582290042008c01281a1003e29ba012c01b15f60c9c579402383c2010a010c36b02fa012c044401f80b2006c0d0868f000a1bd49268327014207845364007803a006c00485430dea001c534801f000a0164153809d14e61bec427872110c24c440ff80a100424ba4536402188620864a91401f803e005c507401f80360024308801f049a4584a028845107a211c0d987a722a21c8c01e82450082298497b8a62803f006c03988f514e5001e00d800926ee213c3d48721003e016400b8021049a023412693290366001c1ad809b00120df4001834502de01f436285af03ce2bec1df8abe8043006c0049377109e1c8442887fd0d72458450b808f1449007e00d86f5066a06842d38a2515ba007c05092b10175007e251800d066a001400d81a100061bd48b780bb03c22d5c579401b8052006c584868f11b2005c5149347107a1fc45708b8b158d006e55a803516122b1c178868f016e1b4c00d80ab15aa065427a8017017a12645148173012a4d1c29f824d0522210a00dc01f006a010c2188b09158e0bc434788d9002e015c26d8a29036600249a382350c6a02e442288430f0a1ff4010801b049900860d9809b059e07c453b809124222bfa00fc01f006202dc55a8ac70d322c24178802125722a8a010c021003f02ac56a801f002e2c24514868f006a02dc2729347108e1c8c2a48547034a11cc29f8252803f0e0c017401b88ba29da00cc0350027008c00f801b0056009401687990032002405b80590156004c47380a50066197c269858320b60e740134033a1164e9c09f8074805700b400c80090056004c052402b80560094011802d003e006433e867f000a026c05b80ab02720e5414a801311ce422c036402b8cfa19fc01180050136006400480ab0272011c0099132804b008c002809b0036007c07b4023804600b400c80090026428482d8179073244ca011c029066a00b400d87990032) (q (ReplayFast.packedGroup 3 0x2cc8208054800f00140148035000d003e1be8078800b00a40008097006a000404280010052306c03c86b90706001403582170102017c2248066800b000403c80b709ca003c42887fd08ba0012007c0010052306c45f805e801b00a40008017012d000e07080018002006c01a80030dea002e29f80128007000405580170006286400583510009002e00080ab002e000c50c861115a21a3c00d81dd054a2a92001c0010156005c00d8035016e000c8e892730c6606cc994824d03a22ac450a91611086298c3fe84c48007213c39080010156005c0058003141e208c8b0824c80171a643478ac28007213c39093470036) (ReplayFast.packedGroup 2 0x10052306c0028009001e00d400180050052002a001c005000e00c401480b70002306c04286ad0012017c006807b000606cc03383bf0b5e014c0318d8100f1000e000802918360214356805f0c62472442987a7000e000c122807100ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30827 : (runProg 6 (evenMask 217) (s30827,get4 s30827 0) p30827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h46 h47 h56 h64 h77 h78 h91 h96 h103 h106 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30827 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R Z7181 u77 77),(R u1 Z6 1)⟩,⟨(R Z967 u91 91),(R (R Z4746 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),Z5291,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6058,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4004 u14 14) u78 78),Z7456,(R u68 Z173 68)⟩,⟨Z1151,(R (R Z4818 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2068,(R (R Z5467 u91 91) u106 106),Z2068,Z2068⟩,⟨(R u121 Z2939 121),Z6322,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4238 u56 56),(R Z7685 u47 47),(R u1 Z398 1)⟩,⟨Z1342,(R (R (R (R Z4898 u14 14) u56 56) u78 78) u124 124),Z1342,Z1342⟩,⟨Z2313,(R Z5663 u106 106),Z2313,Z2313⟩,⟨(R u128 Z3243 128),Z6581,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z716,Z4508,Z716,Z716⟩,⟨(R u96 Z1581 96),(R Z5112 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2580,(R Z5798 u56 56),Z2580,Z2580⟩,⟨Z3503,(R Z6923 u77 77),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7245 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R Z4763 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,(R (R Z5317 u91 91) u106 106),Z1865,Z1865⟩,⟨(R u117 Z2786 117),Z6130,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z251,(R (R (R Z4033 u14 14) u56 56) u78 78),(R (R Z7483 u46 46) u47 47),Z251⟩,⟨Z1179,(R (R Z4847 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z5498 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2956 57),(R Z6386 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4290,(R Z7738 u47 47),(R Z490 u106 106)⟩,⟨Z1397,Z4951,Z1397,Z1397⟩,⟨(R Z2395 u106 106),(R Z5703 u56 56),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3331,(R Z6638 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z756,(R Z4564 u106 106),Z756,Z756⟩,⟨(R u96 Z1640 96),Z5177,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2648,(R Z5834 u56 56),Z2648,Z2648⟩,⟨Z3585,Z6960,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R (R Z7303 u46 46) u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4783 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1948 u46 46),(R (R Z5379 u106 106) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2857 u103 103),Z6198,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z321,(R Z4064 u91 91),(R (R Z7561 u46 46) u47 47),Z321⟩,⟨(R u96 Z1228 96),(R (R (R (R Z4864 u14 14) u56 56) u78 78) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2212 u47 47),(R (R Z5538 u56 56) u103 103),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),Z6454,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R Z4346 u91 91),(R (R Z7827 u46 46) u47 47),Z546⟩,⟨(R Z1496 u77 77),(R Z5014 u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2453 u103 103),(R (R Z5749 u56 56) u103 103),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3385,(R Z6702 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R Z4657 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5211 u91 91) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u56 56),(R Z5864 u56 56),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3639,(R Z7006 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3978 u14 14) u78 78),(R Z7408 u47 47),(R u4 Z157 4)⟩,⟨Z1116,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨Z1974,(R Z5416 u124 124),Z1974,Z1974⟩,⟨(R u57 Z2920 57),(R Z6262 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4142,Z7633,(R u4 Z353 4)⟩,⟨Z1302,(R (R Z4882 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2243,Z5567,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6514,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4387,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1531,(R Z5052 u56 56),Z1531,Z1531⟩,⟨(R u128 Z2496 128),(R (R Z5775 u56 56) u106 106),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3446,Z6861,Z3446,Z3446⟩⟩,⟨⟨Z903,(R Z4714 u56 56),Z903,Z903⟩,⟨(R Z1763 u106 106),(R Z5260 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2729 53),Z5990,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3716,Z7120,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,Z7193,(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z4750 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5297,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z6074,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7462,(R u1 Z180 1)⟩,⟨Z1156,(R (R (R Z4822 u14 14) u56 56) u78 78),Z1156,Z1156⟩,⟨Z2076,(R Z5474 u91 91),Z2076,Z2076⟩,⟨(R u121 Z2944 121),(R Z6338 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4251,(R Z7693 u46 46),(R u65 Z421 65)⟩,⟨Z1347,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1347,Z1347⟩,⟨(R Z2320 u46 46),(R (R Z5668 u56 56) u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6588 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z736,(R Z4520 u103 103),Z736,Z736⟩,⟨(R u96 Z1588 96),(R Z5141 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2607,(R Z5804 u124 124),Z2607,Z2607⟩,⟨Z3545,(R (R Z6928 u46 46) u77 77),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7262 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z4767 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),Z5334,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2806,Z6146,Z2806,Z2806⟩⟩,⟨⟨Z270,(R (R (R Z4037 u14 14) u78 78) u124 124),(R Z7509 u47 47),Z270⟩,⟨Z1185,(R (R (R Z4852 u14 14) u78 78) u103 103),Z1185,Z1185⟩,⟨(R u121 Z2126 121),(R Z5502 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6406,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z512,Z4306,(R Z7778 u46 46),Z512⟩,⟨Z1410,(R Z4965 u91 91),Z1410,Z1410⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z5713 u56 56) u103 103) u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3351,(R Z6657 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z767,(R (R Z4578 u106 106) u124 124),Z767,Z767⟩,⟨(R u96 Z1644 96),(R Z5183 u56 56),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2662,Z5845,Z2662,Z2662⟩,⟨Z3591,Z6971,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R Z7320 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z5397,Z1954,Z1954⟩,⟨(R u128 Z2896 128),Z6214,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4084 u106 106),(R Z7575 u47 47),(R Z332 u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z4869 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,(R Z5545 u106 106),Z2221,Z2221⟩,⟨(R Z3073 u64 64),Z6470,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4354 u56 56) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z5023,Z1500,Z1500⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5756 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3415,Z6722,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),Z4665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5219 u91 91) u124 124),Z1706,Z1706⟩,⟨(R Z2713 u124 124),(R Z5871 u56 56),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3647,(R Z7028 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3986 u14 14) u78 78),Z7423,(R u68 Z161 68)⟩,⟨Z1125,(R (R (R Z4805 u14 14) u78 78) u91 91),Z1125,Z1125⟩,⟨Z1984,(R (R Z5428 u91 91) u124 124),Z1984,Z1984⟩,⟨(R u57 Z2927 57),(R (R Z6278 u46 46) u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4166,(R Z7648 u46 46),(R u68 Z367 68)⟩,⟨Z1316,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1316,Z1316⟩,⟨Z2258,(R Z5573 u56 56),Z2258,Z2258⟩,⟨(R (R Z3181 u46 46) u64 64),Z6526,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4399,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1551 u78 78),Z5059,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 Z2500 128),(R (R Z5779 u56 56) u106 106),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3472,Z6902,Z3472,Z3472⟩⟩,⟨⟨Z913,Z4729,Z913,Z913⟩,⟨Z1789,(R (R Z5264 u56 56) u103 103),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z6006,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3722,Z7132,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z7199 u47 47),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z4754 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5303 u56 56),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),(R Z6090 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4023 u14 14) u78 78),Z7468,(R u65 Z207 65)⟩,⟨Z1163,(R (R (R Z4838 u14 14) u78 78) u103 103),Z1163,Z1163⟩,⟨(R Z2080 u103 103),(R Z5482 u91 91),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2948 57),Z6354,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z436 u77 77),Z4266,(R Z7708 u46 46),(R Z436 u77 77)⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨Z2342,Z5673,Z2342,Z2342⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6602,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z741,(R (R Z4539 u56 56) u103 103),Z741,Z741⟩,⟨Z1595,(R (R Z5153 u56 56) u106 106),Z1595,Z1595⟩,⟨Z2611,(R Z5815 u124 124),Z2611,Z2611⟩,⟨Z3550,Z6936,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R Z7284 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R Z4772 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u117 Z1905 117),Z5339,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z6162,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4042 u14 14) u78 78),Z7517,(R Z280 u78 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R (R Z4856 u14 14) u78 78) u103 103) u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2151,(R (R Z5507 u91 91) u124 124),Z2151,Z2151⟩,⟨(R u57 Z3002 57),Z6422,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z518,(R Z4314 u91 91),(R Z7788 u47 47),Z518⟩,⟨(R u96 Z1432 96),(R Z4976 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2439,(R Z5731 u103 103),Z2439,Z2439⟩,⟨Z3357,(R Z6673 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R Z783 u32 32),Z4625,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5192,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2668,(R Z5851 u124 124),Z2668,Z2668⟩,⟨Z3599,(R Z6979 u47 47),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3883,(R (R Z7359 u47 47) u77 77),(R u4 Z143 4)⟩,⟨Z1082,(R (R Z4792 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1963,Z5403,Z1963,Z1963⟩,⟨(R u128 Z2903 128),Z6226,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4113,Z7586,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5554,Z2233,Z2233⟩,⟨(R Z3078 u64 64),(R Z6482 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4363 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1518,(R Z5038 u56 56),Z1518,Z1518⟩,⟨Z2484,(R (R Z5764 u56 56) u106 106),Z2484,Z2484⟩,⟨Z3422,(R Z6790 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z885,Z4672,Z885,Z885⟩,⟨Z1734,Z5230,Z1734,Z1734⟩,⟨(R Z2717 u124 124),Z5958,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3684,(R Z7079 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z3990 u14 14) u78 78) u91 91),Z7439,(R u68 Z165 68)⟩,⟨Z1129,(R (R (R (R Z4809 u14 14) u56 56) u78 78) u91 91),Z1129,Z1129⟩,⟨(R Z2003 u47 47),(R (R (R Z5454 u91 91) u103 103) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2931 121),Z6294,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4194 u91 91),Z7660,(R u68 Z377 68)⟩,⟨Z1330,(R (R (R Z4890 u14 14) u56 56) u78 78),Z1330,Z1330⟩,⟨Z2266,Z5579,Z2266,Z2266⟩,⟨(R u128 Z3200 128),Z6546,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z625,(R Z4410 u124 124),Z625,Z625⟩,⟨Z1566,Z5081,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5784 u56 56) u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,Z6909,Z3488,Z3488⟩⟩,⟨⟨Z928,(R (R Z4735 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1814 u103 103),(R (R Z5273 u56 56) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),Z6022,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7159 u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7229,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4759 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5308 u56 56),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2782 117),Z6114,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4028 u14 14) u78 78),Z7472,(R Z225 u77 77)⟩,⟨Z1174,(R (R Z4843 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u57 Z2086 57),(R Z5492 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6370,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z464,(R Z4276 u106 106),Z7725,Z464⟩,⟨Z1365,Z4930,Z1365,Z1365⟩,⟨(R Z2347 u77 77),Z5691,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3317,(R Z6618 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z751,(R Z4548 u103 103),Z751,Z751⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5165,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2635,(R Z5824 u56 56),Z2635,Z2635⟩,⟨Z3579,Z6941,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R Z7296 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4778 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,(R (R Z5369 u56 56) u103 103),Z1924,Z1924⟩,⟨(R u117 Z2836 117),Z6182,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z301,(R (R Z4048 u14 14) u78 78),Z7526,Z301⟩,⟨(R u96 Z1219 96),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2162 u46 46),Z5531,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3012 57),(R Z6434 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z541,(R (R Z4330 u91 91) u106 106),(R Z7808 u46 46),Z541⟩,⟨Z1469,(R Z5006 u103 103),Z1469,Z1469⟩,⟨(R Z2448 u103 103),(R (R Z5739 u56 56) u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3376,Z6682,Z3376,Z3376⟩⟩,⟨⟨(R u96 Z794 96),(R Z4634 u56 56),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5204 u56 56),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2675,(R Z5858 u56 56),Z2675,Z2675⟩,⟨Z3613,Z6992,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3973 u14 14) u78 78),(R (R Z7388 u46 46) u77 77),(R u4 Z153 4)⟩,⟨Z1093,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1970,(R Z5408 u56 56),Z1970,Z1970⟩,⟨(R u57 Z2914 57),(R Z6246 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4122,(R Z7602 u47 47),(R u4 Z346 4)⟩,⟨Z1288,(R (R Z4877 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2239,(R Z5562 u56 56),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6501,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4368 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5046,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2491,(R (R Z5770 u56 56) u106 106),Z2491,Z2491⟩,⟨Z3428,Z6831,Z3428,Z3428⟩⟩,⟨⟨Z895,(R Z4683 u124 124),Z895,Z895⟩,⟨Z1744,Z5234,Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z5974,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3692,(R Z7091 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3994 u14 14) u78 78),(R Z7449 u46 46),(R u68 Z169 68)⟩,⟨Z1136,(R (R Z4814 u14 14) u78 78),Z1136,Z1136⟩,⟨Z2052,(R (R (R Z5460 u56 56) u91 91) u103 103),Z2052,Z2052⟩,⟨(R u121 Z2935 121),Z6306,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4210 u103 103),(R Z7674 u46 46),(R u1 Z389 1)⟩,⟨Z1337,(R (R (R Z4894 u14 14) u56 56) u78 78),Z1337,Z1337⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5585 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),Z6562,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z708,(R Z4474 u106 106),Z708,Z708⟩,⟨Z1570,(R Z5101 u91 91),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5788 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R Z6917 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z941,(R (R (R Z4740 u14 14) u78 78) u103 103),Z941,Z941⟩,⟨(R u4 Z1822 4),(R Z5281 u56 56),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6042,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,(R Z7176 u77 77),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R (R Z7184 u46 46) u77 77),(R u1 Z8 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4747 u14 14) u56 56) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),Z5293,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z6062,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4005 u14 14) u78 78) u103 103),(R Z7457 u46 46),(R u68 Z174 68)⟩,⟨Z1153,(R (R Z4819 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2070,(R (R (R Z5469 u56 56) u91 91) u106 106),Z2070,Z2070⟩,⟨(R u121 Z2941 121),Z6326,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4242 u124 124),Z7688,(R u1 Z401 1)⟩,⟨Z1343,(R (R (R Z4899 u14 14) u56 56) u78 78),Z1343,Z1343⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5665 u106 106),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 Z3245 128),Z6582,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z717,Z4512,Z717,Z717⟩,⟨(R u96 Z1582 96),Z5114,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2581,Z5800,Z2581,Z2581⟩,⟨Z3505,(R Z6924 u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,Z7248,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4764 u14 14) u56 56) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5322 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2787 117),Z6134,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4034 u14 14) u56 56) u78 78),(R Z7486 u47 47),(R Z254 u14 14)⟩,⟨Z1180,(R (R Z4848 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R (R Z5499 u56 56) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),(R Z6390 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4294,(R Z7755 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1398,(R Z4952 u91 91),Z1398,Z1398⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5704 u56 56),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3337,(R Z6642 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R Z757 u77 77),(R Z4566 u106 106),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5179 u56 56),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2649,(R Z5839 u56 56),Z2649,Z2649⟩,⟨Z3586,Z6961,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R (R Z7304 u47 47) u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),(R Z5380 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 Z2890 128),Z6202,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z328,Z4068,Z7567,Z328⟩,⟨Z1231,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z1231,Z1231⟩,⟨Z2213,(R Z5540 u103 103),Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z6458,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4347 u91 91),(R Z7834 u47 47),(R u4 Z548 4)⟩,⟨(R Z1497 u77 77),(R Z5015 u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2454,(R Z5752 u103 103),Z2454,Z2454⟩,⟨Z3386,Z6716,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R Z4658 u56 56),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5212 u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,(R Z5865 u56 56),Z2693,Z2693⟩,⟨Z3641,(R Z7023 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3979 u14 14) u78 78),Z7412,(R u4 Z158 4)⟩,⟨Z1119,(R (R (R (R Z4802 u14 14) u78 78) u91 91) u103 103),Z1119,Z1119⟩,⟨Z1975,Z5417,Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z6270 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4150 u106 106),Z7634,(R u68 Z361 68)⟩,⟨Z1305,(R (R Z4883 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2245,(R Z5568 u56 56),Z2245,Z2245⟩,⟨Z3158,(R Z6518 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),Z4390,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1537 96),(R Z5053 u56 56),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2497 128),(R (R Z5776 u106 106) u124 124),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3469,(R (R Z6878 u46 46) u47 47),Z3469,Z3469⟩⟩,⟨⟨Z905,(R Z4716 u56 56),Z905,Z905⟩,⟨Z1765,(R Z5261 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2731 53),Z5994,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,(R Z7124 u46 46),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7194,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z4751 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5298,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z6078,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4016 u14 14) u78 78),(R Z7464 u46 46),(R u1 Z186 1)⟩,⟨Z1158,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1158,Z1158⟩,⟨(R Z2077 u103 103),(R Z5476 u91 91),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2945 121),(R Z6340 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4252,(R Z7694 u47 47),(R u65 Z422 65)⟩,⟨Z1349,(R (R Z4903 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2322,(R (R Z5669 u106 106) u124 124),Z2322,Z2322⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6589 u47 47),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z737,(R Z4523 u103 103),Z737,Z737⟩,⟨(R u96 Z1589 96),(R (R Z5144 u56 56) u103 103),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2608,(R Z5807 u56 56),Z2608,Z2608⟩,⟨Z3546,(R (R Z6929 u47 47) u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7273,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z4768 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5336 u56 56),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),Z6150,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4038 u14 14) u78 78) u124 124),Z7510,(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z4853 u14 14) u78 78) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),(R (R (R Z5503 u56 56) u91 91) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,Z6410,Z2999,Z2999⟩⟩,⟨⟨Z514,Z4308,(R Z7783 u46 46),Z514⟩,⟨(R Z1415 u32 32),(R Z4968 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2428,(R (R Z5715 u103 103) u106 106),Z2428,Z2428⟩,⟨Z3352,(R Z6658 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4582 u106 106),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5186,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2663,Z5846,Z2663,Z2663⟩,⟨Z3593,Z6972,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R Z7323 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,(R Z5399 u56 56),Z1957,Z1957⟩,⟨(R u128 Z2899 128),(R Z6218 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z333 u103 103),Z4100,Z7576,(R Z333 u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z4870 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z5546 u106 106),Z2222,Z2222⟩,⟨(R Z3074 u64 64),Z6474,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4355 u56 56) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1505,(R Z5026 u124 124),Z1505,Z1505⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5758 u106 106) u124 124),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R Z6728 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨Z1712,(R Z5220 u91 91),Z1712,Z1712⟩,⟨(R Z2714 u124 124),(R Z5872 u124 124),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3651,(R (R Z7031 u46 46) u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3987 u14 14) u78 78),Z7428,(R u68 Z162 68)⟩,⟨Z1126,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1126,Z1126⟩,⟨(R Z1998 u47 47),(R Z5429 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),(R (R Z6280 u46 46) u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4178 u124 124),(R Z7649 u47 47),(R u68 Z371 68)⟩,⟨Z1325,(R (R Z4887 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2259,Z5576,Z2259,Z2259⟩,⟨(R (R Z3182 u46 46) u64 64),Z6534,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z615,Z4401,Z615,Z615⟩,⟨Z1553,Z5066,Z1553,Z1553⟩,⟨Z2502,(R Z5781 u106 106),Z2502,Z2502⟩,⟨Z3475,Z6904,Z3475,Z3475⟩⟩,⟨⟨Z914,Z4731,Z914,Z914⟩,⟨Z1799,(R Z5266 u103 103),Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z6010,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,(R Z7133 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7200,(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z4756 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5305,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z6094,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4024 u14 14) u78 78),Z7469,(R u65 Z208 65)⟩,⟨Z1165,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1165,Z1165⟩,⟨(R Z2081 u103 103),(R (R Z5484 u56 56) u91 91),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2949 57),Z6358,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z440,(R Z4270 u103 103),(R Z7714 u46 46),Z440⟩,⟨Z1358,Z4920,Z1358,Z1358⟩,⟨(R Z2344 u77 77),Z5675,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6606,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z748,(R (R Z4544 u103 103) u124 124),Z748,Z748⟩,⟨Z1599,(R Z5155 u106 106),Z1599,Z1599⟩,⟨Z2613,Z5818,Z2613,Z2613⟩,⟨Z3566,Z6937,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,Z7285,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R (R Z4773 u14 14) u78 78) u103 103),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z5356,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z6170 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R (R Z4044 u14 14) u78 78),(R Z7518 u46 46),Z281⟩,⟨(R u96 Z1210 96),(R (R (R Z4857 u14 14) u78 78) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2157 u46 46),(R Z5508 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3003 57),Z6426,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z526,(R Z4322 u91 91),(R (R Z7791 u46 46) u47 47),Z526⟩,⟨(R (R Z1444 u91 91) u124 124),Z4977,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2440,(R Z5732 u103 103),Z2440,Z2440⟩,⟨Z3359,(R Z6674 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4626,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),Z5194,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2669,(R Z5854 u124 124),Z2669,Z2669⟩,⟨Z3601,Z6982,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3884,(R Z7365 u77 77),(R u4 Z144 4)⟩,⟨Z1087,(R (R Z4793 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1965,(R Z5404 u56 56),Z1965,Z1965⟩,⟨Z2904,(R Z6234 u77 77),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),Z4115,Z7588,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R Z4874 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,(R Z5555 u56 56),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6486,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4364 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5040,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2485,(R Z5767 u106 106),Z2485,Z2485⟩,⟨Z3424,(R Z6803 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z887,Z4674,Z887,Z887⟩,⟨Z1735,(R Z5231 u56 56),Z1735,Z1735⟩,⟨(R Z2718 u124 124),Z5962,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3686,Z7083,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z7441 u47 47),(R u68 Z166 68)⟩,⟨Z1130,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1130,Z1130⟩,⟨Z2030,(R (R Z5456 u91 91) u103 103),Z2030,Z2030⟩,⟨(R u121 Z2932 121),Z6298,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4195 u91 91),(R Z7663 u46 46),(R u68 Z378 68)⟩,⟨Z1331,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1331,Z1331⟩,⟨Z2267,Z5580,Z2267,Z2267⟩,⟨Z3209,Z6550,Z3209,Z3209⟩⟩,⟨⟨Z705,Z4414,Z705,Z705⟩,⟨Z1567,(R Z5084 u56 56),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5785 u56 56) u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z6910,Z3489,Z3489⟩⟩,⟨⟨Z935,(R (R (R Z4736 u14 14) u78 78) u91 91),Z935,Z935⟩,⟨Z1815,(R Z5275 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z6030,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R Z7160 u47 47),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,Z7239,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R Z4760 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5309 u56 56),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z6118,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z228,(R (R Z4029 u14 14) u78 78),(R Z7475 u46 46),Z228⟩,⟨Z1176,(R (R Z4844 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u57 Z2089 57),(R Z5493 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6374,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4278,(R (R Z7727 u46 46) u47 47),(R Z466 u14 14)⟩,⟨Z1367,Z4935,Z1367,Z1367⟩,⟨Z2376,(R Z5694 u56 56),Z2376,Z2376⟩,⟨Z3319,Z6622,Z3319,Z3319⟩⟩,⟨⟨(R Z752 u77 77),(R Z4552 u103 103),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u96 Z1637 96),(R Z5168 u56 56),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2637,(R Z5828 u56 56),Z2637,Z2637⟩,⟨Z3581,(R Z6942 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R Z7298 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4780 u14 14) u56 56) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5371 u103 103),Z1928,Z1928⟩,⟨(R u117 Z2843 117),Z6186,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z302,Z4060,(R Z7527 u46 46),Z302⟩,⟨(R u96 Z1223 96),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,(R (R Z5532 u103 103) u106 106),Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z6438 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4332 u91 91) u106 106),(R Z7809 u47 47),(R Z543 u91 91)⟩,⟨Z1472,(R (R Z5009 u103 103) u124 124),Z1472,Z1472⟩,⟨(R Z2449 u103 103),(R Z5741 u103 103),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3378,(R (R Z6690 u46 46) u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z806 u78 78),(R Z4638 u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1653 96),Z5206,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2680,(R Z5859 u56 56),Z2680,Z2680⟩,⟨Z3620,(R Z6997 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3975 u14 14) u78 78),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u4 Z154 4)⟩,⟨Z1108,(R (R Z4797 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1971,Z5411,Z1971,Z1971⟩,⟨(R u57 Z2916 57),(R Z6250 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4126,Z7625,(R u4 Z347 4)⟩,⟨Z1291,(R (R (R Z4879 u14 14) u56 56) u78 78),Z1291,Z1291⟩,⟨Z2240,Z5564,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6502,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4378 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1527 96),(R Z5047 u56 56),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 Z2492 128),(R Z5772 u106 106),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3430,(R Z6845 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z897,Z4703,Z897,Z897⟩,⟨(R Z1760 u106 106),Z5251,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2725 53),Z5978,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3696,Z7107,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3995 u14 14) u78 78),(R Z7450 u47 47),(R u68 Z170 68)⟩,⟨Z1137,(R (R (R Z4815 u14 14) u78 78) u103 103),Z1137,Z1137⟩,⟨(R Z2053 u56 56),(R (R Z5462 u91 91) u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2936 121),Z6310,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4214 u106 106),(R Z7675 u47 47),(R u1 Z392 1)⟩,⟨Z1338,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1338,Z1338⟩,⟨(R Z2293 u124 124),Z5586,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6570,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z710,Z4490,Z710,Z710⟩,⟨Z1571,Z5108,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5789,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,(R Z6919 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z956,(R (R (R Z4741 u14 14) u78 78) u106 106),Z956,Z956⟩,⟨(R u4 Z1825 4),Z5285,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6046,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R Z7177 u77 77),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R (R Z7185 u47 47) u77 77),(R u1 Z9 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4748 u14 14) u78 78) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5294 u56 56),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z6066,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,(R (R (R Z4008 u14 14) u78 78) u103 103),(R Z7458 u47 47),Z175⟩,⟨Z1154,(R (R Z4820 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2072,(R (R Z5471 u91 91) u106 106),Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z6330,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4248,Z7689,(R u1 Z402 1)⟩,⟨Z1344,(R (R (R Z4900 u14 14) u56 56) u78 78),Z1344,Z1344⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5666 u106 106),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 Z3247 128),(R Z6585 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z719,(R (R Z4516 u103 103) u106 106),Z719,Z719⟩,⟨(R u96 Z1583 96),Z5131,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,Z5802,Z2582,Z2582⟩,⟨Z3540,(R Z6925 u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7253 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5323 u56 56) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),Z6138,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z257,(R (R (R Z4035 u14 14) u56 56) u78 78),Z7501,Z257⟩,⟨Z1181,(R (R (R Z4850 u14 14) u78 78) u103 103),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R (R Z5500 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z6394,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4298 u56 56),(R Z7759 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1403,(R (R Z4956 u91 91) u106 106),Z1403,Z1403⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5710 u103 103) u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3339,Z6646,Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z4570 u106 106),Z758,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5181,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2660,Z5841,Z2660,Z2660⟩,⟨Z3587,(R Z6967 u46 46),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R Z7305 u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4785 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5383,Z1951,Z1951⟩,⟨(R u128 Z2893 128),Z6206,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z329 u103 103),Z4076,Z7568,(R Z329 u103 103)⟩,⟨Z1235,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R Z5541 u103 103),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3039 121),Z6462,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4350 u91 91),(R (R Z7837 u46 46) u47 47),(R u4 Z551 4)⟩,⟨(R Z1498 u77 77),(R (R Z5018 u106 106) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2472,(R Z5754 u106 106),Z2472,Z2472⟩,⟨Z3412,Z6718,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R Z4659 u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5215 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,(R Z5867 u124 124),Z2698,Z2698⟩,⟨Z3642,(R Z7024 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3980 u14 14) u78 78),(R Z7420 u47 47),(R u68 Z159 68)⟩,⟨Z1123,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),Z1123,Z1123⟩,⟨Z1976,(R (R Z5420 u91 91) u103 103),Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z6273 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4158,Z7641,(R u68 Z365 68)⟩,⟨Z1310,(R (R Z4884 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2248,Z5570,Z2248,Z2248⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6520 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4397,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1539 96),(R Z5055 u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2498,(R Z5777 u106 106),Z2498,Z2498⟩,⟨Z3470,Z6886,Z3470,Z3470⟩⟩,⟨⟨Z908,(R Z4722 u124 124),Z908,Z908⟩,⟨Z1782,(R Z5262 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z5998,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,Z7128,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,Z7197,(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z4752 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5299 u56 56),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),Z6082,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4020 u14 14) u78 78),(R Z7465 u47 47),(R u1 Z188 1)⟩,⟨Z1160,(R (R Z4824 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z2078 u103 103),(R (R Z5477 u56 56) u91 91),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,Z6342,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),(R Z4254 u91 91),(R Z7701 u46 46),(R u65 Z427 65)⟩,⟨Z1352,Z4905,Z1352,Z1352⟩,⟨Z2323,(R Z5670 u106 106),Z2323,Z2323⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6592 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z738,(R Z4531 u103 103),Z738,Z738⟩,⟨Z1593,(R Z5146 u103 103),Z1593,Z1593⟩,⟨Z2609,(R Z5812 u56 56),Z2609,Z2609⟩,⟨Z3547,Z6934,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R Z7274 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),(R Z5337 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2818 53),(R Z6154 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4039 u14 14) u78 78) u124 124),Z7513,(R Z276 u78 78)⟩,⟨(R Z1205 u56 56),(R (R (R Z4854 u14 14) u78 78) u103 103),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2138,(R (R Z5504 u56 56) u91 91),Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z6414,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z515,Z4309,(R Z7784 u47 47),Z515⟩,⟨(R Z1420 u32 32),Z4973,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2431,(R Z5718 u103 103),Z2431,Z2431⟩,⟨Z3353,(R Z6662 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z780 u14 14),(R Z4609 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 Z1646 96),(R Z5189 u56 56),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2665,(R (R Z5847 u56 56) u124 124),Z2665,Z2665⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R Z7334 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R (R Z4790 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1959,Z5401,Z1959,Z1959⟩,⟨(R u128 Z2900 128),(R Z6220 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z334,(R Z4109 u124 124),Z7579,Z334⟩,⟨(R u57 Z1251 57),(R (R Z4871 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,(R (R Z5547 u56 56) u106 106),Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R Z6478 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4358 u91 91) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,(R Z5032 u56 56),Z1507,Z1507⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5760 u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3418,(R Z6761 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z864,Z4667,Z864,Z864⟩,⟨Z1726,(R Z5221 u91 91),Z1726,Z1726⟩,⟨Z2715,Z5923,Z2715,Z2715⟩,⟨Z3675,(R Z7034 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3988 u14 14) u78 78),(R Z7431 u47 47),(R u68 Z163 68)⟩,⟨Z1127,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1127,Z1127⟩,⟨(R Z2001 u47 47),(R Z5430 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2929 57),(R (R Z6284 u47 47) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4182,(R Z7656 u46 46),(R u68 Z372 68)⟩,⟨Z1328,(R (R Z4888 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2261,(R Z5577 u56 56),Z2261,Z2261⟩,⟨(R Z3183 u46 46),Z6538,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z619,Z4403,Z619,Z619⟩,⟨Z1564,Z5072,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5782 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3481,Z6906,Z3481,Z3481⟩⟩,⟨⟨Z915,(R (R Z4733 u14 14) u78 78),Z915,Z915⟩,⟨Z1805,(R Z5270 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R Z6014 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R Z7134 u47 47),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7223 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4757 u14 14) u78 78) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5306,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2780 117),Z6102,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4026 u14 14) u78 78),(R Z7470 u46 46),(R u65 Z213 65)⟩,⟨Z1169,(R (R Z4841 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2082,(R Z5486 u91 91),Z2082,Z2082⟩,⟨(R u57 Z2950 57),Z6362,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4272 u103 103),(R Z7720 u47 47),(R Z461 u14 14)⟩,⟨Z1363,(R Z4926 u103 103),Z1363,Z1363⟩,⟨(R Z2345 u77 77),(R Z5677 u124 124),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6610,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z749,(R Z4546 u103 103),Z749,Z749⟩,⟨(R Z1605 u91 91),Z5158,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2623,Z5821,Z2623,Z2623⟩,⟨Z3574,Z6938,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R (R Z7287 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R (R Z5363 u103 103) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),Z6174,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z289,(R (R Z4045 u14 14) u78 78),Z7520,Z289⟩,⟨Z1212,(R (R (R Z4858 u14 14) u78 78) u103 103),Z1212,Z1212⟩,⟨(R Z2159 u46 46),(R Z5528 u56 56),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),Z6429,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z532,(R (R Z4326 u91 91) u103 103),(R Z7794 u47 47),Z532⟩,⟨Z1447,Z4978,Z1447,Z1447⟩,⟨Z2443,(R (R Z5734 u56 56) u103 103),Z2443,Z2443⟩,⟨Z3373,(R Z6677 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u96 Z790 96),Z4627,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5201,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2670,Z5855,Z2670,Z2670⟩,⟨Z3602,Z6983,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,(R (R Z7367 u47 47) u77 77),(R u4 Z145 4)⟩,⟨Z1088,(R (R Z4794 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1966,(R Z5405 u124 124),Z1966,Z1966⟩,⟨(R u128 Z2905 128),(R Z6238 u77 77),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4116,(R Z7593 u46 46),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z4875 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z5557,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6494,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4365 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1522 u32 32),Z5042,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2489,(R Z5768 u106 106),Z2489,Z2489⟩,⟨Z3425,Z6809,Z3425,Z3425⟩⟩,⟨⟨Z888,Z4676,Z888,Z888⟩,⟨Z1736,(R Z5232 u124 124),Z1736,Z1736⟩,⟨(R u53 Z2721 53),(R Z5966 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,Z7086,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3992 u14 14) u78 78) u91 91),Z7442,(R u68 Z167 68)⟩,⟨Z1134,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1134,Z1134⟩,⟨Z2032,(R (R Z5457 u91 91) u103 103),Z2032,Z2032⟩,⟨(R u121 Z2933 121),Z6302,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4198,Z7665,(R u68 Z379 68)⟩,⟨Z1335,(R (R Z4892 u14 14) u78 78),Z1335,Z1335⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5582 u56 56),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3211,(R Z6554 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z706,Z4416,Z706,Z706⟩,⟨Z1568,Z5087,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5786 u106 106) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,(R Z6913 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z938,(R (R Z4737 u14 14) u78 78),Z938,Z938⟩,⟨(R Z1817 u103 103),Z5278,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z6034,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R (R Z7167 u46 46) u47 47),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,Z7243,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z4761 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5311 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z6122,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4031 u14 14) u78 78),(R Z7476 u47 47),(R Z249 u14 14)⟩,⟨Z1177,(R (R (R Z4845 u14 14) u56 56) u78 78),Z1177,Z1177⟩,⟨(R u57 Z2091 57),(R Z5494 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2954 57),Z6378,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z469,Z4282,(R Z7730 u47 47),Z469⟩,⟨Z1394,Z4936,Z1394,Z1394⟩,⟨Z2382,(R Z5698 u56 56),Z2382,Z2382⟩,⟨Z3321,Z6630,Z3321,Z3321⟩⟩,⟨⟨(R Z753 u77 77),(R Z4561 u106 106),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u96 Z1638 96),Z5171,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2639,Z5831,Z2639,Z2639⟩,⟨Z3582,(R Z6943 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R Z7299 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R Z5372 u103 103),Z1937,Z1937⟩,⟨(R u117 Z2845 117),Z6190,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z303,(R Z4061 u91 91),(R Z7528 u47 47),Z303⟩,⟨Z1224,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1224,Z1224⟩,⟨Z2198,(R Z5533 u103 103),Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z6442,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4338 u91 91),(R (R Z7812 u46 46) u47 47),(R Z544 u91 91)⟩,⟨Z1473,(R Z5010 u103 103),Z1473,Z1473⟩,⟨(R Z2451 u103 103),(R Z5746 u103 103),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3382,(R (R Z6692 u46 46) u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4645,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5207,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,(R Z5861 u124 124),Z2681,Z2681⟩,⟨Z3635,Z7004,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3976 u14 14) u78 78),Z7400,(R u4 Z155 4)⟩,⟨Z1113,(R (R Z4798 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1972,(R (R Z5412 u56 56) u124 124),Z1972,Z1972⟩,⟨(R u57 Z2917 57),(R Z6254 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4130 u91 91),(R (R Z7627 u46 46) u47 47),(R u4 Z351 4)⟩,⟨Z1299,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1299,Z1299⟩,⟨Z2241,Z5565,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6506,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4379 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1528 96),(R Z5048 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2494 128),(R Z5773 u106 106),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3441,(R Z6853 u47 47),Z3441,Z3441⟩⟩,⟨⟨Z899,Z4704,Z899,Z899⟩,⟨Z1761,Z5252,Z1761,Z1761⟩,⟨(R u53 Z2726 53),Z5982,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3707,Z7108,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3996 u14 14) u78 78),Z7454,(R u68 Z171 68)⟩,⟨Z1143,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1143,Z1143⟩,⟨(R Z2055 u56 56),(R (R Z5463 u91 91) u103 103),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2937 121),Z6314,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4222,(R Z7678 u46 46),(R u1 Z395 1)⟩,⟨Z1339,(R (R Z4896 u14 14) u78 78),Z1339,Z1339⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5655 u103 103),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6574,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z711,Z4506,Z711,Z711⟩,⟨Z1572,Z5109,Z1572,Z1572⟩,⟨Z2560,(R Z5792 u56 56),Z2560,Z2560⟩,⟨Z3500,(R Z6920 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4744 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z5286,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6050,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R Z7179 u77 77),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3763,Z7191,(R u1 Z10 1)⟩,⟨Z970,(R (R Z4749 u14 14) u78 78),Z970,Z970⟩,⟨(R u4 Z1836 4),Z5296,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z6070,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7461,(R u1 Z176 1)⟩,⟨Z1155,(R (R Z4821 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2073,(R (R Z5472 u91 91) u106 106),Z2073,Z2073⟩,⟨(R u121 Z2943 121),(R Z6334 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4249,Z7692,(R u65 Z415 65)⟩,⟨Z1346,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5667 u106 106),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3263,(R Z6586 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z722,(R Z4519 u103 103),Z722,Z722⟩,⟨(R u96 Z1587 96),Z5136,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2585,(R Z5803 u56 56),Z2585,Z2585⟩,⟨Z3543,(R Z6927 u77 77),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7261 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z4766 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z5326 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z6142,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z264,(R (R (R Z4036 u14 14) u56 56) u78 78),Z7502,Z264⟩,⟨Z1182,(R (R (R Z4851 u14 14) u78 78) u103 103),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5501 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z6402,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,(R Z4302 u124 124),(R (R Z7763 u46 46) u47 47),Z493⟩,⟨Z1404,(R Z4964 u91 91),Z1404,Z1404⟩,⟨(R Z2398 u78 78),(R (R Z5711 u103 103) u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3341,Z6654,Z3341,Z3341⟩⟩,⟨⟨Z765,(R (R Z4574 u56 56) u106 106),Z765,Z765⟩,⟨(R u96 Z1643 96),Z5182,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2661,(R Z5843 u56 56),Z2661,Z2661⟩,⟨Z3589,(R Z6968 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R (R Z7317 u47 47) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4787 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,Z5389,Z1952,Z1952⟩,⟨(R u128 Z2894 128),Z6210,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4080 u103 103),(R Z7574 u46 46),(R Z330 u103 103)⟩,⟨(R u57 Z1239 57),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R Z5544 u106 106),Z2220,Z2220⟩,⟨Z3072,Z6466,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4353 u56 56) u91 91),(R (R Z7843 u46 46) u47 47),(R u4 Z554 4)⟩,⟨(R Z1499 u77 77),(R Z5019 u106 106),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5755 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3413,Z6719,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R Z4660 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R Z5218 u56 56) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,Z5868,Z2699,Z2699⟩,⟨Z3644,(R Z7027 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3985 u14 14) u78 78),Z7421,(R u68 Z160 68)⟩,⟨Z1124,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1124,Z1124⟩,⟨Z1981,(R Z5424 u91 91),Z1981,Z1981⟩,⟨(R u57 Z2926 57),(R Z6274 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4164,Z7643,(R u68 Z366 68)⟩,⟨Z1311,(R (R (R Z4885 u14 14) u56 56) u78 78),Z1311,Z1311⟩,⟨Z2254,Z5571,Z2254,Z2254⟩,⟨(R Z3180 u64 64),(R Z6522 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4398,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1541 96),(R Z5058 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2499 128),(R Z5778 u106 106),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3471,(R Z6901 u77 77),Z3471,Z3471⟩⟩,⟨⟨Z911,(R Z4724 u124 124),Z911,Z911⟩,⟨Z1788,(R Z5263 u103 103),Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z6002,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,Z7129,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R Z7198 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z5302,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),(R Z6086 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4021 u14 14) u78 78),Z7466,(R u65 Z202 65)⟩,⟨Z1161,(R (R Z4825 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z2079 u103 103),(R Z5479 u91 91),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2947 57),Z6350,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4258,(R Z7702 u47 47),(R u65 Z428 65)⟩,⟨Z1353,Z4907,Z1353,Z1353⟩,⟨Z2332,(R Z5671 u106 106),Z2332,Z2332⟩,⟨(R u128 Z3304 128),Z6594,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z740,(R (R Z4537 u56 56) u103 103),Z740,Z740⟩,⟨Z1594,(R Z5151 u106 106),Z1594,Z1594⟩,⟨Z2610,(R Z5813 u56 56),Z2610,Z2610⟩,⟨Z3548,Z6935,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7279 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z4770 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5338,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R Z6158 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4040 u14 14) u78 78) u124 124),Z7514,(R Z279 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R (R Z4855 u14 14) u56 56) u78 78) u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2140,(R (R Z5505 u56 56) u91 91),Z2140,Z2140⟩,⟨(R u57 Z3001 57),Z6418,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z517,Z4311,(R Z7787 u46 46),Z517⟩,⟨(R u96 Z1431 96),(R Z4975 u56 56),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2434,(R (R Z5728 u56 56) u103 103),Z2434,Z2434⟩,⟨Z3355,Z6666,Z3355,Z3355⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4616,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5191 u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2666,(R Z5849 u56 56),Z2666,Z2666⟩,⟨Z3596,(R Z6978 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R (R Z7350 u47 47) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R Z4791 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1961,Z5402,Z1961,Z1961⟩,⟨(R u128 Z2902 128),(R Z6222 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4112 u124 124),(R Z7584 u46 46),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4872 u14 14) u56 56) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R Z5549 u106 106),Z2225,Z2225⟩,⟨Z3076,(R Z6480 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z561 4),(R Z4362 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z5034,Z1509,Z1509⟩,⟨(R u128 Z2483 128),(R Z5761 u106 106),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3420,Z6781,Z3420,Z3420⟩⟩,⟨⟨Z882,Z4668,Z882,Z882⟩,⟨Z1729,Z5228,Z1729,Z1729⟩,⟨(R Z2716 u124 124),Z5954,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3680,(R (R Z7065 u47 47) u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3989 u14 14) u78 78) u91 91),Z7432,(R u68 Z164 68)⟩,⟨Z1128,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1128,Z1128⟩,⟨(R Z2002 u47 47),(R Z5453 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2930 121),(R Z6286 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4190,(R Z7657 u47 47),(R u68 Z373 68)⟩,⟨Z1329,(R (R Z4889 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2264,(R Z5578 u124 124),Z2264,Z2264⟩,⟨(R u128 Z3196 128),Z6542,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4406 u56 56),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1565,(R Z5078 u106 106),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5783 u56 56) u106 106) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3486,Z6908,Z3486,Z3486⟩⟩,⟨⟨Z917,(R (R Z4734 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1813 u103 103),(R Z5271 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6018 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R Z7142 u47 47),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7228,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R (R Z5307 u56 56) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),Z6110,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4027 u14 14) u78 78),(R Z7471 u47 47),(R u65 Z214 65)⟩,⟨Z1172,(R (R Z4842 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2083,(R Z5487 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6366,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4274 u106 106),(R Z7723 u46 46),(R Z462 u14 14)⟩,⟨Z1364,(R Z4927 u106 106),Z1364,Z1364⟩,⟨(R Z2346 u77 77),(R Z5689 u56 56),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z6614 u46 46),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z750,(R Z4547 u103 103),Z750,Z750⟩,⟨(R u96 Z1635 96),Z5159,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2634,Z5823,Z2634,Z2634⟩,⟨Z3575,Z6940,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R Z7290 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4777 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R Z5366 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),Z6178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z291,(R (R Z4046 u14 14) u78 78),Z7522,Z291⟩,⟨(R u96 Z1217 96),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2161 u46 46),Z5530,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),Z6430,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4328 u91 91) u103 103),(R Z7804 u46 46),(R Z540 u91 91)⟩,⟨Z1450,Z5000,Z1450,Z1450⟩,⟨Z2446,(R Z5736 u103 103),Z2446,Z2446⟩,⟨Z3375,(R Z6678 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u96 Z792 96),Z4628,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5202,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2674,Z5856,Z2674,Z2674⟩,⟨Z3603,(R Z6989 u47 47),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R (R Z7384 u46 46) u77 77),(R u4 Z152 4)⟩,⟨Z1090,(R (R (R Z4795 u14 14) u56 56) u78 78),Z1090,Z1090⟩,⟨Z1968,Z5407,Z1968,Z1968⟩,⟨Z2908,(R Z6242 u77 77),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4120,(R Z7601 u46 46),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z4876 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z5559,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6498,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4367 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5043 u56 56),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u128 Z2490 128),(R Z5769 u106 106),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3427,(R Z6826 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z890,(R Z4682 u124 124),Z890,Z890⟩,⟨Z1739,Z5233,Z1739,Z1739⟩,⟨(R u53 Z2722 53),Z5970,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,Z7090,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3993 u14 14) u78 78),Z7444,(R u68 Z168 68)⟩,⟨Z1135,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1135,Z1135⟩,⟨Z2035,(R (R Z5459 u91 91) u103 103),Z2035,Z2035⟩,⟨(R u121 Z2934 121),Z6304,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,Z4199,Z7671,Z387⟩,⟨Z1336,(R (R Z4893 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2290 u106 106),(R Z5583 u56 56),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6558 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z707,(R Z4471 u103 103),Z707,Z707⟩,⟨Z1569,(R Z5088 u91 91),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5787 u106 106) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,(R Z6914 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z940,(R (R Z4739 u14 14) u78 78),Z940,Z940⟩,⟨Z1818,Z5279,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z6038 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R Z7173 u77 77),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R Z7244 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z4762 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5312,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z6126,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4032 u14 14) u78 78),(R Z7480 u47 47),(R Z250 u14 14)⟩,⟨Z1178,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1178,Z1178⟩,⟨(R u57 Z2093 57),(R (R Z5495 u56 56) u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2955 57),Z6382,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4286,Z7735,(R (R Z488 u78 78) u106 106)⟩,⟨Z1396,Z4938,Z1396,Z1396⟩,⟨Z2388,Z5701,Z2388,Z2388⟩,⟨Z3327,Z6634,Z3327,Z3327⟩⟩,⟨⟨(R Z754 u77 77),(R Z4563 u106 106),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5176,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2645,(R Z5833 u56 56),Z2645,Z2645⟩,⟨Z3583,Z6944,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R Z7302 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4782 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u46 46),(R (R Z5378 u56 56) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2847 117),Z6194,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z315,(R Z4063 u91 91),(R Z7536 u47 47),Z315⟩,⟨(R u96 Z1226 96),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2210 u47 47),(R Z5537 u103 103),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),Z6450,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4345 u91 91),(R Z7824 u47 47),(R Z545 u91 91)⟩,⟨Z1495,(R Z5012 u106 106),Z1495,Z1495⟩,⟨(R Z2452 u103 103),(R (R Z5748 u56 56) u103 103),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3384,(R Z6694 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z833,Z4647,Z833,Z833⟩,⟨(R u1 Z1672 1),(R Z5208 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2689 u56 56),Z5862,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3637,(R Z7005 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3977 u14 14) u78 78),(R Z7407 u46 46),(R u4 Z156 4)⟩,⟨Z1114,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1114,Z1114⟩,⟨Z1973,(R Z5414 u56 56),Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R Z6258 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4134,(R Z7630 u47 47),(R u4 Z352 4)⟩,⟨Z1300,(R (R Z4881 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2242,Z5566,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6510,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4382 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1530 96),Z5049,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2495,(R Z5774 u106 106),Z2495,Z2495⟩,⟨Z3445,Z6858,Z3445,Z3445⟩⟩,⟨⟨Z901,Z4708,Z901,Z901⟩,⟨(R Z1762 u106 106),(R (R Z5258 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2728 53),Z5986,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,Z7119,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4002 u14 14) u78 78),Z7455,(R u68 Z172 68)⟩,⟨Z1146,(R (R Z4817 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z2056 u56 56),(R (R Z5466 u91 91) u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2938 121),Z6318,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4230,(R (R Z7682 u46 46) u47 47),(R u1 Z396 1)⟩,⟨Z1340,(R (R Z4897 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2295,(R (R Z5659 u56 56) u103 103),Z2295,Z2295⟩,⟨(R Z3237 u47 47),Z6578,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z713,Z4507,Z713,Z713⟩,⟨Z1573,(R Z5111 u56 56),Z1573,Z1573⟩,⟨Z2576,Z5797,Z2576,Z2576⟩,⟨Z3501,(R Z6921 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z966,(R (R Z4745 u14 14) u78 78),Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z5288 u56 56),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6054,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3758,(R Z7180 u77 77),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30827 ok30827)
