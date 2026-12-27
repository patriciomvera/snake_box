import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s14013 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 103364428267546) (lf 548875) (lf 548875)) (lf 31339638579237) (lf 129757943210148) (lf 94563637493767)) (node (node (lf 918828891648401540) (lf 14765555780) (lf 918828891648401540) (lf 918828891648401540)) (lf 69823216705583) (lf 811059) (lf 11677646894)) (node (lf 12416458905) (lf 13758980235) (lf 3293463) (lf 1032278)) (node (lf 7046897705) (lf 52232641372183) (lf 3424613) (lf 81373255860236))) (node (node (node (lf 565253) (lf 990899680899006496) (lf 565253) (lf 565253)) (lf 1564857) (lf 15638003880) (lf 102263507550266)) (node (lf 5435957261) (lf 1441185969645944864) (lf 1693419988130136120) (lf 12080513076)) (node (lf 2214764557) (lf 130306960629957) (lf 3375413) (lf 1032294)) (node (lf 11745468587) (lf 12765696389844703002698) (lf 3424627) (lf 81373390077966))) (node (node (node (lf 1187975) (lf 104465416306736) (lf 1187975) (lf 1187975)) (lf 103916399583387) (lf 7584194661) (lf 8926462036)) (node (lf 1812127763) (lf 1026932878649892996) (lf 1720444884832075870) (lf 13690896460)) (node (lf 2617548835) (lf 122609439695047) (lf 3227973) (lf 94566456623148)) (node (lf 103915460010125) (lf 69825364451415) (lf 3359103) (lf 6936714443421567451156))) (node (node (node (lf 1812045835) (lf 127555697705016) (lf 1812045835) (lf 1812045835)) (lf 499757) (lf 7584211047) (lf 102266124582956)) (node (lf 1677910037) (lf 7047159881) (lf 3326217) (lf 138552290541646)) (node (lf 8412526040113757855876) (lf 1008921229187940496) (lf 3490133) (lf 927843786276061242)) (node (lf 8781442908838841073806) (lf 123710025113761) (lf 1106010) (lf 122055723565076)))) (node (node (node (node (lf 1204357) (lf 114359544709146) (lf 1204357) (lf 1204357)) (lf 93091568025198314593337380) (lf 13208364209916567371814) (lf 94566926450732)) (node (node (lf 9961593105863934074886) (lf 122059750096976) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228358201) (lf 8121131109) (lf 11677925422)) (node (lf 6107389979) (lf 44535388921869) (lf 3178789) (lf 917594)) (node (lf 11879653541) (lf 53332287348761) (lf 3457387) (lf 91268860657676))) (node (node (node (lf 1613957) (lf 118757993938976) (lf 1613957) (lf 1613957)) (lf 1368215) (lf 892971) (lf 1135009369605242938)) (node (lf 9731956877) (lf 13356277955) (lf 1007675) (lf 112162668904506)) (node (lf 1279055281669750804) (lf 8707854109071898132620) (lf 3309881) (lf 16912449656)) (node (lf 1417261) (lf 139103322218701) (lf 3408249) (lf 990879888481452046))) (node (node (node (lf 1187973) (lf 118759067680816) (lf 1187973) (lf 1187973)) (lf 104466155389082) (lf 8389501029) (lf 8926396506)) (node (lf 5704458261) (lf 109964519030918) (lf 14093884496544365527102) (lf 13691125836)) (node (lf 11476967587) (lf 8781650092566125265038) (lf 3342663) (lf 1026916380069101614)) (node (lf 8707709976289488486540) (lf 1835231) (lf 3473791) (lf 990888684977258516))) (node (node (node (lf 11476770955) (lf 114361826410556) (lf 11476770955) (lf 11476770955)) (lf 8389107765) (lf 8523735119) (lf 11543429164)) (node (lf 2214797333) (lf 15638012103) (lf 3244303) (lf 15033172052)) (node (lf 11745435815) (lf 6107586627) (lf 3359067) (lf 102263038083130)) (node (lf 3288719405) (lf 1013431976714764448) (lf 983045) (lf 96767089967126)))) (node (node (node (node (lf 1335435) (lf 122056126218266) (lf 1335435) (lf 1335435)) (lf 101716973625493) (lf 66528037642343) (lf 98964972666932)) (node (node (lf 7600842263877932630150) (lf 15571058792) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4228325409) (lf 8389566549) (lf 112162266251316)) (node (lf 12483518602) (lf 12249124496039062568972) (lf 3227943) (lf 15033303136)) (node (lf 15637815465) (lf 66526963769369) (lf 3408241) (lf 104463000387596))) (node (node (node (lf 581639) (lf 96768029491236) (lf 581639) (lf 581639)) (lf 11511308765289616048152) (lf 811083) (lf 112159112495180)) (node (lf 10805715085) (lf 46734412161093) (lf 1711436586065756220) (lf 12482986042)) (node (lf 6509830169) (lf 44535523106831) (lf 3506491) (lf 783720901618548780)) (node (lf 90673421238059478307651596) (lf 138553499295948) (lf 3219847) (lf 103363622961166))) (node (node (node (lf 1253521) (lf 127555160834096) (lf 1253521) (lf 1253521)) (lf 499771) (lf 8389500973) (lf 125353252028516)) (node (lf 83572884127876) (lf 4899528773) (lf 3514795) (lf 13825114190)) (node (lf 88253503491431971867082756) (lf 62128917192721) (lf 3178833) (lf 95665968250926)) (node (lf 26941189316623) (lf 53332690018385) (lf 12080021509) (lf 101165002326036))) (node (node (node (lf 1155085) (lf 122058407919676) (lf 1155085) (lf 1155085)) (lf 139100905971885) (lf 62129454063665) (lf 11543642156)) (node (lf 5972959257) (lf 14564335817) (lf 3178773) (lf 983124)) (node (lf 3288670247) (lf 46734814781461) (lf 3490139) (lf 7517028436)) (node (lf 91882494582086001678942224) (lf 843875) (lf 16912523388) (lf 6936696432321592819738)))) (node (node (node (node (lf 7158066364012550996100) (lf 96767761055776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 101167217803412) (lf 66527500738633) (lf 98964972896308)) (node (lf 3288473615) (lf 4094042145) (lf 7852433461) (lf 12080332852)) (node (lf 4093911067) (lf 121510062301381) (lf 3457325) (lf 15301738596)) (node (lf 3959791659) (lf 123159866572952) (lf 3506545) (lf 118756651761676))) (node (node (node (lf 1630343) (lf 101166210285606) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665754) (lf 1941707) (lf 123154228576340)) (node (lf 14027071633) (lf 97926681115943860034904068) (lf 16980476092) (lf 12483231802)) (node (lf 15033704600) (lf 122609573945543) (lf 3375425) (lf 918828888023990316)) (node (lf 97318390243469) (lf 69825498701915) (lf 3441021) (lf 84672327663636))) (node (node (node (lf 1646745) (lf 114361557975096) (lf 1646745) (lf 1646745)) (lf 4094124077) (lf 15906676909) (lf 138547391594608)) (node (lf 1252013892092182534) (lf 5973286981) (lf 3211529) (lf 125358150811726)) (node (lf 6641602578041397330052) (lf 101553901350691461164236816) (lf 3342673) (lf 98963563429940)) (node (lf 97318524510351) (lf 1585320401457315872) (lf 1106004) (lf 107762072190996))) (node (node (node (lf 774698310208405636) (lf 118760007204926) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564735) (lf 958563) (lf 98967723868206)) (node (lf 14563877015) (lf 6107553867) (lf 3162391) (lf 15033172054)) (node (lf 3825541157) (lf 12544308434414017740820) (lf 3375457) (lf 125352782200932)) (node (lf 97318457376912) (lf 107598678076773038304280612) (lf 1106046) (lf 990888685379911706))))) (node (node (node (node (node (lf 548899) (lf 104463939911706) (lf 548899) (lf 548899)) (lf 29140480991253) (lf 1062977070777794724) (lf 94566926204972)) (node (node (lf 9961448974183116652550) (lf 122058944790596) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1432213954964701230) (lf 679987) (lf 11677679662)) (node (lf 14563942553) (lf 13893198019) (lf 3326231) (lf 15033172058)) (node (lf 11342766245) (lf 1777753) (lf 3457381) (lf 82472767504396))) (node (node (node (lf 1155205) (lf 107762877497376) (lf 1155205) (lf 1155205)) (lf 12416508055) (lf 128108407095464) (lf 1026922978548154426)) (node (lf 3288604689) (lf 1441184869865881632) (lf 1024123) (lf 12080578612)) (node (lf 4093911061) (lf 121509793800333) (lf 3391797) (lf 983152)) (node (lf 12550774955) (lf 12765696389844703002650) (lf 3506547) (lf 82472901722126))) (node (node (node (lf 1253511) (lf 107763951239216) (lf 1253511) (lf 1253511)) (lf 104466222637226) (lf 8389533805) (lf 138547391594580)) (node (lf 10134659219) (lf 98530627489893313900199942) (lf 1720444884832075838) (lf 13690912844)) (node (lf 2885984291) (lf 8781650092566125297862) (lf 3342661) (lf 7527109347266800336942)) (node (lf 6936768500368374268044) (lf 69825364451407) (lf 3383707) (lf 990882087907393556))) (node (node (node (lf 1812062219) (lf 104466221613116) (lf 1812062219) (lf 1812062219)) (lf 8389107757) (lf 8523751535) (lf 112161729380396)) (node (lf 2214797335) (lf 13490512069) (lf 3195149) (lf 13825458254)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 3178841) (lf 102263037788218)) (node (lf 8781505959783715651726) (lf 123709890961617) (lf 1106022) (lf 127553281785876)))) (node (node (node (node (lf 1138823) (lf 990910675612794906) (lf 1138823) (lf 1138823)) (lf 93091568025198314593337364) (lf 1908841) (lf 1135001673023848492)) (node (node (lf 113811198713999) (lf 14765719640) (lf 113811198713999) (lf 113811198713999)) (lf 4228358193) (lf 8121131093) (lf 138550143057966)) (node (lf 102264984453258) (lf 44535388872717) (lf 3195173) (lf 983130)) (node (lf 12416524453) (lf 66526963769429) (lf 3539307) (lf 96766418878476))) (node (node (node (lf 122887) (lf 14765260832) (lf 122887) (lf 122887)) (lf 104465954029718) (lf 909411) (lf 1026932874152804428)) (node (lf 10805715087) (lf 13624713411) (lf 2072701) (lf 113262180548666)) (node (lf 1279055281267048460) (lf 8707854109071898083468) (lf 3359035) (lf 1032312)) (node (lf 26941055131685) (lf 15034196172) (lf 3424633) (lf 91268994875406))) (node (node (node (lf 1253509) (lf 1044956071641022512) (lf 1253509) (lf 1253509)) (lf 1548349) (lf 7315693645) (lf 8926462042)) (node (lf 5704687637) (lf 113263121064070) (lf 3293443) (lf 13691191372)) (node (lf 1351717) (lf 1712209) (lf 3440973) (lf 1026916380605972526)) (node (lf 8707709974640019669132) (lf 15034212558) (lf 3506559) (lf 96766955749396))) (node (node (node (lf 13624254603) (lf 8191327249606954909756) (lf 13624254603) (lf 13624254603)) (lf 103916399665325) (lf 8523735087) (lf 11543461932)) (node (lf 3825410069) (lf 14027399365) (lf 3260687) (lf 15301640276)) (node (lf 783718705347707014) (lf 6107586579) (lf 3391835) (lf 1008918473160212556)) (node (lf 62125695688749) (lf 1013431976446263456) (lf 1089656) (lf 101165136543766)))) (node (node (node (node (lf 1597579) (lf 127553684439066) (lf 1597579) (lf 1597579)) (lf 103915996881045) (lf 62129454243913) (lf 98964972716084)) (node (node (lf 1187857) (lf 127558247841886) (lf 1187857) (lf 1187857)) (lf 4228259873) (lf 8389566517) (lf 113261777895476)) (node (lf 102264984453258) (lf 114912724082829) (lf 3309863) (lf 15033368672)) (node (lf 15637881001) (lf 103971162662587912732344344) (lf 3441009) (lf 107761535320076))) (node (node (node (lf 1171591) (lf 101166076067876) (lf 1171591) (lf 1171591)) (lf 101716906541208) (lf 811051) (lf 1135019265209892940)) (node (lf 11879456909) (lf 55531042086981) (lf 1711436586065690684) (lf 123157785346106)) (node (lf 6509830161) (lf 52232238784527) (lf 3522875) (lf 810742496966901804)) (node (lf 90673421238057828838834188) (lf 1826911) (lf 3375485) (lf 104463134605326))) (node (node (node (lf 1384593) (lf 103366441533496) (lf 1384593) (lf 1384593)) (lf 8389107771) (lf 7315497005) (lf 1135032459349426276)) (node (lf 810731505810817156) (lf 5436416071) (lf 3547567) (lf 13825130574)) (node (lf 88255274378863047984037892) (lf 101553310987325458780586000) (lf 3211601) (lf 9297996781644673400884)) (node (lf 34637904994319) (lf 53332690018337) (lf 688133) (lf 103364025614356))) (node (node (node (lf 5167751181) (lf 127555966140476) (lf 5167751181) (lf 5167751181)) (lf 103916332548268) (lf 13577312605488510992464) (lf 11543707692)) (node (lf 5973155865) (lf 15638077641) (lf 3195157) (lf 16912449620)) (node (lf 3825541159) (lf 48933972254741) (lf 3539291) (lf 8456634452)) (node (lf 97318524526737) (lf 1876069) (lf 16912449543) (lf 87971265249306)))) (node (node (node (node (lf 106501) (lf 101165807632416) (lf 106501) (lf 106501)) (lf 103366241058964) (lf 66528037642281) (lf 98964972961844)) (node (lf 5435957263) (lf 3825606689) (lf 66527500640313) (lf 123157382692916)) (node (lf 1812111373) (lf 114912724033677) (lf 3522861) (lf 15301804132)) (node (lf 3959808043) (lf 15034163352) (lf 3539313) (lf 14765096972))) (node (node (node (lf 335889) (lf 103365233573926) (lf 335889) (lf 335889)) (lf 94905178124558541550600218) (lf 1941675) (lf 125353251864660)) (node (lf 14027202705) (lf 918844288368394372) (lf 16980345020) (lf 138550948364346)) (node (lf 15033704592) (lf 114912858267791) (lf 3522881) (lf 1008900880974168108)) (node (lf 130304007577765) (lf 69825498701911) (lf 3473789) (lf 6051252713483388846100))) (node (node (node (lf 1646761) (lf 118759604551736) (lf 1646761) (lf 1646761)) (lf 8389107771) (lf 16980484301) (lf 138547391594616)) (node (lf 10256777027746147745798) (lf 7047028805) (lf 3227913) (lf 13825261646)) (node (lf 8412490009117514285188) (lf 123709085573325) (lf 3375445) (lf 98964100300852)) (node (lf 97318524477583) (lf 1585320401457250336) (lf 1089622) (lf 114359142055956))) (node (node (node (lf 918813498284261508) (lf 14765506622) (lf 918813498284261508) (lf 918813498284261508)) (lf 4228341807) (lf 958547) (lf 102266258800686)) (node (lf 10805780629) (lf 6107521091) (lf 3211543) (lf 917590)) (node (lf 7046766629) (lf 52232775721031) (lf 3514795) (lf 12348842040)) (node (lf 97318323159184) (lf 107598678076771388835266596) (lf 810742499852582956) (lf 96767358402586))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 990899680496353306) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 33538930286613) (lf 129757741613220) (lf 1026915281966759980)) (node (node (lf 9961593089371192508422) (lf 118761215164496) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12819325103) (lf 13651140117477859147826) (lf 123156980039726)) (node (lf 14564139161) (lf 13893197963) (lf 3375389) (lf 15301640282)) (node (lf 11879653543) (lf 66526426882133) (lf 3359079) (lf 84671790792716))) (node (node (node (lf 1220741) (lf 114359947362336) (lf 1220741) (lf 1220741)) (lf 1515687) (lf 909421) (lf 102263507779642)) (node (lf 5436088337) (lf 1597507) (lf 1040507) (lf 138550545711156)) (node (lf 4093911053) (lf 8707854109071898132676) (lf 3424565) (lf 16912449648)) (node (lf 12550791339) (lf 12765696388194831515674) (lf 3252619) (lf 990876589946519566))) (node (node (node (lf 1384583) (lf 108863462883376) (lf 1384583) (lf 1384583)) (lf 104466222637210) (lf 7584194637) (lf 125353251864666)) (node (lf 10403094675) (lf 98531217821735768226848774) (lf 1720444884831944766) (lf 13690945612)) (node (lf 3422871587) (lf 8191291231262545068174) (lf 3227975) (lf 918829989951537198)) (node (lf 8707709976289488486564) (lf 69825364418639) (lf 3408255) (lf 90169885884436))) (node (node (node (lf 9597722763) (lf 107764756545596) (lf 9597722763) (lf 9597722763)) (lf 1024061) (lf 7584210991) (lf 113261241024556)) (node (lf 3825410071) (lf 14027399367) (lf 3162383) (lf 704596)) (node (lf 88859811084653856798556166) (lf 6107603027) (lf 3227993) (lf 102262098313274)) (node (lf 1450033) (lf 123709890961569) (lf 1089648) (lf 990876590483390486)))) (node (node (node (node (lf 1204359) (lf 118757591285786) (lf 1204359) (lf 1204359)) (lf 93091568025196665124454420) (lf 62129454243941) (lf 837768495663366196)) (node (node (lf 783705509597364358) (lf 122060286967896) (lf 783705509597364358) (lf 783705509597364358)) (lf 4228358177) (lf 8121131061) (lf 11677974574)) (node (lf 10403070090) (lf 12249124497688531386436) (lf 3309861) (lf 16912449626)) (node (lf 15637749925) (lf 66526426865737) (lf 3285391) (lf 101164465455116))) (node (node (node (lf 188423) (lf 122056528871456) (lf 188423) (lf 188423)) (lf 1515577) (lf 909387) (lf 112159112347724)) (node (lf 11879456911) (lf 13624729795) (lf 1711436586065756268) (lf 12482936890)) (node (lf 1318945) (lf 1695823) (lf 3391803) (lf 16912466044)) (node (lf 26941055082509) (lf 16913268957) (lf 3449251) (lf 96766553096206))) (node (node (node (lf 1384581) (lf 14765391920) (lf 1384581) (lf 1384581)) (lf 4094124085) (lf 7315693613) (lf 125353251881060)) (node (lf 83418980840614172431630340) (lf 113263053914246) (lf 3416479) (lf 138552156323916)) (node (lf 55528894308389) (lf 62127843418185) (lf 3457357) (lf 95665028644910)) (node (lf 8707709976289488437388) (lf 1827022) (lf 3539327) (lf 6936804515414115024916))) (node (node (node (lf 10403045515) (lf 118759872987196) (lf 10403045515) (lf 10403045515)) (lf 139100906021045) (lf 16040714415) (lf 123156845821996)) (node (lf 5972893717) (lf 14564270277) (lf 3293455) (lf 835668)) (node (lf 1384489) (lf 48933972369477) (lf 3440987) (lf 8456454228)) (node (lf 7583703087) (lf 1013430876934635680) (lf 1106040) (lf 103364159832086)))) (node (node (node (node (lf 1335443) (lf 990882088712699936) (lf 1335443) (lf 1335443)) (lf 103366442524836) (lf 66527500754985) (lf 1026919680013271092)) (node (lf 1140973581) (lf 4094107697) (lf 7852564565) (lf 12080283700)) (node (lf 2214813717) (lf 121509793849541) (lf 3375405) (lf 138553498501216)) (node (lf 1400875) (lf 103972048137830297584074776) (lf 3457393) (lf 108861046964236))) (node (node (node (lf 1237127) (lf 103365099356196) (lf 1237127) (lf 1237127)) (lf 1531963) (lf 614443) (lf 113258624122958)) (node (lf 14026940557) (lf 97926090784102505085681668) (lf 139104127525053) (lf 125356808634426)) (node (lf 10805772432) (lf 52232104501263) (lf 3309887) (lf 9297969755648862617644)) (node (lf 97318390292645) (lf 53332690034775) (lf 3391869) (lf 82473304375316))) (node (node (node (lf 1646737) (lf 104465953177656) (lf 1646737) (lf 1646737)) (lf 33539064504365) (lf 16980484325) (lf 8926396518)) (node (lf 98966046916740) (lf 5973286983) (lf 3383707) (lf 13825163342)) (node (lf 88255274414894044227608580) (lf 101553901283135817486237712) (lf 3244369) (lf 918833286070501428)) (node (lf 91277957943850287122169894) (lf 53332689952801) (lf 1089620) (lf 104463537258516))) (node (node (node (lf 81000834017446539126980612) (lf 107764890763326) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 138551150198964) (lf 13577312605488510992432) (lf 138550008840236)) (node (lf 10268893333) (lf 15638143177) (lf 3227925) (lf 1032276)) (node (lf 7046766631) (lf 12544308436063486623812) (lf 3318163) (lf 8456699988)) (node (lf 97318457409704) (lf 57731139018789) (lf 1032197) (lf 990882088310046746)))) (node (node (node (node (lf 172037) (lf 103364830920736) (lf 172037) (lf 172037)) (lf 12819308711) (lf 15638233288) (lf 1135006071070359604)) (node (lf 2214731789) (lf 1441185969646010416) (lf 1693419988130267224) (lf 125356405981236)) (node (lf 4093861909) (lf 121510062301325) (lf 3457327) (lf 15301853284)) (node (lf 3959775267) (lf 14564262040) (lf 3359091) (lf 122055186694156))) (node (node (node (lf 598057) (lf 101166881374256) (lf 598057) (lf 598057)) (lf 94905178115550791936065562) (lf 1958091) (lf 8926314580)) (node (lf 1204243) (lf 8412634141899923931268) (lf 139104060407996) (lf 12483280954)) (node (lf 123156108083344) (lf 131406606508239) (lf 3547567) (lf 94566053789740)) (node (lf 103915728511117) (lf 69825498701903) (lf 3506557) (lf 990879888884105236))) (node (node (node (lf 7379454317793767374980) (lf 14765457464) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 4094074925) (lf 16980484269) (lf 95669054717996)) (node (lf 83573018345606) (lf 5973352521) (lf 3260681) (lf 13825343566)) (node (lf 8412526037914533249156) (lf 941365585509941392) (lf 3424597) (lf 98964502954036)) (node (lf 131403519221927) (lf 123710025212121) (lf 1106006) (lf 118757188632596))) (node (node (node (lf 7527046280383705464964) (lf 122058542137406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8523341883) (lf 958515) (lf 112161863598126)) (node (lf 12416393365) (lf 13893214411) (lf 3227927) (lf 983126)) (node (lf 3825606697) (lf 52232775720983) (lf 3375461) (lf 78074720927756)) (node (lf 3959857203) (lf 128108474179749) (lf 837764097616855084) (lf 990893083426488346))))) (node (node (node (node (node (lf 1138821) (lf 107762474844186) (lf 1138821) (lf 1138821)) (lf 31339638464533) (lf 57731273252903) (lf 94566926385196)) (node (node (lf 81605370723237347941498886) (lf 14765654096) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12819316910) (lf 8389599349) (lf 11677859886)) (node (lf 1269787) (lf 1679437) (lf 3522845) (lf 835674)) (node (lf 15637749927) (lf 66526963769431) (lf 3391851) (lf 87970325725196))) (node (node (node (lf 1351813) (lf 8191327234213792120864) (lf 1351813) (lf 1351813)) (lf 12819161239) (lf 893003) (lf 102263507845178)) (node (lf 5436219409) (lf 4765294659) (lf 1007707) (lf 12080627764)) (node (lf 4093812749) (lf 8117504253868195217548) (lf 3522869) (lf 1032304)) (node (lf 12550758563) (lf 104576584825607806998102042) (lf 3375481) (lf 84671925010446))) (node (node (node (lf 1646727) (lf 114361021104176) (lf 1646727) (lf 1646727)) (lf 103366643761306) (lf 7584194605) (lf 125353386082394)) (node (lf 10403111059) (lf 927851487757353094) (lf 14093884496544365527102) (lf 13691043916)) (node (lf 11208532131) (lf 8781650092566125297806) (lf 3260743) (lf 1026916379398012974)) (node (lf 8707655931444491223180) (lf 12913288357932668993614) (lf 3441023) (lf 91269397528596))) (node (node (node (lf 10403029131) (lf 108864268189756) (lf 10403029131) (lf 10403029131)) (lf 4094074925) (lf 8523735143) (lf 11543412780)) (node (lf 5972893719) (lf 14564270279) (lf 3211535) (lf 737364)) (node (lf 10847144907794660253702) (lf 6107619411) (lf 3293529) (lf 102263038017594)) (node (lf 26941189365801) (lf 123709890896033) (lf 1106032) (lf 84672461881366)))) (node (node (node (node (lf 1204363) (lf 14765211674) (lf 1204363) (lf 1204363)) (lf 103916265447573) (lf 66527500755045) (lf 918833288956182580)) (node (node (lf 927820697673220230) (lf 14899970142) (lf 927820697673220230) (lf 927820697673220230)) (lf 4228325425) (lf 8389566565) (lf 102266661453876)) (node (lf 12483518610) (lf 12249124497688531386380) (lf 3162407) (lf 1032282)) (node (lf 12416589993) (lf 66526963769417) (lf 3375473) (lf 103363488743436))) (node (node (node (lf 319495) (lf 127554087092256) (lf 319495) (lf 319495)) (lf 8120639541) (lf 909355) (lf 112159112429644)) (node (lf 14026940559) (lf 1613893) (lf 14020088513050675347516) (lf 12482953274)) (node (lf 794657) (lf 52232238784583) (lf 3440955) (lf 783720898799976492)) (node (lf 90673421238059478307651620) (lf 16913244364) (lf 3187075) (lf 101164599672846))) (node (node (node (lf 1646725) (lf 122057602613296) (lf 1646725) (lf 1646725)) (lf 4094124077) (lf 8389501005) (lf 125353251962980)) (node (lf 810731505810817156) (lf 1646665) (lf 3449251) (lf 13691240524)) (node (lf 55528894341157) (lf 62128917192781) (lf 3490125) (lf 95665565515822)) (node (lf 1433647) (lf 1843297) (lf 11678031918) (lf 8560117993903508357140))) (node (node (node (lf 13624270987) (lf 14765490236) (lf 13624270987) (lf 13624270987)) (lf 139100906021037) (lf 62129856716849) (lf 125355869110316)) (node (lf 3825475609) (lf 15638012101) (lf 3326223) (lf 917588)) (node (lf 2751782949) (lf 48933972369429) (lf 3473755) (lf 125352379449428)) (node (lf 7583703085) (lf 827491) (lf 16912449541) (lf 122055857782806)))) (node (node (node (node (lf 1597587) (lf 990888685782564896) (lf 1597587) (lf 1597587)) (lf 103366442524820) (lf 66528037642341) (lf 98964972814388)) (node (lf 2214731791) (lf 4094107681) (lf 7852564533) (lf 12080300084)) (node (lf 2214813709) (lf 121509793849485) (lf 3440941) (lf 15033417824)) (node (lf 3154485291) (lf 15034163400) (lf 3482023) (lf 114358605185036))) (node (node (node (lf 1368199) (lf 96768163708966) (lf 1368199) (lf 1368199)) (lf 94905178124558541550665770) (lf 109412288176133264657432618) (lf 5772050439)) (node (lf 11879587985) (lf 97926681079912863791333380) (lf 16980476124) (lf 12483166266)) (node (lf 123156108083344) (lf 114912858300559) (lf 3350935) (lf 837764097147093036)) (node (lf 97318390292621) (lf 53332690034767) (lf 3416479) (lf 990876590349172756))) (node (node (node (lf 1384601) (lf 107764488110136) (lf 1384601) (lf 1384601)) (lf 4094124085) (lf 15906676941) (lf 8926462054)) (node (lf 98966248267908) (lf 5436416069) (lf 3178761) (lf 123159127523406)) (node (lf 125906229502117) (lf 101553901350691461298454544) (lf 3260753) (lf 918833287546896436)) (node (lf 91277957943850287122169870) (lf 53332287299617) (lf 688135) (lf 8560172037099036901396))) (node (node (node (lf 112711552835723) (lf 114361960628286) (lf 112711552835723) (lf 112711552835723)) (lf 138551150149804) (lf 13577312605488510795824) (lf 11543756844)) (node (lf 10805780631) (lf 6107537483) (lf 3277077) (lf 737366)) (node (lf 3288670245) (lf 12544308436063486623764) (lf 3342687) (lf 8456634458)) (node (lf 97318457409680) (lf 107598678076773038304280644) (lf 1089662) (lf 91269800181786)))) (node (node (node (node (lf 303109) (lf 104464342564896) (lf 303109) (lf 303109)) (lf 12819308695) (lf 15638233256) (lf 918836587491065914)) (node (lf 3288473613) (lf 1441185969646010400) (lf 1693419988130267192) (lf 12080431156)) (node (lf 4093861901) (lf 130306155323533) (lf 3309873) (lf 16912449638)) (node (lf 3959775243) (lf 123159866572952) (lf 3391859) (lf 127552744914956))) (node (node (node (lf 79791760605869320014184452) (lf 103365904662576) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 105016045559963) (lf 130857723052202) (lf 8926396500)) (node (lf 1543675923) (lf 1026930679425286276) (lf 139104060407996) (lf 113263388508236)) (node (lf 123156108083344) (lf 131405666967695) (lf 3195205) (lf 94566456442924)) (node (lf 130304007577741) (lf 52232909938767) (lf 3539325) (lf 87970862596116))) (node (node (node (lf 1006739467) (lf 122058139484216) (lf 1006739467) (lf 1006739467)) (lf 499765) (lf 15906480301) (lf 98967589650476)) (node (lf 1253401) (lf 7047094345) (lf 3293449) (lf 13825409102)) (node (lf 8412526040113556504708) (lf 1008921229322158224) (lf 3473749) (lf 918836587021303866)) (node (lf 131403519221903) (lf 123710025212065) (lf 1089626) (lf 14765162516))) (node (node (node (lf 918828891447050372) (lf 127556100358206) (lf 918828891447050372) (lf 918828891447050372)) (lf 8523341871) (lf 811091) (lf 11677630510)) (node (lf 14563877013) (lf 13758980291) (lf 3277079) (lf 16912449622)) (node (lf 7046832169) (lf 48934106488855) (lf 3391845) (lf 990873291277369356)) (node (lf 1482805) (lf 129757943210180) (lf 94566926155820) (lf 101165404979226))))))
set_option maxRecDepth 524288 in
private def p14013 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23ee1d485b0806b031c01a48f986e61f8246dc8c90741235613484ae8a7f0ad429f803e896f115425b48d389120b0a2abc5570b4d230e22a83fe915301b404648a1899a16a244ec489081e127a44bc17509b52256207859d889616722e1c5c51192165224dc49b1125170645884ae8947232426684a28b6f036c27c83108b63116c25b45af80da023a085c0c7021516b61ad82fd0685113e22784ac8b57116c25c45a5817204da2d1c5490ad9167615982c2868b10f41a2449b90be126c4464597870a12722cac2f7112d130e25484c28b1b12a446941d5894a07522c5c2f71151044625481108947128c46a4585894622722c0c4a511290ab601c82ac8aff0f0c29d457b895222822bbc02d11b50fde25285c0847712a411d42c387de0fda0a9c01f02a5054600f8150856f008415b42b580420ad203ac01b00e9036e01680da81b300b406c40cd803a0332041c02b0105021e0158086810b00ac0424089805602220b2c02f02c9058e01781628573008415c4155803e05520b3c02f02cd00c601882c2858b00c416244c5894a1312204c3f1081115d62db857e89af170c26b45578b861612275c58d09d5151e2c685568a8b16342a345418b4a1502288c5a50a2113f62d284fc89eb169427a453d8b4a1512293c53d0a4d146e29e851a8a0f14f428345618af615822a7c57b0a9d13562cb84d48abb165c2ca45598b5a16aa292c5ad0a4915262d6855c8a8716b42c045378a6e15da29fc5370a8514d629b85588a3f14dc2a445138aea14d2287c5750a3d14362ba851289c315d428644df8b6214fa26cc5af0a1d12162d1848489af167424244378b1610da01fc4e1007d132e26f803e8967136401f431189ae00fa002c4cb00090776159844b092a0c4403881cb0296077211bc4a9046d08e62548238847b12a411e44ad894612b21fdc4a309650e9e25383a68743129c1d043a3894e0e8a1d2c4a707490fe61f783f883bb0fbc1fd41b388a606ca037c03300dd06160c281dc80f302cc03c41c583460712165c46911850b260c182ca819f0094067416b806e05aa163c0390591056e01c82c681bb009c0ad407f804601fa03dc02300f5035601280d481a3009406840918066024201ac03501b90236019808c811f00cc047407d804601f2040c0230101034e01280d281af009406b4159804e05620b0c02702c10576013815c82bf009c0af42bd80520af215dc02905750afe01482be858300a416048f790a2212424d883c87af207443483d710d923d640e8853053620fa037c06f011d23ce3fd81170f15002e005800d021923c609787148afb04ec2be451d89461472477c48f089212be25184ae8a33165c28c48ed906a1f4c103885291d70be444b44b1894612c2450c19b114123a63df811b0f0d239e3df878702361fca2e0c36707820e8a28ec4af0a3a1702472c3c10981238e0fe8208899f133c24248e18a5614e246fc12f1059160e2cb858289cb00ac2d784e50109136e2d284db007d0d5e1ab85718ae200fa46ec5810b5a16e22b1c56309f316bc27c459f8b6e167c24244f38b6213ca46dc0bf01b51cd612f82610e6916862d685a10909148e2db852291b316bc27244e38b62138a46bc103016e0172323c6470c8a01722b8c57109b515962b285718b4a1552264c2cd05390416082805c82230f041b383a30ae215ec29885cb047610bc264410f8222003c08748d5912e124421384ac91a708ec1d385338a6614f42b944c384fa130a454c4a9021222a2468c53d0a6517062e088b8919f119c26048b3881a11d22dac41f031e08ca2c4c1e905410c9617e83248ad70bbc02e4339867200fa294c5750a51131e26384c08ad3118c26044d58b1210da266c4cd0b69131e25385c10b8a135426685b30ad622cc21384b28737170c2b44397894a131a182c05500b204da181c139105907de1cb8059073507d60fb805303e9006618283030031233625284670985061e0c3818308011346268857091970f0c17c8469094a11ec26088a5074123262db856a86030c0417f8018918f1304452c8a50ad5231600b810c838b09bc22e81c491870f14260454d8b2e1532460c3a908b612f245fc5b50b6e164245ec13b0b1d22ee23188b9894a130a45bc1ef08ed22d60d281e28b0f14742e043418b0e10da0eac4c906820752459c4a7074211ec25844c1894a1302458c5690a3b170c2d944dd8b2e14721a0c51d0b2e172219cc58d09b9077601b81dd02d501e601181bd00f10b2e0a3815a855b0ab41a082cb05920ce4154832486830b8c1728324855b0d0415640cf818a033a417c10102690ba601c82e900b920964178471104922be0e088aa915b02c409a48ab804601e2285c5b10a1504f6080813c915308f424183a48367053c13381b2914f115425c454b85e60172267c5a10b5a14ba0d9c2b3092a01cc1f783fb0b02133c28b854b036610d4188452b8b8614aa452c4cd0b8906ce22981b28a77129423484c089a7134c29d489d847211f444e48a38b8a14b62db852c836701cc0d948a183fa08da44fc1a50485227611d8429095d226e25285690ad6135426685b30b8a12b421284c08b0f16dc2c34899891a08bc2504897894e0d941d0489583d211ac13f829d09860b3629c813b8b86170209cc13900a204ea156c2ad0599107e028805703f5107620e805b083d) (ReplayFast.packedGroup 6 0x23941b383c111b617120c5c06700fd037606e80c5043624f410b40dd92e2037402b818b12b527d60f6808e9283105c4a0442f885e22e24f9c44d03d206c44f8c117054125062328940834f278c0d349e9882e238e49b88ba811f118c22088bb082e023a12ac24d029e09544c888e2846f16cc2178236916707b445949e380220054086497792ee11d24b9c92d117509560fe825512e525ee128897a9273038449c43d185ba0f424a0c44313c510ae215894086f70b541bd49bb813626ea4aac0e712a926de04d89b692cf064c4b3416582ea05920c6c18d13d1253e0c6894e930b0bbc4c2406b85da01aa4b0c44112c1021e04a80868aef03842bb49b380ca26ca4d8c0fb129908a60158228812302a4048415b85c6056a164c0270591166612681ed0b31238e24688e28b3309ec2cc89b0846f14ac11b497b84fa04244bd823a93df1094214893e820b063c08249ed85ba029c18849eb816a0202454c46d11510dee1bd832f0061054e0ba83f50282054a4f4c3fd02b90f461e8833306a5276605989d893cf02d418e85088a9706442a549e5860e27224f1c1ed08e90efe38086e3077e1c3a4f0c09709d209fc04449319266030449849df88ca075a4eec0ab0b5d276e05889d980ce22aa4ebc4870b79270e16b82a7065e270a155c2bb13920aac1a146ed88221bb2001c00302a527560a081628673008416b83389377018c4dd49d3860e0d4a09bc3cf026d27461ef8138925f02d4497443b87ca04da0e6c4ff01b1070e0e1843b0399252e00b894a82d700540b549cf801e22aa4e6c0b1064601ea4e5c0b100f5272615482e30575271e0c9805c938b0194054807a93870e0401849c1831a0ba22fcc5f90bee01724dfc0c5135526f6169832f06a50af615582bc80d70c8c15d406980d201ac21f4939817e24e24c2c3fd0579252e177894a8307060c4c249bb866202124dcc1d1010526de02f830b00e926d607c8034936702a4455433f804602c402e4337866e0cfc21f49b1849a09ec2bd4945890e12ba25fc27d1289077e13884be83b307640ef843e929f0bbc4a749af87be04da4d6c05901a526ae07f80d09353064c0c584008a9702ec2a549a780c6020a49dc0971275269607080bf01b1072e01380230395268e07f839e92b7034410b40f581ea256a29ec2a70a7924be18e807a82ab24bc0aa40fd81fa25324d0c00f01a1078e10e81e281230194048499f89fe036a4cec05300a208ca4cdc0fb01ad2666073837d132f036c2b183928a7b0dec29e4995812a0ce24c9c0c501a926462958520931f003c03d498d81c6036a4c5c23d086a0e924c4c0fd01ad261e2e2852d0471258e05a89628f4715cc4688238845300b411487a28a7b0b741e8832f006214f41a947ab85ce0e72114c02f04521eaa4c2c14702b1260e05988aa87ff10140c683fe9303117c0e54961891225824bfc0ab115125f613684b88b7b16f426048a1895a228424e48f988b20722446c4170939220e44188f9111925ee46885cd117125e645c842f046d0dbe29285590b42082c1b784a092ef127c2ac8592835f07bc0d748e3845e238a2cfc22f03fa167c2d4849e92eb160c2b7459991c20a722a7c54f0b310d3e2318445069e11ca4b9c199046d0c961ad8324811f023c2e449718436085407e80d092df110c4b6c26507f515d62ba8590926f24dc2e3496b882e0fe42cdc59b093d258620b82c28b3715d42d4451b8a36166a047c55d08e9023603280a9115601ec047808d0a3f0bf4236896089df147c277432b817e0332193c32b08720c9a0d3c1a7048d101e07d80d082cb101c0b24969803602841884967820202ac2b5496589c6137c03a82b903520fcc0b043498a3e140a1a2c3450691132e265850f03e1258e18e836092c3117c485495f879e04e24aec539053d224e238889289cb018c272495b8186034246ac44311a912fe22e84be92b30c4c18f843e92af05e400f802d01ca0ce24aac37f01b5254e49c855492a30f8c1cc494f87fa108a4a6c0c501a1252e1fe82be8a13019c03d44d989b214224a4c4e309cd251e15482ba810f017c0434931926213a2047c0650152023a4a2c13b1171250e254894109aa172445c4941890224fe45c88a3046d24f60c580dc827b02dc09e493b81c624cc06084e9127313f406d456b805215aa49bc559093d226e1e0889a926b030406c493380c60212498c4fd01b1059e0b88166925f1384265476d86ce0d8c3b6456189261582496c5590b8d24ae07f80d692530a5440d49278b0e12c2492c0b10101248e27984fa9243019c086491f8152020248ec26d097210ec123491b8196082a48cc4870961245e0fe824d0471245614281a50491244e06583788a0b0e6c282491188ba09bc25c41d588d60752487c14f092e0fe2486c4910961078e0d081e29217068421f490986ca0e8a22bc45707fd0446084811091ab124c46a4375870a0dd2483c269092612c2482c23f021d055e0ab84590809240e1278199047515c6236843e86ab0b7c0c0857106a9226e243889a891f112424784ac91ff068c12144a380d222aa228c3650945098e2288263095d226e44d83a1084e10b425685870981128e24884a311360e842e288fe8a7b14f42aa490182760e8447fc42d098123f626883a28b7b161c2574561819609a41bc84af0ac216f20adc2a902b5)) (q (ReplayFast.packedGroup 6 0x18e60fb86388a4f0d9c44d428b890e2282144c7971012046c3ed4269890e110c23182690a4e0a2414589768a4f09a4243844308c622ec4718a090b9109a6221848711ba2512106c269120e149c10649c1804e27024f7c491124d0a4e14c829310c515c638583b90e55146e24c857088cb0bf451a41eb888a11940f5851b036114be292852e895f110c257489589a2172c50142539326091a11bc48308f6094c13e89ef112a08dc2574219804e009410c465d83de19722cec26512890e9e24183a6889f113c2ce451d84a609f428e497392e62232247c449082e123c46ec4630b7616e42d9855d0ab204ec23a849f051e22ea227c8dd089d284637383c10dc928262ae829508e924061cd8900914b22942bf438b871607da496c569125a2232501c27d09891426059850886f30d94159837886ef0ddc08a89089143110c20888a093230be44c84937926e15a2100c2010ad1042e036810a93ef0b9c16349f5821e203a4e3c2f3138d265e117848d093d264623488da9307118c46d4979825e20a24b8c597125a239202fc05f010502b605681f892cf21243e583731085246e07d80ce89ef13dc066457184be246a161c1070585034e007805101a506960d2857085b726844c142b785b60ada487c27f13e90f4604d83d0889f1244227459d892a1672226c44d121d00ce0198966927f014c21147558d8a1c140d9866a8e731ce425c8754880b115420248c3855e102c461475d8e3e1044392473f8e7e12e43ae490b849a082247fc0e7132d06360a3818c911b122444648f98ab214ba2e1c5c3072d23c60848a0283c308d413941bb834207820dac1b5037610fa08fc11f0f0d23ae23184690db9231e0d188f8912b27bc28e488188da242a2bac4170ae90d8e2458362895b110c256421b843603144b842cb8b0e0b2a3e0c48b11290fde1fb88a511c9168e23188e48b4309640cc84471421019e03389ca899f07f40cc814f047a2644106436d829e099c3e0401581aa005c00a83fe85030a04235819b127d080620b8441091617242e3836d0b0615641fc8201093d12161bb85a307410db620b83ef094a122c2e485c70b0615641b685a088630d9424581fd0212095c24283a5086a10c4267823c90d704ec2958978904f14d428f82768e630f0437c448583fa122c219c57309a2234411e84330909155e0ac855713ed12e622e827109711c5625f85148e23009c012821a8d6709fc148442b845e10aa34dc8c70b291a1645d857d144119b616087df11160dcc4404581878623aa266c3c108a10a4623588b883ef07dc14886f9070a1a6c11780cb10b626243ee4291852207dc09c8717099a09b429a8a4b07921be42c083c10e0516061c284c510d6209c2e382971475133637c85810d660944088870285230a4447f87150d3616a426688d50e210a46342827903ee122c2c086f90e2a28241c2866d04c604e42dc88290ab20a443984685948a07dc38b81390df20e1443c8829050a23c452488b908d61a12524c48b0b8a13345244a45948a1aca527c46308861472524c2650961160652486b2885709742c0436f84fa129411781fd049a10ac1b7852f8a5e171c4bc442b886610aa526c0cb0fbd292e13f8684949309f438b492788d609fc132892711711b5e38b870307861b5a523c86d10ca0dcc3e9407580be025403a4a45846a0eb40878703148704244074a4190b61f441b98856947f08bc065885d13121f7a51cc82b0fbe04843cd4a2f9472092247fc69b145e1be2299c2eb05811486128810906ca122c0fe85210a6519f613788fe8b33166433e4505845e1412485c45d1215227e0f6889e947b0bb4160447783da11da50dc22f0b3111de2328476880b00a4013840486c70d8c50d4a3b8ab21cc2293c5270b7d28e60d182769423284411e4a3782120e9215bc3f5056d28d623683468aa3245434644e581360d4c272855086db12741b68960946706640f7890313e2256a518c11506ed28be1178730945b041c48a4a2b88b2100a511c411093d04a61488128800b14340024533845e288a11dc109131614cc11d4a29873628122cbc48b0b2d289e464852d12d70e9421a823a8e63122c398437586c60dd2290c96b0a41289621a823c944707f448d4a218566258250fc27b0d19262e0848a0492d70e6c295898a8a37146c23b4505829e25aa095ca050a0a04aa289c5130a0115d64b0857508e52876084870e94370e141bb436f89160dba50cc36505f20e9250bc0270046070a184c30908ed1006202840105de0aea50ac35b05fa0ca2509c2b312e9284624084d4941f267441741b180e6114c0d8407d816601f2506c72503da1a2a505c25f0d49282613588fe940f098433a4a0586ca280a0eec5830a9a07724b5c44112d5280e17b83a4929325240434a0180d201ea4bac441082e25842ba8474918b02cc040432588b60c92161c4950882105c1b282b305ee0b0c4ba83a4913f119423a4535850a227a1ffc3ff0aae0aea009c013118900fe01f853506a527fe02a89fd80b204d23a0c72b045e1a9a398c385094107a60f487310e8127ee20f8751816e04d20f4c1ef03d21d424fcc36507491cc60f6873093ef1084200455787fe016c17781590801102623084110812155c24f495b888e06c249ec0ad03f50ffe20283ff02b110de17b843709aa23442b7858a91b7) (q (ReplayFast.packedGroup 6 0x1c2a54019800e0062172c00706010b4600382e880bb001c02e42b7847e09d2001c17b0005099e24b8266854f118c4b8428180560ce2131c0f7135d0866245837484070b44153416f82de2752100c3a90649017e04a805e83f712a42d041e183fa242a0e5c48d0a0906be22381ae8323001c17a819111ad07260dc89d8838b038405f83810062267a0e1c5690afa2582077c0f101de1282056c1d90159066e19683bd0dae0edc387415d800e271a018c4eb0a8a021400080308293006c04a8310827f27ac03d81bf00d1044e1e286f6811f1f4c090878e809b039c06d404b8a62234426885bf074a109c1fd404988ba070c0e4814902b900a62b18576804f12442e089f8800f001c2fb4023894e10da003c113080a00a402585c90b8a173428c852d09a609fc011864f000e072c312808f0e22066c303824b027d001e01181e1000e012402681f9022600a401381c50c0e10ac0fd8618804707840038049009a07e408984050052008c013890f0402135c0e28605085607ec30a420180520784487827f0096173426985c50a5a172428c8113080a286c30a808f0e2218141258a3283c3044c20280290e4619440f0865683f709b438841e1888209fc23588b3117a23320e5c0290c4a186412b81a0835b046c3fd41a183fa0a0209fc9f31205044e01185f0811f001c024804d04e207e450b4023805209fc2f2808f004622ea047c48709221902027c0cb06c5012e3598029800e173a012c5690047161c256400988c611d2003c0090bb6001c2f5848700960124026804f04c616cc09d82b70ad200a2004c0090046176c003804b0092013402782b708a2180a004c023000e17ac004802508be1164317864f089e103c32a40258012176c00381a1004617ac24384a500960124026804f0396092c012864f11de16cc09d82b70053233c32a4025809600940138029009a100c0ab840b0466186411787d1093e1dec42b883304060b92004c1a10bb6001c2f5804b0092013402784630886023c0e5824b0011023e2ed80070bd6121c22c848f0bb6001c2f5864904d1008e2f580070bb6009c01485ff0c7e09a42058417145618ea004c2b713ad001e2ed8023004e001c09f81130012190431886090342260419d864b049609c428f862706ca186c31a810904fa07f41e183a28013001c09f8113035a023c2028009067617fc30281e1027e181a0f0c5db00960124026804f056e0802004c113080a001c09f81ad011e0024117804d009608cc012804f0c4618843128423082e032c3e740098bb60dbc004863a811f10142ed8023004e18542fd860f0342117c0e3833b0c320794047860c835b044c202813f0e2209b413885fd06e21812089c13f000e176c01180270052196c319860b0342260422f81c70cb20794089861d02ae09ac3298629011f09f404741138cb6044c321413f8be2001c0d681e1009a012c09f81ff0466053c013822f1065078609f814f004a009c3e28640827f176c0258049009a013c09f86410c361c44136862704fa192c08489030a62134415b8908827f04fc38881e10a6a18320f0c5db00960124026804f04fa0adc26285c50a5a240c0848612827f176c0258049009a013c09f860f04da187c13e82b7098a08642e3822d0ab22274316413f8096012402781e107ea0de40fd839f0c7204fc1c5897883f7013c024804d080a06a41d4842303f618643bf81ef10950de613685db00960124026804f056e0de4496862487eb1844136862083c306a40f08371843208b42ed827d06e10de647d838a86e301340258049009e0adc24485db098a27a42e38559113a19520d6c405000e176c0258049009a013c31d86510c56122c1b886150e22092c1368623056e09f410c84c5045a171c2e285cd0ab214b426984a112060a7c14e838b022a0ea40d64371880a194431d8113809601340ff822f0466009406587d0800f17c400385d48013176c026804b0092013c15b837104fa13142e38559113a18f2003c04d0096012402782b70bb6044c2c68405004a00a400386130c8a032c15985df08461f5a003c5db080a1294004800706f2185421883f50c450de6026804b0092013c15b85950ada15242b7858309161f041bc80cb0c2d163620286510c36192c24a82b306ca16542b685491225044e388827104da00240038113049610140258049009a013c3d186470c0a188c1b282f70212066413e858c8f470acc012802300521f643c9811b100d1dfe30a84170c31193601685b68c93104432645df8c92105c32244cf88860fea1d1c7a30745099e1338109099d06b60128023004e1dfc0d687c28bb7012c024804d009e17e226bc623080a18a21b8c22d045e0864308433b84de0cea172c5a706e2135a15bc2e5056e01721fac10d12290cee0d0845d03950b962fc85dd0782178215bc5f90bbe0f042ed400387ea000c15b40af815e0b9419d835c932b006c01589948673026c19c4a3581f626ba153c2a70061159616e83530aca0e4a2bac4410ae90ef619683bd0dad143628684ec945f02c40818134876303dc01a431d863a0ec2504c31d13d526864d088aa940703ec2d248bf816220ba206c40f081a1c8a257c475117e12ba4a2c12f0e2d249e02b8134841f083c4c4490782021d4246ec0cf122922861f281389137121c4934245945e09123e2c0cb0f89) (ReplayFast.packedGroup 6 0xb320acc3e102b10436116810c890b093425f4339849e0ce2162c2d505890966259850b09be000a0d8c25903610036006804301a1120e3cc84850fb909ee241874504f61d7a251c92306550d26251834883d307a40a487230ce21a8421586868a7f1e0c3f3811b0f69101629f886e86bf003c06a433d8ac610142c487be82b30cf41af4011802205622c6c58d0d71047e08f83a686770cec365458d82121c2a024c8a700910a661d4845b1429043608682988927124c411412593260ca208fc125023e1fca092c119024a1e122c5c9e706511016202811d0fe50ca604783290f0e049c3df458982321ee22c3c7df101e0474437458581ca19322bfc4fd009915ce06b80d500a2273a29dc3331261148e19989328a0f007400f87ba895f099439a447f84be11fa254c411082e1d1a24fc7d10ffe046c3c6447f84a209943a9441388261602166c22f03fa09f4435895c852309fc23f82cd0521121608d880c804b121c01240d393360c9a03fc07f01a60202240c4af109d082e08a820a88ff09fc2c4447981961212234c0a1007d10ce1e08518836306640d88515073614ac2c5420984e62302011c2f700460964104441389a2172c29d41298ae62344283856d0a4a095c094436b88d2042417c83c306d5082623c82088813104c27243f18782170a1d3c81d0f1e045c40043978f3621bc09387de86e30f041b3837086d7094444a83a7072d08de12d8109046e09f40258585116208e2104c47f090210cc1d2419f84ca127a0cec28f1445001620883f10952123411781fd132e15fc20485a906d20dac2968523047a08240cf819d000915fe246859e847308e44b5457d85be1392226c417089915ee43687ed06fa21c2219c4a908650b8e20882e28a3b121c22184630a390c3618688e88ac71f4c40e81151001153647988188a97003c03d846a825307f40948916872f09f44c383968a63032c21844cf8a6221ba043c02b010d0a5e14b8840864b10c41928436894705cc0be88368687133c48686ee80c30184031877c85270d0c4548344851b0a4c41f828d108102d605a89eb09462562018c37f006114fe41581250f3514c641581230fbd146e02a893e83f7093c0fd451988c61a6a282c27d04a20442277c46307ed135e35786fb0d860c2433444c79056222c1e9888e82431f843ce812110591316408879d02361f82260c7a103a21f1a25fc27d03fa23e444c44af90fa0a3c42f416982d208aa242c365090912b613e827f0cf5128613f868a893f232c25885b3027615fa24ec9250f35125e3ea87910236200a0d6c1ad0f9501be17e806e864b046c19240318aee00c427f44938f2604843ec42ff85fe1f2a10ac0c71241066e0cd86d7042a1b8a1b1c09b06c50c26222830882270f0c089432b81c20caa229c0b108a50a5e14b887686bf02e41af448f9112224c427448384fe09f43a1446f8882111c337446b90561e6c08b880e88a7263c203444f8136029c3d6409f813e0284423408f811e207221cc8e7061a10e43dc4329824a048c3c04327901e1f7c08d879a85ff04843c542bf864e116c25b832905fe0afa202c11502462002086c0e101d61faa00cc019064a043408a8404887b046c08e878e887304843c2429788e221fa0f2c1e511ea206414b883c886f1e2c3cf84710f2d10c63e587e308e21f6a211c887109a11c4448440f837a2312202c7cb08e21f8a201c06d10310ff63ef882b022a203a086c325003204543ed406d8f9604543fd4019904a2062005c9e30016043400c806c868f07bc333405b80b60d1a1cec05500a20e721a3c057073901b6036834687eb1a64117870a829307b432e40878292236404343c581d603b442d431b8f5a26ec42242e38886121c257429981ca1ed20f2c1e511ea0a64494405d8636261201cc03905c601721dec0c113310d86010853e86bb13e44d24203866226ec277820280fb06e403e4349907205c441e42c586fe25541a482c4867701cc339433586ca0cea186c117022a1e020e2c33503890bce065867e85df0b4c19781c485d7039c49842e58f5a0cc442242c982f205f441841ad835a1e2a15ec2eb06c108160f7872e836b11142ae854d061a230c23941858932244a0aec26f1181051e08080b902b9033607280bf040a033205dc0bb05e60d7201bc147030a00dc17783fd059206d417282bc86e3099448085b306e10a8613d824d05410eee08486b6876f287435e439f84ce0e7c38b43b58f0227ac3ed41fb80e6111c0cc82f7131604242b785730a9a1464468830f036211bc0fd4215879e08521d1c5ab07550e7e3988702872b0df41aa43258ff62024238881280470964011426784ce0c94387426787760ee437b4215877a0ee436a40238332114c01141eb8196099a0a5c4890a8615641fc849f029608b410a4197832e07aa184c463033207bc13e824f097e0ce44a1858f06110de622988b68117022c0f981ba86eb09f445c88a3122d0d5607383950ac6013218bc3b9098103be05284a1093a03bc1aa4069887210f418b806913950cee19d83b911f904a628d80cb02510dc61fd8425098d0d8e199808886770ee42e584c48473120c11c43398332118c0f7871512b507de38981f70dd10c961da870085430a84470857a800b00bc002816e841b124c106430185ee236a082c2eb06b9001e003810485d3)))) (q (q (ReplayFast.packedGroup 6 0x440c82ff0f96000440c8003109204543fd884d07ba213c0068381108a0b9c00982c6801b000442683dd109e20641e7857709fe140c2758537024620fc04687ad06660d8c1e3827f120a2102001c001109a0e0c00a4001879e00c442380010ff6030442683df07ca213c424837d05ba23fc02684ff09d6000c3e5896702361e2c4e6832300ca272418d4003909a0f9442483df109e0df400087fb0182013427f84eb079e00c442380fb001a000c3c5809f002202ac29187ac80230b74073802d06fa013427c896902da13fc2a3835500220c2c42180390ad62114428832f082a0b12008c16d137a0d64422841b05a22142001c84d07ca21241e780010ff603041ef884f06fa00c442382dd01f6035c203800f009a13ec26f850109c20d5405889cb139a2684183884302ae06a420e885111ee000c1088830800321344d887cb0002210c0188847079e0f7c1f2884f10920df416e80110f5a113c0e28577108a13fc4e48547060e0f42008c84f13621f2c42380ab011a25fc4ee878b08da0cb404f8011060e27f4155401185ba0df405f80e112a60d4a000c2af136200044b383e5109900064d887cb01c200c442380e9079e0b94000808d0f16027c42683df07ca213c1848848800300c442389b10f96038417280e905ae008401683cf089e0d4c01f85550aa605b427a854106560ae415a81ff029a0004418896500210b9619689dd0f5a0ccc42783df109900463c58011115903a6183830b00ce1e2a071c0f50fd1033607180e90fd203d43e540118022211c018c3e71099004602c805701ee1fa4081884901f61f2c08080df01621eb422782dd002221141728030802321243e5801112ce2134191894680230b74227883d0fd2081c418801106ba13c2008c32b019a07fc41f88af03820042103c0bf12ae081c27b430986fa15920c9c19305a10b8e00a83e88597128c2bb42c388c20b8a127c1ef0cc508ee127833903de27c44814219890e293a0fcc0170801058e0e881630a1a017a037c23b0e4d016e02d840d0e9a105c3a7405b8e9612a43a44025802a0f8c1ee82c3073a016c037821903f2213c01282838d1a07b43934219804a073c10c8235122a0a144df89b510fa1f843f782830a26269210cc10f076e2042037c38302260d0c2dc85b30a92156409d806f043228441c286b3099a1a0210cc6f50e021cac39385970432223420582af08ae1c72037c39d08da11942d687ab01fe0b2c009806e8597023421c42c389560eba102c3dd002901be03782050b5d0a4e1e0869684771bec1e08708840b27dc14941b582f620d2089c3bf05960efc08983c10da5065e0f68204824b07bc0d840ef8026278c1ff401581de005409283a9032e1b1435887090dce0c2433584b90d320dbc3854197875204940cb81b50d921adc4c5827d04a2134411d85cb085d06d61b281b504fa09440848a270b8a22ea0dac3a90d52069e21986ae832f1bbc36086ad08c60c2408483750cce12e434a4125875204920afc2510fe10496367870f0dea1c9c35e83b703f6262c33b812909721a9a06ec4c91175005607780150752244436783a900fe1b0434886c90cc6126423181ef088e1b2c117897708221b1a03fc26d034e037200ac19701de0ea400a807f04da09bc38486e70d3219ac2228463093207bc385822f12ee1044383407f834e244406e815f00fe062c092415f84be09843994015832e03bc0af824b096a09b413782c3002a1c8c3508671019610ac039812b145a1a1a00ac36505ee0ea422284630a320ecc1f5834b091600540da807306f2153c18741b58ce6149c337401585ee06d42b783a5002a0c32161c6ef0de21a54333844508c6123411781ef0dda25da0afc3a9034e229c48880dd02be0b0c1af83eb076614641da435f88a2264c1af40dd914e03721dac7190d4206cc33842c38dd61a54333814f04be20d20cbc0ef0e1e0ea42b683eb06961bd439587270586092c136826f0d4e19dc0658073032e0ed44c985508587229c1af82c30e3915b61d987270dea16542b685490aea09b4353872b009e1c022bac5950ade160c453872b14421c7206ec0dd12390d7e08f833d13d624bc25c835e8a4f0acc2ba448b922227aa228c58b06790dde08486ac83af1cf425c875a81df03bc0eb870c8597044c36a40ef83ae03bc1d7835b0e1e1b5438486f7059625ba0ebc3af06ee0f3c18381d70e590e9e08486ba86ef0ddc07783af06b60e9c293845086ef03bc1d7835b077e0dda228c19f0da5104e1e18412868709941a143cd879a229437043cd8de6160437043a7833e1b7a1c2c6e713de1a0a077c3af07d60e9c228870d08a20f3419683b3060e1ca437985f30bde1bfc1b283850916240441488850ab6169c51884ef01dd11461d9802588a2009438443a787661cb438783778e4e0e9c221896d0b7216cc2a4839b0b121c0437a88290eda0dda228c4510dca149c37843a7890e12443ba41d78e4a118c37986ff074e14141b2899109de168c46d8901020e172421a84270b1e137448a868b141a09fc23b889f0afa075a011c1090045168606a80d7002e016415d459f84ca281a2c4c72b0dea0e1438045058dfe0f0438643a78dfe141435d407f867a01fc1d345638da21b6433281b30d25009638580250e1d142e13e86b0897f0cf420784388967099450542cd849a) (ReplayFast.packedGroup 6 0xcf203ec3e7072d019648f81a900ca02a403e81b7037e20d419b80910176073c0ed8873020a02bc41d886510ce05040a984d902c9052e05280a3012e21a441f87b1138a26cc22f8313036e0cdc0ec8090806f214c0b9817d030220ec41f8873129600da098c2231075031616a82d910ce0aa443240c38186052c11288528187064443680b7031203ec06180c5138204c43f6880102d6219c43481db06fe080c3d8414b845a062410b818303721e3c3e9811b1002043c29a816a82870f9c501413b85e22542091c94900e9047600a83ec819b03041ca403587ce0052013c0270d4e00d4393872d11aa16ec2ae872b12821a3201ac727023a00140664027806a009c29a826f019900d61db80350ece0474013845b0d4e001439b813b0ec20bf4236843f032a053c12e81af0a2e150c091413b806a047437a86a7004e1d9c0028737027615bc50c413b8b06048e2268768804f00d435e86f502461cb422486e305f2245429a81070496009a091c827023900d637a811d02121a9c39381fd04ae07ac01a86770b6623bc002872c806b0e6c2958a250069047637a80218d9e0acc1b286a7004206141db8a290ab5008601086cf05ee0d9435381a30566112c0c285610abe1cb4137845d03b902161b28184806b0d9451b40218d4e1b3c37a81b30ced0026377891100fe002404284550042245414289e30aae015c0c389a9006a08aa042c76f034219ba004c6f50dce021400440f385fa0692042c4630de20c5c20b85c90aba0d3c042400988c6110437386f10912105c1a3897512ee00242c985910b1e150c2ac813b07f222342d182d901e60e4c2b384e1023a05e4231844107e60fbc253814d045e0bdc1a081430342054208ec26d029502161dc844107de118c25283170912105c49681c30b92171449b838707220e3c2c1855d119202141fc847300120d4408e82fb0c6e0d8208ec4d5074206ac1b4860106c1027e37786a10e32032c1b6867081170a4c34c40799256266c00a4063877207da00fc25f04a21a3a002c07902ba0c1c031807901160ecc1d48005060e15a400f85c51192053404f85810d55022e03c83a9060e018c089888e803f007c3584079860e018c1e5830700c6066c09c88df03ed01de06587b8800b12e448883b700ee073c35e82510bea1c3c39586a70d7a00143904077876e043c35e8235050e287c4014063811601e428f80770272251408e80630d7a043c1db827102bd04764a2813904de12e440e825f0d4d01e604580770a3e01e413781a30cfa091c13c810703ee229c0918335023901e604580770a3e0a1c256813900da207a03bc8c1053201dc03c835b075212dc20e8422811712e4488820b045a11740dd808d01161a442cc86a8811711b450081f303c6022a0ddc20b1312083c236810f037610e2045c46d011506ee080882f0ea202ac0f181ba841f0a1c13d810f092d082e10584b90d21082e0ff820b04de068c12986c10196097c3e6822f0d95082e36786cb0d520dbc360405b83da016a0f0c36f0ec9072e07b85a4832f053437a4021832e00820a6c14d0dce1ba41dc812f879204bc18141a18d2a072c375414d91f61b02078c48904fa09340fe822f059a121412a81a110d6078407885390b4e053414e89970146106426541e183fa09f4126852f03c106b643d828f10b9051e2b186be808301040a3419180820642003c041000d0666020833e826301041744047808215aa022c38902620f62021c109088625b42d9839b0a5608e2020c0430082011402385f90bb217742f385e10bda178c20882a682af114426741238de21bbc33f890f0dd5047634187090e16243c382411987be081208ac30b08d103a61918452819b1c9c33b81ef0d4e1cac11780cd0272251440c85b51035038e20f8751097d033647d87270cee033438e81ef0d4e1b3c03986f5114e0004065841f081e035c3c040cd8d4e072c395401f84a209f438587091176171c2e285cd0a4a14b4269801f0cd6077c1fa8699053e07f4246820b122d027e084836b0dba118c4bd837503321a4c0ef8664810b05f40c0847480db04bc0fb406385061a3435382a10d7900e63b580730e7500be0fa81ef000100860fa8000803f09f411d40118422060a006c02f112d000600080111031000600f87fb001a2124000884d137e1f2c17f81230042279c046883f109e211c3d6833307aa26d408787170fd208fc42089e109fa269200fc00d109203340968001020e00e408c854d00da0234495883f135608a4109820f1346003c418883d00aa0b3c17682f500f622ac00f81791086214418381a904b100e600688490002029404e88470f160bc44b1884c806324bc4b1800f13590036006802180020f22006c12d109e00841be87e901ea0032010c001109e0f4c37c4011800204e2001c0c3080d000642680010fd2000c42483e501ea2064006c403042a0bfa001c0010fd20e0c00a83e7108e0b741ef884f079e000c058808d04521eb42278333042a1fec03184e5010a0c1c27489cb0102003c20387cb117e0074076883d023a20fc0e082c909b5000e00087e90706005400183b10359000e071800180022134001884707c60052001c003000200544264003801a1eb40018001103221341ee89bf01fe213c3fd833312760e043d58844801b02340018001109a15344df80148007)) (q (ReplayFast.packedGroup 6 0x884121404380020a5443040418a0a1cb2010c70f00421c7201fc367120216cc1fd8425084e236a01dc0090dce0ddc4fa402b802e12dc183803f08ba12f41378047009202340de81c10056010403380b113fe283c5178135058203dc37383770f4a1fe43fa88050f6e1ff440587e501320b6401d4041808220aa015c03f08ba12f402481c1037a0234023804103520c1c25b80530f7a1ea440b8507102a0324065802b013205dc02a88210a6628f41f6804280ab0acc158815480a701240238307096e27fc517866c809300fc22e84bd04de043c1938047860e005c4cd804680830c1c00b812d0082011e4c980d701aa01442a5404383ee0f242634041807e117425e826f021e04b41fe403f860e005c01f812d008200fc0968a39007e04b42358017132501060c5857307f900fe01f80711056010400b80d2808320ac01f8073002e246c3338a4d0cbd00fe183849d1055005e25d826d002e1adc01f84bb04da043c521403f8e12005e25d826d0b62077c087803f03de005c407403f8002107c207875108d500f612d804280770394103403782e2058a01ac4b9009100ce1f180348063009c38e402987761c2200bc661021219aa008c3a70e19001e02989268007005c00180911039000e00b809300521ec404d8095013221a43c7883f00060f84003830502b1001e05a813f036e2562001c01700521ec404c883f012a1e3c04d88690126001c00187ed00221f4c2bd886f14120f9c0dc813d029a23b41654029811a005c3c780a110d2004403e8138802f001c00b802912be0f5a014c01102ae257c00bc01100061fb400b80070af600a4436837f10ce07dc08c8587072e019c4ed845f055900a600884cf040a07da00bc00710da000c3f680110fa602fc01888ff006e00a401880170aaa001c43680030fda00443e980bf148e21bc1aa838b002a04641f3887110d200ec01987b08077001c43680110fa6000c3f681c507a227944334033806621cc483817f000100de018800710da000c3f680110fa602fc070801d005a0c4427c804c805300c400187ed00221f4c05f801d10a61614003886d00061fb400887d301c200dc5238029072500c6003886d00061fb400887d3017e038401e82dd05b20b84062886910ca21cc0ab804110a6036c28084fb0a5213cc01888ed06560e341184031930a017418c8396802f000c3f6801112721f4a003c017000e219a00bc09702820044267811910e2055c434808f002e00f440e8065079e000c3f687d3017e0384197838105de036c3d884ff138a151c4e940078022050419e808f002e0b9c01881c90166001c05d88348063005c0a0881d00020a340f28171043a20ea00bc0970282207403283cf00061fb400887d301c2007401680170f62055c04784cf067a21a408c803110e2136c19984e9007e0d5c044830703da142441f403185a60b5c433886505520504008808f00d6133a00bc141002202340474011802e0044434814310dd004600b80030fda00c44008011012602dc05580b100021ec43c7803b10da039c16e8047065a0cc4433815b10ca015427d84ff09c613ac4ca89b703ce269a02ac031100200ec43680030fda039c49a404780060bac3f6403b802e004402a809d10dd0046008801710de03ec21d401180061fb401888010182005c016886d01ce0b74437801100761e3c4b484f9146a15ec026403b8022005c437886d00061fb40738031100203040748865011a1ec414081cc802321bc436801701f605b401d80470f1e03a443280a3060e004443982d110ce14f451a88708023060400888528147114c00b404782da005c07d80a3060e0c2c43285a1006e011c10881b510e5028e01d886f10da0b7400187ed0062200406080170146029451a83590af615fc2aa40a5802e03ec09b40a3802e03ec09b803b10de21b416e80030fda00c440080c1002e03ec51a88710af60334026841b09fe101c43985470186064c4de8866813b03ec1f28398806326c400b401182fe05ec0ba883f106a20ec0dc8010802f005c40e8031132603f44298097040a101410d81c90209025e43783a3075900c604b811f10de005404e831d141212e4018409d90de00541eb81f6812f005c40e886f07ba01b200bc81d10e2005c1e783d507a621a443682f11345005e04b887101fe000c3f6881d01a226fc00b800f017a27dc4338381023e2634437892f09fe01ac43485451386219204bc2e303ed000e07a8097013a000c057815707d607da04ec003103a02bc43883d507a621a4437886d01f204ea032c0a500ca21a204bc003136a02a2048c09d02961e3a032c0a3013a025c048883f0f1e1ec41ad80648123028c04e8097107e1e3c3d889c501220c4c18f81d88007000c0a78869015e21c408587b1066603b2085c7d3011a042c21e880081db050443687d301da053c43482dd01ee04d43a880ab016200043d8878f02a2218c0e9808702fa05c4098885282a3000410f822710760d240e88086821725fc29a810a829f072c1f3886e829b291c18c82bc828304e41f2886e8187214c0b9817d030205e401b883b107e21cc41a80c310c902be0a080af1362031c4e88921072d050605780f50fa620042c3843d0162098a082c29b000100be0d4802e806f214c0bc8037106902be07a80ae817705e442940af867a085419440a981ea) (q (ReplayFast.packedGroup 6 0x62016c4b900f20464373801507ca27fc03482c11102044c4414029837a007e00f8002800f0464262843907ca001c24180f70a7e0df437b4013897201e4373891103520a1c01480cb0e7e004c01c4029850e043c3dc83b70a161f52011c9110009005e0198023006616c2002c017002a009c0028022804f1b9c013875903c21c8a011c02b0d89005600a802d08aa25f425c84b70232008c087802900de2042011c1ef114e11544be84b70752000420f810f13f612fc068821303f1005600a802d097219aa00ac02d097219dc01684b90ce200b422a897d0972198401684b9096e0ea4331801506ca23c426885cb08c6130a00ac02d0972199c22a802d12fa1ab425b86e707521b040118455005a25f400a846708c61dc200ac0150ee500b625b80790752229c22a805704de012402c802d0d7a1bd438786a7076e010a016c4b7075201e40168057114e09bc22a804900b2118c01b86b106021aba01bc463006e1b9c34a837706e900de13e8463006e1a641f88696806f0dbc01b40598d821aa434886c5021201da02bc4b7075211544538273005a01240058001122a0522016c02d096e0ea402ac0290dde1b2435b86a100861c2201cc119011621f2016c8a704de12dc00480790752008635086c901961c8c338822f00e61f443c0899d010100560f781970dce06c43b1401384fa1a3a007c4110d3d002e13789fb04de2314136841f00ae003c01680550066046403c80150872002448288c50872004c09081f500420f0c0a3846d0016031c4fb8345127a063c0b4402d84da09bc462841f0756015a007c26d04de231420f81f511ba003c03687870072099c016400f80aa003c38240579472033c235400f91f609b413789fb001e1b9c1f988c51472005451e849305661b1202ac455096e229c4be80790752012413780e280a300dc09c806d0e260f242b8882c806f0144351872b08c6014c39480370e15014e25c88fb0ce61b2c03f870b00461ae2028c1ff0e56006c385404d83fe075a025c91100fd011e25883fb08f611f4214804b0479003e03c80d701aa0144007899308d623ec03d403b8d7a1c3c33b81fb0de900be023803b053201c400d802f009a014c002c0050411014e35b836f0ddd0136023803b053201c410082af005e116c079804d0d0e1acc2e38549010a1bba026c04708b600ec079801b07520a64038802f04be08bc002814903ea037413f857305e61f22017c45b0d42001432f83390d1e03cc017403b8036011c1d4803b082628fc3494047808e0f3402384b3003624640cf84870b721a4c2ac822f0dba288c36d40478036011c11b837111361abc4138680808f006c352848d045e1c94023875d04ee238c28f84a08037006c394803786e21bf200dc6a304be00dc02983a90de21b2c24c80cb05ee0134488833b0256006c00a838308f20f0437e401b800e249400d40538b6200ac365404d8b1a1ae4021c129140900de031812f03ed00d635a869d0e361484375402d8792048200ec59b11a5006e07b878302061e6409c879b02321e7409c879b07ce1e5c060837d009a13fc2a2801d02720f3c3cd800100ae03ec06f82dd077a1e041b9801b0f260c8401a8315015a1df200ec037003a040c3cc401d814e1e6c07b810101f6037c16e813902321e0c3c0878d0f3a00b4060801d02fa0df42db40378f2e1e6c1f38138806b026c29d401b80b21e041b9879313920aec3ca82a506f5001e02e875113fe04e40038135033202ac05c80d70036010c08c88a1006a00dc210805300ca0c94482810f116a11b408940278eee009c3bc4035806a229c0b0851b00b6027a021c0b913fe0afc25b802b0a361b0421180550eae08bc42e40378036035c4ff8007033204e402e875111420ea401b80430e810126482810f0cfa03ba021c00103d209bc143810f095a125a01bc49f021e004c00482bb1481006e06b813513fe001c0cc805d0ea202e40558139000200dc00d885d0fa2012442c87af0f1a046445083c504ee0adc42f885b0352215419982dd03a6048c043830b069205fc0bb885710c20634419401b806e000409c801b00be046402182b70901017e1cb82b7051e21ea00dc0ab00c200041d9804304ea0adc120801b051e1eca00dc3b3008609dc00080b900360a3c43b401b800205f40558229017204e41e78333051e1f54075801b10f60b7445088788037006c0498357022a0a5c02f887480c3000403380610087010c0014067827204641cb8061856e0a3c3c84037800202e40558093051200dc24f405f8a36253c22c81c6806f05f411484b300ce000c13a8277122a06a41228037044e043429f80610f72017c4d240618452030406c805f89f227b424188a1064d00de0be822900be13a427684e711b2144428784e300c200dc3be87810f1203ac0e8816713da1a240f8828b0d1500de08d87a10f8e130401b816f0cf21a2c0a2820c80c305f411487b90f4e1e143fb80eb00ea074426d834d03e1017e03087a70f0a1fdc0e8805e80c30184035811b0f421304041406b8efa26e43c440678bd208bc2e840658e461a8437780cb045e1f42021c4af008611fa02ec0070465016e2188437024e000a02ac7230a621a8a029c49b091e1c8a023c4b30005010e463841d0002000c02388c700860a5442f853500b601ba024c0030f1a049c3e840478346) (ReplayFast.packedGroup 5 0x34002800100061a9c46a85b90a921bd4380804f00a1000e2318005088600041328051043209a44eb82790006003c002844300a216742df84d30b7215641d98265000208bc44c838305c604b41518471141e216401981ac80070014132844308c601444eb82690822018c3834001800e000435e800700021abc00286ad099a1ac2000c00d00160014132800304d600b40f780090002107c008846b05b60ff2008c9d9129a28e2005c019000e002c35786b1000e0014132802b0d79002e002802504ca000c135802d001a00260f789fb0001001e003800d000a147401440078e1e00141328235076e011c2dc800d0ab200f40148721090e06741614005802e005400f800506ce2644480858f000e009c21a8427085a0bdc47283f70016172408384dd001a00241e7801103462454124801b004609e4009889f08ee10244ef4009802e007c1b38015000a24042c785791322007401081f7008a00bc28f801b004609fc44f847703aa277c16f8008804f007c00b801513060032003c007002e007c1b38015000a240428a800d130613bc0f78435020e009c008895b122a045c148801a801b1bec006872706e21c22016c02d000d007600e82650dba110c37188eb0da2124408985bc805f04cc1a883da805b19dc33583710cd100ae1e0803e805301443914005800a0102013c0050b3d00460028010804700145064021800a17ba00fc0050dfd007600286e0803700143454019800a0eb200bc0050e190056002872c8027001438f400d800a1c92005c0050d99001e33a8005800a04e4003800507920e7c416400992660034274400780da00160038005003200bc00480070006098412f800b1222197a005c009000e007a004c019000e001400a800900161b0400d85d70d2a1ab42e986eb006e03c2005c0050016001c0048019002a006c01a844b00260152005c0090032001c002801b000e1a4400c836f002d0026004826f0016000412786c880130014004826f0032001c00a801b005601e40058001004211bc0f780130cdd00660038005002a00c200bc007000a00bc35440138566125423184170d0a284c147801c800f23ec25c80050096001c00986770d9e049439340138ece00ec3af4007800a012c47d84b9000e094413e811109ad001e35b86a9034e1ab2002c007000a005c00a870f0e12012c28586e711f607fc009866f009a1a1439c401388c6012c28581ef000227ec08e838300a625cc3824007800a005447d86e70eaa1a62002c911000e0ea400240079222043c25c8017002a008c03c80270026001c014802d083a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14013 : (runProg 6 (evenMask 217) (s14013,get4 s14013 0) p14013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h109 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s14013 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7361 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1290,(R (R Z2608 u113 113) u122 122),(R Z4151 u106 106)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1568,(R u57 Z2927 57),(R (R (R Z4928 u15 15) u79 79) u107 107)⟩,⟨(R u68 Z589 68),(R u117 Z1907 117),Z3428,(R (R (R (R Z5028 u15 15) u79 79) u107 107) u127 127)⟩,⟨(R u4 Z990 4),Z2207,Z3778,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7464 u46 46),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u123 (R u91 Z1374 91) 123),(R (R (R Z2717 u115 115) u120 120) u124 124),(R Z4382 u106 106)⟩,⟨(R u4 Z347 4),(R (R u32 Z1630 32) u64 64),(R (R Z3075 u59 59) u64 64),(R (R (R Z4948 u15 15) u79 79) u120 120)⟩,⟨(R u14 Z663 14),Z1967,Z3563,(R (R (R (R Z5050 u15 15) u79 79) u115 115) u127 127)⟩,⟨(R u117 Z1053 117),(R Z2316 u46 46),Z3837,(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7659 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1481,(R u53 Z2754 53),(R (R Z4578 u106 106) u124 124)⟩,⟨(R u1 Z398 1),(R Z1764 u106 106),(R (R Z3232 u59 59) u64 64),(R (R (R Z4992 u15 15) u79 79) u106 106)⟩,⟨(R u1 Z814 1),Z2014,Z3635,(R (R Z5189 u120 120) u127 127)⟩,⟨Z1119,Z2413,Z3880,Z7085⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7732 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u32 (R u14 Z1514 14) 32),(R u53 Z2807 53),(R (R Z4907 u15 15) u79 79)⟩,⟨(R u4 Z548 4),(R u4 Z1838 4),Z3359,(R (R Z5010 u15 15) u79 79)⟩,⟨Z916,(R Z2082 u120 120),Z3713,(R Z5541 u127 127)⟩,⟨Z1178,Z2489,(R (R (R Z4092 u15 15) u79 79) u109 109),(R (R Z7171 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7387 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1310,(R Z2635 u59 59),(R Z4178 u124 124)⟩,⟨⟨(R Z306 u15 15),(R (R Z7841 u64 64) u128 128),(R Z306 u15 15),(R Z306 u15 15)⟩,(R u32 Z1607 32),(R u57 Z2948 57),(R (R (R Z4934 u15 15) u79 79) u124 124)⟩,⟨(R u14 Z609 14),Z1928,Z3488,(R (R (R (R Z5032 u15 15) u79 79) u109 109) u120 120)⟩,⟨(R u68 Z1008 68),Z2249,Z3806,(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u123 (R u91 Z1387 91) 123),(R u53 Z2725 53),Z4414⟩,⟨(R u68 Z361 68),(R u65 Z1689 65),(R u57 (R u53 Z3123 53) 57),(R (R Z4967 u15 15) u79 79)⟩,⟨(R (R u14 Z675 14) u46 46),Z1974,Z3586,(R (R (R Z5054 u15 15) u79 79) u124 124)⟩,⟨Z1076,Z2388,Z3859,(R Z6942 u46 46)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7681 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2758 53),(R (R Z4634 u109 109) u120 120)⟩,⟨(R u14 Z453 14),(R (R Z1815 u107 107) u115 115),(R Z3237 u59 59),(R (R (R Z4998 u15 15) u79 79) u120 120)⟩,⟨(R u65 Z843 65),Z2028,Z3651,(R Z5299 u120 120)⟩,⟨Z1126,(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),Z3884,(R Z7114 u46 46)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7758 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u14 Z1519 14),(R u53 Z2820 53),(R (R (R Z4912 u15 15) u79 79) u107 107)⟩,⟨(R u4 Z557 4),(R u68 Z1854 68),Z3385,(R (R (R Z5014 u15 15) u79 79) u106 106)⟩,⟨(R u91 Z948 91),(R u57 Z2100 57),Z3733,(R (R Z5585 u124 124) u127 127)⟩,⟨(R u32 Z1184 32),(R Z2503 u128 128),(R (R (R Z4109 u15 15) u79 79) u124 124),(R (R Z7237 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7396 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1328,Z2671,(R Z4274 u106 106)⟩,⟨⟨Z330,(R (R (R Z7851 u46 46) u64 64) u128 128),Z330,Z330⟩,(R u32 Z1612 32),(R u57 Z2952 57),(R (R Z4940 u15 15) u79 79)⟩,⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z1949 u46 46),Z3501,(R (R (R Z5038 u15 15) u79 79) u120 120)⟩,⟨(R u68 Z1015 68),Z2261,Z3827,(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1418 u27 27),(R u53 Z2731 53),(R Z4502 u124 124)⟩,⟨(R u68 Z371 68),Z1723,(R (R Z3181 u46 46) u64 64),(R (R (R Z4971 u15 15) u79 79) u109 109)⟩,⟨(R u32 Z777 32),Z1984,Z3595,(R Z5072 u127 127)⟩,⟨Z1100,(R (R Z2400 u78 78) u106 106),Z3868,(R (R Z7000 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7687 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u32 (R u14 Z1503 14) 32),(R u53 Z2762 53),(R Z4682 u124 124)⟩,⟨(R (R Z488 u78 78) u106 106),(R u4 Z1822 4),Z3337,(R (R (R Z5002 u15 15) u79 79) u106 106)⟩,⟨Z885,Z2050,Z3689,(R (R Z5309 u120 120) u127 127)⟩,⟨Z1135,Z2459,(R (R Z4057 u15 15) u79 79),(R (R Z7127 u64 64) u128 128)⟩⟩,⟨⟨⟨Z228,(R (R Z7767 u64 64) u128 128),Z228,Z228⟩,Z1544,Z2878,(R (R (R Z4917 u15 15) u79 79) u120 120)⟩,⟨(R u4 Z564 4),(R u68 Z1862 68),Z3412,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124)⟩,⟨(R u4 Z976 4),Z2145,Z3739,(R (R (R Z5779 u106 106) u115 115) u120 120)⟩,⟨Z1205,(R u57 (R u53 Z2518 53) 57),(R (R Z4114 u15 15) u79 79),Z7297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7433 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1338 u89 89) u122 122),Z2680,(R Z4298 u120 120)⟩,⟨(R u4 Z340 4),(R u32 Z1620 32),(R u57 Z2956 57),(R (R (R Z4944 u15 15) u79 79) u109 109)⟩,⟨(R u14 Z655 14),Z1961,Z3531,(R (R (R Z5043 u15 15) u79 79) u120 120)⟩,⟨(R u53 Z1032 53),(R (R Z2290 u106 106) u107 107),Z3831,(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1470,(R u117 Z2740 117),(R Z4562 u106 106)⟩,⟨(R u68 Z378 68),Z1738,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z4976 u15 15) u79 79) u124 124)⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z2008,Z3614,(R Z5130 u109 109)⟩,⟨Z1114,Z2404,Z3876,(R (R Z7067 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7722 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u14 Z1508 14),(R u117 Z2786 117),(R Z4714 u120 120)⟩,⟨(R (R Z514 u15 15) u27 27),(R u4 Z1833 4),Z3352,(R (R Z5006 u15 15) u79 79)⟩,⟨Z911,Z2056,Z3696,(R (R Z5393 u109 109) u120 120)⟩,⟨Z1158,(R (R Z2477 u46 46) u64 64),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z7151 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R Z7790 u64 64) u128 128),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1553,(R u57 Z2916 57),(R (R Z4921 u15 15) u79 79)⟩,⟨(R u68 Z581 68),(R u53 Z1885 53),Z3422,(R (R (R Z5022 u15 15) u79 79) u107 107)⟩,⟨(R u4 Z984 4),(R Z2161 u46 46),Z3758,(R (R Z5859 u120 120) u127 127)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2582,(R (R (R Z4120 u15 15) u79 79) u127 127),(R Z7339 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7369 u64 64) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1296,(R Z2609 u113 113),(R Z4158 u109 109)⟩,⟨⟨(R Z302 u15 15),(R (R Z7816 u64 64) u128 128),(R Z302 u15 15),(R Z302 u15 15)⟩,(R (R Z1579 u15 15) u27 27),(R u57 Z2928 57),(R (R (R Z4929 u15 15) u79 79) u109 109)⟩,⟨(R u68 Z590 68),(R u117 Z1909 117),Z3430,(R (R (R Z5029 u15 15) u79 79) u109 109)⟩,⟨(R u68 Z999 68),Z2242,Z3780,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u91 Z1375 91),(R (R Z2718 u120 120) u124 124),Z4398⟩,⟨(R u4 Z351 4),(R (R u32 Z1632 32) u64 64),(R u57 (R u53 Z3110 53) 57),(R (R (R Z4949 u15 15) u79 79) u124 124)⟩,⟨(R u14 Z664 14),Z1968,Z3564,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124)⟩,⟨(R u117 Z1058 117),(R Z2318 u46 46),Z3840,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7666 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2755 53),(R Z4582 u106 106)⟩,⟨(R u65 Z415 65),Z1787,(R (R Z3233 u59 59) u64 64),(R (R (R Z4993 u15 15) u79 79) u107 107)⟩,⟨(R u1 Z817 1),Z2024,Z3641,Z5223⟩,⟨Z1123,Z2415,Z3881,(R Z7091 u46 46)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7740 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u32 Z1515 32),(R u53 Z2808 53),(R (R Z4909 u15 15) u79 79)⟩,⟨(R u4 Z551 4),(R u68 Z1848 68),Z3373,(R (R (R Z5011 u15 15) u79 79) u127 127)⟩,⟨(R Z938 u27 27),(R u57 Z2086 57),Z3725,(R (R Z5550 u106 106) u127 127)⟩,⟨Z1179,Z2491,(R (R (R Z4104 u15 15) u79 79) u115 115),(R (R Z7172 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7388 u46 46),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1311,Z2666,Z4182⟩,⟨⟨Z317,(R (R (R Z7845 u46 46) u64 64) u128 128),Z317,Z317⟩,(R u32 Z1608 32),(R u57 Z2949 57),(R (R Z4935 u15 15) u79 79)⟩,⟨(R (R Z646 u78 78) u79 79),Z1937,Z3489,(R (R (R (R Z5033 u15 15) u79 79) u109 109) u124 124)⟩,⟨(R u68 Z1010 68),Z2254,Z3809,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u91 (R Z1388 u89 89) 91),(R u53 Z2726 53),Z4490⟩,⟨(R u68 Z365 68),(R u65 Z1692 65),Z3158,(R (R Z4968 u15 15) u79 79)⟩,⟨(R (R u14 Z677 14) u46 46),Z1976,Z3589,(R (R (R (R Z5055 u15 15) u79 79) u124 124) u127 127)⟩,⟨Z1077,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3860,(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7683 u46 46),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1500,(R u53 Z2759 53),(R (R Z4638 u109 109) u124 124)⟩,⟨(R u14 Z459 14),(R (R Z1816 u107 107) u115 115),Z3325,(R (R (R Z4999 u15 15) u79 79) u124 124)⟩,⟨Z864,Z2030,Z3674,(R Z5300 u124 124)⟩,⟨Z1127,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3885,(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7760,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1531,(R u53 Z2821 53),(R (R (R Z4913 u15 15) u79 79) u109 109)⟩,⟨(R u4 Z560 4),(R u68 Z1857 68),Z3386,(R (R (R Z5015 u15 15) u79 79) u106 106)⟩,⟨(R Z966 u115 115),(R u57 Z2102 57),Z3735,(R Z5680 u109 109)⟩,⟨Z1186,(R Z2505 u128 128),(R (R (R Z4110 u15 15) u79 79) u124 124),(R (R Z7247 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7397 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1331,Z2672,(R Z4282 u109 109)⟩,⟨⟨Z334,(R (R Z7852 u64 64) u128 128),Z334,Z334⟩,(R u32 Z1614 32),(R u57 Z2953 57),(R (R Z4941 u15 15) u79 79)⟩,⟨(R (R Z650 u78 78) u109 109),Z1954,Z3505,(R (R (R Z5039 u15 15) u79 79) u124 124)⟩,⟨(R u68 Z1016 68),Z2264,Z3828,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7521 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R Z1446 u96 96) u124 124),(R u53 Z2732 53),Z4506⟩,⟨(R u68 Z372 68),Z1729,(R (R Z3182 u46 46) u64 64),(R (R Z4972 u15 15) u79 79)⟩,⟨(R u32 Z778 32),Z1986,Z3596,(R Z5080 u109 109)⟩,⟨Z1101,Z2401,Z3873,(R (R Z7008 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7696 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 Z1504 32),(R u53 Z2763 53),Z4686⟩,⟨(R Z490 u106 106),(R u4 Z1825 4),Z3339,(R (R (R Z5003 u15 15) u79 79) u107 107)⟩,⟨Z887,Z2052,Z3690,Z5338⟩,⟨Z1137,Z2461,(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z7136 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z7768 u64 64) u128 128),(R u14 Z248 14),(R u14 Z248 14)⟩,(R (R Z1547 u78 78) u96 96),(R Z2880 u64 64),(R (R (R Z4918 u15 15) u79 79) u124 124)⟩,⟨(R u4 Z566 4),(R u68 Z1863 68),Z3413,(R (R (R Z5019 u15 15) u79 79) u106 106)⟩,⟨(R u4 Z978 4),Z2151,Z3741,(R (R (R Z5785 u106 106) u120 120) u127 127)⟩,⟨Z1211,Z2560,(R (R Z4115 u15 15) u79 79),(R (R Z7306 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1339 u89 89) u122 122),Z2684,(R Z4302 u124 124)⟩,⟨(R u4 Z341 4),(R u32 Z1623 32),Z3072,(R (R Z4945 u15 15) u79 79)⟩,⟨(R u14 Z657 14),Z1963,Z3534,(R (R (R Z5044 u15 15) u79 79) u124 124)⟩,⟨(R u53 Z1038 53),(R (R (R Z2291 u106 106) u107 107) u124 124),Z3832,(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z7596 u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1471,(R u117 Z2741 117),(R Z4566 u106 106)⟩,⟨(R u68 Z379 68),(R Z1760 u106 106),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4977 u15 15) u79 79)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z2010,Z3619,(R Z5165 u109 109)⟩,⟨Z1115,Z2407,Z3877,Z7068⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7726 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u14 Z1510 14),(R u117 Z2787 117),(R Z4722 u124 124)⟩,⟨(R Z515 u15 15),(R u4 Z1834 4),Z3353,(R (R (R Z5007 u15 15) u79 79) u115 115)⟩,⟨Z913,Z2058,Z3707,(R (R Z5394 u109 109) u124 124)⟩,⟨Z1161,(R (R Z2478 u46 46) u64 64),(R (R (R Z4086 u15 15) u79 79) u107 107),(R (R Z7162 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u32 Z1555 32),(R u57 Z2917 57),(R (R Z4923 u15 15) u79 79)⟩,⟨(R u68 Z583 68),(R u53 Z1888 53),Z3424,(R (R (R (R Z5025 u15 15) u79 79) u107 107) u120 120)⟩,⟨(R u4 Z986 4),Z2194,Z3763,(R (R Z6529 u64 64) u128 128)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2585,Z4126,(R (R Z7342 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7373 u46 46),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1300,(R (R Z2611 u113 113) u122 122),Z4166⟩,⟨⟨(R Z303 u15 15),(R (R Z7836 u64 64) u128 128),(R Z303 u15 15),(R Z303 u15 15)⟩,(R u91 Z1590 91),(R (R u57 Z2929 57) u59 59),(R (R Z4930 u15 15) u79 79)⟩,⟨(R u68 Z592 68),(R u117 Z1913 117),Z3451,(R (R (R Z5030 u15 15) u79 79) u109 109)⟩,⟨(R u68 Z1002 68),Z2245,Z3784,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u123 (R u91 Z1376 91) 123),(R u53 Z2721 53),(R Z4406 u120 120)⟩,⟨(R u4 Z352 4),Z1659,(R u57 (R u53 Z3116 53) 57),(R (R Z4950 u15 15) u79 79)⟩,⟨(R u14 Z666 14),Z1971,Z3566,(R (R (R Z5052 u15 15) u79 79) u120 120)⟩,⟨(R u117 Z1064 117),(R Z2320 u46 46),Z3854,(R Z6928 u46 46)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7672 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2756 53),(R Z4626 u109 109)⟩,⟨(R u65 Z418 65),Z1790,(R (R Z3234 u59 59) u64 64),(R (R (R Z4994 u15 15) u79 79) u109 109)⟩,⟨(R u1 Z825 1),Z2025,Z3645,(R Z5257 u127 127)⟩,⟨Z1124,Z2418,Z3882,(R (R Z7094 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7747 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u32 (R u14 Z1516 14) 32),(R u53 Z2810 53),(R (R Z4910 u15 15) u79 79)⟩,⟨(R u4 Z554 4),(R u68 Z1851 68),Z3382,(R (R (R (R Z5012 u15 15) u79 79) u106 106) u107 107)⟩,⟨Z940,(R u57 Z2089 57),Z3727,(R (R Z5562 u109 109) u120 120)⟩,⟨Z1182,Z2493,(R (R (R Z4106 u15 15) u79 79) u120 120),(R Z7184 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7391 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1313,Z2667,Z4258⟩,⟨⟨(R Z328 u79 79),(R (R Z7847 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u32 Z1609 32),(R u57 Z2950 57),(R (R (R Z4936 u15 15) u79 79) u127 127)⟩,⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z1945 u46 46),Z3495,(R (R (R Z5034 u15 15) u79 79) u109 109)⟩,⟨(R u68 Z1012 68),Z2256,Z3823,(R (R Z6838 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7487 u64 64) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1394,(R u53 Z2728 53),(R Z4494 u115 115)⟩,⟨(R u68 Z366 68),(R u65 Z1698 65),(R (R Z3179 u46 46) u64 64),(R (R (R Z4969 u15 15) u79 79) u106 106)⟩,⟨Z758,Z1977,Z3591,(R (R (R Z5056 u15 15) u79 79) u127 127)⟩,⟨Z1088,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3861,(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1501 32),(R u53 Z2760 53),(R Z4674 u115 115)⟩,⟨Z464,(R (R Z1817 u107 107) u115 115),Z3331,(R (R Z5000 u15 15) u79 79)⟩,⟨Z879,Z2042,Z3675,(R (R Z5303 u115 115) u120 120)⟩,⟨Z1128,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),Z3886,Z7118⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7762 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1533,(R u117 Z2848 117),(R (R Z4914 u15 15) u79 79)⟩,⟨(R u4 Z561 4),(R u68 Z1859 68),Z3388,(R (R (R (R Z5016 u15 15) u79 79) u106 106) u115 115)⟩,⟨Z970,Z2138,Z3737,(R (R (R Z5767 u106 106) u109 109) u127 127)⟩,⟨(R u32 Z1191 32),(R Z2506 u128 128),(R (R (R Z4112 u15 15) u79 79) u124 124),(R (R Z7256 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7407 u46 46),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1336 u89 89) u122 122),Z2675,Z4290⟩,⟨(R u4 Z335 4),(R u32 Z1617 32),(R u57 Z2954 57),(R (R (R Z4942 u15 15) u79 79) u106 106)⟩,⟨(R u14 Z653 14),Z1955,Z3527,(R (R Z5040 u15 15) u79 79)⟩,⟨Z1023,Z2267,Z3829,(R (R Z6868 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7530 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1447,(R u53 Z2735 53),(R Z4542 u124 124)⟩,⟨(R u68 Z373 68),Z1734,Z3204,(R (R Z4973 u15 15) u79 79)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z1995,Z3611,Z5086⟩,⟨Z1103,Z2402,Z3874,(R (R Z7052 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7704 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1505,(R u117 Z2784 117),(R (R Z4694 u115 115) u120 120)⟩,⟨(R (R Z491 u78 78) u106 106),(R u4 Z1827 4),Z3341,(R (R (R Z5004 u15 15) u79 79) u109 109)⟩,⟨Z890,Z2053,Z3691,(R Z5355 u109 109)⟩,⟨Z1151,Z2463,(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z7144 u64 64) u128 128)⟩⟩,⟨⟨⟨Z251,(R (R Z7775 u64 64) u128 128),Z251,Z251⟩,(R (R Z1549 u78 78) u96 96),(R Z2881 u64 64),(R (R Z4919 u15 15) u79 79)⟩,⟨(R u68 Z574 68),(R u68 Z1864 68),Z3415,(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127)⟩,⟨(R u4 Z980 4),(R Z2157 u46 46),Z3756,(R (R (R Z5787 u106 106) u124 124) u127 127)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2576,(R (R (R Z4117 u15 15) u79 79) u127 127),(R Z7316 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u91 Z1372 91),(R (R (R Z2713 u115 115) u120 120) u124 124),Z4306⟩,⟨(R u4 Z345 4),(R (R u32 Z1628 32) u64 64),(R (R Z3073 u59 59) u64 64),(R (R Z4946 u15 15) u79 79)⟩,⟨(R u14 Z658 14),Z1965,Z3540,(R (R (R Z5046 u15 15) u79 79) u127 127)⟩,⟨(R u53 Z1041 53),(R (R (R Z2292 u106 106) u107 107) u124 124),Z3833,(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7642 u64 64) u128 128),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1472,(R u117 Z2744 117),(R (R Z4570 u106 106) u115 115)⟩,⟨Z387,Z1761,(R (R Z3208 u125 125) u128 128),(R (R (R Z4978 u15 15) u79 79) u127 127)⟩,⟨(R (R Z809 u79 79) u96 96),Z2011,Z3620,(R (R Z5169 u109 109) u124 124)⟩,⟨Z1116,Z2409,Z3878,(R Z7078 u46 46)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u32 Z1511 32),(R u117 Z2788 117),(R (R Z4904 u15 15) u79 79)⟩,⟨(R (R Z541 u79 79) u107 107),(R u4 Z1836 4),Z3355,(R (R (R Z5008 u15 15) u79 79) u120 120)⟩,⟨Z914,(R Z2079 u120 120),Z3710,(R (R Z5396 u109 109) u127 127)⟩,⟨Z1162,Z2481,(R (R (R Z4088 u15 15) u79 79) u107 107),(R (R Z7166 u64 64) u128 128)⟩⟩,⟨⟨⟨Z277,(R (R Z7795 u64 64) u128 128),Z277,Z277⟩,(R u32 Z1557 32),(R u57 Z2918 57),(R (R Z4925 u15 15) u79 79)⟩,⟨(R u68 Z586 68),(R u117 Z1900 117),Z3425,(R (R (R (R Z5026 u15 15) u79 79) u107 107) u124 124)⟩,⟨(R u4 Z987 4),Z2196,Z3775,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u57 Z1242 57),Z2602,Z4134,(R Z7349 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7376 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1302,Z2623,(R Z4174 u120 120)⟩,⟨⟨Z304,(R (R (R Z7839 u46 46) u64 64) u128 128),Z304,Z304⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u57 Z2947 57),(R (R (R Z4933 u15 15) u79 79) u120 120)⟩,⟨Z599,Z1924,Z3458,(R (R (R (R Z5031 u15 15) u79 79) u109 109) u115 115)⟩,⟨(R u68 Z1006 68),Z2248,Z3803,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7480,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u91 Z1384 91),(R u53 Z2724 53),(R Z4410 u124 124)⟩,⟨(R u4 Z353 4),(R u1 Z1663 1),(R u57 (R u53 Z3122 53) 57),(R (R (R Z4951 u15 15) u79 79) u127 127)⟩,⟨(R u14 Z669 14),Z1972,Z3570,(R (R (R (R Z5053 u15 15) u79 79) u120 120) u127 127)⟩,⟨(R u117 Z1067 117),Z2321,Z3858,(R (R Z6931 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7677 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2757 53),(R Z4628 u109 109)⟩,⟨(R u65 Z424 65),(R Z1813 u107 107),(R Z3235 u64 64),(R (R (R Z4997 u15 15) u79 79) u115 115)⟩,⟨(R u65 Z840 65),Z2027,Z3647,(R Z5298 u115 115)⟩,⟨Z1125,(R Z2426 u15 15),Z3883,(R (R Z7106 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7753 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u14 Z1517 14),(R u53 Z2817 53),(R (R (R Z4911 u15 15) u79 79) u106 106)⟩,⟨(R u4 Z555 4),(R u68 Z1853 68),Z3384,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109)⟩,⟨(R Z942 u27 27),(R u57 Z2095 57),Z3730,(R (R Z5583 u120 120) u127 127)⟩,⟨Z1183,Z2495,(R (R (R Z4108 u15 15) u79 79) u120 120),(R (R Z7187 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1326,Z2668,Z4266⟩,⟨⟨(R Z329 u79 79),(R (R (R Z7850 u46 46) u64 64) u128 128),(R Z329 u79 79),(R Z329 u79 79)⟩,(R u32 Z1611 32),(R u57 Z2951 57),(R (R Z4938 u15 15) u79 79)⟩,⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z1948 u46 46),Z3498,(R (R (R (R Z5035 u15 15) u79 79) u109 109) u127 127)⟩,⟨(R u68 Z1013 68),Z2259,Z3826,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7488 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u32 Z1407 32),(R u53 Z2729 53),(R Z4498 u120 120)⟩,⟨(R u68 Z367 68),Z1712,(R Z3180 u64 64),(R (R (R Z4970 u15 15) u79 79) u107 107)⟩,⟨(R u32 (R u14 Z774 14) 32),Z1982,Z3593,(R Z5063 u106 106)⟩,⟨Z1098,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3866,(R (R Z6991 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7686 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u32 Z1502 32),(R u53 Z2761 53),(R Z4678 u120 120)⟩,⟨(R Z487 u78 78),Z1818,Z3333,(R (R (R Z5001 u15 15) u79 79) u127 127)⟩,⟨Z882,Z2044,Z3677,(R (R Z5304 u115 115) u124 124)⟩,⟨Z1129,Z2454,(R (R Z4054 u15 15) u79 79),Z7126⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1535,Z2869,(R (R Z4915 u15 15) u79 79)⟩,⟨(R u4 Z563 4),(R u68 Z1860 68),Z3390,(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120)⟩,⟨(R u4 Z973 4),Z2140,Z3738,(R (R Z5776 u106 106) u124 124)⟩,⟨(R u32 Z1197 32),(R u57 (R u53 Z2512 53) 57),(R (R Z4113 u15 15) u79 79),(R (R Z7291 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7430 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1337 u89 89) u122 122),Z2677,(R Z4294 u115 115)⟩,⟨(R u4 Z339 4),(R u32 Z1618 32),(R u57 Z2955 57),(R (R (R Z4943 u15 15) u79 79) u107 107)⟩,⟨(R u14 Z654 14),Z1959,Z3530,(R (R (R Z5041 u15 15) u79 79) u127 127)⟩,⟨(R u53 Z1027 53),(R (R (R Z2289 u106 106) u107 107) u124 124),Z3830,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1469,(R u53 Z2736 53),(R (R Z4555 u106 106) u107 107)⟩,⟨(R u68 Z377 68),Z1735,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z4975 u15 15) u79 79) u120 120)⟩,⟨(R (R Z806 u78 78) u79 79),Z2007,Z3613,(R Z5114 u127 127)⟩,⟨Z1105,Z2403,Z3875,(R Z7064 u46 46)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7711 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u14 Z1506 14),(R u117 Z2785 117),(R (R Z4698 u115 115) u124 124)⟩,⟨(R (R Z492 u78 78) u106 106),(R u4 Z1831 4),Z3351,(R (R Z5005 u15 15) u79 79)⟩,⟨Z908,Z2055,Z3692,(R Z5359 u120 120)⟩,⟨Z1153,Z2472,(R (R (R Z4083 u15 15) u79 79) u106 106),Z7150⟩⟩,⟨⟨⟨Z264,(R (R Z7786 u64 64) u128 128),Z264,Z264⟩,(R (R Z1552 u78 78) u96 96),(R Z2883 u64 64),(R (R (R Z4920 u15 15) u79 79) u127 127)⟩,⟨(R u68 Z577 68),(R u53 Z1879 53),Z3417,(R (R (R (R Z5021 u15 15) u79 79) u107 107) u109 109)⟩,⟨(R u4 Z982 4),(R Z2159 u46 46),Z3757,(R (R (R Z5834 u109 109) u120 120) u127 127)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2581,(R (R (R Z4118 u15 15) u79 79) u127 127),(R (R Z7331 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u91 Z1373 91),(R (R (R Z2714 u115 115) u120 120) u124 124),Z4374⟩,⟨(R u4 Z346 4),(R (R u32 Z1629 32) u64 64),(R (R Z3074 u59 59) u64 64),(R (R (R Z4947 u15 15) u79 79) u115 115)⟩,⟨(R u14 Z660 14),Z1966,Z3550,(R (R (R Z5049 u15 15) u79 79) u115 115)⟩,⟨(R u53 Z1043 53),(R (R Z2294 u106 106) u124 124),Z3835,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7651 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1476,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4574 u106 106) u120 120)⟩,⟨(R u1 Z389 1),(R Z1762 u106 106),(R (R Z3209 u122 122) u125 125),(R (R Z4991 u15 15) u79 79)⟩,⟨(R (R Z810 u78 78) u96 96),Z2013,Z3633,(R (R Z5171 u109 109) u127 127)⟩,⟨Z1118,Z2412,Z3879,(R (R Z7081 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7731 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u32 (R u14 Z1512 14) 32),(R u117 Z2789 117),(R (R Z4905 u15 15) u79 79)⟩,⟨Z546,(R u4 Z1837 4),Z3357,(R (R (R Z5009 u15 15) u79 79) u124 124)⟩,⟨Z915,(R Z2081 u120 120),Z3712,(R Z5531 u127 127)⟩,⟨Z1165,Z2484,(R (R (R Z4090 u15 15) u79 79) u109 109),(R (R (R Z7169 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R Z7796 u64 64) u128 128),(R Z279 u78 78),(R Z279 u78 78)⟩,(R u32 Z1562 32),(R u57 Z2926 57),(R (R (R Z4927 u15 15) u79 79) u106 106)⟩,⟨(R u68 Z587 68),(R u117 Z1903 117),Z3427,(R (R (R Z5027 u15 15) u79 79) u107 107)⟩,⟨(R u4 Z989 4),Z2198,Z3776,(R Z6744 u46 46)⟩,⟨Z1288,(R (R Z2607 u113 113) u122 122),(R Z4150 u106 106),(R (R Z7352 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14013 ok14013)
