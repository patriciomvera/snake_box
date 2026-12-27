import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31569 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457327) (lf 96763332132912) (lf 286725)) (node (lf 8486322024707362447494) (lf 98967723868206) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8412634141899923931268) (lf 1022438071222370318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 972855590743392270) (lf 1859747) (lf 1859747))) (node (node (lf 13624254603) (lf 3375461) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 136351656640566) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 124805307940896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023323630321834) (lf 6051252713483388846100) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118207768879251) (lf 1026919680013271092) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995749) (lf 125358687682646) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 1044959921273897028) (lf 52232775720983) (lf 52232775720983)) (node (lf 1126034062429536434) (lf 747680007824130070) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 4228128783) (lf 112159246417996) (lf 4228128783) (lf 4228128783)) (node (lf 94905178124558541550665754) (lf 1144034160575987796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 6051252709085342334988) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054572732) (lf 6308888602) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3309881) (lf 101161378644024) (lf 1335443)) (node (lf 12416524453) (lf 9298077843139431333934) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 124804502519828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 747675609777618958) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 117660227125306) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784583) (lf 1130506871703568422) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 7010510426915794632724) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 12483354682) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 126459138850916) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 138003474006108) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 882787996645490710) (lf 16980549813) (lf 16980549813))) (node (node (lf 794657) (lf 119855827861588) (lf 794657) (lf 794657)) (node (lf 68723570860077) (lf 9372081014206750490710) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 792710506539778060) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523817057) (lf 828750297735561248) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 581639) (lf 3539277) (lf 882809986878046270) (lf 581639)) (node (lf 11611234443) (lf 125356405981236) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 124804636852246) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 855762000834707470) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 9371927876426256826426) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 124806918438968) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 8117423157731438084116) (lf 17114718415) (lf 17114718415))) (node (node (lf 6107389979) (lf 1089620) (lf 6107389979) (lf 6107389979)) (node (lf 100617327796375) (lf 1117004865827668044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570696) (lf 666609712409772044) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121032793) (lf 990882084149297178) (lf 8121032793) (lf 8121032793))) (node (node (lf 55528894275619) (lf 1144037459110920199) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148527) (lf 124803965206540) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604059) (lf 891789698342109196) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 972865486348484640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3424599) (lf 990910671452045392) (lf 1646727)) (node (lf 97318390292621) (lf 9150611980239078457396) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 16845094938) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 7305586274501646270484) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 11543085061) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 119860592590926) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 1022438074309378108) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 882787994900316182) (lf 974931) (lf 974931))) (node (node (lf 6241624097) (lf 15435874309) (lf 6241624097) (lf 6241624097)) (node (lf 101717107974313) (lf 8265123242996786741326) (lf 101717107974313) (lf 101717107974313)) (node (lf 1126020867820241098) (lf 6789077436038792790028) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1040507) (lf 990893079265738778) (lf 1040507) (lf 1040507))) (node (node (lf 8412526040113757855876) (lf 117659287601196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044470) (lf 1130485979371716622) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510288977) (lf 675618011176157198) (lf 6510288977) (lf 6510288977)) (node (lf 3473695) (lf 972867685774458916) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 8117414170323392626744) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9150422825756193669166) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 124804502077460) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 6125039686479826386958) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 9298086854736732602422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1022418281489170468) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 7010483405318030360596) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 12214902838) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1130522267014070342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131093) (lf 7010591492808599076886) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228079639) (lf 1144026464464650316) (lf 4228079639) (lf 4228079639)) (node (lf 105016045559987) (lf 1117018059967332436) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820749) (lf 720652911562194956) (lf 6241820749) (lf 6241820749)) (node (lf 8523800687) (lf 1044956066809085978) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1089541) (lf 3473723) (lf 7969849227131725791292) (lf 1089541)) (node (lf 15637881001) (lf 981880382318870574) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 1044959918052671508) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999206) (lf 6936804512115580141582) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 783705509597364358) (lf 3473779) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458745999) (lf 126456320278586) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104501263) (lf 1022425978204897318) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 8117360107336654782484) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780631) (lf 981886979388424199) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 5903597691702104670220) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 990874387702579222) (lf 8121147479) (lf 8121147479))) (node (node (lf 15033704592) (lf 139646903238740) (lf 15033704592) (lf 15033704592)) (node (lf 8389107765) (lf 9150621008329054142554) (lf 8389107765) (lf 8389107765)) (node (lf 6510338139) (lf 828739303558807564) (lf 6510338139) (lf 6510338139)) (node (lf 3162371) (lf 7010609512704666730528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3490127) (lf 972881979425620030) (lf 1630343)) (node (lf 12550758563) (lf 139650057355316) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 137999446966298) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 882783598598979598) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715087) (lf 3383707) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 113263388508236) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 990893079735795768) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709681) (lf 8117459186528457113620) (lf 15906709681) (lf 15906709681))) (node (node (lf 6241394715) (lf 14362402902) (lf 6241394715) (lf 6241394715)) (node (lf 828762948696850582) (lf 8412724216084984234060) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1117015867454455960) (lf 6936642381429482881036) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 113643491687329514818043960) (lf 91265773649946) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274414891845003001860) (lf 1144040758115811430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705583) (lf 1022418279878557708) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604047) (lf 972854491634925580) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 972865486751203360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646725) (lf 3211609) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 9372080995515052818484) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1022420480244023328) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 675621314274443284) (lf 2056429) (lf 2056429))) (node (node (lf 5704458261) (lf 1008900883457245228) (lf 5704458261) (lf 5704458261)) (node (lf 12550824083) (lf 138552290541646) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1022424880303865918) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 990874387567820822) (lf 679987) (lf 679987))) (node (node (lf 6241624077) (lf 16643981317) (lf 6241624077) (lf 6241624077)) (node (lf 136901614297241) (lf 9371954909019137376334) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817037) (lf 7969669056758351577100) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089211) (lf 972880879511109658) (lf 2089211) (lf 2089211))) (node (node (lf 56628003266595) (lf 126455380754476) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 1130491476929937422) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 6936651389728249266190) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 7010591501604692099110) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 855785090578890808) (lf 1597573)) (node (lf 7046766629) (lf 117659421818926) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 1022408384810631188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 7010483402019495477262) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 3457383) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155307) (lf 9150611981338590085174) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097464516) (lf 1130507971080994852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 8117288049742616723476) (lf 1941733) (lf 1941733))) (node (node (lf 1253401) (lf 981884783385329718) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 136354072559706) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 138003205521488) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 7305757412386998288406) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375858203) (lf 981897977390645326) (lf 6375858203) (lf 6375858203)) (node (lf 1126004373065261226) (lf 1144052852273938516) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 139103322218715) (lf 6936714439023520940044) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457101795695841518534718) (lf 738678306127511584) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 565253) (lf 3547567) (lf 882808887366418492) (lf 565253)) (node (lf 3959791659) (lf 9150404814656219037748) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1022420479572934678) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 8117396132835138928654) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837190347636870) (lf 3449251) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959783715651726) (lf 9150512904345811009594) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 1022424879364341808) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 7231952420594004721684) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091763) (lf 139654620758136) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048137830297449857048) (lf 6789041407241773760524) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800631) (lf 792721498568917018) (lf 8523800631) (lf 8523800631))) (node (node (lf 2885984291) (lf 1144031962022789206) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021037) (lf 9372081019704308629600) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 8117414146134136815628) (lf 69825498701903) (lf 69825498701903)) (node (lf 3514795) (lf 855771895499833376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 3260753) (lf 891820484667686980) (lf 598033)) (node (lf 26941055082509) (lf 9371873829932193398836) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 138001326243866) (lf 5167996939) (lf 5167996939)) (node (lf 893003) (lf 990869989656068110) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1044959920468590648) (lf 1728595) (lf 1728595)) (node (lf 15973843120) (lf 8117540251321749930004) (lf 15973843120) (lf 15973843120))) (node (node (lf 4093861901) (lf 14630838362) (lf 4093861901) (lf 4093861901)) (node (lf 66524279136309) (lf 9372062994310682837068) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 7969660049559096819724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 972874282441244698) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125906229436579) (lf 95669054717996) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341879) (lf 1022425976460066828) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 5903624714399380570126) (lf 6510338137) (lf 6510338137)) (node (lf 3293463) (lf 7231871364596804927524) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384601) (lf 3359067) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 1022424878290599968) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056431) (lf 846758097832853524) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 1008901980485435399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 15033172052) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 104460249186366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 6936696430122569564182) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020239884300) (lf 16912523388) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1116994424628740264) (lf 9372062995410194464846) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718605909) (lf 792710503452590092) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566557) (lf 104458973855770) (lf 8389566557) (lf 8389566557))) (node (node (lf 88859811120682653817520134) (lf 8265060173910305767468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 1130506870092955662) (lf 14161600707) (lf 14161600707)) (node (lf 15101264032) (lf 675618015739559950) (lf 15101264032) (lf 15101264032)) (node (lf 3211559) (lf 846767995719483430) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 8560172056890246201400) (lf 1597575)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 127007486173379) (lf 1022421578950361108) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 6125057700878335901710) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 9372080996614564446262) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 1044959919126413348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 7010501419716539875348) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 1144014369970962486) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 126458870415456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 127558583386192) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980582645) (lf 846759199626461206) (lf 16980582645) (lf 16980582645))) (node (node (lf 6375858191) (lf 1135020364855738446) (lf 6375858191) (lf 6375858191)) (node (lf 33539064504365) (lf 9371954913417183887446) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155916) (lf 7231871351402665394188) (lf 123160135155916) (lf 123160135155916)) (node (lf 140204511707326) (lf 8117360113933724549152) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1613957) (lf 3375437) (lf 103360401899580) (lf 1613957)) (node (lf 3959775243) (lf 12080283700) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 1022425977131155478) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 846754800640425998) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 3375485) (lf 3288473615) (lf 3288473615)) (node (lf 26941189365777) (lf 9298122885732774887482) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855776895118) (lf 855785090914435128) (lf 130855776895118) (lf 130855776895118)) (node (lf 1958063) (lf 7231970434992514236436) (lf 1958063) (lf 1958063))) (node (node (lf 14564139161) (lf 13825064965) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 9371873843126332932172) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 7969633027961332547596) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 87966299193370) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 1135026961925505114) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198964) (lf 9372081023002843512934) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 855760901323079692) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 882793493264105504) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1106053) (lf 3424597) (lf 990899676470018116) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 8265105214304626065460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 138003205521434) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 6493929535256949604372) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 138552156323916) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 1022425979681292348) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 792716001010728982) (lf 958563) (lf 958563))) (node (node (lf 4093911061) (lf 15033491552) (lf 4093911061) (lf 4093911061)) (node (lf 11511025036863824265240) (lf 8043744299713359953998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439179) (lf 675616911664529420) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121530463204868280) (lf 855785088431357978) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6641602578041397330052) (lf 102266124582956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 124803965763596) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338081) (lf 7010429358823966933006) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 7231970443788607258660) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 119858981978166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 137999447359520) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859755) (lf 972858889278275604) (lf 1859755) (lf 1859755))) (node (node (lf 5838675991) (lf 12080701492) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025196665124454420) (lf 16912449620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 124807723745348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 720658410059857942) (lf 2056371) (lf 2056371))) (node (node (lf 6375612443) (lf 17046741118) (lf 6375612443) (lf 6375612443)) (node (lf 1531963) (lf 1117010363385823316) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 76971182866444) (lf 8389369947) (lf 8389369947)) (node (lf 139104664395965) (lf 107758448312346) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127005875364007) (lf 9298194935630231552044) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 1022425976594284558) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 828740400520052750) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 8117396151526836600880) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286727) (lf 3506479) (lf 7010609525898806263864) (lf 286727)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 137998239514638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 990869989521309710) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3391845) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 137999447474208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 6493974571253223391252) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 1144013269854748677) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 126458199326806) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 124807857963078) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6936768487716607623190) (lf 2007157) (lf 2007157))) (node (node (lf 6375612431) (lf 1008918475643289676) (lf 6375612431) (lf 6375612431)) (node (lf 94905178124558541550600218) (lf 1035951066443415636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 6936696424625011425292) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 990910671452045338) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8117540271112959230008) (lf 1597587)) (node (lf 15637749925) (lf 8043708253324154880046) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 1022435872601735188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 6936768483318561112078) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 96216999387275) (lf 3359091) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 119859250413626) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806791) (lf 1022421580158320678) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906480301) (lf 747678908312502292) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 918836583665713157) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 136354743648356) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 5460875833932270125068) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 891795195900248086) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805772432) (lf 123154228576340) (lf 10805772432) (lf 10805772432)) (node (lf 8389107771) (lf 9298167939321234718810) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034775) (lf 7010591487311040937996) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389599329) (lf 7969822190140798730272) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1171591) (lf 3408207) (lf 891817186132803646) (lf 1171591)) (node (lf 11745452195) (lf 126455917625396) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 137998776385558) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 7305793436785970806798) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 9150611983537613340730) (lf 11879702697) (lf 11879702697)) (node (lf 44535523155985) (lf 138001057972280) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718383) (lf 855765299369590804) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214813717) (lf 1106004) (lf 2214813717) (lf 2214813717)) (node (lf 105015642742935) (lf 1135019264605585484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 5903624713299868942348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121032761) (lf 90166262005786) (lf 8121032761) (lf 8121032761))) (node (node (lf 29140078370853) (lf 1144039658604183652) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341815) (lf 1022405085738827788) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 990868890010124300) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 990879885126402080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3473751) (lf 118753564754000) (lf 1187973)) (node (lf 103915460059301) (lf 9371972909123995729972) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 127558583386138) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 675621313334919188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 11543814188) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 123159127523406) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1130524465366270012) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 891795194289274902) (lf 974899) (lf 974899))) (node (node (lf 4093812749) (lf 15436128358) (lf 4093812749) (lf 4093812749)) (node (lf 101717107974297) (lf 9298140911126400680014) (lf 101717107974297) (lf 101717107974297)) (node (lf 137453652033738) (lf 6936651388628737638412) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007707) (lf 101161378447386) (lf 1007707) (lf 1007707))) (node (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 124804099424270) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332287299617) (lf 5903633721598635327502) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490079) (lf 990882084283973668) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 846777891324133432) (lf 1138821)) (node (lf 3825541159) (lf 112161863598126) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 137998641610772) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 6493974567954688507918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5167751181) (lf 3359079) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 8486466144289054965814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1022420480512458788) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 7231844334202947633172) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026202252887867526) (lf 12214919222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 123159932829786) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 124807858077766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 828744801116946454) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375563287) (lf 113258758045774) (lf 6375563287) (lf 6375563287)) (node (lf 103916399648939) (lf 1135033558256894036) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 7969714092754625363980) (lf 8389369941) (lf 8389369941)) (node (lf 8523800639) (lf 6936714450018637217824) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 106501) (lf 3506491) (lf 855787289602146364) (lf 106501)) (node (lf 1400875) (lf 9298122879135705120814) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 124804636295190) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 7010591488410552565774) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 927820697673220230) (lf 3506547) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7010555477762724118670) (lf 136351925076026) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 1130512369261789222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 792714904586289172) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 1008908577555300359) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 138553901154406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 6051171644292049518604) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147447) (lf 1044917583902130198) (lf 8121147447) (lf 8121147447))) (node (node (lf 123156108083344) (lf 981902375571374166) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107757) (lf 9372063002007264231514) (lf 8389107757) (lf 8389107757)) (node (lf 53332690001999) (lf 7010609501709550452748) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227907) (lf 7231970441589584003104) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3178833) (lf 8560280146579838173246) (lf 139271)) (node (lf 12550758539) (lf 8043699249423435006004) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 124805575901210) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 891790797853736974) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3408255) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 13690896460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396644407632502292496) (lf 1022438074040942648) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973843176) (lf 891794096388620308) (lf 15973843176) (lf 15973843176))) (node (node (lf 1812111373) (lf 14630469637) (lf 1812111373) (lf 1812111373)) (node (lf 855785096552431766) (lf 9298167931624653324364) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 828759092217905178) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414894044227608580) (lf 1144040758250029158) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 1022420478901846028) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 990868890144440332) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 990879885260718112) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3227993) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 102266795671606) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 1130506871300915232) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941707) (lf 720657306387431444) (lf 1941707) (lf 1941707))) (node (node (lf 5704687637) (lf 1026915281966759980) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 139651802185806) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 124807321092158) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 82469680529430) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020239933460) (lf 16644087928) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 136901614280873) (lf 9298185947122674466894) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057755) (lf 8117243009348296425484) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056411) (lf 990895278289027098) (lf 2056411) (lf 2056411))) (node (node (lf 56628540203047) (lf 136350985551916) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1130494775464869902) (lf 13624713411) (lf 13624713411)) (node (lf 15101296856) (lf 7010438366023221690382) (lf 15101296856) (lf 15101296856)) (node (lf 3309861) (lf 7231952430489609371686) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 7969876246530466807864) (lf 1138823)) (node (lf 3825606697) (lf 119858445107246) (lf 3825606697) (lf 3825606697)) (node (lf 118211393167559) (lf 828743701940862996) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229124) (lf 7231844330904412749838) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 774698310208405636) (lf 3506535) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 9150620988537844842550) (lf 97318524510351) (lf 97318524510351)) (node (lf 990904631520952460) (lf 1022424878559035428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2072813) (lf 720657310548230164) (lf 2072813) (lf 2072813))) (node (node (lf 1677910037) (lf 1008906381149601846) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 138553095848026) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 138003473989712) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 846759198686937110) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228046863) (lf 981897977524863054) (lf 4228046863) (lf 4228046863)) (node (lf 1126003273486450858) (lf 8265123247394833252438) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766861) (lf 7010501415318493364236) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114808558) (lf 6494001599448057430048) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1155205) (lf 3195205) (lf 8560172059089269456956) (lf 1155205)) (node (lf 3020251147) (lf 102266661453876) (lf 3020251147) (lf 3020251147)) (node (lf 5973286981) (lf 1130506870629826582) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 828740403070435342) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 9298086856935755857978) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 846777891659677752) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958119) (lf 8117396136133673811988) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 1144016568389681159) (lf 14563877013) (lf 14563877013)) (node (lf 101717107957927) (lf 139654889193596) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 6936615359831718608908) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 828750296124751898) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 1144031962157006934) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 9298194966416557129828) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338127) (lf 846753702068322316) (lf 6510338127) (lf 6510338127)) (node (lf 3383707) (lf 7969849211738563002400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3293521) (lf 972885277557784644) (lf 598041)) (node (lf 33538124849165) (lf 1026919677798547508) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 138001460477978) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 8560280120191559106574) (lf 892971) (lf 892971))) (node (node (lf 792721505079378060) (lf 3539327) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1022421581634715708) (lf 5839167571) (lf 5839167571)) (node (lf 15973810352) (lf 972858889681436692) (lf 15973810352) (lf 15973810352))) (node (node (lf 6241345549) (lf 15033171973) (lf 6241345549) (lf 6241345549)) (node (lf 66524279136297) (lf 9372081008709192351820) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 8117234002149041668108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905574121688) (lf 990888681219162138) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 1130512367516958732) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 6124985643284297842702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 6936804524210208047140) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646745) (lf 3391835) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 113261912113206) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140421) (lf 1022425977802244128) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958091) (lf 855765297221812244) (lf 1958091) (lf 1958091))) (node (node (lf 98966046916740) (lf 1135002772669693998) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661720085) (lf 15301640276) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 138001460740158) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007219) (lf 7010483406417541988374) (lf 2007219) (lf 2007219))) (node (node (lf 2214813719) (lf 16912449543) (lf 2214813719) (lf 2214813719)) (node (lf 1116994424628740248) (lf 9372081009808703979598) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6241869909) (lf 828739301008424972) (lf 6241869909) (lf 6241869909)) (node (lf 8389501021) (lf 990896377800671258) (lf 8389501021) (lf 8389501021))) (node (node (lf 100617059360931) (lf 9371873825534146887724) (lf 100617059360931) (lf 100617059360931)) (node (lf 8338874188302428700867) (lf 1130507969604599822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 720654007852548110) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227943) (lf 7231979452087373643814) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 891813886658396216) (lf 1204363)) (node (lf 12416524455) (lf 136351119769646) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 1130507970007253012) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 7305649321597894688782) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171471) (lf 3506539) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 112162668904506) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472097415308) (lf 1022413883576811558) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 7231862348601457147924) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 12482723845) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 136354475212896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118761685827734) (lf 138003205570648) (lf 118761685827734) (lf 118761685827734)) (node (lf 16712114405) (lf 8560136009401529499670) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613844508686) (lf 1144027563976278094) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4094124085) (lf 9371972927815693402198) (lf 4094124085) (lf 4094124085)) (node (lf 138553499295962) (lf 747674510265991180) (lf 138553499295962) (lf 138553499295962)) (node (lf 140204511707326) (lf 792721501656055840) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 122887) (lf 3440973) (lf 972880879913992252) (lf 122887)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 1130512368188047382) (lf 7047159881) (lf 7047159881)) (node (lf 16712016103) (lf 7969840194643703595022) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957263) (lf 3391869) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 8265123232001670463546) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130855776862350) (lf 1022424879901212728) (lf 130855776862350) (lf 130855776862350)) (node (lf 17114718439) (lf 7969840197942238478356) (lf 17114718439) (lf 17114718439))) (node (node (lf 483355) (lf 13825515598) (lf 483355) (lf 483355)) (node (lf 101717107859607) (lf 981896874993287244) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043033) (lf 8117206980551277395980) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147481) (lf 972865486348091418) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013854883) (lf 1144034160575987719) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198956) (lf 124807858315334) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376087639) (lf 7969876222341210996748) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 8117450185926272122912) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3473749) (lf 8560280149878373056580) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 8412697181293080428596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 124809334456346) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 6789077440436839301140) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 1089543) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 139651667968076) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1130512370738184252) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 828744798566563862) (lf 958547) (lf 958547))) (node (node (lf 6241394709) (lf 15301640197) (lf 6241394709) (lf 6241394709)) (node (lf 94300641405253634983526424) (lf 8265105228598277226574) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020867820241098) (lf 5903633720499123699724) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136904768684216) (lf 882806686598234138) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 8412490009117514285188) (lf 112161729380396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551833775) (lf 137998105296908) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321753) (lf 7969660050658608447502) (lf 6510321753) (lf 6510321753)) (node (lf 3490077) (lf 846766896207855652) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1812062219) (lf 3539291) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 123157516910646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 1022435873407041568) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 990873288056193044) (lf 2056395) (lf 2056395))) (node (node (lf 5838659603) (lf 927840488210939956) (lf 5838659603) (lf 5838659603)) (node (lf 93091568025198314593222676) (lf 17046683732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1022435875822960708) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 6936714444521079078934) (lf 1859795) (lf 1859795))) (node (node (lf 2214780943) (lf 17046683655) (lf 2214780943) (lf 2214780943)) (node (lf 34638710399027) (lf 1144031961552699476) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555767885) (lf 972854491231764492) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104127525053) (lf 108857959956506) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6715398561535624495238) (lf 9372062976718496792620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926090784102505085681668) (lf 1130512367651176462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 846754799297970190) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 846773493277622320) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548871) (lf 3244337) (lf 7231970454783723536440) (lf 548871)) (node (lf 1384489) (lf 9297978763947629002798) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 1044959917650018318) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 78071634018318) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624270987) (lf 3424613) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 139650191573046) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849541) (lf 1044959918857977888) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 6789122476433113088020) (lf 8389501029) (lf 8389501029))) (node (node (lf 118209782145171) (lf 1144013270325116980) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 136353804124246) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 138001997496390) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 792716004097916950) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375858209) (lf 1008918473160097799) (lf 6375858209) (lf 6375858209)) (node (lf 94905178115550791936065562) (lf 1135030259721961556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402717) (lf 7010483400919983849484) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 118753564753946) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3391803) (lf 972878680890736696) (lf 1597603)) (node (lf 12416589993) (lf 8265069182209072152622) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 1022438071625023508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 792711605111881742) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198713999) (lf 3391859) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 123157785346106) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 1130507971215212582) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 6789194534027151147028) (lf 1957999) (lf 1957999))) (node (node (lf 5973155865) (lf 927843786745823290) (lf 5973155865) (lf 5973155865)) (node (lf 34638307680295) (lf 138553766936676) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 5534662810227242549260) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 82469680971798) (lf 8523817079) (lf 8523817079))) (node (node (lf 123156108083344) (lf 126452897726548) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094074925) (lf 9371954915616207143002) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034767) (lf 7231952416195958210572) (lf 53332690034767) (lf 53332690034767)) (node (lf 1729451534465302624) (lf 8117396142730743578656) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1237127) (lf 3440975) (lf 972881979022901310) (lf 1237127)) (node (lf 12550791339) (lf 136351522422836) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1044959918186889238) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 882783597659455502) (lf 16712016073) (lf 16712016073))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 9298276008120105762874) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632502292552) (lf 972878681226281016) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040714415) (lf 8117450179329202356244) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214813709) (lf 14362001413) (lf 2214813709) (lf 2214813709)) (node (lf 855785096552530086) (lf 8265123241897275113548) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1117015867454570648) (lf 6493920523659648335884) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8120901689) (lf 855775192826560538) (lf 8120901689) (lf 8120901689))) (node (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 1022407284762116108) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376054863) (lf 76972122832908) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 87967239110688) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3490135) (lf 120952588042320) (lf 1253509)) (node (lf 103915460059277) (lf 9371981916323250487348) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 1022407286104293408) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 7969669061156398088212) (lf 1958125) (lf 1958125))) (node (node (lf 945853788350218387) (lf 11543830572) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12282388627) (lf 126457662455886) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 138001326522428) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 82468741005334) (lf 811091) (lf 811091))) (node (node (lf 6241296397) (lf 15435874311) (lf 6241296397) (lf 6241296397)) (node (lf 136901614297269) (lf 9371927887421373104206) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 7010438364923710062604) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 855787287454646298) (lf 1007675) (lf 1007675))) (node (node (lf 56628003282983) (lf 123156845821996) (lf 56628003282983) (lf 56628003282983)) (node (lf 139650796011694) (lf 137998238957582) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510288929) (lf 6493929531958414721038) (lf 6510288929) (lf 6510288929)) (node (lf 3178789) (lf 7231916401692590342182) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 855785089639366712) (lf 1204357)) (node (lf 3288670245) (lf 113261375242286) (lf 3288670245) (lf 3288670245)) (node (lf 56630687883331) (lf 1022405086275698708) (lf 56630687883331) (lf 56630687883331)) (node (lf 134705812644037) (lf 6789122473134578204686) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 9298122883533751631926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1130506871569350692) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 720657309608706068) (lf 8389500973) (lf 8389500973))) (node (node (lf 963870386017198214) (lf 927841587856785462) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134702591025301) (lf 125358956118106) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 138001997611078) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 7010609507207108591638) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228079631) (lf 963883578881130574) (lf 4228079631) (lf 4228079631)) (node (lf 9224227824150620029098) (lf 1144040757645852756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369933) (lf 8117288045344570212364) (lf 8389369933) (lf 8389369933)) (node (lf 8523735135) (lf 7010501426313609642016) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 172037) (lf 3522875) (lf 7969876248729490063420) (lf 172037)) (node (lf 3154485291) (lf 9371981913024715604014) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 137998775828502) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 7305739393590442262542) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 137999850012710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 6936804515414115024916) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 1026922976333217797) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 139653412798566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048106303450790821912) (lf 6124958620587021942796) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800679) (lf 738678302235164698) (lf 8523800679) (lf 8523800679))) (node (node (lf 123156108083344) (lf 1008923973201428566) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 9372081016405773746266) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 7231970430594467725324) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 8117414157129253093408) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3211601) (lf 1044939574134685758) (lf 204807)) (node (lf 1417261) (lf 8412634130898297126964) (lf 1417261) (lf 1417261)) (node (lf 5167996995) (lf 124806918242330) (lf 5167996995) (lf 5167996995)) (node (lf 893027) (lf 78071634460686) (lf 893027) (lf 893027))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 990893081346408504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723297968) (lf 990873288056635412) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 4093861909) (lf 14630821978) (lf 4093861909) (lf 4093861909)) (node (lf 855784546461073558) (lf 9371954907919625748556) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905995) (lf 7231790286609372577804) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905641238713) (lf 846773490995822618) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99517413499043) (lf 1144052852743716988) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228309039) (lf 1022421578413490188) (lf 4228309039) (lf 4228309039)) (node (lf 6510338141) (lf 5534689832924518449166) (lf 6510338141) (lf 6510338141)) (node (lf 3211543) (lf 6936723459416915230756) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3277145) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 9150422830154240180278) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458688581) (lf 1022421579755667488) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941675) (lf 792714901499101204) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 11678031918) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 14362001492) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 972881979761164350) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 6493974572352735019030) (lf 2056437) (lf 2056437))) (node (node (lf 10478164998020239933452) (lf 16643981319) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 136901614280857) (lf 9371972923417646891086) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510321755) (lf 675616916227932172) (lf 6510321755) (lf 6510321755)) (node (lf 2056379) (lf 103360401735706) (lf 2056379) (lf 2056379))) (node (node (lf 88858040197222780681601030) (lf 138550008840236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 1130504671069667342) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 7305586271203111387150) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326245) (lf 7010609516003201613862) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8117450199120411656248) (lf 1204359)) (node (lf 7046897705) (lf 123156980039726) (lf 7046897705) (lf 7046897705)) (node (lf 127007486189767) (lf 1022418280415428628) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229092) (lf 8117288046444081840142) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 3359083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 9298194941127789690934) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062962225558880396) (lf 124805576261668) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 8560009907512451268628) (lf 1941709) (lf 1941709))) (node (node (lf 2214797335) (lf 1035927978913873974) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 139652607492186) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118761685926086) (lf 15234482256) (lf 118761685926086) (lf 118761685926086)) (node (lf 7852564533) (lf 7969840199041750106134) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375530511) (lf 1008919575154917454) (lf 6375530511) (lf 6375530511)) (node (lf 1126004372998078634) (lf 9298140915524447191126) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218701) (lf 8117306059743079727116) (lf 139103322218701) (lf 139103322218701)) (node (lf 140204511707326) (lf 747685505382268960) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1220741) (lf 3260741) (lf 7969885255928744820796) (lf 1220741)) (node (lf 3959808043) (lf 112162266251316) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 1130507970141470742) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 7010609502809062080526) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 1008908577555513402) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776895174) (lf 1022420481854636088) (lf 130855776895174) (lf 130855776895174)) (node (lf 2089199) (lf 828743701605318676) (lf 2089199) (lf 2089199))) (node (node (lf 12416458905) (lf 13690830853) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 927853679062138956) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 7010402336126691033100) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 846764694902669338) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 1008926172224684122) (lf 11476967587) (lf 11476967587)) (node (lf 103916332548268) (lf 9372063007504822370404) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523620447) (lf 7231979437793722482700) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 8117423164328507850784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3342673) (lf 107758448410692) (lf 598057)) (node (lf 90671650296583557193433100) (lf 1116991671688134708) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 124807723647002) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 675621309711040532) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 3244417) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 126457528238156) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 1130507972691607612) (lf 6107603027) (lf 6107603027)) (node (lf 15839592624) (lf 990873288190951444) (lf 15839592624) (lf 15839592624))) (node (node (lf 6241624091) (lf 15033475168) (lf 6241624091) (lf 6241624091)) (node (lf 66524279136281) (lf 981897974504915022) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584816600607743361050) (lf 666609716973174796) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905574121656) (lf 96763331870746) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 125905692598437) (lf 8043591158634331406380) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309487) (lf 124803965648908) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338129) (lf 6789068429939049660430) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 7231952429390097743908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646761) (lf 3440987) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 12214501430) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1130512368859136032) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 882786895388688404) (lf 1958059) (lf 1958059))) (node (node (lf 98966248267908) (lf 12080021509) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025198314593337380) (lf 15435874388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1022425980218163268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419))) (node (node (lf 2214813711) (lf 16912539772) (lf 2214813711) (lf 2214813711)) (node (lf 1116994424628641944) (lf 981902372551442516) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605901) (lf 846753699786342412) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389369917) (lf 104459913379866) (lf 8389369917) (lf 8389369917))) (node (node (lf 127005338427555) (lf 9298122878036193493036) (lf 127005338427555) (lf 127005338427555)) (node (lf 1613893) (lf 1022424877082640398) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 747675606019424270) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 891803991993270310) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3227961) (lf 891813887597920312) (lf 1335435)) (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 1022424877485293588) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 8560027918612425900046) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3154239499) (lf 3539307) (lf 3154239499) (lf 3154239499)) (node (lf 131403519221903) (lf 113262180548666) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1022418281623388198) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 8117306064141126238228) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 12483338298) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 118211594469526) (lf 1044959922616074328) (lf 118211594469526) (lf 118211594469526)) (node (lf 16712114357) (lf 8117423158830949711894) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613844475918) (lf 1144027564110495822) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 68723570860085) (lf 9298194958719975735382) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 6789194529629104635916) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523849849) (lf 7010591498306157215776) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 188423) (lf 3457357) (lf 990895278423507004) (lf 188423)) (node (lf 11611234467) (lf 119858847760436) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 137998776270870) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 846754801579950094) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842846736) (lf 9150566947541339553850) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071970524325265550) (lf 1022425979412856888) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 8117414150532183326740) (lf 16040911055) (lf 16040911055))) (node (node (lf 745499) (lf 13825531982) (lf 745499) (lf 745499)) (node (lf 105015642841255) (lf 1008918473160163404) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930377) (lf 639588119208902668) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147449) (lf 990879885126008858) (lf 8121147449) (lf 8121147449))) (node (node (lf 8338730055520019054755) (lf 1026943869269082208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150149804) (lf 1130481581190922252) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451407) (lf 8117450174931155845132) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 882793494203629600) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3490133) (lf 108857960038470) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 9371927873127721943092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 138003473989658) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 6936651393026784149524) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 139647037456389) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 13825114190) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 138001326407740) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 846759197344481302) (lf 958515) (lf 958515))) (node (node (lf 4093911053) (lf 15301910628) (lf 4093911053) (lf 4093911053)) (node (lf 11511308765289750265880) (lf 9298122896727891165262) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 137453719216338) (lf 6124994649384040972300) (lf 137453719216338) (lf 137453719216338)) (node (lf 2056315) (lf 101160438923290) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 113261241024556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015844192430) (lf 1044959917515800588) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321745) (lf 8117234003248553295886) (lf 6510321745) (lf 6510321745)) (node (lf 3522845) (lf 8117423166527531106340) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 125356540198966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1022438072430329888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 81370168901652) (lf 2056363) (lf 2056363))) (node (node (lf 5838921751) (lf 981883680853491719) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447603) (lf 119861129461846) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 1130522266879852612) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 738672808569372694) (lf 1859763) (lf 1859763))) (node (node (lf 4228128791) (lf 17046757502) (lf 4228128791) (lf 4228128791)) (node (lf 33539064422427) (lf 1008926169741606996) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057749) (lf 990868890009681932) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 118753162035226) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486285992611741450374) (lf 9372080991117006307372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 137998239399950) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 855761998686928910) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 855780692532379696) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548875) (lf 3309873) (lf 7969840217733447778360) (lf 548875)) (node (lf 2751782949) (lf 102266258800686) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 1022399588717477908) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 6051252710184853962766) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 909820592747806859) (lf 3457381) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 34637770711055) (lf 9150512902146787754038) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1022408385884373028) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 6936696429023057936404) (lf 7315693645) (lf 7315693645))) (node (node (lf 819738705199775878) (lf 1144013269854748679) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702859493557) (lf 138552827412566) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 1022435875957178438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 6936804516513626652694) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127759) (lf 1026932871938015239) (lf 1812127759) (lf 1812127759)) (node (lf 94905178124557991190806554) (lf 1144037459110920276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556749) (lf 7231844329804901122060) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089087) (lf 120952588042266) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7231979464182001549372) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 9298086850338686091310) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 124804502634516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 792711606051405838) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113811198697611) (lf 3424627) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 125356808634426) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 1022424878693253158) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 792714903646765076) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 963872580610506759) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 139653278580836) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 639588114645499916) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 972859989193064470) (lf 8121147495) (lf 8121147495))) (node (node (lf 15033704600) (lf 138547525812308) (lf 15033704600) (lf 15033704600)) (node (lf 68723570810925) (lf 9371972930014716657754) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 8117396131735627300876) (lf 69825498701915) (lf 69825498701915)) (node (lf 211114689232992) (lf 828750298675085344) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 1368199) (lf 3457359) (lf 104459913527358) (lf 1368199)) (node (lf 11745452171) (lf 138550545711156) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 124805307432986) (lf 15638143177) (lf 15638143177)) (node (lf 16712016041) (lf 7969876223440722624526) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 9372062984415078187066) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 1022435875017654328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040927409) (lf 7969885233938512265236) (lf 16040927409) (lf 16040927409))) (node (node (lf 4093911067) (lf 14362386518) (lf 4093911067) (lf 4093911067)) (node (lf 855785096552530070) (lf 9298140910026889052236) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1117012018962432152) (lf 6789068428839538032652) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 990883183660941338) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88253503491431971867082756) (lf 1135033558995271782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 1022408384273760268) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 8117540246923703418892) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 8117540257918819696672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3178841) (lf 1044956066809102428) (lf 1384581)) (node (lf 103915728511141) (lf 9372062981116543303732) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1022418281220735008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941731) (lf 8117243013746342936596) (lf 1941731) (lf 1941731))) (node (node (lf 1220629) (lf 918828887084204039) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 136353267253326) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 1044959920737026108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 972859988789903382) (lf 811059) (lf 811059))) (node (node (lf 6241624085) (lf 15436144742) (lf 6241624085) (lf 6241624085)) (node (lf 136901614297257) (lf 9298167932724164952142) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 675616915288408076) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072827) (lf 103359462211610) (lf 2072827) (lf 2072827))) (node (node (lf 56628540153895) (lf 125355869110316) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294659) (lf 1022405085873045518) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 6789077437138304417806) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 6936804525309719674918) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 8117423177522647384120) (lf 1335429)) (node (lf 3825541157) (lf 11677630510) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1022407285298987028) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 6936696425724523053070) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 112711552835723) (lf 3424615) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 9150566945342316298294) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 1022421580024102948) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 7969714097152671875092) (lf 7315497005) (lf 7315497005))) (node (node (lf 963870385950048390) (lf 963870384875814966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702859460773) (lf 126458467762266) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 124809065988176) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 7231970436092025864214) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375563279) (lf 963883579015348302) (lf 6375563279) (lf 6375563279)) (node (lf 1126004373065261234) (lf 1144050653250650196) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890977997) (lf 720652912501719052) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523604031) (lf 8117306070738196004896) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 303109) (lf 3350935) (lf 8117450201319434911804) (lf 303109)) (node (lf 3020251171) (lf 100067638165556) (lf 3020251171) (lf 3020251171)) (node (lf 7047028807) (lf 1022407285433204758) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 828740402130911246) (lf 1908841) (lf 1908841))) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781442908838841073806) (lf 139650460008506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 1022435873809694758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 7010591491709087449108) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780629) (lf 1135009369739460666) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 138555109113976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 6493893502061884063756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 747685501624123418) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1135024762902249558) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 9371972933313251541088) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338135) (lf 7969840193544191967244) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 846764697184600096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598023) (lf 3244369) (lf 891820483728162884) (lf 598023)) (node (lf 24741897609229) (lf 9371864822732938641460) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 124807186710554) (lf 6107537483) (lf 6107537483)) (node (lf 1007725) (lf 972855591146553358) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 119860458373196) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 124806918553656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723297968) (lf 81370169344020) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 6241345557) (lf 14630469639) (lf 6241345557) (lf 6241345557)) (node (lf 1515577) (lf 9298194953222417596492) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 666609716033650700) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641107641) (lf 96762392346650) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125905692565667) (lf 1144052852273938439) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672815) (lf 1022424876948422668) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018385) (lf 666610811921399822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7010510435711887654948) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3342681) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 9297996782744185028662) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1130507970812559392) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 828743699054936084) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 11678048302) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538930286613) (lf 14630469716) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 1022435875420307518) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 6789122477532624715798) (lf 2007267) (lf 2007267))) (node (node (lf 10478164998019837231116) (lf 16912449541) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 833265998702641304) (lf 9298194954321929224270) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 720652908340920332) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 882809985133166618) (lf 2072701) (lf 2072701))) (node (node (lf 88859811084653856798556166) (lf 139649520484396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1022420479036063758) (lf 13624729795) (lf 13624729795)) (node (lf 15101296800) (lf 8117243010447808053262) (lf 15101296800) (lf 15101296800)) (node (lf 3162407) (lf 7231970444888118886438) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 882806688343162936) (lf 1335431)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 1022420479438716948) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 720654012013346830) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 3391851) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 9372062982216054931510) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 1022435873675477028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941677) (lf 6936714443421567451156) (lf 1941677) (lf 1941677))) (node (node (lf 3825410071) (lf 1135007170716205110) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 125359358771296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761685926038) (lf 16845094992) (lf 118761685926038) (lf 118761685926038)) (node (lf 7852433461) (lf 8117414151631694954518) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375858199) (lf 1135020364721520718) (lf 6375858199) (lf 6375858199)) (node (lf 1548349) (lf 9371927891819419615318) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 7010510422517748121612) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114808510) (lf 6936768493214165762080) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1351813) (lf 3227975) (lf 891816086621175868) (lf 1351813)) (node (lf 3959775267) (lf 113261777895476) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 1022424877619511318) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 7305757407988951777294) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731791) (lf 3219847) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 9150548933142830039098) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 1130506872911527992) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958095) (lf 7010609506107596963860) (lf 1958095) (lf 1958095))) (node (node (lf 14563942553) (lf 13691297868) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 9298086866831360507980) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 639588118269378572) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 855771894291628058) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013838499) (lf 1035947770123173978) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 9372081021903331885156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938767) (lf 8117423153333391573004) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 855771896439357472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 972885277960503364) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 1144013269855010868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 16844980250) (lf 13758980291) (lf 13758980291)) (node (lf 1007727) (lf 5903633724897170210836) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 3277185) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 136353133035596) (lf 3959840787) (lf 3959840787)) (node (lf 5704933443) (lf 1022424880169648188) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 720658405899059222) (lf 974965) (lf 974965))) (node (node (lf 2214764557) (lf 15033171975) (lf 2214764557) (lf 2214764557)) (node (lf 66524279119897) (lf 1144027563506171982) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825607806998102042) (lf 8559955859918876213260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905573990584) (lf 846777889042399258) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866551) (lf 1022438071088152588) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 6936642382528994508814) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391773) (lf 7010609514903689986084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140365) (lf 124805307826208) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859787) (lf 81369229377556) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 12080685108) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 16643981396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1130512371275055172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 8117288050842128351254) (lf 2056403) (lf 2056403))) (node (node (lf 4228128795) (lf 17046683653) (lf 4228128795) (lf 4228128795)) (node (lf 1116994424494424216) (lf 1026938369496236116) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6241869901) (lf 855760899175301132) (lf 6241869901) (lf 6241869901)) (node (lf 114852565098911132447113276) (lf 990899676335603738) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875298467) (lf 9371954890327439704108) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734412161093) (lf 1130511268139532302) (lf 46734412161093) (lf 46734412161093)) (node (lf 827491) (lf 792711602964217870) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 91265773994022) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597579) (lf 3277113) (lf 972878680488017976) (lf 1597579)) (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 1022425976996937748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 6936723447322287325198) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5301985295) (lf 3285391) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 12482936890) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 1022420480646676518) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484301) (lf 738671709057744916) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893717) (lf 12482723847) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 139653010145376) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 124809334472796) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 855766398881218582) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 117656804573268) (lf 1318945) (lf 1318945)) (node (lf 4094124077) (lf 9371981935014948159574) (lf 4094124077) (lf 4094124077)) (node (lf 138553297944780) (lf 8117360102938608271372) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523849825) (lf 7231952427191074488352) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 319495) (lf 3490125) (lf 8117450202418946539582) (lf 319495)) (node (lf 12550774955) (lf 123157382692916) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 1022438071759241238) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 855761999895183374) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227708629008) (lf 9298140900131284402234) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535523156041) (lf 1130512370469748792) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 846758100114833428) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 688133) (lf 6107389979) (lf 6107389979)) (node (lf 105015642841239) (lf 1026932871938080844) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930329) (lf 5534689831825006821388) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440164409) (lf 87967238717466) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1351717) (lf 1144037459580928096) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 882782499087351820) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 891800693458386976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3408215) (lf 972886377472131142) (lf 1384583)) (node (lf 103915728511147) (lf 9371954894725486215220) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 15234482202) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 7010438369321756573716) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 810742499852582956) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 117661569302606) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1130522266342981692) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 855766396733440022) (lf 974947) (lf 974947))) (node (node (lf 6241394701) (lf 15301927012) (lf 6241394701) (lf 6241394701)) (node (lf 11511308765289616048152) (lf 9371909873022863589454) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 137453719216330) (lf 6493929530858903093260) (lf 137453719216330) (lf 137453719216330)) (node (lf 1024123) (lf 972878680487821338) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 11543412780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298414) (lf 1022398488803180558) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510321697) (lf 666610816484802574) (lf 6510321697) (lf 6510321697)) (node (lf 3408159) (lf 855774095462613028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1130524463487221792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 1044916484389945364) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 1008905281503756340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 123159664394326) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 124807723860036) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 6936723451720333836310) (lf 1728691) (lf 1728691))) (node (node (lf 6375612439) (lf 927853682350473292) (lf 6375612439) (lf 6375612439)) (node (lf 94905178124558541550665770) (lf 1135026961187029076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 76972122390540) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703804) (lf 120952453726234) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322021408760414342) (lf 6715425586424339398702) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 1130522263255973902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 78070694494222) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 891809489551409200) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p31569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c48d286f5044a191c3664a7d8ce2257e32286ca8deb444c37a91ab164a1db48d091ad0ed225744af8a7d01a217c28d0d1a105922a9c1d089e6a34b469437a86ed0eae2c948d6c76b0ed22c9c5868a7d0a6a2c042dc8ce4a35719c436851a5a34a1db455351a587462c92889d1a50c7a444a8d2c6ed0ea604e43aa51138ed22c94889813502724692889c6ed0eae14fc3b48a7d964e1e7c58b46f58dda29f43aa863b0c8a191c3ab86f5164a0e5c3b5875d0ce21db48d5879f162e25745868aa7164214d429f86a70e5a2c04579895f0b721c3c2b886d1058a0b2450b918f07921ddc8898790a3571da45934a7d8dea2c943b4918d0ea229f40cf91a5a34a2c9a8d4c1eb234546963cf85f1162d29f68d491a5231a191411486f50ce21db41db86d106ca1da43b6895d14fa257c06882c507be31ba8d4d1a5231a191411486f50ce21b4416491a0a34b1db48d251a38ed21db41ef91a2a34f1f9c3db51a586da0ee253ec7690eda2a9c59383c514f9468e1008ca4a34325744afc95f00ed467e29887bb80ae1eec4365199a3321ee28cec4cf233721ac8ccc8ad109d465e1648076a31b19c436550e18cfa19c4870807700860ad23f4c8ad0fd11bd637a86710eda1bb431e918d0d9a185413383b6a32b13542b3854ea327233c8c09174a32304e403b48798e5e16e426d855110f221fc41588d10706196c3c8518f964a1a344f3518d8dea1c7431e8755060618528c5c23107420e0a8c4c3830aae461e416883110f51e563b486bb0f290cbe39b832e90c322c4430518590fe212285fc765027e15dc85f5183906220b28c0c8a11121446e3b283c5223545fe20e8626a2fb428c45c51738eda45ca8bdc1f9055d45e606580aaa2ef19dc37d8560865f03f41975175881e186a8b9c38d0de61dfa8b8c6930efd427e2c1868f0116427a8b7c14902b639ca8b6c08b07f212028b5c455092141b62228076a0d71db4835839320da45a617382e92259459e3dd8056a0d71db433f8249049641aa40ec8ad1039208643e8820a2cb136c28451638c4619223d9c7b30fed458634a86caa2bf1ae4368515d9132198a8adc6b50f25456634b845f228922ee2078e4a8f5b1eb445d51578d2e125a8aac2450d01450e8a18860a2a71db41ec86c30f3545464648870a29f1db41258392a29b10740d4514b8d6e1b2a3ccc6b50f31151635b90e68a8315040398544a293089c16551478d2e0ef28a2c6b70d01450e45888cca283118422e8026a27f107425a513d8bf2187a89dc5fd0d7a1074316513988aa449a89bc3db0f2944d610e82170c2944ce2fe860103f944c63d988950cc51ec63d88878a25f22f4439512d88ca118c01350a1a14221ca895c3b10d4209da894c8c1107b228441e50918b2a4242893c6a321cd449626a856f0a9d448e2fd871f0d321852889d113118d223e458888ea24308d4144437386e6198a88fc8911142218a88ec66310ee228444c511b85a60dfa88cc23505a60e1a88bc13906ed44564389113919222e2888c8a11001443e05880af003601ac084510d808e07ec35f90c6a2170d7402b881f0f77227c3dd510985ca1c040718346a20f0fa42105105806e085c0d981dc86370ce41b7431186221bcc18d510381a206b2880c04704320a540fd4093806609ac04940df89ba157206ec0df01ba1c0287fc2db071943f602e82c103f943ee35c809901261a5404082470d0143e616c8346a1ef00d438e80f4a1eb1bfc28a50f38bc21332878c035026201da86bc6230882435a877c5fd0c4a1a02876c1b303b543ae02483ef08aa107a874cc73085631da873c76d047e1a02872c6bd21c7115434050d7808e435a870c047043601da86fc3dd0d860f8286ec21306b1436e11d86a321b3116434050d783fe009421150d5826a068a869c049088201da868c37506de1c7418c50cfa19602543518276a19b03340d150cb8066024a3f3c8b70fcd431602390c4a18f085c86350c9826a06aa863c047036607fa862c1ff001e01da3efc825117a1f7a861c75f104620ac3d987b1117221e42a885530db619443bb50c1878e027c0cd50bf870a1ba42aa50bd838a0e943d750bb8ece1a6438f877ea1731d8439883d10f2142de85a877711721ecc41188a306fe197c37550b58c9a194c375837f2167229c4588826a163036c079455b8ed6156a857c7610796423c84287908f5f16241fc8713011617dc30588850f5e1fe441d90ada102198424050ab80d6150a854c83f0cc61ec444d50a789a6148428350a589ba1dac83d856308c61082851c8c9104542863d688caa13f1304225847ea0d341a42b150818d1e420283ec5f70e2a1a2483e509d85b60c6284dc5f70af61a1c1fc84f905e2182a84cc87109aa0fe43d9885709e1425e2fd8612a12b06fc15b8256a1271d9c34f84590f0a1bc42b050918d3e1e0a847c761079604ec1cf8231070542362218752a11705041c350898ed613742adc45f0ab5421e3b5907aa10b232c841c8bd10494206045825aa0ff0b441bf507d838a182a83dc45f112f13742b14373917a225a1b8c37300e20dc283cc2d3070941de3b184d50ae2153a83ac3e9087a1c6c20150738ec605041c150719192231a837c7b111a141b62b086ff072541ae2b0906989c6139401341a98bfa1afc0fc862c834f069c03581a8895716ac225840f0955) (ReplayFast.packedGroup 6 0x221445888be893f12743768a7d231a191c33886d10dea23bc275886b0c76127c210801f094631e48bc891198ae05d45fe4867852a07f2251ca7d093a463431d86f511de13ac24f8421003e19c4368917914fa463432388ef0ce21b4437a84eb093e127431d842510ce128a487c3e307c20b141b4807690cf219c253817917c9219e601817518c1128e43384a290d74684472875690cf1bdc37684a710d61d5c28b88e50256219a435d1a10a76219e8d68be889471bb425187572342320a251c8e51905127e37a918d11de13ac33886d10d0a18ec32385f714fa1bb4487849f0eae239443584a10946320a3e5c8670a9b22d43e544a38dda1d5c43584a1094a23943b687390186244416480cf0196128c207854d07762fc2488c6ed0eae01dc09583690ed21db41f08c4302fa33ca435c8e50ed21db463c893d00ee04ac1b48c3d02fa05fc1f08cf28947180c21584a517fe2fa45de85e1024614bc43588ad109e133c2348475080e2fda24fc63b0c8e1dac3ae876d2342244429a853b00ee032c1628949094a128c24f84a117d2179c5528af1142a2c2c83b8235223925263b58c791922166c6894911893a24444a48b591a2d252629f8077127b032c5fe84a91a2d24468d084a11222320a489c53f00ed24462f3891115fe103c58c49118942129429f80770196300a487c49d0dea463447784eb0ce21b4431d86470c5e17dc53e876b0ed2341448791a118ea179c4888b3d0a7e01dc0658bfb094e3432488c53516322c7c5858af10d521cb42de845320ee186c8c08876921f341437a918d11de13ac33886d10c8e180c53e86f70dda1ce43ab8d090bc210dc4728c750186048c48784fb0a3214bc095886b00ee22b4067884f17a6133c23a8469080e33da487ca7d231a191c33886d10dea23bc27586ed0eae239424e85f11679239609a91948a9b2aa41ce83a1148627a41b6919689d719c4368870d0d0a18ec31785f70eba1bdc33d80450086012425b854d072e23943a88519127a259c3548949081e3414684873322ea222c46488811172181c3bb83f50aca11cc275849113010c9e354873522ea223419388a5917a229437548e58cf6010c3388049096e011c022876b0ed21be43768757069223944878c3d17c230ec252893c921f19ec0218671009212dc49e890f008e010c4888323195a12945f54911998612945f6490f8092011c65f83231955239628f89191222245448686a70b7a244c29a890f09b6103c497454d8cf6010c3388049096e011c022863b0df215341a488e519ba32dc5f88ca119b630cc1918ca5894a2432472c0450df2011c1a48cdf0742259c47282c11949337e3b689208a9b1c34342863b0bee1db43a88cdf1242011c1d089670a9a0b044724cdf8dee011402485190cf6010c33884b719ba337c5f88cdb18661294281898ea347468c4ec839d13a5468e1d083a714651f1e45b87c6967b2d64686456b8ad62cf2489c9130f3e24625a2cb7d0b0e2d1259ec5750ae22cf25acc76916b216de2db85a30b4a169c5af45b7a3462da42db8b98a34716e42de8b5a96b31dac3b48b59174a2e4e5b085c317252d663b587690b5a16ae5cb85ab16c916b62d685b116b1464e3b5876921c32c7c58585b915fd32462ef8b0b0ae22bc2477c67111de1b425a5cc9121c22d2c2b78b84a1c3159c2b48b4299232e8c5a3857b16fd3236096810698370af41ae881d903a201240ac8b110292d9e38a88a79162229c37549a7915a21aa48bc8b50f8523be8c6863b0c8e18bc37a8a7d0eda1bb448b8757134e23bc02e806b06da04d4098812b06d2306c5b382c123462cac50e81eb15052d9e3b68c1b0c060b2c0f08b671655306e55683c515052d9e3b683b718360a642fb875d0dee19ec338851709722d9c5834c1b9922306c66a82f3148d2d9e39686a716ce1e4446788a1112245d45744b678b5a170c2f88b6691df191c31d86ed0eae269c31785f70ed61d7437b867b0ce223bc16290e100ee434c1df8299008a271c28c84b70d4e1cb48d29193135d23be323863b0dda1d5c4d3876d11de0d94556897523562cac54183c9235123be47786030eda0b240f08aad0eda0edc4f68a470732071464649a78ed22cca497c7330a0e447c30d49178ed22ccc8c687510c76191c31786f50bee29f43b5867b0ce2245c29f8535234a2c1c8d8872f0eba19ec338876d0086011c024892f138e269c25b86a723271e448c98998a36319c433d876b234a2c1c03b80cb2361213642687c1916e1f028d8c67b0ce212e457484251656103c68651a5a34a16e42de89af16ba01dc8d7c0cb097146964dc8b9500ee170c06584b916c5245e8c6864714fa1dac33d8671122e2e8c4dc91a50b6216b45b18b95097214ec8d6c0cb00ed245e58e918d0c761db42d386710cf61be43ae8751122e46928d5c077058a28728d2ca7d231a191c8d08d170bce320a8d0c137232b034403b49a78df20efc1e283451505245e2d380450086011c024892f138e0d2425b86a70e5a245c4cc83c508a61e4446588bd10e646544d348ef92ea01da2a6c76912fa1cb4353876b12a21db4490875d11de0f2411a8ca506ca23e41ce82d106fe20a4413882d114222c44188899114e234c33186eb0a9a1e42652c76912fa1db449088ef07920f7c48581eb19491bd633886f5222718f436546f594fa)) (q (ReplayFast.packedGroup 6 0x181430e888d112222f44508825102e446c1958397069e0c42146c8db0ebe00e4275806300b2003c033895d11da23dc2fb86850e1a1abc4a488ef03f624241cb83ad197e1cc41e782cb11c6258c1168cb703d61ddc46088b9114223244008891118e0a3430f861d0f2212a4317893b0d6e1b32477c035006e1c7484e402980b2003c033802903f632fc66a88ee89771adc25d4cd580ca0bac033836f00b2003c0fd8035006e23b44848963079e07ac66a8fe91d420bc47e74cd58f0e0f92661c23520fd32fe31d86f4987b0dfc5f5c823119222e465b877680532ff401448ef80f6236e8ad89789133097c340488b8c763282014c03909d600a44ae47f98eba078c15b8288805325c4175806300ce01ec01482cb0eba00441db8035006600dc47183a7038a3e2c6c881571d2d0046031806705961a142fb871105d60b84236897911c60e9c0e288ed12c61abc116872d00220efc5f586750d9a18bc3048881110a2324458888b0ff21874140825680231a143af8010910f1adc368401192c61cb447686af00ce016400781fd0bee018c00580a9002218bc30488811192231c23887908023258c02c8011006e01a436686b71276108404f88ee8ebb18ec35986cc88db0f5c3cc402992e201ec236888700521d7447683c912391d7634285f70e221d7c019803911da2474357839d046a0b441bf88231052232445088811172226461e860a805301ec5fd807b12e211b444386850bee0c74388875f00c600a400580590e720efc46d88ed123a0e7411a82d101520dfc3ae882311922204404860b0c120bd417c8435023a08548854887806600dc11f827d0f4e2fec47683d3110d2fee3cc8978910f00d4019803717f51e9e1cb86850bee1c443af83bf07ae25e43cf88ed12aa1abc65b8777118222fc45c88a111622324443880b118e182423887910dc61cbc17a8947069e14d4317875a88e317042e485c7129a24ec83d894688db25c434285f70e221d7c019803900f61e9c3cc897911da1abc65f891d073a08d416883c906fe208c41488c9114222e444c87770cc615942248499126e11c42368db4997f0b8411f83949923136c2dc8550908f228442347a78f4e18ec4b187a70c5e0efc4b886850bee1c443af8033007223b43558bd3123a0e7411a82d119220dfa5e9c8ed0d5618bc1df86850bee1d7c03180330016016401b823f07ae09e413e897901521b1c1cb872d196e1ddc46088b91142232444888c717a61e4420485c9097624ea65bc033007215942c6849b126d32b66558d8302963cd2655c14302ae35d2650c6b30d951e9e5e687a69923208c41488c91142220445c88990c0e30f63bb86630aca11b42248499126d1e9e61e80350f4e3a540a28e7e98eb14343804bcd8c0a2f3461ec0eb12812f3601a80390f4e3a2c0a28e7488df00d40198c19179a055c636446b8d0e1c542fb8765046a0b441bf88231052232445088811132181c331846f08d62f524a4c71d129130ee3b2823507820dfa605c5e922052ffe17090d506892ff6032806303452fee74c8f8d02ae364a5fbc2f517e3221c450880c97db0b841ea8beb877a0e325f0c033006e0b0411d8278977b095c44288b10ff12d6633a86d094fb42cc3754949806a00dc16c89488ffb23243fe494986ca0c5a488c1c51915243e1498299072923be70c8e1d0c32386a44ac2c1077921c6031806705951d763ae8033006e34ac05e8e068ebb00cc01b875c8f4f00d401980391aae18146a6475d816e02d46c046f58d6618a2275c5fb0e3618f4309449f8f3e25521bec8a1110d01ee03d80330072463431d862f0dea19ec24a89710e1a1a142fb876b0ed21d743b6894d12f224744b189370d4e113c2ba894107f213543038881110a23244588871112a22fc2aa866306fa1dda03dc911093e463432386f511de13ac30186ed14fa19c4368886b0ed21db45ac807b019601dc46b8c6f0f4e2abc58f83c30a7e2a141b4875691af1da43b6829907c51e9e3b686ed0f4e14fc3ab83690f870f2c1e88a6a8f4f0f2c552407b94fa19c436886ed10d62d6463c87690eda1ce45f480bb12921d5c5de890f1096214463788b5113e1f0c46b87a717c201ec6244be180760f4c050494996b21da433d86710eda252403b82c507c631bc25c8c830f1e2baa5accc79167b175464149118dea463447784eb0ce21b443238a7d167a2d645f58be112212fae2ec8d1697c3032c03b853b0a7e464c68b4b5994fa1bd42fb918d11de19c436884eb093e2cf428f863b0c8e18bc3b587690cf6179c5ac80cb00ee14ec29f919315fe2b8c58f8b0b1632136c353892f081212d25e9c6a70c352d662f38a7d0dea463447786710da213ac24f8b3d0c8e252403b80cf16b1252633d86710a7e25225acca7d0dea463447786710da213ac24f8b3d0ea21bb4323886b0c061dac33d876d00d60b241dd89490a6a2d640118403092a167c2f74b598df21db4376810901de0c548d18c3302f62fc259ec49f0dda29f48c686470ce21b4437a88ef09d621ac33d875716b22cf406585f112912d662f385e51a212cf603b836d025643c43b68b3d07722d640ac814718152ef626684cb086e10ac21884691a1233f41f4840096b330cc0be8cd4967b1da43b6890e8f7322b43dc8056930313344b3d19900ad252625c8ae2927b015c8d381c68947) (ReplayFast.packedGroup 6 0x1ea645a87a88fdf22d43f746eb91561baa44dc8a90dd51efe45186ea8cc7227433147bd9136198a02bc7bf00ad1ede3de80568f6b1edc02b47ab8f6a015a004c7ab001142f61fc86870e261204044827d037e182a416c82d1062234c3c848738b820f2c0a083810dd21d841c186610dc6196c3c888cb117a21cc2ab437f8eca0dfa1c3c765070d0e063b28380870b1d941c247778ebe1dda3c8c7610f21154e3b185528aaf1d8c2ab454f8ec6153a2a8c7630aa115563b185548c1317dc304460b8bee182a859c68f21790fbe02483ee9b23010c6c84cdd8d2e33721f9c5ff07e532360228c8ca163010c8bc46f58bfa1bd284ec695110d00a634a802880f71d9c03d50938ece45c2848c76922b5423610b910c8127033c049507f8bf644d283dc049220d41d611f912aa0df1d9c84848978ed6225a06fc76b01bd419e3b690fe9fe7085c8764fe9843a435a0fdc04703f507f602381fc83ff011c0ff4203808e080a211c0490845109e024842688430124210441f8092107a212c04908491e5e3b487968f271da43c9479b8ed21e6a100c0470401076e01b81da8abf1dac2af455d8ed615721cac76d0729158e3b585628ac31dac2b04fe38b26424a3c0c7670f01025e0198096812b00cc04a41bd8c0206f2079c03501e503be01a80ee815b010c05640b1808602c2316c5fd0c593f3e01a90b082130114084410b808a042a087c045021d0436022810c815f010c05740a9808602a2055c04301550266019809881e300d40784107808a041a07ac03501e918562fd86148c5717f431546298bfa18a2313c5fd0c4d076601b81d883c300dc0f041dd806e07720efc03703bd100601c840087ff00e41ff440580721012201c0390805101e01c8406871b1db41c6438f8eda0e3a1c8c76d07210e4e3b683928c2f17ec30b47858ece1e123c1c7670f051dfe3b3877e8efb1d9c3be4d138ebe344a275c69109d52f8634b8be09f9b1dac8bb4f8d808e44ca7c5c03920e91ea63d480089d33031473f4e95818a442a73fc42b1301387605480831c3702143404e19884617fc1f887009c0f19e412582490e0236d626f84e1004d119e011801b08cd2126353861c895b1d8435684ad0f2241bc42443ef87de10826c9c6ef0ea5364604280aa9b0309141ea82b0997f17f40fc8cbe96bb17242e38b5c9aaf1c6c31e87529a9b1a240e282569a5716d42e08ba29a271d8c3b08bac9a131adc2fe863b22fd2d1e5a38d058092146a67ec6ab0e5a1e4267bc6010cf2077413c4cdf889613042564cdd8592221a5f6c36917d9336e8338fe30c0a4162309c71b211a184a66ac517196f1bc43ab4b478a36145c1f88420968704dc0d643f3887e110c1f949138a7a244a40bc817168615cc5a34c9b8286055c6be4c3d825a04ac3ab4c058a7614625ffc6b717fb115425c4bfb8a76146a5f6c36700ed2fae595840f160d2f4e32383670ea92f367c88e9305e23e9a46dcecf1bbe129476548c79c82411c2529042912316241fc8800904b38146ef814b1a79208e79e8ef7030e385240bc5890aee2dfa400cec51eee052c6de47fb83422c723d9c6b712bd1e662fc86ab0e6a07ac30e461f823a442a238c7b310450ede378850f0ead01662fe8cbe802325c43af803909d601ec0088be100b2257447b88e30d0a1c344a48909076e247411883a108e21e644bc8beb223511c61698be111c60e84118803909d6257438686850ebe0efc61e43b79292242401c84eb12ba1c34342875f11de0e5c65b87771172232446383b7048a0b6c1ca43b7a2a625e423890b90d4e258c2fe861e80b300445f086b912e21d7c01c84eb006a00cc01b82eb0e2225744718685074e071402c83b7123a3a5c6c882d104621fec464882302960e123fdc5f711021fdc30482570c5e0adc3664059802201648a9897880b30bac0088be112e2238c1d3803909d625740e28059077a00dc7eb878f1fb5016603282eb00ce01ec008803909d625745f088e3038a1fec1b7890900c6003402c803700d2041c40085fd191230bc8628323190d2006008807b12e20bac01c84eb12ba2f8447181c50ff600340328059020e019c1b78909074e018c01b80690c3e43141de8fd31df60c8c7e647fb848a2f845f647a791421fea30fc6b90c7618a414a875c805300cc01c849a802325c43af803909d600d401b80290dde17f437e80110f4e2574476891d12c6187c47b86850e1a252418c831712120e5c1a783c105a607ac39a87770656205445f47a7802200a44b8803909d601ec388875f12ba23b448e8685073a187c3bb88b91192208c66183bf07922fea30fc677006600e42b28499126e161c4a0446f88a641da008c05900ce00a489985fd00c600cc01b88ed12c6004447b894911de0eb448482cb11c607ac64d8bc704a2321a008c0290bfa258c476805900ce44cc0328035006e0bac008890906de07ac64e8c1105e2321a008c05900ce00a4899806300f600445ff846d12f223b41e9846e80232ff4005806300b202a41758971007213ac4ae870d005217f44b180670cf21bbc0328033006e01ec0088bd304fa1d543d3831b179a3114642817b18090a360a58c46805325c401c84eb006a0164007803700ce01ec01488db0f0e0a344ae88ed123a23dc2fb86af046a0f244a481fb12120f7c65f873105a6258c0f58ff31f9e))) (q (q (ReplayFast.packedGroup 6 0x4ac61f480fb0c6e100a957c79d0f422c72956c7a316654aae5738ae30f422baa954c079014118363068402a54f01f406380aaa54b1bf41a452a388be158a950c21f03b941b601c906ca53f18442034e9b89ba145a52ac7130e2a1c1c52a44cb805a00c40178e9a898b131402884caa53b032c14c88d71c391fae3f587b6a53736d428b428b846a0a2a07dc43d01f54a660d781c6a52f09a40ed529587360e944ec52938532032c16550c1807200cc24a47df878e08d486087df07054a3611f928d24c94a46079823f2515496e3b6925aa51f04cc07a528d8de60e4a937c2e124dd4a2e1748392a513148407584d309e94a1e0668098a50b04a40865283819202ba940c6bd03ee18b293fc6bd0d0149f61e986af0f2149ee0c38e10a4f31c841d782db0efe19b41c9527781d60bda93ac2e1068d49ce1d5918d8e1e4632938c687247149be1ea8245072949b622784808f9714bc06b87cb01fd49ae07584f68a5b1f2c2965269a2a21f52933c5f72149499635083b10efd498e0fc834ca4c30304267884d909a02328c5c3652315497e11a9072a4bb1a843bf525b85c21c028ebc51f23ad492e38e924aa4b30fd430b52578d7a10743135255838a1c543045253859e229a8c5c2d92315483e390877ea41b4834907877e916b1b0c45a52518e321d5a927c2e303f9493611a88bca4970d943ab52498ca61dda923c23b0561491611d8680a48705041c252418a96166a91fc1c505e948f609e923b89aa154291cc3f90c1548de0eb8318a46b0b6c7039066a467114c35884aea32b450434050c38e464652429c3a3027e430a403c80710a548c67038392a45f115484d522d8cba153a910c7110d1a48828dfc711237d48ae35690b88a1303f42918508a45303f4207850aa44f049c083522583ae1852911c73110ea1ec445388d10caa42e2910c3a70eed1cd62fc8735114d429635890a4a43f092c1c8521d813e1ac4145521b80ea01c42a45219813e1ac466f521781fa1cdc8b2521585a60e02861d0c30701484e096810ca423086c100520f8cca1e6a906c6f30f3619d41c6520b826e152403781aa903b04d41ba42bf903a0afa904c13b0701481e16d831484e709cc34052058252041a8dec4d32379480e0eb869d0c2d48060358548a3ff08c41c151fd8d8a1a028fdc4d309e147e611f838ca3ef0b6c38051f5872609141f251f392ce13228f8c083016147be11f9066a3db01fc86551eb826a01da892c459224947a62bb8552a3cf163c2f751e58fb605b28f1c70123c30fb41ff51df8d761e4a8eec717114d450e8a18508906320c442751db87f21a1c43b91d986fa181a8ebc62f0ea547562048626a3a71ec42a851d1836e07628e7c77710ba230a8e6c3e9083d472e41e885aa39304ec899486590ca1baa8e3c59522f147168c38872a387041c00d80b08827137420985330a29470623a8dc8a37f0ea43bb51bd8a46141a8ddc6990e3e1df2320ce1d096d184e320861287fb1a6c1fe9096a2ff1a648bf51a387f2468a8dcc719221a111c3ab51b78256041a8dac02308414616112836e9127114c26d888d112644bc8c288650aae12bc0c3850aa0ef44bc83b51b390c221d28d8c13101e146b6122838ca3570f2c4168872a353037407851a78f6e201c15e51a58c62433e34390cea34715bc87e8882a33316542f7519583ae0c4a8c9c8cb225e220a88ad1150eed46363468776a3171c7418a518981fe15362a687aaa2ff1c7c84b51798d3e1df28bbc66b0ef945d62f4875aa2e3115425a515d8d861e4a8adc60709e22174444513f8b321df289bc69f0b261df2255c4c1095544ce11a9132a26b117c2c88560a2670e8c3bb917d070544ae227854ea24b163c2b051198ce61e4a887c21f03c1443638c8754a20f135487fc4530a9d43f627890fb90b221d2879c7b7100e0afa876c51b0a2a138408350d789ba1582867c3f90c0d43163428776a17f08d41c350b78d821e4a422c84510c2141a85ac0cb015d4296116887c81f70fa421140f981f203ec3d487aa9107113c44143278bf20c9a84dc6bd227d3a660208e989cff010473f508b8eca462283cc75f216d41a638a909a9c3b010c70e4cf78bf633da497c5f9125d33f622790be90f31d9443c4cc380e243f2655c03321f5326e3b59068992300cc867464f8c9e42d2309c5fb0c25243e399917491cb10dc87948c9809242923d7c68f0f5d22f63b2908a89571aa425548498bf2212245bc76119f911b63b4846c916b1da489b48b182b6326a456c76d121d22ae0ac8caa91531d946614867808e219a451c22511c922863b08c90913f1d948c5431b82560c6a44ec045221d22161e0911891071d8c89243838eca0e0a303c5f70c0d186e2fc861a839300bc0e441c7805e071a1fdc03107f50236015808c81ff00f407f40ed805a03b2050c03b014107be01f81ee83e300fc0f841ed807e07b20e5c02f039521fe3b2907888230104208461d8bf218723ebc8bd0fad214645e88828f7f23243df48119192204241ac89f106920de44f8850801322b400447f3915a1fca418c8ad106d1f7641887dc90cb21fc432485d90fe217241fc87f107d1f8e43f87e28fb721fc3ed487d91424572405c8b110152166458885890df22c4442482f905e21ba42ac82f10a9201e43e88068feb21f43fa47eb90fa1faa419c8b71065) (ReplayFast.packedGroup 6 0x2c42265cc7b076611ac33785fb0bfa1a849b184cb0c92089c36844cb8dde1d5c9bb928f099617fc2fe85350846172c33786d104d62f146068bbf1842303c60f8c27024202f410784a11cfd2f165ea8c6502ae2f125eac11d0cde19dc25a820f05e231cc5e88bd517b2128451b4c7382ae31dc6398c71190243a423a80c1008212848f94c7b888e23e62f8846b876617ec2fe86a111f21ce468e846b222e4d0c9a88c67190a4da432484470e8a31ea9b4c3b300e203d423586a1076623e468e911726864d446429377268e28fa9aec42b0f694d4639c85fb0bfa18049a8933d035a01cc038812f03ba19249aa8a3ea687347447c85fb0bfa2c643188b16a22f11ac35083b3268623e439c935d222e32129aec5fb0bfa08a4324807306ed445e39c866f0e824d7488b8c7aa6bf17ec3009348a6b7428c404446b88d6347447c866f0bf617f43508b17163218c49ad8bdd04d61b329adc14518c511ae68e88f90e720ec41d983970cde19dc2fd85fd0d4218bc9ad8649088a1b4413582c1092a11ac3cd83bf162e28fc58c8aa515a24d7c50a5365998232ec23a8bc888d717ec2fe8b17147e2c645528b1f15a2285435383c908d54d6e35082272689313600d80949897313462582f118114d5e2b68aee99a333443a08743198d347647c8739076619bc2fd85fd0d424d5c9a8933d035a01cc03886490d95334666887451a394d5e47c87390d42343c9a9c66f0bf617f436586d1058e33de223864891f30ecc3508cf726b64da49a9936d11f2111c68748f987661a849ad935726d24d4c67b83b10bf64d8c47c8033006a25749b88593126e25041fc9364a6c30e1464ac6610aa923e61d986ef26b61a8467b936926a64db49b08757251e4ddc47c936b147232549a353778bf6180411181dc992b055c33785fb0c02191c36881dd04d632541788bc891f30ecc377935b0d4233dc9b4935326da4d843ab928f11f24dae9b58c0c998743ec27a48f98dde4d5c9ad86a1076633dc9b4935326da4d843ab851f0c5e15942fd80eb14821c4c47c8c3d0a7628ec2698cc3146a456e34383f922b5330e1d985fd14861ccc1d88a330eca1bf42fa86010dde44dc51e813f0b46154443a8861114e141c169840f145e28dc1a48cc3213923e607588f926eb191c03b5365a6ca31c29b0c7511a1f343c9b0536d8d424db29b9c0eb07f230729b8c91d129a04fc6238c0902ae2f029b7c13f18c54db633786caa6d7179c61053698cde1a849b3c2c90da14d962f38cf8992b179c64a53638bf617fc201536198ee178463d5353a6a24d4a687c5e50bce343a9afc6ab08d54d6e9ad8cf6a6bb0b1c11486cca6b74cdc59881a7034216d46405359a696286a9abc6ef0d421df29aacc9918520bc4668535180c601940d6534f826203d299dc8cb21060e0267bcb1b19ee4cea9a6c15b02be2efa9a1d343026a018c0d64cf799ee09ac35093458cde1b4267bc6a10cde257c1d986a119ee25649a24cf792aa01b41648cf6a68b4d449a2934d12aa19e437e85fd0c021a849ab934f26b207f49aa5359a21a4d349a286fd043a4d561a29354a69f04e403b8225269d4d5e4aa85fd0c021bbc6c9875704522fb40fe93558bfa2c6450a8a7b079207ac65153538dde4d0c5a18756a6a34d341d986a1058219bc33c85fb04f24414156534f844209e25adc5c70b922d6a9a6c6a10f0e0ec433783e326970b043685349844207725c9c7870b6e2e4a9a3cc6718ca0bc4606534587622a929a1d33d21914d0616086cca67f08a41b7533d80da03440668cf6a6774cdc58f53398dde1df299bc66f0f254cd643d918307014cce2298552a44b1b043cd51638e464892418c44122c514b61b78377063a1ce429680fe8f771eec2954411886e173c25084111062131a158c6650cda0ac2085c12d0a22042a998c12d0a2210fc2a35163843a458a997c3e9080520d641a886ca65b117c25c532b8a261c02994c21b03fd4c9e3118752a56b4ad4083532583660762991c0cf21954c8630b8223212d4c7e0678494a63b1a540668496a63711642c7855ea2d31bfc8b453198cfe09241258c9aa62f03445a153158c6a425a932c71924c94c4e31d86ca8dab0ebc90746d38daa199436953118bf2243a987c71921254c360948108a61703f477c5169a2d2158a984c4dd0a2943962fe90e4a60f117c25a5305843e0b2a981c2e10719328631a8ca0a60347841ff83e90a294bfe1be8876a5fb120497dc83f11114be62228406a5ef0b3c3df51b1a3621d5a97ac34f0a3e1d5a979c76925e30b6438052ef84620dfa976c1b303f54bae1b290f8a44b1a7491252358eda48d2974c647002201da94dc74b0e010406010801b02024a6a875c423083e43ac93f52e782164b9607180e10e014b8e03e80c72196025495380a925c3115436292c0a5bf008400e80c9025202a40f98106a5bb13bc06b80eca5b7199433984948937126c3358492a5b3123c2448680a5af0b9c1248392a5ab04bc07750e388060ffc34d90e2a5a700ac06087aaa5a319b433f8496a59f04d4064906ca59b1a4432452cb8e46185a964c4ef07ce0fea963c041007a3c8a962c44108494b0e3328673092d4b063519244a57f0b641a252bd8d7e07e431452bb8cd619fc13b52b9841e00bc01e811722cd4ade8c0889a836f06dc0ee52b586821c02959c6110805)) (q (ReplayFast.packedGroup 6 0x116c9c95379843a4de295fc365257d4c463549310a6871a44650528d87624a32954c0b5255149ce2c59272a52f087c94b522b8b9248aa424c72d1091219e10c8866910b1d944424f17818e3c5a930c07d24c14bb610b92eca65f10f4997446b818e11aa901c7232405473621e91cc80f719a403d508d8366423283dc43d20f53fce01b8ff2a58308c41e2837e8c7f0b7c9d54487a582121c13c43fd8c7e0ff2968c13f0aa54a7e1d9920ea3234da431350e3a30e0e122a4c4470a9141fe1129190999f04c46674f1b87fe4e142014611888a1842667cccf0615036628180d901fd3c5e03e92a70d8a02a2789c03d02321ee277dc07500de1ae41654e1b8e3618526b1c247054e386a619c62308411fb635b86cf0c7319ac25c460d8a6a146a286c445253d131634b86ce80ab015478784311e250a86150868080ab0154788842b1e251236332867504ed07261f583fe80ab4da41f484291e2610dc78a84391e3618346198c3100aa438c72e405588524cbc301850d091a11a41f48f13086e3c5421c8f1b0c1a4e9c77d804900aa358c7788137270241fc11086430c723bfc7838549084206bc17885cb093a072426287ec9ac710a41f4850d2686056c78b450d88523c4c6b1850d265e10dc78a842908723c6c96893a51de14b4631e9382a1c704cc185450d87d210a478984371e2a10e478d860d009200e46198c3125864b4424990e308b6143438093a90266037407893ab85ba009a9d4cf171ac6059472e44c590aa13129d3c3e91e2610e49598f1aa74b051476e48358d6e115434a868087f720d41fd51f78eda47da9d1c69508aa2ffc9d0c25d273f032c70e51fb8b0e47ea9cec44b08f94e6e38c91c6876f146c1db8514a7334e645af85bf172d4e662e285bb16c90ace09781a285570acc33a82aaa72f419c390866d0f094e3e2e2809f1be2393c2818e4aa35b4e3c24844938926125c34d932e8fc70b848d6419b83361f8c468539587360e025c2c56d17092e8e5be858b17454e4e0478241010d4e467279063094a417a9c7c6a32196126a9c6c6b30c4d4e2e3788752970b15e42b98b84a71304ac19c810690db459c436852ea70f0ffc9b483eb0969438e8e683e921c54e1634d8614a6a301c403681a2827304e49a853838bd204dc2a45381888e4dfe09b884ca6fb1a5c36846218c421ae40fe46118c2219229bdc01b219520d641a852aa6f3188c0ff5373888a100a9b8c44108454dbe09c8751088e151a9b6c0cd01294dae06690caa6d30fa421e83fea6cf19ac25e53658c7a1a44366535fa5ca042219fc33f0e014d5621f841ea6a701f4063809486630cc4380535184520dda006c00d002a01da005c00b002601da87bd0f701dd0c2e06e80ee85ff0c2c17f8700a68b03c487bd0f701b94d0e24583fea67b08a432446298d7a18a2992c07f01021a02959c44525654a8610b9324a5331a5c9b35261818e432a426c033019a01da264c431017611d403c884d09912d161f684048ad715ac5a24b4b8d22452a5a2cb4b168a15f42c08b3a8ad715ac5a54817902e162c2bc858d16750a4e25884b30d010976149829d0d010236128808c84ab0954329825c87df110431183ee8c1f183c882511780de01b4201802503b943a609980eea15701bc8554d1d83fa346600e80a8844308a4110861499a30a5c0fe801d0159333e186934e915722ac6a081471a91001e35086ef000e1dfa5e5cbcb02ba051c5e04cc790a22232184c0f301de0c24099875899830d949af4cbd808a011c9524c9d954a0f1453d4c1585da322465a82f31829319e6338d010862346264bc2f32531322e0638c7b80fa02a25e5cc4f028a2f2a63bc037006609f260bc5fb0c024a82607c1330a911fae09380db01dd0bbe09f8aaa85db0bbc60b82ed181d0bbe17782f11915074e03881d301e9072e3f581ca98e700c40178c9298cf10e421a8cf8927b06bc49e4c6598ca05640a38c0898cb305c0a18c4e91f300b40188c1c88d701f40564007800e11ac35088f926a5308e0a18c5e984331c40a18c5491f319bc3a886ca88d711ac47c4bdd80da01ac1bb44cb9a3e052462f446b8d420ecc61090d5000f11ac37786a10996001c2f4877c800f001c265846b07661bbc8e38bc918ca17ec2ff840519f6308c377875717aa2f741788cd126ee325a632cbc90dde1d5c3a28bdc985304a40d14c2180c64cf260fcc1909de33a25e4c12f01e9259e1c0841182d61f6c4154007899611ac2e5866f0bf617fc37786a10efa471c2f48405199e1d5c66386cb197610cc660866f0bf617f412686d104d6089c5e493650c9203049308441000e32f427f8410899711ac2e583b30bf617f430085ff0dde1a842658c67238e101465d803126da4ddc644934504d6089c1608967179207f466093650eae02f464e8431099e4a3c01f8207109e305408d87b892cf32ec01885fb0bfa1804135822705822f2432481fd26a633049b280bd0852327466384cf007e081c0918966978b20bc29844cb978a132c23583b10bf617fc37786a10e861df48e387550b2210145918aab16222b5c57b813f07f231525eec5fb0bfe10145918a4515ae4dcc57b4bc5899611ac1d883b30bf617fc37786a1190a1df48e38591080a34045e28c2917aa4d54138815717b92f5651c8a4107f228d25e2c6ef0eaa4a3c6688aab26de) (ReplayFast.packedGroup 6 0x51cc44b53e98ed6137491c53bf806e00d418c52398e424bc28c8c34f07f21c2443788592472433c0df87470622039c27c50bd824e4efa16bc6b305ad1f9641e837d0bee1a1c9f490bc85af18d48c8909685ab0b5c16a87a90fca071aa59c68707f21a4c3b386b90582491411d8449257609ec0df808925fa48e2a58c721227d52be97c86caa95b1ec444154ab8b7a441a916d12f2459525e3b29083292d21e609f857310f151dea3b9492944b1abc51254a98bf61c7c92d50db8ed61ae486d54a7a14243faa52c13b1e6d2d86a5285c90b822d82a52cba50b7e2da2512c6ad1449455635c9154a7531ae49d454a38882146aa50c2190595527e2fc845328554e8e9d1909ca93b1a7c36a549b8e4244daa4cd2f710114d6e9ad92ee8fbf04ec3ef546da8da0e52a4bd4671149525631a86cea9271a54a045491a30e48eaa47c455092948de1d893aaa18748dc66790c2a91b058c6b752f78e564bdaa43c567290d491635080072489110e2218406a15342a49ce548b8e3e1a6430b524789aa491aa44c039006e185aa43c5a5220d468e26a91a2a90b065476d5253a4a621d2a41c2cf199150462699410a90306cc13c50958e464252a3fc10509c20392a3ec1e30de951ee31a92bca12b1a4436790950c2951e635c83e4811f115435b8695096a2ffc997808f092951de93084b6811f023c04880a8a8eb4c9404b54159172454490184d5117e2164460883d282a50a2a39d12d28e319dc380545185a61c3ca28546f887621b2a36c23f077944b616e912c8c7f18fc380546b8e1e1d7ca34c4d32825519e32f86e706fd51462699450a77b14d474d41b5803a0b8c9de81f3036a19cc22f90b0a8cb0e541c882db07794f462b893d0a8c71bc42b0546182963632a2fc62f219d51761fc939ca8b703ac48254598d8a12e2a2bc44b10f951560c38e50a8a71ac443e54518e6e41e2a27c047009218b2a26c5712891512e03a81fca89316fc8835447836607f2a22c02d006213daa21c14127dd504e2fc9412989b01ac626544181ba03caa1fc2e3277950f622f855ea877217440754398d120df43d3943704b20fd4044849aa86f1a243035435a5f650a2a19c4f128632174375542f827e507c8c38382a85b1374380542b8d5244c2a14c56f24d9509e1728026a84b1b1422f8680a847100c24d542183f20d12a0fc13f24053eae0fc83489d733eac0ab8eb8a6c345448519360a83b006c077541b8fba05aa934d20324d205ba871d0e32405506641394178aaa197445353d389aa04fc923d3b72405423611d93d3248e423413b5415829613daa09c733114d121e16e8486a823148c27a53e9845621f29dbc76510ea21ec45391830cbe0e1a901c56f27d1224e0a0908a8d3b103c4499310890f08f49db41d784760fac351823b0bf6480c0eb848687d717ec34e920307d65032249c49b087a124aa05d2cb28161852a07c3ed281550369019163281711141ff540988aa125a91bc723246d436634a90d8a4a71cac929540783063e72a02cbdd21a9500e045868f04b15006038806b05954ffe2258480a7fb48749f7912f0ffd4fee347887ca7f3089416553f79c1e3bc40ca8fae9d33128474c53f5a7ea3c640c18de8a7eb05fc0bd8e3ca7e73ccc7d3818b1ddd4fc611f82db075a0e4a8f7c3ad23dd4fbe26a85bf08a6155a9f6c5bf11054fae12283909d534c648b483929b3f3aa47a9814b1b3d4fa626a93e7889e15529f2d32501290fae1f58680a7c7033c04c53e18cca19cc24853df87d610129edc22506e94f6622184029d074f64741815b27b51f8e1ea87e2a79b4c849e683fea3eb47d41c753dd80de01cc0d153db9d06053c7984e839cda052474153d99f323aa40a18f52a7af3acc7b0814b1b4d106e024841b004d086e10d81fc8c8319d433c867f0c814f560968108999b03440d14cc9999a33243df53d384f64d4c15553d189aa1552923c27b26a6491a858c2ad21620ad287ad0f5191a14729e7c2e707294f369908075088a076430a53cb86ea0c5a9e4c071043603bc18b53c7a63245a41ca53218c2e4c840ec53c5a30244f25bcc7250e5e2de29e1c6950d6e11545ff84b524c24cbc24a4663889e198c43e918310ee33f29d3c1f9274e0d341a28023025604229e0c0b101060e4a9dfc0db02114ef612181f303794eee15b86d2a25b1bfc16f912d0ac54ee627184630ac1449e22c9126a76f07340de53b58d2a116489286fb0d014ece35b84b8a7631a5c11f8276a75f1a1c2fb81c5045a0e9489887f721014eb63188798a75708fc98147f98ff201629d4c23b0d2e1a029d3c1a9257a110420f45458d2e117c2a2419b8d5e172404f819b0f214e9626e9124a72f0b841c95393812e01fc1c851738d4208fc8b952ef85a20e6c90452e985a20e6497742f58e2a20a4413837d101618243a182f481f300f407c52318c8a4ba2911c76d24610fee21983fa912716fc44945098e6e142270cc7612445381e3b68e069943012470c469b8d3632828fdc70f23f50406032810090a715e442951ab8b8246aa8d1c71323454b0616992c081b3046406c408d817e0232310c21d0c41325e1038c9699a3032c66852cf84524b3a964c42d25914b7608c92dca563111495852198b6648629c2c4430a8d243e354890e91cb0314472461184461842619c44118654e0e1d79396a703)))) (q (q (q (ReplayFast.packedGroup 6 0x70c53d85090f2e0f4458f45098e721824284890f147e03ac0e18a7b06a20dc432e8eaf07622f2407980f51f3a3d6400d806b028a432c6d1465d8e721824284865d038629ec74b8a3f06e20d440758eaf01e60ba41c74e97a70647bc2c989e515a24e4c04581a71b7236ac6c2817f02b235943f58d4a8cbb142430481c314f61c2458584d51d2e2c7c4878a3f06a20b3c833857301d6197440482f7072e0e948b989e48cbb1d8c8a892f70cba1e3c2a750678c1214244878b0b09aa1d8c0e18a7b0e561c2439c8a3f06e20d4416780eb19723abc3df8bc910123e747ac814705ed3a5e58584d50ec6142430481c314f61c249068795072e0ebc58c8a3f0bf20d4416780eb25ee202417b4e7f81fa16ec09e9165236615425f8c76504621cd622593fa85af1a4c0e18a7b05a61d9439587090e6a2c645f88827114e17dc58b871f0d360b5a5f8c8a1038629ec1e282d30eca1cac384946725821efc4f2880917e11cd645081c314f60b4c3b2872b0e1217e439a87bf104e202473f48a1872e0e6c4504e7fa58227945f8d29f1cfd155e26a86ad0f22232c897949729560e5c2b287828a132a940e18a7b0f2e2c7c39587090aae2c2c28485c70b922fc457f4e7f947e0d4493b4ced8e124692450d20f147d14265528765038629ec39c88a10a82142457f48a18e12070c53d872b154a1e5c58f855716160b4c304869311422fc68438ae291431ab445990af0736279494f8a3e8aaf17042ab4865843a08022abc3c305a61d9426a814107b6155c330865d14fa22f2304cb1d0f2e1e7458f450985a6148c269872b0e120f0c2848ced10c90f6e1e182d302824eda0e1c1c30ae60f6c26a8aa50c120efc1ea94df142a2c7c35785c1027a1c9485087908c13070c2b984d50e12182457f85231cfe28fc07584f510ae45445f88b1f027a22825f8c13d17e139fe1ed8aa528a6243e1d790670cda1b52304c3db154a514c91b89e512b225540e1857309aa39fc51f80eb074a243c74b8b170d1207148598ad10c1252ac571923727851826384887710ea0df442c880b0c120bee27a874705f53a5ea29895512b20f6c55282e10e3e381c1ca490f87b6243a73fc721075e48d239fc6890f791ca645387b10cba15521edc3db038613543b18a3f027e03ac2b9839b29ba1cfc393872927de155458c8aff15c6112484d4bf1a7de489457143db87b6180ca2987210386152c09f8bf1077e1a4c3bf929f072e52c44f28231070620ac3d893ef27862b8a5f8c1c309aa514c3cb8b1f0e4a04fc39086930efe4a7c1cb89e504620f2c2e091ab0cb2422a1edd45303860f6c58b872505b22fc44f2839f28f646aa1edcb1f0f2e0efc1ed93fd14292fc62fd87670766430a487cb1f29be1e5a3f2d0b715c50d5e0e2925517e20be20e1c1c328762c2c1ab87250ec2514c5528693121e001c2a283b124de2b8c50a8a250b9249f44678e7f15a2162422587e49cff514c1d88fe2921f514c34989e5121e28fc859848315a1254e35b9477265e1242487c6d528a522ce356813b0796172499d879086af514c384869306ae4a7c51f80eb0736120c568858907f2531450a83c9115220a4413837d10b2433c3a084f8890711642c99463226d0d5ea29869306f2180c38489e506ae0e7c11883b50e42526c3be8ad10aca0fe4045848327d22bfc269852309e2216c3c0c37d0f4e433ca0185078c5e4eea241c5ff0cde1014a5f435793ca0e7ca298357147e42cc7f18ad086af279430182d90e421e042c98ad107f2022c3d781bf06260c641b180ef0046006c20280971b590ae60e283a51d2d070ea74839728a61c244a98b0b162e1a4c2fd871f0a0e2a941d883af29e2279451f8aff01d6134c291872908da2c7ca3d913723762b442b2808b0d1e13d442d885d107a1e9c8c088b324de28541169081280606fc0e182b90c2a185c317863507ea1d2458c848306ae17e44878e7f0c35141ea29871f0d260e5c1bc9091163e53cc2b28507147e0ed40759259298a285292cc2d10e120f24454882710b2202c17b82f90e8a06fc92c84f88a0f17eca299091163e53cc2c98ad10aca1c944a983970e124fa41d98aff13ca148c347808b0462134c09d908f0b8e20a4413882b215e20f43d3885910c21f6c32c86ad08fe4204a0184f50a0e05b4062820d023639faa79d1bb28a553c626e925aa9d353a458b54ef8b82464c93e50a1a1421542a76c8a710ea153aa75c4f521f6153aa74d0bb28a551ee35786a7142a51ec58c54e78e421e02a72c6930f05538e8518880a7fb050411a86b50d2642dc57193fd29c30adc3685453a8a62c72358c6b1089644c2a6fc3d71549514e3ce943ba1222c7a39ec45328a51cee26a870905a25374075873b0e7a13d4a1d82f6a9bb1354075870905a204fc1cd873f0aaa198432e8a7d0709536e2d09088a9b31a4484b54d78d2e09e2a6ac1f30689534e0c2816aa9a307cc85854cf8d2e09eaa15c5f9285544f6353913ca99b027c6ef473f85a21c2443a887b0f622164405918309ea0bdc1c2873f0cbe1baaa65d15124755326851924299a3086466854c7819202aa92fc3c724bd531635094c38d724d2aa13c2e3284d4236160908ca9831c8435083b30efd52fe5e794bda7c61b42a5dc79721be1e4aa5cc6930ef952de8be889ea96b0c043804a5f969a2ebc8598a5ea8e7) (ReplayFast.packedGroup 6 0x97e0eb825f0e42424a12fc7a104be0b5c578425f8d26075c3c18739063a0dc42c882f51472097c1a88f5685eb075c34987830b2241bc17a877f0e06159439c831d06e242ec1e2878705a61d941bc82f706a2400c1ef873b13c62c34a598ace85ef274c5208a3529664d6a17ac1d70efe1c0c3c190bb0f420b4c96082f5147e28e483785910c9d0bd6413880b06a20bd417b80eb15e5193e9608827049a27522abc5c71729136611d86b905820ab226bc13f162508de35c82ae83af08dc0eb879d15f111e6349888684bf04fc577423783ae1e8411b87032972097c1a9c59115e108de3d081d7046e097e578876703ae0e5c1e287870e561ce4169876506f20c741a982eb06a20dc426b80070d422bbc09f83812306234c5258add110e0b0412f826b07be283c41a8da3197240343578235159611e433144d785d647921a9c3530d424a7c51c4353872e1a4c57789df14724b04390882b238e1df43d88acb0aca04fc22783530dca15521a9c13f04621d94227868f0cc61e342a9432d8aee4f9a11bc7a103ae0e5c39582d3046e1a8457885910efa1bc489a88b315b908de19684d10dca08dc335877b0ac108de3d081d713be2bc42c8913523761df456e8721046e28e2196c7a103ae0e5c39582d30eca277c57892c10b22209c8dd88a70bee2bca11bc6ad03ae0e5c1e2872b05a64b0417a882923062fc44698b3f1fc64e945bb41d78aae0e5c384879d078a1cac169876503ae2c4c26a94971196292c57482370d2e221c8a582c10c5e04fc43c8a1d248e2c1c4088ad9245e2caa11bc55706f20eea0ebc557072e1e74957873906f21dac1dd83b90d2e075c57486b708be221c8a584b5058e097c22093b507d64edc34041d78e121e7495783c50e560b4c356864f09a21b9426c84d309ae44945838ad90b12075c40982370a3e1d1419680f70a2d075e34b876b2106214488d82350ac6287433982c103ae1b34a2f8b24846f2b644b9896f0e121cac1698813111a22bc32e8b2507f208dc31787430c6208e6195947d165508de343844b0e561d943038749110222241aa8353226220fc11c823708fa12043d484bf25a5193e35687090f3a4abc1e2872b05a61d9432794971026223446587910b862c1c9d28ad90b12197459285f70fca0fe444dc89b0e82476232ec76b0bf6458ca06863508c62cac9d490671439155e1cb92150e420ecc2ab865d0e121cac52d8693238e221c3be82b70aca0f1416989dd13c64f4c4ed49dd85a61d949608471104e20ac56787b109aa04fca0b465da42a1c84349877d0b22296a2abd21507661c841cb8a5b0d261c24395877d238e164434989dd258220a441587b126761ab42ab8acf17e211c49fe85f9056e2c3432e8b0ea6772b24a0f8ae0a42b296c3498767072e0f1416991e5000e4cec35b88870582097c41a868108be4d6c9e28827242a22a409f8a12a78b202c664535b947a280451a813f046a438a99dd2530d261c241e2872b26764d2e9ad8cc8a67728f42ab8a36a4a716448bb51e586f20ed28edc41d0a3927764f1855713b947262e18afc85eb071434482f494b71e8416b4a4d8d6e4582525c6ad0b7a1e424eac7090e56202c66483c505a61d9452688a709aa275452d93fd149529362fb865f14b650bc52651778aba157c37891769fc71ab42e1879099931c24169933a88e308c42389164998f08ec1574cc5a3ca20aa238c471280520462fc92b70f311f962fb83f92865142604f85c91c81070e0e182d714f50f662c591c885af14241df870905ae514c66283d9142a1f941cb83af147e0d4416780eb05ee203440491811022419c7f147e5998a1f946638b0b28a642ec58b85f70e1216fc6648ad123464fb43a091da998f514c85d8b1705ae142466283d9198d3f8e8ef8b18999313543b182d728a61c2434f86d50ae628fc9299448998b514c16b872b03861c2439c8b1f0ec2331458584d50d261b5451f837106a20b3c7f183970ae603ac17b880925ee33242fb85f90b322c5c34d8b189fc7514c16b869303861dfc37991f4998b2c7c3b0945305ae070c38487390d261b5451f837106a20b3c0758fe3072e0bdc40490712696150457f84d30a46331497b534ba10e48ac5715169827a480a7f1c2d712b225540e1916923e9331e7f18a1523be2b446638b1885af0b5c0e194ba85af2a9428481c3163e0f7c9f493fb072e4d2c58584d505ad4d2e9e28b170e3e1a6489b8ad10d724d2c8b2823110521e9ca709402a78b1c2434986b9278a2b449fe934ba69627929fed16504621e0441453fba7d21d9439587090d264fec3bf8783278a1c842b28b0b29ba28fa9fdcad10b1242ec58b83f90d261ae4a5794b311422794a5e808b1b594fa69578b1ea76f17f4324495388aa254a304c573276e1822922c6c524894f1622c85932707518c3be533b86a24966075839b05ed331e9d68cc719d948de35b93a287b70b4c3b1814107b61826a0c8608a46b0384087520f86fe45f68be87768cbb1acc32e520d827a532c45c51b38e1250428d2c0eb1da938d604f8e34a2cb0e7c96050c38ae6537252fca5f13ed155e1e282d30b7a155a850d2e5021d218e9e288629d2f13742b18e9701bd422e9a98278a0cf1cac833482d905a0e1a833c1eb0f321d0c1954e9788b2168264ac58b0746514232ec6912929182664a83868a13)) (q (ReplayFast.packedGroup 6 0x263269155155e00240e8d3f113dd002612c8adb0b1a1a2c8b985cb22aa2abc326870512fa25e44bd89770e560eac3bb88c106fa20f43d3918106aa2bac35b8289143e00242618b2680130914045876d0bf61a4439190930892120423f83f508624b2c84b81bf03a218bc12a90810c2e031432d8233045e0354266861b109e0f9c00443558e0a096456d868b0b1a0eac3bb88c106fa09342fc875f22aa2abc22590a5143e130c59385fb0d22424c1aa8081012d130e6768afa86ab096456d858d0756022c3268afb0e0a1a2c3bb88c1107a112c23f84c3097e12041fa875f0bf2429445c942b04561aa48c087a722aa2abc16d897b12ee1cac1fc8b270e464b2c84b81bf0c5e095430d861d0726128410483031b520d548d3425999961c1439c9155155e193412c9172851308b49d68799164e18bc84a425993de0eac34686950ede38c433a86a50d6e1ae43598aeb143e2cb411681eb1ff20964369862f0f3222343d6927315f50966044822d056e0964a3287f7077e1ff41444ff9a5863fe42c78777162a42a445c4e3193de0eac34686950eda0c748b086d11c620b14807867708b211546558b1515d63fe43bb88b922a2512457d500f8d2a1b448b0822705b6424c37786010bfa17ec0ed864900e611149ed8495062e50749914e31844e18bc4f783ab0d1a1a543af8a1f0596033c7fc877711820df48c08e310f3219fc596931f0c6a0fd4a1b8b269ff315942bc849708b22c52718c62f0d2a46043cc8b2d0bfa439431a868115d62c9c224926699971a543269155155e0c748f78ccb0da20b041f24ccb863a4554557947923dd19368b9864d0b162bea326d155155e1dbc83583bd14920ea4167889b063a1ce41b887050e5619348b28ada8c9b1db418e864d162a163c22c8ccb22ae4ea497183e504d6287c718900f050a3fe2326c2cf15f60ea43af927709aa202440587bf117e19348df506b94920ea4167889b063a1ce41b887050ebe45545578cb322e641ac804919115b6163c57d8b1524ee1354a4c51918752459634591650eed45ce3d18b1ea2cb22fc405927715f541ae4be89790aca15e48358b14a2ab0b5c0eb8afaa27b1a5ca6145a5827e15b42d29332a1c715dc936508b8d7208ec160908b055d436634a86d0a19f113c43e50a98ec6527a849c76d22a942363b39238a0cf09249e7500d8ed650927f1c76b21b1040602e81009e3b1cbc7f14cc98e2649c265cc72d22792fde34a948e912f1c4c867487f8d1249523f2c3b122e51ea602192ce8e53010c25d452d823214b21f5c68924aa07145fb43db8d2a1b3216bd09105ae1c240eb82d30b160f6c1f58cb90d160e8c3bb88bf1016332442c869116122924291946b23f61c8c59683f526290fae1ed82d703ae1ca42c5872b05a61d9456d8b090f522c9a1edc2d70746075c394858b07b61c2456d868b0eee230445f88b906fa1e9c40590a319921d245248a1f07d627bc11890810f0206fc59388970d221c8c231940a8f53134c3f242d790fe1ea416b8379063a0f840d383c3034252923d4c1d707b61ca465c8b330b121a4c2c891bb27721df420287210f520fe45934cb98e52075c56d47a98e720c7444d837120290f6e1ed81d721222c521edc72b0e120f6c84887a89877290c59594c113d11ea661d872903ae1cac1698b1516662b6c5f88a49298204fc3d489ee98771ca40eb872b05a61d941cb8b1516662b6c26a856f21761f94593489b86a229223f2c7090bee1f941fc868711351ca639483c32695126e24b849b2586115c9b9916097e31d94861472990fe1ca40eb8a488e5321fc5f882d70f461ca25f8c87f17e2075c61d8b150b160e8c9d283c328a22c2261dc7090e560f6e26a857107b52fc65f8887f86f20c74a5d465f90ea21ec45391830cbe0e12394c1d70e522ccca4d8b148e530b5c2b384d50e12075c39582d30eca2ccc39094c10d3e1dfc09f89ef072e08c443f88270e5220aa5f8cb3f03ae2cca5cac5730b122b3a5bbc57316252cfe39091c694b715f456c49f38b16162456c49dd8d3252224eac067006e00d40328375062122be04589f287d71ae456d876b0e121a5c160823b07d62c9c867862f0d9d22861fc8810910b117c84d485180de4802409c44b21512046260939c8f5308c4871478d86a228021edc3c307b51d261698c3a86ff420c11a837e8e770fa420047358d2e1ae49a0465d8d5a1cd230bc6b72329182609f939489af1a2ca2b44718bee1a1c12fc7650d5e08d443e42398ece49120ebc25f0f3a075c58983c50e560b4c26b8af90eca1c2426a860883af11c43ce825f0f422c740eb83c50f0e0de418e83e1047211642c793a5263a2c1c94281a301fa04bc7868f1d02ce397a238c79d04be1e8458e878706f20c741f091e70473097c3ce813b03ae0c742388697211a2874442879d04be2b6457c85890e12075c1e2872b05a620a4413837d2302202c40a8cc9148e19745928687219e33b48c8862f047111c63ce825f15b227b457c8231073e459441487a7210206fc413880b107a11c415b868f01161e7412f87090b1233249fe8a47164a1a443918617110e0fd49ff8ae88c9f464c3c842f7949616f4a5342f5a25e154a12fc1d7078a1cac169825f0f421a4c450906f0d261e0c3bf85910e420bd41cd8a3885eb1a4c3bf87210e060e6c51a93d31479) (ReplayFast.packedGroup 6 0x4eca16ac27d0f3a1c8416a839f13d90b56390887d079625cc4b7839706f209f442988a103861c943c38e310e460bac381813b1c26114456c83f9089228741f1823505aa53bc1b98b0716262ba42098407208111261fc86870d2e1bbc37693a9058208ec22492bb04f606fc04492fd1991114637887fd0796287411a8451224a2c4a709c6f10dde15945bb89f302c2436c2ad8a1d03362ba25a0c6b323a922863908af910fb1e7413e48538f4209f68ab827d0f3e42448a7478ba5f62282237d27306f61ebc460883d24290dee9399201118109f638e909104fa2cc2145c5bf114d09f638e91e504fa0a2c58d837b0e461c749e18ae686f738c48ab86850ebe17dc38e870306f63c7457b89eb160a4e9458884530b7a292c453846f0e621cb41d0887715022ca455590a5212e286a1bdd1570f16384c2bc837a8f171bc4892437b877e1e2c2de84530d5a38c48ab86850ebe17dc38e87030de62bdc26a94ab114e21dc1bd839710fa2aac115838c851709f48f2871d20d60a2c1df91ef15560f2450d87fd8d720b0486c428b8e3a0a2c57391571e3a2c149d28b110b7a292c371885323b10a2e38e8e3122ae1a1438186f10dde1bb435b92e12272479c50d8aab079244cc09f919084fb1c7457b91e504fa230414544d78b3e17aa145c71d22ae38c4342870315ae161c3bb839724e61c744f5869729861c744f586971c622b5c1fc91570d0a1d7c2fb87030dde286c35784d70d6e452c443862f056e181c44087fd05161124898823523b1135e38e8a1b13d61a5c7188ad707f2424439186f315ce0f4c2e4809f116e2ca435994af208239249e083e285171abc87384b91556026c1e4828a84fb2d048fe837d1c62225c3178cc9037e0fe441e91570d0a1d7c2fb871d0da648cc57386ad0896093c26b848113d608ac0448697058209f450d83ad04be2aaa919c71d06fa38c444b862f19920fe441e91570d0a1c0c8a5869713d64854900424f907a112c127865ca42b1984127520187561e0287dc3f90d0a438ca0a877702a2058c90190fb232947f638e8ad69683455c38e8b40a3cb232c3d68e3122ae1a1438e870323ca479c3bb4b418b1616345a051e78b162bda8f2c7ad22ae1c7457b9273074627ac8ecd3f1155541ae38e8b1aa053476c20e909b250204148a04dbd811636f2807ce310e3a1c0c37992bd0c5e181c835900f060e0c3481484ef1d6d18b631686489c271c7458848a788de15c488a481387f21a1c2bd8812811f023c9e147ff894e384a283c5a91e7d11c622a86b70d2a1c8c37786ed265e12dc9cf909c88a304ec2e08573247621ec3d8918311a222f4371927c889b192436942d58d5e1d842fb872f09a6171c93e90af119e23341be8471114e332444b8451089a084416a43738d0e1abc3b085f708961ac41b988810ffe225c283921ca32b13541fc856f09ed123634b848d0da1204e2608812a3270fe4a1a8cc8a23703dc0f1886390c6142a53ec76105a629f488d437b8ec221d43d888a7118623443bb837b0f2146468928b10a2cb15c4a2687b111860e8c3bb43d9878e0f628abc71d0e422cba34ec7330d39453e38e8b30a243161c44b84a30eed444e84187ad24920e0a872d273027652da856d3c30b3d38c638e87231c622c8a854c6b91fc5425e1ea87e3060e41aa84ac4590ac541ae3799420a01f498c99881a8a01b1b24340500990ee211c9194e319c621c8c848879d164d3fe615b91209d671a548494e318e421c8c5924ccb87a229b2661c57915dd2dde2c58b7699672a9c54f91a31535304e31e86d2849f093c240497791064bfc664493d8b5248f2452c6c10969226e25a888d887e108a406c69122251f2609e8f3e8f7f0ee47b54799a90e03ac26a8cc28e57090c806464d859e1c5c452461d844e33da30ac207127917d6065939f0d6e02ba266d2e5020d130e349847f8e321df2218c2e9072903b63e480ec86ab007c00e93cc84ab225c1fc943484671ae48b04009801208cc4be897922aa3aa4557400984660024599825529ce095457d8b150ae608cc8aa8aaf0e720c741b8889b1492402407583a51d664a444f7425595f600245999155155e09540759279149109560048b3322aa2abc12a927900122ccc8aa8aaf14920e9494689ee84ab2bec58a84d50ec608cc3848009166645545578739063a0d5442b825524f20dc45248cb325ed0956119800916664554557834f11360b6c3908313037e0954a4e8ada84ab216c1be8afb199209521aacafb09aa15cc119870900122ccc27a84f70a4e2c7c2ca8adb07f20952119cafb0e1200245999155155e1db43958739063a0e5c1d783711136292416780eb24ee20241aa8b150ec615cc26a87bf046617d4609877928810d561cb8afb22aa2abc0048b33075e2924384889b059e49dc407885d101a20f407583b113de0d5456d858923662c248438aeb213e2c7c1f3c59101bd0d56004848316650a268a7809681e3006c03580f084b307ac5964255a1762c9a119c72b0e720c741b8889b29062922117c24523f900263829155155e193412c8adb0d1616340048b2d27e227bc1d5877711820df441e87a7045e08cc593889715f508ce04586910e4618d4119422f811618bc1178b270d221c8c119d0970c2a0fd40df90ac845f18bc045822f0c0a120433093bb280508be04593bb04a9))) (q (q (ReplayFast.packedGroup 6 0x93c1878e310d0a1c0c1f98aaf07b30f6489e8a1e87e70c3c127827d0e462b6c2c581d10d2a126c37786ed25c6002454283070e3a1f8c3c58a1f15d6027c72983f30ce61acc36384910c224ec21f9d127162a16fc72842ff85fe4c8c03f839285ff436433a839283a307441278adb05fe0c3c7188685060e093c38183f322410bfe18784e903a238c43428307049e1c0c3778adb22420eac4f7854505fe2baa274c1d10e42167a0e8c27d061e1e8c0e1858f0f16093c2748b151c620c3c342870304fa093c3d181c30b1e1e2c41d828b0756074241dc68515d62c548b28aae8fff027ca2485bf20111aae22084208c371aac30d478b8d6e1bbc37693a28c5b1a1c44b857b0f150a3e3918615265e1c7437786b91fc6458486c844505860a3c316474182760e1230ac6950a5311642c7849088a30984991441389aa456a1f9c3a3155d0c1e209830f049e09f47188703060e0fcc5a08afb07f213542ba874109e2216c41e90fa87e718c459643079c6209f4318824f165a114425f8307049e2c52183c41316821acc31786f107e60c1c2b0866b0d950fce1f984e9849e2baa1f9c62f0dea117c9d9914b0da61a5c202437b845a0dea183c27d0e821d0c187830707e5094e12989ee897f093c57d44138c5e104c718827d0c62093c5964451861e093c8b9827c880b032c14b94a0861f1c841278b32860f1594234827d0e46147c22183070e860c3a183ce3104fa18c431783f908d2093c390840517721b4c35986cb0d2e27f49f1808b1b5a0c1c3a18da4880b112c71883f90d0e1c0c3bb88c1117e20f442c886f09010c3e718827d0c6218bc12787210de20c3c5dc86b30d9619ac2b1430f8bd238c42b2844b07f21a1c202883b0902058c0a8830e880b38c41fc84690e06216427c886f02b2361c7dc8fbd26a61ffa1f9ce3104fa18c4317856508960fe434384690e060fcc3bb88c1117e20f442c848110de47ec5bb43f38aca112c71883f90d0e11a41f98481107621648fd8b7720a636ec9a98e47094e415a1f9c5651c620fe434384690e461c0c0b1815109f2216c41e945d061e4cbc2028407004601cc0778ec709423b4a17fc27d0aca112c71883f90d0e1c0c44b9121111220fc42e84810a52058c8d984f90e8a147c7188687112e222441f945d097e112c1fc8481018200ac127872322da0bfc0b18151061e4cbc2288b08861f1bbc3768e75199e3d6a17fce3107f21a1c12787230e3a1c843819121139e2e84228932f05fe20c480c830720650bfe17582ff060e0c3c7f586151fa90bfe17586f10dde1bb48028fef05fe18547ec430d8e0638c413e83f90d0e225c444883f0896120442e84690e461bc41f992f909d21d14186901509ee0c1c0b1902e89d31c0c7188897111221741fc8687049e1c8427c816322422cca186c27d0e8a13a480a830d1d890fce82d93df080a101c1f985ea90df161c71886850e0609f4450886f117e1ddc1fc874102c613e2450ce3107f209f438188970c5e1d0c3a084f91142404c18381632059228671883f919da17a4073816302ae228475c4ced8de215845f5c66b0ce61b2a5bbc24f0e461bc499793df080a101c1f98451271a2e7a5bac5b316c92d0612791df15b5093e13e879d049d14a629480e909f1214e75c8dac849f214c37892a3049d27e60948516849f093c2e4872115d125ce1e483cf14d5214e12785c110a522861838f9e90fb078c7fc485390fa1c84589473d8a3e456a26cc5c10b8e2dd2238c6b70969112612d80bf04ad0a4629381c2849f21f41488721155a093c35b887d11421bbc3768449106a427489c824b048a4c8c2388bf6889309f4718872115b212bc2248b12895f220c8d188770e820df444b44498de24a8a127c27d10fa22843928e310e422ba4356824f119e1e4485c927d077e2a0c50e91ef212e12bc4f689f316562b64344808b07f233b422592fc849f21f43908ae911421d8471885f706fa112450e84af15b21a1c1fc8897199218bc39a89ed13e6093a257c6b9048a21f413e872115d21ab445087250de61bbc7f18b13095e1ec44688791077e0e52257cb77220d112643e827d0e422ba435688531142070c3b08e31089212bc9f889ec895f2b64392927d119a21841e991110ec217dc344822d0e7a487458982b709b24e9486c91bd0d662faa224c37d04fa38c42fb87210d0e33b444b862f27e2211c225809f214a12bc5a089f888271acc8b042d5882e12d2148c27d0f3a09f40eb872115061bc4390827d11420b54209886106f21c943c3844907c60a440d48409237a25cc5838b13229a46ac3568ae892e709f439288a10de21c8442981c305aa104c430878706f211241f18291035210248de886f1c624af4317889709b32b649d28b0685231e1c1bc844907c61bc4390827d11420b54209886f0e4a38c43778b2b0d721a9c67691ab15b22c4c86c82911fc51146378851488931bc4390827d10a622840e182d5082621bc224845109b209f471887210de22cac676912515b1136613e87250e4246ac589445184fa1c9439083cb08921bc445082d5082621bc22883cb0f22232c8418a1d046a04ec1c144519c621c8480781f90d1213644f644498de21c8413e88a105aa104c43783cb0c961a9c35787211656403c50e441387961c9441388cd0f22196c356907315d24a8c589437388be) (ReplayFast.packedGroup 6 0x1ea44358c1f135127262fe8229177a287c83991310c8a40bc3a8866f0cee1bec33386ef053217c425c813510d62134355899b20da2724860898917a2145420789b0a24344c45de8645045243c41628a1ea20f0954883425984b22a12883d0e703d62a12873c5fd165941ce3378667058a1b42817d02f163d4186095800d271140be5de87511a1e44c406890c89f1b2abc1e08a84998308a4377886b2261321612a8a84977b17f42fd822904aa1924039837484ab41ac337866704aa1b421d3c87f29c64ba212ac2550c8a18bc2fd8b27074e001c4f7868912f225f430086ef17a6076c333877f072e32145248bbd1b762fb48834c858dde1bf41b283170fd64182631c0cf0017002c8654c4b888e3112146c28d1813055c0a28c08988b089c39e46318bf618048174255a26241ac2fd8b27074e001c4f786890bfa18c433386ef044e192403984470efa31148e38254988b2c7c303d1031a1d0e9e33786770bf6199c2fe90730c0e41ac1148b2716661a1438683a7072e318c3248c4500de2bec8908adb092a312c3684c63874e0e5c59985fb164e1a144bc897d20d6181c839866f0cce0d941b48dbb14921b445dec2b705920b144f78a1f038a21fc1168bbc874f25e4599897d0bf62c9c835860718c633041b283691b76292489882c9074d318e8358607045217f42fd8649088219bc33b8c630bf617f4835860704521924223844116621bec6428515161132162fe8b2d081e341c2918afa98c712d45754c458bf617f41148c44989709ac9fc926f07753116222864898571a1489046078c0e4a9437e8347229e41cc6228aaf07c604ec1518c2b17c605ec62346079f1a1bf437791570c0d244610e81fc8c0f3e348a78607122241cc33c866714920ee41de8279188a3f3c9a38c4b03422c7c0a18149027a05d46128b1517be163c9a94c458dfa17f43008347254a0f540fe821d190a31140b98c6292231bf42fd86ef06262c9c8738b328c0f3e3483086070dde1bf41898fcf182a2922303d061229e3e34839839722ca09ac48883ad1f9e181c524428d851a3032303d347269a19dc2fd8667164e2ccc342870d237e23041be860707ea125456d912115f524468b28f8d122145968308f8d0dfa1bbc1de91578fd60c5a8a7d13120c244ce0948ccca0b70abc1f14f8d806e32f437e85fb0c021bbc8999131043e076c1608f8d068a416c91183e2a26740cc898c66f0cce1b42883cc3d20c1439e33c866704ee29241d3c3a713dd42962fd8601006e087c8cb81daa12f17f42ff85110845416e83086fd0dde305c81990bd0629244637e82c1058e09ac7c6905b06890e9e1d38910a10713bc57d4631965a18c459850738c5e41ae33786670d95418637e85fd0c020d1c43392a4a0b719e4333827905820f8a5e8cd0319ea11d45e8425595b6164457d808b04aa2c52829c1c513dd1aae2fe85ff0d5540ce2fd860104ce40be10f81daa05b17a40d3501998e22f3c0a28c549d2b084c74a50158a2212d2809c6ef0ea92e1e5c38b1aa01f299c0758b8e9f8f3f1c2f385e520c13f1e7e385e11f85402657d900581d62922532ca6714c618c45324ff994d203ac5c84d818d7236025c3c1c3170d3fbe3d08fe29fd73fac9f48b1a9fd73fac597879f16613fae95792ac9fc7070c5784fd981a24fe25bfc585170a15fc5bf4fbd83862c6a7dcc79f16253e7e57c879f15e13b1e763935715e13b1e2bf857316153ae62f28e809ceb03ac3cc85e502d5394ea36838e9c8f00940fb84208c73199431c4e358f3a25aa4d1c7a10386268a718c57f0f31384e22293869b7b0c141b74dbb8c8a4dd26d6c66526cd36ae26e8cec9b4b1adc024804308aa12da6c3c71922f1189e21f84b4883f18ec313410b887e042c2888023083d33b602280490a39250e1fc8dbc83370f4c0cd49419282250c03b4cc5812a026434b93249837036c9134b778b5216d45d549cf873e022c66289ce9683084c60d460985a218224e7c39f23fd254e22791e8927b055c6d548a1a43e02a2437c1751c8120fe3cf8b1a9077196c3c848138e5e171c3c8463f83a21dac33b84650c7d1fa63b594710ac51ef60e8876b09ba51ca3dcc72d0f211e8e2b9923a8f1713548ee473f8dca1b6436f86e720f11cf62fe85fb0c911c8e2fb876504621cfa390c4530f791c7611181da8ddb4c9404945aba2a241c42a985510cb21b843c8455b8e2e03ac17c44e98b1a1a2c8df44bf8ed650b21f9c3cb0b921e421ecc57323490c3e0e88037006a0c5a186c5b70b5500260048a84860f07440338037006a01949e542ff8bee204a147c57f1279000e10682bb100a1fa43dc8003038d09f635a9160849f42dc56e41d1a12212fc381827d1c620a3c1878587060e1e8c0e181d1061a093c3788aeb0ab62c542f584d50e790a3e0e8827d061e1e8c0e18e310d0a0c1c12787230e062b6c14782ff155e0fcc1ec89ee87e7093c13e830f0e061c8c71883070f46070c0e88adb051e0bfc390824d07750bfe1cb86950d0a0eb44a989ef24e62bac460828b06fa2c5430383f50c290a3e391824f15b6074434a849b0de60fcc17f830f049e0fcc4f7872315b6074434a849b155e0e84147878b07c6287c57592a7078e38d2147c231061e0e8413e87a30386093c56d81d1060e38c438186b9051e436458a82b70ae250e4460918c87e7)) (q (ReplayFast.packedGroup 6 0x33a2187c0c10f69014e2fd8601040e08246498cb120664a5c0298bce83e30c743e68c370226035c07f8cff09f617f42ff85010a0a33ec4468cf4817b31c405bc1351999014e0b18cd6800303440008323185230da000c30f01a2078c05b80010346324c1a786fd0dde04dc09781290eb2307418b92a505e228c2000c2270dde0004039806500ba21ac39e4001869e19bc33b80010626010c0248cbd19f22fd425b8ca519e900061a780bd016e324c0d78c7301a2000413f820b0cde19dc220844719f233d467d85e100a62f3c0f880bb17ea01f425a80ac83e300fc3db886d13021fd40f84053807e4b4c02987ef10da26040f8c40f03e10c4e11380d10cce1bbc39e87572462302c3be40bd844e17f42ff86ef08521cf43ab813719f210ac67a93710a6a440a05bc0d104160d3c0f1803f0bf6180401b821f252e18c45e7812f0056014c885842906b201dc952890a80a7030467c4001816e0e3418783c1000231c4068812f062500061c683c1061e014c105803f0bf618041ae881b103e1fbc0f68001035e459c64980bd252e2f3a1e0c11102423334638438d816e0c741918c1b186d0c4e67c834f0dfa17ec30086ef07820bac1c680c101762f3c5fa9297055a0c4a029c34f03c617ec2fe86ef061e0d6461b92a50646014c6808755152218cc5494053869e02dc1ac8c3706460c3c0298051085219bc33b86ef188a1d5c0998cf9078210ac1758cf5071a46bc355435988521bbc21740b7869e1bbc3188359064630dc05b8429085f10bc6808c450eae425c67c842b19e902de1a7863106b20c7c674871d18e202dc60e8c9305e2047447c820b007e459c40f830f06bd02de05b80bd17ea2f3c14c807d016602a2217c429087610bc84b8cf48e3b0d3c3188359064644cc61b46318dfa1bbc8198315182d0d6660e811d0416324c0d782f103da1fbc40d83588783082c60b8c93035e07b43f7881b078231c4318871d183a04741ac471d982e324c1e08c710c62082c0d781ed0fde206c7e78c37022e0c3c1ad463185e233340978c1c878333e40618121192606bc639820b007e07b43f7881b0f56319c1e0835c861f0c3c1e0c739188a111c3a28cfa871b33e4105803f06b6206c40f87ef03da00040d791671926319c2158037043e434c67a432780fa4c8a187c7431a010ab603e809284b319bc12accff0f361e3c00641e7961a07144f1412796461e8458b400d84aa096400683bf061e287c0f38127190a19bc33c86fd055a0f0c557889507190c3e64283cd0019079e642800d079a287c00683bf04aa19bc33c85fd03ce431c15682c10c61079e00683bf04aa19bc33c81e70582272415641e784aa079c12cc327177627120f3c1e70dfa1bbc1898127001a0efc3378679055a036c15a4127990a00341df81e704aa19bc33c86fd0bf618043778007115a2abc1e08127061e25f41f58a1f0eaa0c9c38e82ad056a0c5c0658258824f180400385fb03be049c00648ad8c02001c2fd800d077e243c0ef81278dde32140f3825507d6049c3aa862f1912326418f8327190d096637787550eae04cc6dd40db915a0eea006c255150a09541f58259143e44c400680db12fa199c16090730dde079c3aa875720661bf49188133062e0ef25ddc5fd0c0208640ff4a6581920aca4e4c327138b19bc33386cc86af0b4c118920e801b0d5c003825903ce1bf42fd86010dde27143aa91b90eae191c38e8317026643a40069073143d271612a83ea935304dc6054357800e17ec06d839703ce095452482cf164e0fac4f787150d124434317900906ad0c9e2fe860105db08740ff40dba1ce0c9c06d8cd2824f29248298b2681b719e437e839303ce095437e86ef024e30c406d8c1b0629036e06d8a48824f036c0f38cb504aa1bf42fd85fd0c021bbc1918c9f03fe431c10e831319ce1d5453240db83ce09542fe8601024e327c0ff82030546431c0388bef182a036c6188187189d036e06d8106824f079c65a835105d609542fd8601064630c44d4810700e2049c0ee82ec93530bac0f38cb50bf617f430085ff0dde036c1768c4f26ee077467380750c3233642108423212e421c3ac8bab02822b1a193c3271232001c52483a513dd246652483a916650c9e0f386fd0bf61804377831312321c740038326923309541f581e7202509662fe860104aa09fc101825907ca328a21dc435087633ea46ec5fd0c024ca246ac1a1163d1ea6281886c8f4b108467a41e783ce41aa27ec305269d0c9e33c86fd064d0fae0048b30864f0e4c192caaf07462cca129c7131855079e81785cb177a1d4439c85fd04aa180411481ff0c5e094c12a866f0cee1bec2fd85fd008a010c02488dd123227144e584b70a3226744d9840f1776340c6548bf91a0e30e421b81e7017613f4789832711aa1c343d24253a2622ef432287510bfa0954300822903fe19bc1928caf07d604c487890a51b7a4a640678c87193e094c5e343eb8bf617fc60893732106329a192d107224217ec3009131143e0b0438e89c90bfa095411481ff0cde19e415a87a9177a41cc317834f0dde2bec5428b2712f227bc19483250e2636ec1b68c3d149230bc60382f307d51ea601f8bbd205e172c3a887390bf617fc60c8c8f19de33ac016811f040e10dc3d48c6d01864dcc02b8c1f17891ea65de875119de44c432282290dde) (q (ReplayFast.packedGroup 6 0xe5c2374357878a0e841ab44a3a442128c83e449f8d1e45b2183c49f12e10a9e3f78e3512d61fbc3928971060e0a9c3b0806500c6019c03484af0cf2250449b88e306ea14744a690c3123919e65f088de895f25c418386790766238a183c971054e24dc1ba894d054e12bc4b58759038a1fbc0328063006a00dc0338069128203ac2b983071d391d663ac896a86eb1a7c019803906e91d6649b88f70fde07448e389a2895f1b244ae437588b2164c24c43078b2a268a153c9710d9225744b58be111c61ca41538375060e1d64484437587f2019c032837511ee00dc01c81c51faa0d4448442a78e52019c032806300d20a9c473896b0d922574257894c91cf23ac2c488e691d71fbc2c888dc91cf239c474c1d12971239e3648be1006600e447388df12862402473c0350072239c1fc80eb1d89239e01a803311d6022c0758d5291bb268c4b54295852a0d22456c03d23110c1e16d8306912b17dc5b3481f9d1e362c0a58f3a9037063c0c38ef88feb385c0c58de28cf319e44ea47f19e6e49ec77947efa2ba25e23e2c5af26151eae99a85508f4b3a44a308f3c8f370ebc477478f9a923a1c0a28e708eb30b5c48e472980ca018c0338069128114761d8851c8e3b1a1434688ea8b630eb447743e787ce26d42d88990887b1c4c8ad43ef8f1e352a1f3c5a70b7a2652153c3ef054e01dc45a89410e3a10f439493a507ce25fc2e489888e531ca42e485c513611ca64cd85c713190f9e26e87290b920f9c4cb926f124a158c1e5813b0cee1d6439d88fa87cf0f9c38e475985a21c5c2c3868b0f351ca645a800d0e761c7401a8039116a516c2c48729139a16443648ec507f2270a39dc1d105b212fa394c8b5120a516c27483a91172230c85187db24de24c409d94d325dd10f61f79087054e01dc21e85c7128d1c760198039116a1c7439d85c70b6a3ef44d68949211223fc3ac872917ee260a3cdc39d22fa0e023acc45f0b261b2411c8983137a42cc474473b916a1c744df85af210e26c2394c4690b411c7638e85c90b6a265238ec99b0b6626fa364c71f13b919e60e882d9277d147611d86a118ed10f645a897887df0a9c03b88b5129a17044bc42a7916a0a9c4be42b5808e010c33f867305690a9e15383ef0b8e17244c743ef8092011428e84dd0b8217244c942a780921ca2056c0ad0d2a02b49638691054e3c9401f8f01087a02b43488ff31dfa0fbc6b6847511ce261c12886051e0a1b24795443d8d2e02b21f7c03b1be24d4c34a80ac854f3c84149c43d0e7502b601d8df1007e3c049638c43188202b40658293053e0a9c052868107de1b3a149c03b1be202b4065806d007e3c0496382930cf20802149c03b1be202b4065806d00de00fc78092c71886310438e82931c8e07f433cc6250cf11c7601d8df1015a032c036803f1e024b1c33a81b903fa19e631186ce815b00ec6f8803f1e024b1c6218c410cf202b42598e1c815b02b400f801d01060214877944b084119e601d8df1007e3c049638c4318820a7c6b1829301550aee14182ba8c67287c318c3cb140d186686f879307c1180694781d10615039617280e48b5b09848f6452b8b4242542cd44f789ee4154252905089ef12a4253904e88772dfc5c28ba2885f291c3ce8a44885309ac1de43c19686145a1c6cc5b028630920f7c437098e466c295400183de00021acc66f0cee12e2193c4d309ed0c4e06682b2855b033415641ef83de41aa156c137034509663378667188a1b4212ac5ad172506be0d78d15094a342a0f7c5fb0bfe4dca0d7c4a70952340a000c001183a1fac62a8cff031630da0d2d41d219502f6333933880a703240d24001a262014c65d811d0cde17f43008c210002329c433825480a7014c3f3802d035e329c01f81ef017a32c410482ad18e2046c12c827f05062fd464582ad2031096612c91a6855b43540668bcf02963152112c0cd21a907c606490d4817b02f40f8822517ea033c62a90d502ea31c2112c0b718e20894156815919ad089605b8c7103e3055c5e741ef99f217ec30080c5017603046588bf5179e0ab494b832719ae324c1268c9680a7014c0d7c8dd06760cdc61b81ef19d1014e073802d194e00fc0f881af186e044c02982590f6a33e40608bcf0dfa17ec30080c50176030c6588bf518e2089494b82ad026a434212cc4290bf617f41e08cf883df065c67f41af83e21f14095825919d20e342178cb1087606bc5e7835917ea0a64054801b020d06be3e2825919d20e342178cb10c6210a4034843b025607c49ed8045194e00fc3f8802d0bf6180494b8c93035e081c0f78dbb1a02186467a843f19f633e408f83130f690d663e2825919d20e342178cb10c6210a409581f127b6329c01f802d016a043429c8cfb023e0d62318c43b044a418221dc5fd0bfe01bc06580cf17ea33e45e792a9093a12943d2442f994e00fc016866f0cf217f42ff82b7041210bc157843b0c6201bc05280c9084231c467c8cf502364d72318c12b03e219e433782b7085e0abc083801b0156043421d8ca7041200fc016863119f6047c3da843719f118c63378677202910ee0628cf8885f096467481f10cde1e4c1f243c1886e319c67d875126790e3612c8ce903e24cdc13f83e4857b031415e4259877e09621acc0530f690c4e06180c118e243345e741f18cde07c419c825584aa) (ReplayFast.packedGroup 6 0x253634b8cdd128e452a497c589005600c487191cb1299170e353840f0b8624ba2bac5c701fa450c2ba49558c7a2d2a2bac5c7217112060158031089e15d424047d98ae2253236ec7d909aa2164a2246db8dba1b6c015802d027e05bc9b087d4929b1354a224949805600c49ff460b8e1a182a18dc12b0635003e0078cc0928f003c6dd47bd801e1ef231fc00f0c7d250e00793c69283003c8144617801e185a49dc00f1d5124de00794268837003c20d4931801e44b2492c00f20fd247600793189227003c6da490f801e381a485c00f17d92426007891290d7003c4354905801e4682451c00f11452406007914091ff003c64d4027801e009a03bc00f00ed23ee02e81a291f326e44d789990d3a271a47bc6b528f123be38690c484030804908821d0eb523b629a85ea91d71bec37b86f121411b0e27184dd084d1aee36186bb03f9239e38990fa8f171d8c3c54495892a4bb20d5c13503550aee05c82ba91c71bfc87a48df8d0e5172186c5cb06190a2e387828a91bb194c90a48a78e1e229a45dc69721151e6639b87988c8319f4320475983a21d6233cc57f0cf122de37b837a845f1db4117463187a618c21f9c6ad07e522a638991948d3b1aa434e48958d0e464a449c5bb242d1d0e38b874286af11841ab487185ca51fa433c1d1240d214e0e891f68fdf0744979431983a20c6218ac1d1062902b601e80ac8f3704c4099875a8f031c4c3c0449b8d2a126a3ccc4db1cfd190633686408f0b15dc9344759842e4f22284c3d30a111d0e16892588e7b1c5c93b4729801e111c11391a087db0fb49b947238c1e188c650460f83a2183a38ec33b236d0ae6533900f13f60ae45da46c98b6a16cc57546b187560ea44e946798e2e4a22331c7190f0919760ba8dee8c2b3c8c2528f248c0f027c45d460191064bfc44b45b1949a427434a84550d6e17fc2fe800126e20fd425b8bf7263e31ec160926089f31a5400083f5263e13e412c8073088e181a27cc00f0dde089c4af8dbb10d614ec68744f7801e293484e82270d6e11545ff84b52746032c22090d30dde1bec39e853b187a145a279ca4d213a089c34a86b708aa524c24880cf07ea000489c90930595125635c90c70c761cd44068ff2883f04cc87b8c0e862f074418b41ab97ba06aa209c1d11f9d0d9e34a888a868b0d9c1a24229801e1d4c65b822923d50f9e1a5924f068d0eb6392872d17510dee099860086eb0d940e882e123160c5c1d68ff284b70e6411882d1038a1c5434488c1117e22e43d3880b2146096c17c814b07090dbe09584cd03a20dba18dc339063607442664357848e029c043430789f21b6c2794287801e01dc83f82270ea908b6348863d1c3506b61a38867069101a63878571222a4f42033ce0b050e3e4a032c67f0929018e38a923e807308b40e283a5210100d627b8e451c921284721400f801e42444bc40338ec6198a014c6b7260d003e00789710ec206b40328063006600e403380690d9223b44ae86af0bee00d4471822d0d120c1c49b837517ee00a44a0894d12762554229911d290d0c1e364895d006a238c34481ad11da08b443885f70ec20194031806700d211e44a0893b0d62220444b862f0da500d6032806300ce01a4a6088f7060e24dc1ab895512820dec4b583770d9225741fc8715006a00e42c480eb1d8a3ac42c887430e8a104c4a6437b86ae2554364895d060e24dc34385f70d2606b447686af0ec24c3c932847f072e24742c882350cc625321abc6c912ba0c1c49b94c111ee1c5434981ad11da0194031806700d21e844b5930f24ca0e5c445891d12c60f2416888a91052209c8c1837d10b2202c469894124b222dc2e89068860f06b4476806500c600cc01c806700d20dd45fb80291282253449d83e709aa114c46e930f24ca0e5c48e83c9046a224a014c595005107ae38c877e83af03ac748400f801e1ca201bc6b3083d004638785bd114d003e00789091c6a252447b803909d61dbc008895d0d2a1a5c49b84a311c5003e0eb8067035a003c18e81fb0ede00cc01b80390f3a0d5c183896b0c2a13ac02c8011126e25744b1869707f207ac43888e31fa236641288fe486af06b447641d783ae1cc43b7876100721e744b5894d11ee13ac00884d50ae20b3c4ae8697112a238c45f922083af075c387876f035a00e43ce88ed12d6247400884eb0b621a544ae88e306f624da0ebc70f0ede075c008894d0d061a5c2b8835711c5075e0eb896a8a3b0b3c44a44af8ae21c3c34591151105128e1fc8587094511be7498ecf0bc63b4a1d0c6850e1e0fe42c39414854f41c440441ad835a2f8447141ad8e520e84364895d0e260a9c3f7806500c600d40198037007211bc49b8375273625344aa8567035a2fdc49d86ad290e114c3d88723123a1e6c47b81c501d63ae43cc446f8a3a12bc23789088a3b0e84364895d054e1ca41cb90b3073e23dc477891c88df1ca41d086c912ba0a9c4a4846e895f12bc48e82310e520e84364895d07f2000438985f7054e1c643f7876100ca018c01a803300721cc49608a7d1052134426984d506fa19744a3894d112e41f449d862f11ee44d425f910d035a0bf442944af8e520e84364895d054e1e6c237d0b311ed0e8639482a70fde00e44b8870f17c213ac00888e30e3a257434a89370b0e0fe425188f7129224241ab891d11de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee68188ebf09de40ea019c39f00651e6e2da85af0b522e5a3c2d4a30ea51df61e883d313fd1c8668c81fa8e0716cc2d78b5e8b6f16d45ad42558b6e0952375c3f91d150f6e09f83da8daf1b5c2f285e720891b5e7d985e11f611a3e775817b1c090c3635687911e3a1d0c3988a8a84ab09541868ba4806708c434780328d37022c2d8c13d0f0913de27b85b1246d196e38b8e308cab3f5c80182f11d6d193649e8eb68c7f4afc7f986008c6f0b740ed4609816202bc00e806d03f50e0e0e883650ea908d611a83c907051816231863e8c030b641b283168b573a240ae8d4a8ad30e94075808b0f0915466d686d08a9b13ac59344f994aa298438b8b8881b300f406c842d0a9913ce2b692d0892b196432a94ec878b25cc50183c5140d1066335867309124c949b644158b821542200c5fb0e361c021edc1270b4e474a1c3c1270b4e52b2195c60123ae468a149c64d1195049e3cf8126835318dc38d8754824f06a4359869b00b218ec01b8387065616ac09385a7143a32fc0fa849505262ab4880840085270f6c9b28ad9164a0a4c32d440183521a6c02c863b006e16ac09388d115061cc45258ae909e6125420c841515b208b42008569164a40fc7ee860520950e1e34d85ab0b4e23443a186af0f221cbc59584f9006e102457c85670ffd0cae34d85ab0b4e23443a188030ec21b5c19586af046a1e4436f87310e5e2a5454687f91a121a0c3908a8886571b5c2d588d10b4e0cac3c8873115050cae35686550d36182402c81e30c761b5c2d588190ec21e243be8387140a136c169832b0dd60d3c38187548efb1e2434d805903c618ec36b85ab103220ac39a8a8313da0b4c19592e9069e291c0e887548cb715a466d46098dae16ac2d388d10e8620ac54a87310f22196c30446d78d3616ac2d388d10e861b5c4048b2a835316ac0d446d78b4e234441586af0f221b8c926469b8b561a6a304c2d3117916ae09388d10f42203c41586930efa07442618a4515ee46ec59187030f060e5c075860915560ec44f581c521660be456b86e309e61b5a093c5ab0f361ee43bd888b024e169c3ecc8d10fab1d0c57a47b98b564c3c3cdc1270ec71e8457b46d794962b9a34dc5cb0f0e3faa2d5c1270b2f1e7c57c44f9960e34245744387944e342451541a98b4e23443a18b2a824f04f42e5854b0b3623440d4854b0b4e15941c3876309f2172c2cc87a1101e0ec41d7859707fa1a6c09387130f35165e1d783970b4e23443a185ab15ca0ec4526909d044e0b2c0658bfe89f3152c2e585990eda091435c85971b4a20d422a8a4d213a13e42d845978b2e0e5c2d385650e86172c92083af15ca16ae2d385ab0faa13543a182f70dae39d452145978a96172c2cc87b90d2a165a3dcc5fd048a1db426a85650f42172c2a587870f72166417b883525551ee62cd87870e621cbc3dc849d0d7e17f412284811502166422d81f907aa42c23dcd2ab1502453458247638f3e2ab446887a115561d0c1fe8aa88b2f1afc98941a9870e1e842e5854b0ec61e7c0d4859703520e1c3d0883a8353169c46887a103521ee498792790d261dfc381928d2176203c2e5879b9436049c52289eb0d5e03ac0e283a50f221b8c17c41a9870e1e843b1879f09aa15940d482f70e621f643f1879b15051f663cf883b158a32fc53741a991a20e1c2d387a10ec61e7c2b2923b10ea21842e5854b03521cc43c886550fb220ec2cbcac506ce165a41dd30f15551f6639884d50ec21ee4987869324f21dfc38186eb059e29123dcc5cb248106a63cf85cb0352166c3cdc7e3261e2a020d4c79b0e5e429c20481a914d51e6e13f879b158a2ae46848ab28f371e6c9878a088f374c3c55b8ab1229a29b23b1c8d10b4e1d0c3cf87628e871a9c3dc43878b4e159426a88d110561d0c1cb879b0cb61abc353838705a20b4c3cf87a10fb21d8e3b18b2a8fb31e843ec8b2f1506202665f8a1c8fb31e84349930f0efe0744522479b8aca13542d388d110561d0c1cb85cb0a961e44371872d0e4a0e1c85f82310f36166c3598693261e4d644f5479b8b361d8e9878b288e871eac1c186e310751c3642b88090e2e03ac3a192f509e91b761498b450886145236dc6930d95182e10b944689031d9c35986930d010ff6349888a864f1af4a27913b03ee0c9c489846121350c9e35e944f12810c263b190ce83ab19e438b84d3286100c636d896900620c220b7c5351aad00c6015802d0af20c9c0188935090221043ee813d02dd00c6018895b064e15e40ea893f0e1e473c3ec41d58e362364015802d0d1a2384116863d07fa0754369895d04d2099c03b879b1a911206345848080631c34018888910ba1f6449f4031805e00c4342860a8d8718f48b143098db60c24193c3a907460eac47a891b27e22382184c9690db624fc4a5870f0b160c2449a868b0dba1ddc49c88bf10b2511426892a2861324fc2c5870f12c200c4016858f274a25141938859117e23bc4ad943d224a1c6c49c84e50d8608b431e840f06123b2236ec68b129244a43bb46db92de25a438c939b125e24fc47086a124ca11fc3bf85650b22252c1cb802b005e1b6c4918895125a08b431e82670da51b6e015802d027e1b6c36e816e925f4e6c015802d09864c3c2c88397127e24d44a5868f0f0a24bc09f871712360ebc47a495f8d1e438a4aec2c90da5) (ReplayFast.packedGroup 6 0x11ec82a4a67a72e0f920a4cab714ce05240af8d7e94cf3cfc0a98d8e942302ec05a8dc482c328445338f3f02c23e1a533c14702aa3f2a508cfaf1eda052481e4581957616045088e91028e39ea508ca1102aa39aa2c0cabb14ce05642c04abb95763a1c5088ebc9577299c7d681431ed5246e55d891b1e7e053c749491b9236056c73e4abb9f0e3b540a18fca8997132c6404ab9990634840a48c60956f372c7c381451f952ace559814702c23172559cce302923142558cce1028e316a32ec65d11622ac46b781651cd52ac60a9814f1a85187e016861e952b0c440f04a939bba34ec0a58e0294c3053c5304a91803a06e46484a279522289c0bc817f1dd12a4679e8ef703163f2a546cd6f1ab6062c6c74a8b827604f455f4a8987760ee41388316937b007c2014991817e26423d5c4d50f551b064de8e770d823ce24dec9bd0d8205146a749bd937a3a3253ec39f074627b2537c01d05d929b6568858915e1299e0b38a11029e3cd2531c6a304ca1a02458c8b10cba05240af8d4094c305940b38d7494b70a6485a49c9939a27247d64a5581321e3a525c0cf050d24fe04a8275264922ae13593e29133088c8e84823927e208c0ba81731bc9208e70581871dd91e9606582868cbb22ac3d240f7913203dc32e8822946351941dd4a2b9d9a370c0a58f7e944f3e1c0b98f289423056c0b081491ce1282618091d0940b214c4dc49cf946628e451782d7148901963368064939b27344e78db1028a3daa4ffc15502d235ba4e6c14702c227324eecd910ac525e686381bb062d1fc67fd8f9702fe3c0a360c14302ae35e231bc6670cee1242188c3150c6e0c422c3c23d11fd16060a68f3c8af715ec5688a5b159515ee2bd8b1d0b0e2bc22bdc57b0b022be2313c6c10c4e1fc24b4c03d12f101d603a896893ab01bc035854692d301c42a3489981ee3ba235dc1b30d7509b61368898915722c473d81451aa51e3e455878f12d2523473549d183422a92146c28d178630245df81431781273e0af81491ae9089e11388bc939b05746be49c99b1a054479e49c598fa31a40aa8c4693870a041428e0884df0e6c1d48aac84c309841378680914b46b404a4115822a22924dfc43f084909ce1318272937b052c6c449b9826646a24dac9eb13ae45544ec43299e0e400c1948fe693633dc4823818f1c7d265e34c932086670ccc0dd4979808225e2452c9971cae045c74247f1884622920bdc17b0fe126b60c48f349347060c6f049638972117625d845d084512a6254901a8fe31fc44b18df303263b5a4cdc17302fa05fc7ba47f99e1605e476d4115823604522ecc5d90ff1265e08e811b02263bba45ec043117905ee4b1817b030205f46f04995916a42dc94142a1a1be0a841ee4991816a030471241218fde52ea08ac121022a396a4c6c043018e01da4c4cae916561a7458949879426284450c869d1419260e334867b092d034e05280d2863306ec863831892f300ec6f6497381ae03fa4b8c281050a374a4b7c3c5143d177634a916a878325c41e085dd0b9625e22eec5dd12dd1e6e37b8129026e145a1e0cd1707821dac3b385cb0f3e34aa1e0cd1707821dac3b4897e8783345c3b587690cf619c42e584b5097203243cd89730dee0f024bfc5a916e925e63b3876b0b3525ce28885d11a2125c64b885e7167925c668b85d918f125be2ea8d2086370c6c3b6876907c125ae14b821903f515d6397857491c70ba447148ab8f1e05744554969829a05446a1478f995a1e3a0bdcedf1e6e05ec6fe496392c606340bb81891bc5258e3f8817502e637aa40dc7f5103605cc0bc8df0925b24b449747f592c6206c3fa49639be63b5c0ca8f3e92c3068451f495d9b3a3a940a58f4a92b73b6c72d814b1ac11d06a0787008d07159c3a0454f8a6a17c212bc71724d508ce0e885fd25e106fe2e085710f3a1c3c25781bf0f3e08cc3d888c311a21ddc47787430c96204c12b8b2916062c640b78b2084af1e7c12b8ad715a22b340b78ad284af0d9c9a18b22846717042b8923c837f0f4c1e583d10f3a06fc5558a8124de286a0dfc1bf0e1e17041e98571241a1ddc4778682837f0f4c2e084af0ae21354116863d037e256c119868d231a230445c87a722a2153c33093bb04ad08ce4ed823313a1256e1e983d1077e1cd43188a030da6099c9d546838d061dbc8c794c3142d252e0e894b49293006c0544945a5ca4c3240dc17510352506269843c927f37dc798817b1db124f69779085102510f62c4843c9273134c39b9228926b39cc79b81571aed07fe7da8ec102863dca0ddc1bb03fd03de07b882302e605ec701492f9e7e179c7c0492d8baa176479c49239ec639f41788f42923705240a18ed491eb3df42f38f3a91c33dbc7b884751aed23660a581451d1122f60658076912b22546a780bf1d4d225606080c51a89222609d813d157521763cd90e0908321046e58d55029e35fa420c8411f0e059473e48418296054c76a483b8b0604ec0d089ce90331cb48d5434b808a011c1a5470d8ae61c323a0c5a902825244921428f83420a3c09e941b10f510460d0813b08221d02386c2d109aa04fc9b0870c901f06843ef4809a51e46c2401c7132132480a3ffc16302ba3a4a326c7130e2e298a2d5c5ab1b0a3ea40b18e888b5719340ac85aa8ff3179c2f290628fc736cc75f81571f5d)) (q (ReplayFast.packedGroup 6 0x1e944a882c285ff04fc49642f78a7614e43d2892105870a1c0bd82c507c50a2e16182c500ed097e29c853b03ae0e841dd82350f3e25d211ac2c7059201da0ebd09103ad0886342828a83af075c578822105ee069c38c84bf0ed6137429d82ff05ee0884349908703ae0e5c8af8a9f15ba1b244078a0e8443075c57881d70b2e2bea0ebc2f709ba14e40eb86930e3244dc8438235060e214c1d8822122be297c3b08a2515a22b8c50a8a3f13ca097c58b4307846a0bdc0eb86930e32421c25f82cd0eba0e5c1838b19154a190c5714307963e08d617b81d70e32069c25f876b09ba14ec11a82ff8c660e240bd80431285097e22593ae846b075c349915f078e0bdc0eb8235210e1b240d381a11f6d08d638c84bf226e0f841f1833d0e762f4c35c83b526ca06dc45d41d783ae0bdc26e876b072e2c7c58e870f046a15ec56894db0d162b8c3bb85c90896230445c9071245629ec12f8aa505c24a6c369425f87961cfc12f8743142a32fc58c423583ae2c7458f82f709ba0e5c28f8459213a2b8c2e48235154a214c7598a3f077a2854893858b01d60f4c3598b190e86233446588590f5a0c1c47783f509d62c5a11ac695079604ec11a918311a61d743a18b18846b227c11a89e521b628520ebc38705ee13741cb854d29b60bfc3cf88530af61dac52385a1034e0dec3fd81d685ff1e7c3b08aad15d22b645e886ad06fe287435c9365164a18b417f862f04621cd44f6437f8982112c2da809f243212b442186e306fd15361c382f70b6a42742a6879f05ee1374429876b06f6069c52387fb0e9115362da879f072e2ab457487fb07761f7c86d8a1c870f0bdc1cb8b330afa1c3c2a68adb29b60e1a2a6c2f709ba0e844298a490ed642740d3837b0d9206843a444af8cd619cc368438795d61a2c2608777118220f446f854d10210bde1c384af05ee3e7c2618599213a2bbc57886930eba2bd456e8bc1034204f439686b90336283a17bc387095e1db41cb85a509860dec1d78599034e0bdc58585b503423a4c0758a3c85ef427426a865b0d261d74261856516322b8c5e0872d0d720bdc1e98a148cb7427428f84c30aca196c5da8a368cb7521c3d8812707a62f1c32d45a5870e12bc2d28fb9161516961c384af072e16945ee464f8d4e1cb432745a58b4e147c0df85a517c21adc84e8ad923464d9459245a58b4e1ab4a4388770f62211c468812724560f4c5418a1d1b021ae404d8cdf21b22b62257cafb0eda0e5c257869309860dec1d78599034e159484e8b1f0b4a2f3c52e81a10b661d260758e928b4b16945da8a508b4b147c5e244af962a147c26a84af17621c3c2b8856716d242744be45678ae21c3c26a85bf21fe229c43a868510b22ebc27883f509d512be2b385a90a3e2ccc257870f114e1d24342854d87ea15321c3c3970b4a0e1c7cf86930eba2fb455a8b7d10322e0a5f6cbef0d261d741cb8a9f10322bd21c3c5a5072e0e1c3498bed16161d745528b1910331a9c40c4bed8b4a2fb45f7caa30b6a069c0d0813b1e7d2fb62d2838709aa130c5f685990986159484e8a9d07960f6a5f6d4870f62049c5e383c6870f0e1c5858be9872e2f760df8b1c870f3ee41cb8bdd17c242740df8bd1070e2b625f0c1bf15d12f76a4387b1024e1e7c5e8c3cb1559169657d85a507412f3e4438b648b4b1a4c2d28397155e2c54a21887b2306497c5e38a1e8743147c1d044af963e2ccc58a8aeb0b5212bc84e8ada978f1ae45e0465b8cb628025e2cb150cb629225e0c6930da1159e2be8566977f4b6c368497d969a1a2c3bb88bf10b213c41fa83f909d62eba1b5c36b00ed1d2626a90fd290d1b0e0758bd48b4b221c57543a1963e2bec2bf8aaf12fa0e5c1dc83bb16661b0c59388ef1172428c1d0876b09ba1cec3028a8527521d2450f43a19172454445f885915f62ccc3878b1f0afe166c58a84d5074216942788adb15d60fd42ee4bbd8d0a229a5dac0eb051d190e39688b2844301ec38d8691176a08843214bbb8d0a279a5dac22d0e3613ac50491e29753087c504425d9b2209724d1cc9d163d25be022817a88af115c24b47a580861e9214ec29d2169115e22b9422903717547e147f5831e38421e2c3c51f1a25ba347c81b0fea1a3c0bf89a2974711546c84b979726320c624818f17d12e4e5c48c6103062f925c4c17502f2300a3d5c1410f552e1674b859a967b2cf46418c49032231ba5bfcfe316352dd649b834696cf3e040bb9046893f162424f48e78ae2239a5afd3f527ed22c60cf88b091c70b84471431b86720c6a381c5b50e05200e2b7880296b716f48e442bb84120aea4b9c11312e504e63a88138883319ec20c44818bfa12025a5c6b722e11ef629a93088d7736ac3de4217842e1aea001c02f00052cf659e8179030a314a59eccf302ee318259dc1831c052c0e3e18a8492ff2d842da897e8c67496c26643c78c6618c41e38aae8bff4c942ff4ac58ece14ec266850f2119190e38d86430ea92afe51584a715252aee11c83b4956f2c6c7f78b8694db2adc5364ab989760d6463a4ab78ada160c2bf8b3a8acf159c5d64a638506365a44dd43d1b22157a2ffca632195059e7d78fcb02ce3a4a239c47320ca372c23a905889974a9c645935324c2115411c447b8bfe17f433b866f11350526265814915724b8a239c47b1b7e11cc6e2447b88ee) (ReplayFast.packedGroup 6 0xec6f44ba99f523d940a18eb6974b0e6c5524b9b9ed236bc0a58eba973300fc01d8e1e97072f2c6344a9183662a420b3c167207929ae555835114d51eee21b87ba84bf097c5734b7d9bae050c6fd410181ea03cc947810096eb10dc2974b6da076140c78c4b699eda3afc0a58db28b5b033c2d692d896c3052c75e4b4d825e4d125a5c14b1da11c9e3938bf0964b1e845224aed95d6103c596442b885647ca562cacb0116277a2a6d2950a9a28ca55ac163207509b635b84550ece4c3c003826d213909be1378a330746291a282c4ff0a0a3c5253ec1431bb90fc61f8842694c7136c26a8aec94bf4f343244a2594722bdc1a88a74940b27dc2de85b98b722b7a4fbd1c915c127b634986b708f2452436549a98d6e49845ff84528fef14f44924737947a29e41a88b108a3b1cdc28e44978d2a125a183c0eb060d155611894030fee45448518cfc8067113c019839f0aa925f61cf89e28e1b44f41da46d987361c322aac6d90aa907d612181f492eb0b6418b46df83a21b7a373c9090be11b9656582d714e116362c5858d15951b7e1b587568cbf04ac97345558dca1b7c373865f0aa925c63ce8b10839347840e4496f955e1e74555425384a62e6a4acc253164d25463ce8ad6927f1e74582493595d624863ce8ae6921f094c5b648dfa06e40d42808f10839307242b148d9881e22f2460c70f0e2228e245ec733257e446c975478b97ee03ec5a547658c7a1d6a1a6c8cd119648b43c5421b84360d3215ac46508c60ad4013465f8eca197a45dc4d3256d2286295855c8fff020424842ff85fe1b423f1c76d14090e361c68c7c85cf319463442dd926a23646c281431a9507361dc83bb05ba073418b42498fc61ffc6c781591aa9002e0678269001506f612482e70379227e7aa8da102963aaa437c6710cf612e22ffc6f10ea90ac6158915e891f123c49f8098891f123c2ff48478ed619ac339845927c9177e79a818b1de1165e2cb85df1f6d210e28084ff1de920663008f37032e3b5a408ce0f031e3cd2407c34b16e91fb6349929c8fbf092c04347ad805a00ac6a44749a7d622822ecc5d90e91176e2ed868d031237c22ecc5d90c591d262ec8fc90baa3f0239fc223152917ee1e3868c8bcb17942fd45db831a1a3222ec45d0bb61fb222ec6b709721fb431d845c8e6b010401d8e4a8b2f177c2cb468d9c823dd40c38f1e852b0a541a3468b8c76244232dc7570de60d22321c119023e049472d431585b20c52319c3cb153506060c0817710dd06067ba81811c09177e2ef899b1dd6061476f462d8bc217447e246018316064477945fb8bc23ce22efc17702e63c7a2c3c76b08be161c25b45dd92620c522edc441097517362db8b990b8a2da22d2cd8302a63cd22cbcf3f03123be20b3c16702b23b522bec1d125e115ee3468bba83eb07d415745678e32496a293c9e707f2276a292c52515da149c582454da52a0e7c4e945258a4a148457b45398b162bc21b6c5391f8d0dae1b6836a874b1ac44f683a5148d0eae53e89d907562ab211ec23d004d14e62e685388a771dac8ac45398bb6177c7e444c19d8640441788fde896f1a5c8a244ad9eea3b0c0a58db887171adc1c5909c88a7498404b8081097111363f5833c87433b047b9814b1b6d0e1e04881d6867b0cf47498d8f02963cfa142cdc51d9e052c7c04281870e0e8414082851a590e865318d34870f0e1c0a583a105020a146fa43a19bfa0a0c7a2438792e23a841418dd8867b0cf473e81451aa90cf60ab81431afd0bfe359828708990966337866704b21b2a17bcf2928aa3e1a143c4470da5097e5398351146d075e34a8bbe817b075c37d8ced03ae02f433b86fb0ac502f612f81d7017a097c29c81d726c619bc33b86670dde14ec2cc82871781097e12f895904be14e40eb853b072e4d8c33785fb0cce0bfc365862f15e22c7458b825315a1097e12f82f71b5616840eb853926c614ec17fc6770cce1bbc8988287a63e0a1a17bc59b04bf075c29c9363000219bc2fd8793001a1e7c57c8b2507f218dc56c41d78a7614e40eb82ff04be1c6425f84c30f4a26a419e82f729e20e241748c8d02f50cf66d5823485ef097c38c82ff03ae130c4d4853b0a721e9484884bf076a1cec16f8c8d05ed097e12f81d70a7614e419e82ff070e137442983bc870f14e429d81d704be0eec19ec95904690bfe12f851f067a0e1c38c83af098615942cc82ff21222bc45b08b0b147e2b8c38b80eb08a60c1a1c3c25f15e2097c4ac81d70a7214ec11a909104be2c2c28f825f17d20e1a1c5d3a1096d0e1e1cb8ba51762159c4fb84d50ae21c3c5b4918d117e216427883f509d62ebc1fc8b4d0b36177219ec1d70a7614e498b82c3046a0eec1da8719158a1e9434742c3808a010c347425f84be0cf438c81d7262e14ec29c87a505861a3a19ec25f03ae14ec29c833d09ba214c6d5837f846a0ef219ec1d704be10ec2cd853b0a724c5c19e837f07790cf61638235117a0cf21bfc1d10f4a0b0c07b433d808a03da183c4d529d50bfe3b688351b4a0e2c48742c38eda14ec287863284bf42440eb853b0a72097c38c84c30f4a26a416182c1046a0f8c4b742c383ae097c26189a90a7614e438c87a50ece0dec16184bf17520ed43008ac505ef0f840bd42c383ae097c26189a90e320ed456282f70e322b1429d853905fe))) (q (q (ReplayFast.packedGroup 6 0x281600092e2938b000487547ef80021fba4cdc00125352626000925a92bf000494e493d8002387206ec00101b924e60008caa914b0004884468180021a02380c0010e01218e3a18b6e879b0f34542481997263122099c133223e4c4220ac13d08290d361a690b88feb0f0c64a47e987762952391c40f1f7d1bf60cb8eee806704fc01946fb8116257a2d5c01f004a118c47f43db87b616aa337c0f301ea008c37d45578aae19ba37dc07307fd1bbe4c48b068d7f25b48cf46bb8f1e4d4c5be46ab94ee29e434e8a7e8cef4d4c04b80990d1e006c03581088cdf2e842dd8bac8ccf04f458a466380024d4c2d680970da629bc15746578cea23dca3242f59196113c17a46378dfe0f841f182a30691180685a825d8002032c12e45578b82155a055c7eb01ea03cc035801b09ca4a8c055868e821b137408643db87b609222efc3bb07562d7a2b5caf701d629122aac18316f9126622f9458892b043419e447b8bbe05e40bf8edc84b3165c12c881913363b7a21dc001199d0f6e0c281991842383a1c6c185103106061c68181032206140cc8df283030e340c08f3f031a385a1c6c38d07b61fd479b43db82f2060c6fe438d83023eda086d353021a1a3a1c3c001067e0f821acc6f30ead0c161f28a3085cf0fe401a410d821a3134087428f8002496c3a6865a851b2fdc0ec41eb965e07aa12cc1790c010956164838683eb1afc0fa42298cae125206cc11901b108963998862835f110439141618de208a2099c5c5127102f62b683da801f0f2c49e400d8ada0a3a000d131001e00040069102800344c4007866f0f26000455b400f801e000433786672262312c365400f8be244c4666800d800201cc12c40078a6a02f2000c001044a069a000c00f044a00041fa866702c202f400386370cc63f3412a4007801e08940b080bd001a2e0c09980f5035e1bbc3aa80070d76166a0b0c161051a2e0a12ac9c50ad62ac20b0c28d0dfa1bbc37d800f001a1fa423d81af044a19bc3aa8793000e09542cd8160851b1bbc00681af09fa1d520d7c00f044a1d44223800d0266150c00782250df61bf433386ef03d602f43f4852b05190036007866f0f26003411281af017a0b9a0d7c47b0b6e32046118c26801f1bbc3ab800f06b21bec37e86ef0fd22f0c5c181af044a19bc37787930eae0c14080885c86b31bbc3ab8359035e1bec11280070a550d660d782250cce3f3427e89c50cc610ec558428d88762ac44e240078cce1bbc0038bcf060a1dfa0d7c6ef0eae06bc007c28d00de016c0078d92851b089486441af844a1bec37e86ef051a1fa41c6859b1a1e001c930875306b2126435581af15c50e361128fcd1d8e0e3224ccbe317ce050c5ef422580020fd433b86fb0dfa199c37782250aaa22943f587e9140a17a424c847f102e347c61f818b18b5281637e86ef0df622943f48535044a19bc5e1879308f628140064bc39902317c0a28bd88aab089400083f50cee199c5e1849908fe15525e1c225114a17a414648a58be21bbc3ab81350cde199c5594303860609e2112cbc30bde19dc37d8bc30ac2089429a800107ea199c066847f0c6e22949a988170036300468f93d5032a30fa5e5cae9037e2b825e1c2250cde1bbc29e853f0cce2f0c0228a4b0da12f0e11285e90a6a11ec953868e844b1bbc3ab82250be10b9e1738c65188e05346064b8397962e0c5e18151188d2ace66686d08aab19dc37d8563102e316c5eb814b18490e7e1cf855484d309a498245ad819e16b46624155956631fc624815518d530866e881631a51000e1288002956f19bc33386cb1896343c55b4c1f8d6a298260ed34314c1306609e813b154510ae252842a85af2b9c16b8a9c982f1b1c8064c158d223fca5d8c43717612d2e6e38b4b1f0530463b69440981f1a4499049ada516041a47ac77b228d086e10d834682fb303c0be89ad1de117962f288f48c2f0074009801b0482185a5becb7d1c1d05f60be81771db9303e7d48f0d02e63d92078c0b101e202ba530c6d3259a1b420a9ca611a92054c7384c0b8da230263698c078d6619225fbc22329b2077a4ffc213041a3f4a2fec5fd0ed6117c93f438b97ee115407d838a8f0b146c4ff851700921e141144bf9886e46745ba4bf5943a287c3cf8a1495232a440fe4bf18b2a1a7ca044bef9b522fb67b1814b1d692f7635c828b0da12f065e083ea976b17645bf4b2f8a6a49420f5c71903d602f43ab452f8e8a14ba523c4a709910f3e53a83cf141d207e5978a4706a22a0a194c96d10d90c7e18f83291e1a0c8c7f64805976a207a3f9c7f31009179e86c86b30bcd1b0629a8cd48bcf2d645ee45e18d8217842f3881e96b319b45ac4be98d6e18e436848658da21b4c359886497c339840a18ee297bb1b4c34b81d70c2209e218fc32906420c7c77f4bd5837252025e8c62312212f3e07a80f300d64dea5e3ced502c6372a5e2c02d0056351a5e0c7250e622a025d2c0b9018a38e25b0c11d022e3972423c677108d280e5d28a3e84eb409c32a8bd484cb099413a868093ff1bc428b49cd9b622d847b5478d94061e3450d49c9a7ae27240a9814f1a8d27266b981651cdd16964e489cd13fe16925dfcf37029e3a22017c02d005e3a025ddc74728dd2ed65da8d51028a39e25dac157028635ea5d8c42d0866413a263c437098e466c5ba4baf807a) (ReplayFast.packedGroup 6 0x1d9c8e3906f0b2a436438f86ed09350abe1e585c10c9d09062fc873311764c4211ec2410479019e4e1806682eb05d47498dd1031e39aa0bac2af1bbe05d473e42af830605e46e7428781a6470c0c042598b7e17045b8417da12205f2102c13b027a2b020bec0750be1046e5ac82ae821b1e7457b4075806e04340be820524de046c4ea80750a8a02bc347407585c201d44ea82cb0da60a1c9b7868f015e1adc01483490c462982102c17d0ede0434170803700ea2754937820504b208fc1c9425985962d641c942058eda167c27b89d5015e0c7c12c8547040a09ac143431f80ea275416582870a8e0966096868e82fb00dc4ea8259006e05f42c7831f13aa44f43b787e882fb01d44ea876f0b3e096435c913d21b245841dd83ab088e151c09685df252605f212cc3e301a606044a493d4840f4cb425d86bd1119046e09681090a8e008400d844717d623fa086c5f1040e00dc8ef807513aa484c3b78797021a09648a9811b0d1d09661ee913d0532177a103c5f1006e147c1038259063f1dac1bd4259806e17c428f82070b1e12541f5879d0b8e2c12103c56507d625c43ce8a810f322c12102d3850a8e4b6c2239160823702bc054801f010a189a086c287183d02460868b150b8e2bf202cc4d3112615d442f865920ed00de04880590d6618ec8b080370ede17c42cf853511161b4c34b840506e616ac9aa41158d6e258a048c0910be2424429f853d0a6a1ce4018807b0ede29fc08a859f08d21a5427b8bdd137e096c0db8235216a09d4170811b0c7a20341c1867506fe0e4a08dc76f046a09d439a825906fe443c35892d71fb638f481c8ebf1f5e40dc05d811b0856081410381fd1fe109d61dd83ab04ab3db475f81431f5d06de03d8a7f0da62d6460986470e961d444a38bdf07ce0f8c170825913120fb41c98255077904562f8853f00f6024429e85350b1e04540db82e104ea13ac8f0840084eb08d403d8a7f0ede09641de893a84b30b840e8836506ea2f7c1a441b78a7e14f411a828b212214d42d5888d00521dbc1d583bb07c60f1c176902a822b01ec53f90910da612bc323874b0ea2251c5ef80b3022a06dc1f383e305c20d24650868b08e20074058868e836f1b4c3a8831d21221ce40db83d524e906de89e827f095e1dbc2d583bb0756223423887f105da2d04805410d8b8216ec58440d38b2e0e3412c40918be214fc29e85350ede024411a80d312aa06da069c5f10a7e14f40488235021a034c3b7859f0a6a424429f853d04b609d432b916084eb01ec3238c63037729fc19e40d381a6250c08640d38be214fc29e8091051642441f24091821a17c429f876f16b2034c048894d28c9024629f807b0da629fc29a874b17ae251c3a886470c5e2d6484889430b3e06ec12d827507be219c124831f01220e921efca3101220cf2069c5f10a7e1b4c4a3909107be25344d480d307c90f7e3b783df0b3e23dc86c43df8be214fc03d8a7f0a6a42442c78b5911ee0f949be8663067a0bb66088c0084b7096c9cc42758d5629ca12dc5b913ed06ee17681bb004a0084273899a821b17c429f853d0a6a1dbc0868955129a06de85680290b56108a086c5f1212214fc29e85350ede043434a8bdd036e42441ef90b5030106de34a807b0da62d6460988650c8e1d2c3a8894717ae29fc0db809104aa09ec13c83ed12960ee20dbc3df07760eac54a8311063e0f1432a8a2e821b17c429a853f0a7a01ec0868235036e2fac3b7859f04b61d3c32f87a50bbd096e2ff8562836f1dbc3a5822717ae177a086c5f10a7e42441f0807b14fe304c36987510c8e2d643b7859f212201ec2b2825b227a09d41dc848d299e06dc086899a84eb167c3a890910bba0f142cf875112622a2416e425ba5f218bc3b783bb075615ec39f831111821ddc12d89590f8609d22dcd39916b616e217acaf515960bd43a1425b95e628e454f825b13bd0b5648082d5004d305e1e58cca97c3412482084ef1d8501a60a0870f05a20e743bb806911721984a644b8987a6282a372ca9b0dca2b5a5b6c2cf1c31259e15b84788ad32bec58a8adb149227bc09e85688f9317043e448df85a203ac4b348439ef63bac2818f8486bb20141ae833c8a0b237c2828b6c89ff11ec7b6435d8a0213fc5f08842857f084c15f835c903320645c48c829823171c2e48ade981b07443ab82fd097d300658485c515d525664ac8ada8c2f3e143a28f628003000430b45ad800216b25fbc001182d2f9e0008c10871700041c54265800209925a6c0011699197e000865e891f000424747e380021f8a3f6c0010fd9161e0008586867f000419f472b80021caa5f1c0012151098600082608a77000429d44b7800212da2bec0010af9159e000856697bf00049af4bd9800251d25ebc00125cd09ce0008272937300044dc4121800204824a5c00112951d06000874085430004150431b80020c6a4a2c00112891066000841886df00041b7422f800208ba5e7c0011d6522de00088b6883f000420f473b80021cea1bdc00106f51bb600086ec978700049d044bf800212fa266c001099917d600085f497270004a204b838002424a5b7c00129e12ade00092e0956300049d445458002151241ac0011069214e0008852950b0004992430b80020c2a198c001066129fe00090f694f300049954a6f80024b9252ac0012569)) (q (ReplayFast.packedGroup 6 0x11c38c8b2f0a6a17c400a84e10c76228c23c8b4727121a4c36886b9026a21340218019001605bc20380590b820f4c50b832b141d016609e88e080934414663404780860116005859f11d9010e322863b006b23243de40198a6a002c00c871909ad0066005816f0c8a101c00986470c76424429a807b0eae17ac00a84e109be153c43592d502c2167c064869308f21b445a3842100be1ae419c8019006a17245704035974e2d941738b80803300645b280171701006600c8b550a1228a200cc01717c20f4c51140158a6a1c0428b812b066a1332009c53507bd004634a84550d6e427454282612645002e00885f1002a0044009800b0c8a191c1b3807b09ee017a00ac013002200542c7909100f617c49428035019a281424493b304b6002c322939b219a017409a86df06b2006449c91ed060a0f948fa85fa803301ec502913d07ca01242fd40158bd60046005863d0d2a004422c85290b1e0fb42b04011806a002c32386450a7e004c3a5807b080a14d4848862f06ce4e6c008937f149642742f780750ddd0046848939b1a2600d400586470c8a14fc4c685350a3e004c317836700f6006400a8da511f2139c12d899b059a010c2f4801104b626744868993131601644c7401185ee1dcc3ba8771008a26cc4d58011133d011602289cb134a26dc02c8914808b1a7412089a08087263434740358026002c32286470c7a0d9c9cd807b0936163c01a8043212217c402284f700be011c09792d5199a008c9b981d680bf2d1c1b78129020e46d41db404787ca01ec27b86450c7a096c02383ed095a0f1442980499ca60d6409a933e808f01ec27b825b07ca01940eb88a306b20e541e284ac808b002c31e80350be2006402e9373199a075a021d0910d7243641628035001617c4021878507be04a44a34043801618f424d87fd278600d42f886b921b20b1413f858f00261914323873906ce00c434a939b08d201ec2e5842504b6097466690d5250a04440978043008a0eec1de8b8312f2121414288251422011c6cd8da91b8235fc6e48d6d04160c8c06c404780f2011c21b84cf109e212c4d389170a62005c05040479da6052c7c24045a07614146d990391c7a02d45fc4043872e0c441d24035801618f424d858f06ce01ec29a85e906f642443c5804280274244009800b0c7a0d9c34a807b006a17c429a837b0716126c2c78042806b424401a801300161914323863d0c5e0d9c9cd807b008a163c2f484f724962d34023807712160584094865b06b2145c8828347084a096c02f81ad19a20a5401281b907c64dcc1c98825072e012456e809f130d017e86c81d70d724dcc0128910808f01ec02285e924962d3427b858f2122004c005863d06ce1a549cd80d121b22d640eb86b920f64dcc1f691170a2a008c012827904b64c3434583bd051e0eac5b440458026002c322863d0d2a115a01ac03500ba016c0d140359b4a017402380450026002c31e803500be0d2424d853505b2163c07a90910087096c19e403580161d442f84013806a010c02280130d1d00d6005939b0026191c37385f10a6a01ac06790d90d6a1ae41b381b68027002c32286470c7a0d9c9cd846900f6172c39c80cd034a018486c909d095e1ad423580131212058403b890b0dbe2d3408881290cb6182c4888a91004a391c1cb9373180a158c12d804915ba00d446d9391086614c443488332592087e7258f23030e3dea024c01717962944491813d16c9005e01a88db09de4e42009c1a500c24364005863d0032004c2f4937327c1004e02480150026005c00c8045034a01845ac80cd001618f49cd924b00be4d243a685eb0b1e324430683b909ce26220d2c0cd00f61ff449c406180161914323836700c221ac0228017034a14d49b7834b035a424417083e2834b002c03086c700f61d5c7ec8261083217aa030c00b0d8e01ec3a585ad0bd5017e02280470cb5002e34a86d317d6069424b849100be018400c840300161c6c78d405f97d6069424b939b0da6017c1c18429019e1a5436586b90cea09f416486f3043e0b2ca50834507260f8a10fc6d317d6069424b80cf058e08b202fc21f0da62fac0d28497019e1a5424886cb0d72017c1348e1b0802108c16389090eb604d48c244239df6100c00f936a84d3033c13444018da62fac0d28497019e017c0e882c98ea61fdc3aa422d921217aa02fc6d317d6069424b86950922018400c800b1c36100a005c05d00be0184005421f8da62fac0d284970d2a12442f9853f0a7a087c02f801927b2002c116421f8da606942f9853f0a7a08d45f584970d2a12440678909043e386c14ec403003e4c8a13aca5114ba229c52b41a58da6069421182c90eb643542f841a58bd214f429f85350a3e163c34a86cb0d721b4c526827d06ce4e6c14e846b019e10ac12d8401046a24940d290cb04ea007400d865727aa0b840d64401935e23cc4cc8401138d10ae2f48037008a1a3a14ec5e90d2a1b2c3698a4d053a10ac222c7eb0d1d10ae526827d0a6a163c12d85e90679108e36986950d961ae42f88fd922e90f0e1e883c3155d10165378c8c8803127404f840f216a393c4df8e4a81bb037440443e7987a2f7a1efc0451a090d36537810e845308a41a643dda38e165486c871f09364f8436986b326e6111400f864900da432a1c6c6b30dea21f4366431f8d26) (q (ReplayFast.packedGroup 6 0x15cc3bb88c30fb622fc42c84d501d613d428f85f1033e04f40b541678362180c0b3800b04ae1b4c2f3822304e24b5c0ee4257a51a06c43b6823f106a1a5413b839704ae16fc5754309a1b21acc369800b19ee09d4144d3dd0be109d60058c0921b1095e57d81d396662ef457541678eda06c411f88350d2a069c0e9907504f2059c50280e70a91074e0d3876d036208fc41a854b12fe180c0e981dd00424b5c07982710679074e0d3876d036208fc41a854b12fe2bec0e9816724ca2e1c90d8a4901d611ba0b3c54b12fe2bec2b9859b04ae0e5c0b3425795f615cc2a58ed507b23fe4342827484232c7c006c0eb001901a62b8806883632bec56d83f90362084410dc87510b2071a108d16915b5071e26a857304ad06c65278a570362225c14488808363293c52b81b110ee45a20d8c62f0c06295c32686870ade0fe42278903120e0df441e8cc908fa50a410880c10872086c0d887e70f6a071c42b8289a2a245a210dca570d0e20f42fb83090d4a1b6c4738a68838f13542b783f91152047c27841b1836223740e34175a4f2010e10d856902ea15a410d804316f21364577928d05122b2c51c8af714c61c2c27f8b6d0f6229d4468927d079f49bc50742898b2a0c7c1ee86b90aa617ba021c21b0ad2010c0bac76315e1010e26c821b0ad21a4c848928d02ea0dc451282890d72010c18f94bd15960f3c8a590211c2636a423a9016879f119c0798bee851328941b883cf07ca40420bad26f251a136410d8aef02ea17bc2a983dd15964a1c2bb8ac51b9505d6080821b09b20b8494686930ece165422986b302ea17c4299833d05124f8c04c80970ef21b4c036801f003a297a0bac7670d261364946821b02ea04042ca84530d6615942f485530da615840d1807302062d1a2b0cacb251a136410d856915de01bc03693010c921c7c4cb94a920ce13441df912b0f621f62229cbd90ac20cf20bad28d0ece1adc27b84530a3249bc4f68175067913662b482f58b822bba10dc56915de086c2d38af10026136210dc4c30aca0ff438c856915de1d9c2bd800b00262b2c17a84ff0f62234457a8743077e0f3c83382e107ce086a17ad26f05e915ee2b48af1034e06843e48aee8ad3424457d45618da2154ea008ccc85eb29d41e885c1027a0bd22a8c1c513bd15265e480d8824f17040934543978e40f2298cdc9156a3b4a294c7090e161c1c5294519a51e2f242f844ff827a254a279c5170dfe0d22275c5bb1085137e34987ed0da1135e1e58aaa895305347d744a591aa3cfa222c7eb06f603d4079851900e646d20a4c149088a246a250c1a713a2081479f449586f20f8c1e38f74891b0f8c79b41ff83fe45bc5df44899e6e05347444487a476154c2278aca890b0c4411c4045808a3e8c7d085cf1f4d06ae90581ab204511c6349930f000e3034a58446b84c217c222ac4870689111e26e842b895e158a130c41d04c110a627292a280b708fc1d88a670fc9000602d8000847b016c11e42d580b60b52212c05b17b905f602d817c806f016c01b442380b616aa200c05b0bb90dae02d836a8517016c145423580b608d21bfc05b06fd0fb602d894c82c3016c0b043df80b64dfa1e2c05b0e510ede02d89468717016c302436f80b6250a1b6c05b12750da602d893686a3016c498434b80b621321a3c05b12390d1602d8912866b016c484432b80b62412188c05b120101de02d88fe804f016c013404780b601da022c045008e4082182c36d16fd0bce008838a858735b40c38d3c80b7016c47d82c285cf064c77542cb87620e4a164cf27030e393a08dc6b902350b1e2818e4e858b38842528ff6852b254456d428f8f3a2c8a086c10d15f509f62e485bf175909a69f987f902fe05cc7b142618d7a44ec92b944f043a111c130853700ee12ec25a80cb095d098613091db025a495c684854884c3495c130863b0a91098628786f10d7a22145fd84b5245e19ac3c9913f1fd5097671384a52001090651d8a7706a22c12116c71728d108a688c855e83af1abc40940018d2e1dac000858683730cc43ab41b788be0dcc35b8bc3110d06b60c8818b1e1906967ab818b1e0d066e3198ada82eb032406886b700da01bc530841d0aa105be3f589b90a2d057616d83af23e9049e38b84d50e620b3c11440ed9e3205cc7d740d98d1e1fac0ba40bd9e7e3db40ac815d1cfa35fc3f58a050d1d028627f8f351eda1fac0c186ba806715dc0194075a61e1a4c31e8d570c26443400383690a85019621b81250f6d018642880072155017e06b92b905e203b202ec05d1c664084252901c80bb017471684a11c5d017625384a880b318546f840478bc64092022c5d70ba6407a021c693170500d609f80bd024e1b8437487b109e6198432c882c8033220c43a885912ee0bcc45440138a6a004c3ad854f026a333436940138c76191401a8012802b2d4c5a78b3714421cb40cd40138032002c5678019001605bc3228407002618ec29a807b0086011438c8693165e17c421d88a321aa11e406486d1002a2d1c35c84e10a264e240238b350b7a2e244634047959216f400b40438016424456d8019801605bc32284070026191c31d90910a6a01ec0218019008e1c643498b2f0be204d4451884d08f21b4402f8015168e1ae492584e12712017403083c700b10186946856880bb01ec32386450026) (ReplayFast.packedGroup 6 0xdc418e806702f60cdc797828303da1fcc15d406786720cec0ff80670556283a074c02f1596361c577805f0ada2dfc3b3815b0806197450280d8812b23a40178acb1b0e2bbc02f856d16fe04f434f87830ece02540af80e911622fc46b88fcf0c021a3a074ca0504d63a0c7e78822812b00bc5658aef027a1a7c3c191bb1e620206135849a80bf2bbc02f80e9027a014470181830291017e4748aef027a00bc565869f1b0e46ec9a893dd280a3d8457b874505fe3e0a017c8e923761d9c23483a10d421e0c23f8439078a28141358271005e072c06693dd280a0ab40d18095080e04a4040938315de15dc09e8e031ea63d047bb8e7b1ec23e0c77480b90866017a0e5c42d07421a8423f85ef16fe160c40d8fca81d32bbc09e8f3c805f0e843508783078a09c41358767140a10e4216847f049a11a48dd858908b63a4470a8f99005e3e3c07480eb007602e410681cb1f76110c18241cb87f20fdc0e5445b8b120e843508783078a10e41d8846911d246ec06693dd012a101c040938318323ddc3618e7a878b46ec1d086a108fe1e0c1d8843911d219749a893dd280a2724233845b0aee0f1222dd1bb07421a8423f8783076210e4474865d26a24f74a0289c908ce116c2298b4a88cf11a420385891122200422d8b4b09de1d1473d813b1585116e32e82ff86560bfa21cc3a10d4211fc4748767179210e2229c74515ed10e61bd83058bda0c12216c3a10d4211fc20e81a116fd10760cf85ee874311a41d091bb09861a4c19243a18742067c32e83a1034223a43b3841d16fe1c645c9441d833e100e474928f0bd90e861d085770b120f168bb8aee874311a447491bb0742022404589e7078a4f745e484071122277a1ecc1a3026e17aa1e2c8e907420224028865d1f9e03da1d0d1bb08d2130c34983251b1a4d448dd84c30d260e3c4748bc91aa607846ca81a3026a04dc6d38dc70e8a0bc4522438f80de01b40688c0a864b4f8c04c94bd0da601bc0368c0683371e1c54d8acf15962e540cd91ab0b821b8c3d540cf9346033a191d2f90da50c86925837b0c7d0c6e05786b71279030e2f180c2836f004c23841178ed606da02fc11700bd0c3e4b88b12828f051c5d4430b824a14ba177c051152500d62d38034857b22dc3f142b98a5213e2130d2572276087420e82610a360d0c35e84bd054607ec876806b1a310a769b28c1c8243214c0904267878a17aa10ac6ff071d054e0a989cc841f0bbc09d8abc835b06b478c8f6d031240aa0d6c1ad1eca065c76e420b83de31720e1c8070579014602881c3140a07be3b6876b1831070e0288c5d1409048e1bd85f081ff04bc0e8830a80f30a5c85a405180f201443f58a2681b7001c3ab407994ca0146420865d00a202d40c58e67029635aa028c65d0192068c32e81a7022219740948ee91cf635f403c80d7038603fc3e9882f026e2d2c09a89c902c6273402880db0245070e32e8137169604a40e18ee881b701c4109820b041e08547a98f471e823e2430780da80a3172c028852e8247044432e81291dd239ec6be807901ae04dc5a5802b115a10dc7bf40db84ce2824a0094b901b502d60648c28811b13bc23a8aca80f30224073808d152602d403c408d81ce02240a5865d01920c749a881a321aa04a44e48ee906460c847a383a105461c8203cc31d02963174073808902c6273432e8a9300f22d2c4208195157e066477483a105724a1428884051392001c25d81d104bd01e6073808902960c7418785cb152601e401d865d03de0c6c04681231dd1023607380890cba4f7408f814b005a04a415c8107199a27240118a2b1b3e084c5dd829d0f763e243e084ef10020ffc9598469011a3d0218dca93074206647c3430f834e19720f7c4fb063a03f49428ee8838714047c34123832a3e1a07dd1cd01f63e2c95893270c51030e09180c303de070c26342b9863601b486a429d823e00b421b830e84ef17a45a142579d8639f40c48e6884472bfc2e38b1e844340440ca8e2a819f069c06741dd822600b401e842d0f51033e06780d30fd6077416e4211818a187c07e886c83bf397c0a58d6483bb28140c040cf8eda1dac06741d38d1a05660ac818f031637aa0accdfd032a3b7a0a3c489028e056473941b1963e0f4c1e583d1142a2a949378a7a819f2224629409391561a7c049845b003e033c13591ed17ee1244891840282cf0ecc987408f858208eca6b405b8a96016c09e8afb0ae606c404783250772077c628851909ee0774738408f80b604f457d85730362023c2ca831f0d720f8c1e38f72811f1d9c2a586030362016c57d8573027a08840e9854d02ce2adc04741d3834e1d9c2a5821103a63cfa108c21112c1088600581df261e0ed413694c512fe125425041df864a166c3df41d389ee25fa02dc1b10c06016c0e9800b03be165418f849b07ba3bec14e93e083bf180c0d8805b03a64f0c0058afb0ae613543268919077a4b5c0ef85190572077411094051d7a17a475687451d7508862f8851f09ea216445f88ef1665077657d80eb1ff2088452841d380b606c430193c3034e152c4bf8b1f027a24ba0b3c13d0a9625fc0d3892f170d016e3b681b1047e20d40b382c103ba016c2a5897f15f624640e941dd8eda06c411f883515f615cc301864d251a246459986850eee22e48a881dd027a4fbc52841dd8d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc1f54015999a068c9ee93510696015407d80f502720824113822102d212bc98e80c917d200540f283bd05da0592110cccd0346015407d93dd26a20d2c07a84af01922fa400a83bd0442150a00ac1a3019233345f481a70bd612bc98e8b590da64f749a8834b033e535c9be913d0d6618442a390d7040204f410f8473052a0052113c1cb034e03245f482271b86372c253823595d6248457442278bd612bc98e89d503cb435c40b41cb8192072c0f28d231a76053c69341e5895e2fa40f2822185da435c100821f8b7e1704575420d8b922fa457341cb819202cc0d385cb205a08340e58d231a6e34e4697802d086e1d141098a4512da073e075919e83970324816820d034e02cc2e5821f0e8a073c3a28a450442072c6eb42218e8a00ac0b180eb1c4638e410984370d7d073e0648be916b212bc1dc83bd11ea535c1c787df104a073c03b82590401087e6ed814b1c010836092811d1bb5082606482091baa34c40a58df8841308246d4818f1ae5082605989c9034e172c816895d041240840c78f5c841300ec5e2820d077a0e948038ead201610dc08f84a7130208244ff92a11fcd08365ac86d3049a535c9be86b30c222fb40c784a709923d6a100c30f162905660ac8197033206446f041d787c245ec1f141539c06065477440fba6a24f746668055018f477c60f4055a12203d406381530346032405993dd26a20d2c09c8ccd0402015492881ca80ab083407d8055043e075c80581951e0d087e1098e231ff6065478140fb96c2190c8034055834e08343d68b9b01f610dc02a9039032a38e2106c1a700264a1207dc7390b961b045d7886d233e141407d87b90a0239742778f0e83970e940e5826e840304e4063835902a649441dc83bd047e08041f28394840344f41de40c7818e069a0b2c5431d7e05946d941538272054c38c8757205a52e20a9c0f502a507966ef81651ca1054e9ee93510696069c09c8ccd02a6079481687570e360c242cf41e5834e21040f285ea82a708040a980df05c20db41de876b0846157c2ae866b08ca1bc42728945004e2f541a44201a05a32dc2154139999a069c9a8813906ed054e1dc826f02a504e600b81390da507b609489ad06864c0a0f4c5eb034d079629a809083bb16345ae41d79a6237540b18e28839708fca674133834a402a07cc97f0679035e40c80bd01b2050c254409d852a2b6202cd28726d61a7c3ff403184423c2200bc5f10026005c86a80d10192117200bc5f1026a068c00b85f101a20324099811b0da61d34009807b07ce1ce431d8031258a02cc84881ed013a0bb44b4862f0b964e4402c88db0232035c07c81cb04ba077410482c483973ffc82e8ff50412064e21b886c81f31aa420793111c96223c0c988cd1025035e5848607143d02768488aeb2122004c17680170be20344064813302361b4c3a6801300f60f9c39c863b006218bc0598adf141a1cb41e981d7119e4604424861b03ca07a4205840d01ae0a0c04e80f91e09035e1638df0802f17c406880c90266046c369874d002601ec1f387390c7600c49628c13016601b4848813503da002c2e58ae5002e28b49c78b9e802f25a439c85c92722016446d80d70232072c1f2836506622d1400b8bb1233e14b42818fff04123fd20e5c509143104ce2f885eb01a21b4c3a6801300f60f9c31d92c50c5e304c06480cd00da01bc848813503da045400581e306661d04106933f04020c641588425072e0efc3bd81cb043e2e445dc8ba116e604cc54c421f844e08d410f85c5002e2e3211acb57121e2ce2113cacd04a62dea10fc40f0b8a087a0e5c1cb044e212444788cd05da1d0a113c227117241c4176830d15c9089e4778b2083972d7411388cf0e86072c5ce422786fa46044248bb31716225c5a7420d80f61b4c31d83330e9a0f9c6098b5906ca0cdc88294d7072a0ed42a681ac83db01ec21d41158aca130c08a8af9001616320e5cf1d10c505ee3b08731052642e208ac00b0aca130c4f940c7806e14fc08a80c7212200dc29f80130da617bc25783b70abe032422e825a822b33342f740c7806e14fc03d8a7f12360ab442040378026424401b8591022a096c0634115806e045423c40c78a7e14f401b8693084a164498790910bd201ec005801302f611e436983b70a7e29fc19e80c70396499404b801f0036139c4cd856707120a1a0e5c71907c60f9c2fd417b8a7e14f42f4800b02f507067ba81bb9f6e05146dc417b846a4f8c03d81ba822b00dc1fe86930a7a14fc0098115044e452a01bc00b0bd200dc0e5817b03822b620e5c0372122004c58385c71665070600985e9006e424429e853f0a3e0fb411a869718261b4c3ae862f03822c1c57c84d3087a2ecc2e18b6a83832e445d08941176d05ee005817b0bd2004c33b833c82f701ec1bd415f87c60f843628fab069203a44b1415b82fa17ba074c2a31a39025634a82f281274c3c0038d570986024c13693c28127421c2cc40818e4a53ba033c573060d017e18f910f1df6024a017c02f1596120c474802f15961a7c3c18043076a00bc5658d8700ce2bbc02f856d16fe1a7c3c191bb01024f749a8827480cf23a4577813d005e2b2c34f87831b0e46ec3b3809501d2019c21d837b1e66114c79d4067849a2bbc09e87670cba28141388f2d041a37cc73582b714722bcc17881c11e66) (ReplayFast.packedGroup 6 0x4fc02f405b816e0154019805a817b146405bd4c1167e02f42f8928700aa00cc93c93dd26a21a4c1108ccd016e154c09486b90d960964324821f05b23eaa10fc3eb136a1b94045821e844300cc05e85f10d264d449ee8259181502f64748565167e015401987670a3e17a411092790a9630642e080bd072e017c6594221967e530402a803315b62c9c57d83f909aa23a42b28713100613c409f885b24f2276441e86fa808f011c3ac822080bf17044399187090d01663b3906f0b2a0f7402f849a80ab01641579253006617c402a919915de2c34567844305ce0fe460c8f7880ab494c0198055162a01642f8869301221724570914b08f211ac30e4059a4a601545888b15055e494c01982b7161a2a8c9ee82e7159e1a7c2ca805908ad0b9e4f18aef24f242cc51e42b78e4a494c1578033161a278c4be8231211e20a48c188d307e62b849e18aef0f022b3a02ac2af24a600cc9cd8287250e4f7402a88e90bd2101c93c924b07c22c5456787c31832238202ac2870e32015426142878be200dc2f740558bd20a1c02a42afa27a530428c925315de4a341f18a3d18320f1c0758e7284cf17bc257826717d506e60dc83e0850f04d43ab4211a95e101c77d832280670adc8dd93430d32084436a803315521cb414394c10b2216544ec8a9b01162a8ca77821f140e1ae4a5e4033856e46ec9a182870422530417585910b2a1dbc01989e313b60abc61d419ba38a1052019d1bb26860bfc15b85910d32066c01983ad046242ec1cb8b0f0d4e423c85788290b921e9c57089672805066e15b91bb268642ec10886990daa0e5c2c8859515aa1a9c0cd42b7842253044f791bb0b221a6410886d5056e2c540198aae856f46ec2ca8ada850f46ec2c88aef0b2a2b2c34c821129821b544ef8a9f00670e7c01982b70d4a1b4210fc13d0b8235fa108d1bb05fe4d0c10882870b22165438f82e70e4a087c1798a01147228f4a778a3485e71c7c8dd859104220a1c28c821f18320f1c1f18e731eea03ac17a42e795ae2c445948af7055e2aaa108c28705ce1c7c8dd85910d32165485d9343076205d428c856505e628f44f180eb01160c0c2e48ae108f21adc4d48d4107de063c108817912be34a2181ce7d1aaa084493080d885e7135409e85c1082a39f443b87b101d620f446889d314861bec3a183f5077e419c60742e7a37616442ca81750a3228d456780eb027a170473e4287a3760b9c181830501d60bcc1bc830721760e5c8dd85910b2a2d445d5869b050d0c1e17f91ba860b0bfc5c74303948a0bfe31e803702d10bce38f91bb0b220b9c58a8a4916621b6455742e7a1760e5c8dd85910b2a2bec56d8b15149209f49a189ef251a2cb43938aae855b171c2e08afc84fb022c1564059a6d626f402c410d821a2be210ec27d16c617045b940258da61104311821d186629840128620858f1db416383e505c20e4c33686750cfe24f425c42c787221d2433a867f09710aee39d80de855b03ac2d8428793f64a3456340df81be13742b1866b0ce60a1c0948ab2850f13742b1866b254617c429985370576109414340df855a037c15dd09107ca17c429985370516111a06fc2bb01bd0b1606489dc855b034c15682bb8bd23a6a156c0d309ba435c9a893dd0a2e0cac257417f9e123e740bf901084f3069c2ec42178cea085c668827883a7176c0e982e71c090aae0c5818f1bdd0a9671981871e150a660288b3b1e7909ee33a8665060609ea14ac50f0af90a4e1e983cc851b05fc6ac4283979202aa140c1a10a0d09d6395835700ed09b615a856284bb04ec46f425989861c6401b80170ead094e0d387c884972d9c7e242278496009a110c34906c20d8c023421f8d261c343bf4211802a4a1c033420d827a02f2104cb15163e29241cb800d15f507b658a90bb00b7016c59341e5877e1e5a09cc1350271075e3b684f68397134c255840f0a4221120b4c0170eb503ee09480671ab1027e21b830a80cf04a40338129026a04bc09b811100d601c404f8d3f1ad23584692802d034e172c6b38d6d0e8a06446b280811abe084c06280f5007e25b46ae875b0c7603a207ac43710da17144c0409f8316062404f81a68103235c0409292813f00f409a812f026e044403885cb1b9235546e28da91a7a36e401684370e8a027c9498da10426084204fcbdb022209340408da104260314879408185321a5c2fa4067830e063c6b6405d85c6535200ac01501ea03ec02a81a301924f749a8834b034e04e466684af0da62d6423c84810d26192421291bb217640b42ca859100ce017404083e3251a2fbc570813d0b8235cc4578b38810312bc5ac84810102419c0fe895d05022832040c3c71c5640440c78f5880bb1c7c02e907b0842522c012828d07620f8c1e389b11c56129c80840678b22165423c816900ce2bac5068add1592020457040678396027c50f8a01141e282c50985c90e16112c3a280668397072c2e487451c9d072e5248afb162a03ac10f8dde82d32cc45738a1b041a15aca66401581ea03ec02a81a301924f749a8834b0272333410481cb17d2005408d8ae702cb027c50d411b8236027c50f879d1439046e575879d15d10056666813927ba4d440d180c900aa03ec07a834b041200548168b590da60ac408d8425054a44f434888f514c2075c1d2883103da07e4282851b103e)) (q (ReplayFast.packedGroup 6 0x16402f877b0b26117c11c809900e101d602c801900be018c3b390870ef20f9c0d380d280e704b45ef40638032421c2a0806280e3117c13a405f80ea49e403a8019210e017c3f581a7216e10a4077813106a2034c035807100e6057a03ac05f085203ca02fc05f0032069c3c7405f8996017c2119087040d017e02f8019034e132c3c7405f80be0064031c27916fd017e24c90b700be018c1b683e280c700640d38063078e051a031c2150acd017e85b83e500b2164c003805f078e018c9c991ef0efa2922031c019034e0f6a02fc019034e051a02dc0190a822ed202cd0b70032001c4748a49147e130c5924049800e2924021c3cb146500e683382270729002600483a6801f0b441e5838080130714344871504620e641688829104e0df43d3880b20fa3534224806305f210d4109861e800f002400c9091000e2c6c59881a1001e094c588400f80120064848800716622c6c17585b50342069c055805a801b16a42da8b14800f424400c80070d3242ec8dd8397001a003c01c8b1f154a0d4c3b082d102760f2c1c0882710161cf41a781a903d62c641168afe80730bac00c800d034e42440d08043155e2bec09d80eb0071010e00391bb001a42ec1cb85b500862a7c1fe80b680870bac0d08007001a424407590bb00320ed40d387190ece037400c8075017a0f8474440399cd64a3c2f2400f801a001c8dd856521760e5c00c82eb034e42441048c19001e0684021400f80322a9458581b105a217043d58af0801b0064175800d00722c2c09e8719000e499400785c102ea03ac5f38e7c8073003438c800724ca003c85d8019034e16d40ba82eb034203ac74984fd251e1d92006c719000e4994007869900320bac0d3913706aa025c0068af103422b1401c400d85d61c640039265226e00340078019034e03ac02f804900b2279202fc0eb0e3244dc00c8ad100b306842da8e92809303ac1758719000e499489b800d0d320d5404b9091011601249b48d5500321c6402f88e3097d012638c82eb003245fca458899097e017c6aa40398b6a363a007d0bb0d32006417581a72122082458f81a113de44dc56d8afb06aa022c07580971a86003633780f30042265a003c2eb0e32424400c930f072e001c932800d04122c9c4f79137038a2b6c3d78afa801b0034003930f072e003c2a58058801f0064175800d0b6a0684003930f072e0ff434981a70e32003c01c804915dd00e600c800d0b6a0684003926507fa1a4c0d38719226e0844044872d007249f404783cf14e9023e175804981d62f9c749403980320bac0d0930f072e130c2b283fd034e1c643b388cf119a232c3d388590fae00e4075867902e20124045852713c23a2c04984dd088901265668b6f14e100e65658af313be29d401c83ce801f16d43b092650e320b3c1e88731001e44dc04485f90e862334024880b011e1544579408f8e7a07541a781eb13c20714580408993d22bd459090b315a9012646788cd107a1e9c405855b15962bcc4ef909f00722b74507845f045d003e1e882cf15de079c587855b054e1d0a006c01915e2006458b800724ca27940e29091163e130c2b282eb0e3203ac8598ad1226e2c2c2e0812714f62f4c5f381e11d3d001e987839707fa00648488007163e2c64552872d0d4e0b44459800f15c6024c57f4007a1220bac9878019076a02f41cb84c30aca0ff40d387190ece06840248aaf155216d43a188cd119621643eb8a9f01d6003433c817115462a840448093000e137422281b905b9012617581a1212202f42b282d10276482412e882b0fb605b4044813f07c61ae404782c109be012209fc0190342069c7db85b515f502f689e83c6816f0b440d085650796482412e918311a61f5202fc2230b5e16d4584405b8ad63a4a02cc00d02e9002639c801900122dfa017c01903563e92004d091001215fc2b2802e8013016c00c87a10342069c39c82eb00b2002458a8afb01560a440758e911d1e164c2a08adb16de1c7c36e86eb164d016e3d082eb0a9602da02cc7a1155e06841cd82d10032016c0d387a105d602dc02f8afb01d6016420886c9045614ea05bc019041207b202fc57f15f5016e3d08019155e27bc1cc823105a22bec3418b1505d6069c1da81a101d602ac743405985d603ac1488e93251e3f2202acc191e7d010e2da8f3e806714cc1444019a12200642ca802f00aa135400c906f072e016c12c80b7006615cc0cd813d082a21ec3ee805901d6010c5194059a0de0e5c2ca841d02d5010e1d88058803302f402d8259016e0154019805f0b82010c5228af70ad62c8c56b80191d7d010e021805b00aa04f42e0805f1ed9010e02d872500aa02dc09e85c100be02f412c854b0066010c3d187b10d265394468927d027e071c9468325042209242f481390a621d1480b84ef1d69071e2a6913d140d04fe1bc839b0a9a44f45004043808628e41cd8a9e80bf0e5c02d8259016e01542a5803300be0ec40ba813f038e170444141c7838e279c13e8a40838f21d442c8877107a113c1fc849f038e274a09fc4d505722b5c51a89db15a615cc07581c5082a21dc43a837d10b2202c17d887e80bf0e5c02d8055027e086c54d857300bd086e02a80b700b604fc26a854b0066087c5198aa707f2306410d832c843f015402d813f0ade017e2a58c1900bd04fe5658a9f0aee) (ReplayFast.packedGroup 6 0x134c01781e1026215d435686a701fe041c22f83670241078616d876d03a2492c1c18365057a01cc31e8375069107769c0841a8243036c2af40f780a203dc32e41058046006c082880e80ab0acc06480cd215617a445b855d179242f402a81211306057404882f683ab09148f841cd80b2001c2df893481ef1fac07b41cb87c22f3c1f240ed88f603b47b64007800e08720e3c00704690276003809c838b001c0ee41b9800e207a0dbc00716b906d600385568363001c1d241ab800e09ba0d4c00717e9066e0038b848303001c0e64179800e22820bac007075505ce003837e82e3001c544416f800e394a0b6c007085d05ae0038ff882cf001c74b4165800e51920aec007102d051e00387fa827f001c1dd4131800e2a0a093c0071639046e003859a821b001c5c84107800e2caa080c007155903fe0038ae881f3001c58340f3800e2cca077c00716a5039600389fc81bb001c1de40db800e1682067c00713e902f60038af8816f001c2ce4099951a02640bc828c813335b40b98d7e812b001c1dc407d991607cc9538f1700fa0b540844093820a13742b181b504d9022659e8181140a034c3f5878e80ff001c2cf4071913a034a037c70f00e201bc60b82d3074621e42c5813b21ca444c54789d711961a5c78e8117150d01be037870f09a601c43978c170746162c83c40718fea2a5a037c79d21220faa031cb5900fe1142030c007040a2a2c3ce820e80bf385407b8e030fd629f202dc0070236059202cc0070401015607f85188093001c0864043802a14dc4fc40358686041a017c0071fd50066003852a801b3e14769814b1b91001e8488007005e010c00c81a1006a081479f8043001900d693c80628033006458f4007800e00647f7402f8032069a003c007006a42445984007a122010c003930f075e00640d38035040a00bc4bf84a4806b001c00c8787006a4c3c1d78055005e01241f08061249500be02a806b00de4c3c1d78019034e1a4c01787670d6e221c14586ed101a0f8c1e3832105ba033c20f86d680ab0ff498784c303a21a4c02180190ece01543d9836b01b602542cc4055a61e0ebc00c81a7005e1d9c02483e107c6492c49c837b00bd012698783af009201d402d4035800e010c00c8b1b162249e455584d70069001e00c81a700b2001c09e8280800f010c0038a3c809300bc3b383830c7a0c82017d4c1251a022400c81a7005e010c0038a3d00b228ec2d18054805f00bc379925d298200bc37986ff0132022484883b1009200640d3805f01260b7403a8071078d02663b3816e81270f8c1f0807184720b8c172831080bf010c00c80f880930ec400c81a70d42010c135888700bd00be848807109c200bc3b38098805f530403884e1005e041408080e4805f00645bf8089034e010c3b3837101263e9c024897f16ee0ec48fc817505220f942bf802f156e1662049c0190112069c02187370f920faa024c37107c201247ce4071a98203cc0498071016e00640218599034e01240ff40b780e2024ca6080f307c20f8c00c80430b32069c3508783016e1214a1f82710cb902de00c81a7008625fc48d4071812653040448019034e010c3b3807107c62adc02f4071812653040448019034e010c05b823b00e102de0498767227a20d41e3805a81331c643804093847e0b2a038c3c71832123202fc97f00a9016e021801912fe30647ba40598032001c51f4043a122016404c86c900b6120c003876f261e0ff41cb8043049a0ecc1d88c3b146e28d40318a3914661cb445981cb059a017c51d404381324244241804300e2018c56d89ef24f220ec557407180b60ff4848805901321b242418007008601c451a8a430e8641c451b8839213e274a038c01900b6069c02c80990906010c0db8093034201c2049d09100b649e426186930ece024a04cd09100b600640038059147e2c7c57185c90d5a0ff493c816716322a944f2872d215d016e04c801916fe02dc00c85250a82069c02d40b780322dfc0039091016e2c9403140b780322dfc04c9091034e010c39d81a11f6e05741f0409980322dfc00380590d9216bc2d98adf146e137439d8a7310a60b5c127409387c61ae4049808e812f1c0c2e640938ab20e2a047c681048e090c03b40718b6e3eda02fc719097d010e021836d00bd016e0d08fc8808701c4021805f075e079402d405f80860efc3cb807480b7017c1f540438032069c038804309ba016a021c3bf00861e5c1b783c681130064003896080870efc45a836f00e2016400c8767000e010c119873b034e108c5bf84270e0602240d08fbf15da2c22044c019034e0f2c5548a9d1542274439140438086018a038c3bf00b21d9c38c879700e20f1c03a80890ac601d41e383bf00b2134437f84dd274e023c57583bf05da2c245968063081e1aa445e408f877e00641e585b7000e2a745508a3315521ab446c40898cfe19cc232846329a20da415a84e50e0101d61e18b0280e30efc1b74063800e292202fc3d1000e28ba02cc06300b2017c3bc8019034e1d9c84383e701a601c4031805f216e117c03a83e107c6492c55d407580b2017c951806300e232dc27e938b0ece421c3bc83e708461dec00c81a70b26001c1d78347076217f433b9371100a0cf41ae85d114b101c63b3805900be1dec00c90b708be018403a807107c60d1c35b868080e3))) (q (q (ReplayFast.packedGroup 6 0xfac3ce80f8808b0f5c170816e80873c147aa81871c4d01060a08069073a0b443298651070a461c9e8403f8a6a010c09c8cb680734a0c038403582fa06d2010c6b321b1006600c86f7140a046c272819b0042034c85e93d50bc21bdc37880348043006437b8a0502361394378819b004242f49ea85e1006b0f9c5bf402181b6006437b8a050236116421184e50dfe00d401080390d0204fc04a82a107c6477c85b821714b609ec1a44039847a04fa01ac0db0d4604fa00dca0501da006c3c740218552023a00fc0ab0235006e5328397140a1694532801b125a29941bd85f100322dfc21d8cb6803729943f58a0502a20262002c2130192531c054849d04fe070c4724003815a00d401c80050c124a0c1a18b3d011200e40568035000a18241a180b1003a02bc03681fd0f2a0d048f88395113a4a0c001851f0082006c00f8513208617c407f401f807202b401a80050c120d0c058801d015e01b40fe87952506092c1a091f1072a0c7444e80210006147c03c92a7046614545e88625010a0114025401b807202b401a80050c120d0c058801d015e01b40fe87952506092c1a091f1072a227401080030a3e01042f186d71f7e144c312804504660212002c01b0006147c0568039009e07cc00f83450a2a00841518105004e0fa401a94c7020613ec9538005009a49bc049824b014e31846bf8f791e7e295423a85e307f6104c2778e7c803f00e401a8079254e007c01f8c330da500fe05680411b823dec0a587eb1d95006e0568035254e42f401f801b261a0cf201fc0ad217a00d4953803e809f02b460d8035254e013c902833c809f02b460d8035254e006c01fd4c706790086001851f007200d495380ad06761c7430480210036038414f82a32652531c1ca87950be2092c0e089a30bc618b2001c039006a02b4001804f06860d0402e8fcf007e14444df93a7113900fe0208ecb008200d4953803e80bb02b40018fcf006a4a9c006404f806a4a9c05680411836013c085800c809f306c765803f9b82052c7bd4003807200d403c92a7015a01040e8804f00ba182413f80031a1a101482f400383a202b40858ed31b92058c81d8075007e0b7c18082fd240a055c0014075a50a3e140a18fc880bb074401c8035015a01041a183410676017401f889d03f20fc44df8d1b0af901760e88d0d20be229414a93d4809f074460d90bd068200fc686829520bd00fe2888d1b14f100e601f8039006a4a9c0a24039816a02b201ac03f006a3d2401c804f014d00d6056805d054600d202ec039009e02b403a833b244a017485e807d12ea032c0fc80a4819702b485e81771376241c065893282ef00f401f804102ee2aa449389290d4e136c112417787963dd4260814111f9032e0a0892280fb013c01c807d014f247c0a0894e814b322c19e80c912924c3203ec0ad00ba01d49128341007201047ba8f7b18c212cc0d7807d052e0f1a03ec6cf098a305202ec05d1eea489401c81d880bb02b405284b300ea0cec08280cb064e017416a80a712221b4a025c04b009a3ff480890491b723f7c82682510e8e0afa02ec0ad014a01d419d8105020601f4912834100724b7c0d9805d049606ec022c0ad0a2614442f880ff0782011453c857d0826072c2378bcd05e2178c7f040a5815a01047bd9043014a4b7c0bb8fbe814b0104056807506760414081807d1b82410c7bd9225007202941a280a7078d029602080ad1a1a15f47e7814b1d9501d601c8041014a410c9128074814b02b40528fe9021e00844b586d2814b0294010896b26f21b4a052c0ad0a22489401c92050be201d436b8956807302b401c926f014e091405282a320ce0e541749235004e105c47140a5807200fc056926f18363a8c7a480a5033a050c7ca419d985202b201cc0ad007200d405a819c806b0d0c01a80a9003a006c230820304c2043a01ac34300da01ac0fd802100690676645803f028b3e546cd803f028a3d2201cc0ad033a0324054801f0036078401c419d833a067c3b680ad096212cc226826524c1067e05680411ef607947df8143033e3b2c8f78fce83cb0324054864100360e540f0c2e12409067e0a292611b810676027894f033a1db4106419d815a00f401f80410136067c0648749077e06743f09181216e25ec1638cb924de0a8c4b2913b2509013e843804e83b3247c1e5897a839718c4483404f815a1dac3f58a050395000e025804d009e363c7cd8bcd00063e420e5c76b25461bc44a2833c838b0a3c3ce84a313d506de3ce883e821b16340e280ef81de162408641538ce219f482d40cf8b8e2c143ce80ce820325bc080407b82a606b403f836d254618dc1b940618eda1dac03d806082a7002c2c784f700b204f4628406180c23142068c0d101922fa20a4c1b70576001a098c0c90f09049e2c58cc2824304fc42980dc820f0744198833708a903fe4e088f1079224aa065c07901960a5c10c83271a39021600e808504e6076207bc2f70556054a079c1a7017a3b1c08d805100bf017c0a4818f053102f60d393f102ce02f45788b7f01ee162c1b780f308b2424407f40f7824e02f605e8167034e4fc42c2836f01e6116484880ff005d03ce06d867701ed02f605e81a103a20b6c0b381a70eda03cc07c870109ca138c01c83d702620d343e240ff83c2072a05ec1670f3e02f43c380f90a42) (ReplayFast.packedGroup 6 0x143c00881210726018c3c7401b8036048c00c401b803217c400d801f0012006401285330a6e034c84883e107c60b6443882a3008e0d240518107004d007e00d80190a9e004400f85f1004a017c28880dd00620e4a00fc01b0032153c50280190022007c15d90910cba0cf403f81d70399007e06e801e8037006c502878f0012006406e82870021006e00d85ef0031006e0e880190be201cc502801b0032163c0ad85f1013200cc84893f1006e027419e808b019e0392019c0190be21e3c09f8037000244f4027401b8032056c84881b50679006600d80330fd6017404d80191d8e281408d82ee80bf1bcc170840480bb006408d8019034e3b1c02f40338ed219ec338876d003600641e0888918c2315c42e897f09f6127443784b50a2231640198c49018611a405b8a6d0415009e09f817501d9007e0d880ec803700640d3811b1d8e289a00cc0790ac6139426e80190212006c00c80790ac6139426e8109025623ac3b587eb034e1bfc2118009062a25d402e813f030205c41318087004d006e2b186f106da03cc06e8c3d0021006603c81a70ac613742af876b0d1e281400c836d01e6424406e801f0a8a025c19e401980f2069c347855f0ed6006400d4079834e117c03c80d30d1e296c257407980f61fac22c807d010a002439d8109261a01ac4238078810b108c232802700fa11641b78343037a02f40d3836d0fd60374138807880fb059c087407b81c605e203cc0db0cb9014e942930d01c607440948ccd00a61db49f8833f16b20592029c129034602d46669285261a038c3f790bd00a601b63f781d1070e0d0c0a94053819a014c06884af0ac6096a029c4ad05620f1a019c12900a500c633a867f096a0752017c15903a5004601993f100220dc401c802f047e00c403c806d0192013203cc23f002200bc9f8803906e200cc01880b500f206440c28f3280f308fc008802f27e200e41b88033006202d43b68a0500f23abc7ce81571b4500c6018807b00fa501c715407d83320614706407b88624812018c0310332065c6f340799f9e01b4532815880db05fc0c286fc80670044848913d07c900be9f880110eda00e41b8802f002a04bc0948f0b006638cc5028bee8067061c7b1402fa7e2004401c83711f4e09a47b18fcf02863ad2008c02f00f601e41ea846d05c24fc43b6806d002250149ee806f002a04bc094805b04b6001c4388349168e146c019807f03ee077202dc059038e04f402d8e0480231db49f8846d00f20f5403d802f00da036403e801100c301840e3407d805e11b403d81cc80db281494180f1039a0cf2019c0150252049c07b402f80f601e41ea846d27e2071c02d802f25060054094812f009200cc8028ddf1b9a062c6e7403382da1724036402f805e01ec03c83d508da0b849f8823f00fa17c40248393006605f44ea80af01b205ac075816c8067111c019853702e501f62f7802e80f708fc29d802f047e1db425b883500fe099a017c46d005d01e611f82e1072901b60758dde80d31a5c6054061893a016a026c6970eda44f418d402583a20a5420240119c2e050c702400fa1220f8c1f08343046d0026004802500d2025408d804c80130094034806d03560254026800901da3f3c0088769001e28142aa4011806a153c03f81cd00c20042036c02500da02543c7406d804a3f3c0d5806d012a11ea036c095001300940d58faf004a06ac12a8025251e17c4004404d804a06ac2d2858102aa3f3c5028b5e804b06ac036804d012a0094666812900e237ec0c58de880e3063c0ca8edc804b06ac04a804d0272009401d818f032a3d5c7a68edd042602e47e78e71005a04747b384a70baa260421b806f1ed100960d58095009a01b403881391c52388c6fd8213031637a47e781291bae00b408e814b174a38e46998be90da6175406683b71d3209dc71b8e3b004a1d145cc80f4809b06ac026806d0356025471e81871e3201d6094801480db01b40d5809514ca33945028b6880db01d403880c904ee04e40d58095034e01b46148133007226541f182a309e601ec176407580e2032413b813903561d6c31d83b70c8e04a404a81ad01d2196c30c407183d201be09b801480db06ac04a8015025206b2004c1a10012051a034c76b050602540d5878f140a035c5be8183001d0176502865d00321e3a027c9d5015d003e23d88111f9e28143c74009a1222a94501804f147e2c7c09d8711079606dc3ce800f1052460c88888c511a613a43a1805d0f121cc403486910d2a1a5c5a48985001227c2034ca7b163232fc31d838d035101763c8864b0a721dda027d091154a013c57185c9163d013e09d9091140602540d3806109ee0282026c0951ed901062c680ee8073424451281b9005e0fac3ce803900820404037873701be090201cc1b907d62f043ce8a8102da00bc512805d037e1cdc06f8039048209145f185c7013a013412f8545009e071202ec1b907d60ea40b64041944a06e44e7804114d5013616781b9009a1d7c1e8922b119a232c40a8861225e513439b80df0072090435c84d301fa1474a09832f0a162c8c59481e3081218d4315403981be09040dc878d0072289485b84d307d60f9414986af0b8e05b43ce8cf102f62a0201cc25f0f1a037c84883eb07ca00e4284404f8d8a117c3b583730d222f0c368404d8e0a1c44522404b960a)) (q (ReplayFast.packedGroup 6 0x20948488be9002e49bc9258060802f4a1490283e5002603840718245002204841c9400f8036002c0068129016a33345ac800e801b006c00580b50036002c09487eb000600340c690cd0959003600587eb003604a486688248017000c005801f005e2814006801b0296299412b400d9ada06246dc400b8006007c00d800b001a281406481a302a2019a006c00b0006006c0a6815105860c4c00b400b8016006c9a893dd015a001c001801f0032172c01482c3019a0c4c1a590d50c86005c152802d029e1d1407b8419001a3c646f88f25091e10dc05d802b0086084c0e78024801b106406685cb030e38f4247800d1c4e00ae14d826b280100363a2800c8053002c00d80070006007c00c85cb0056052c00b812f199a0054021899105d6009421d82a4804b02b4092874504260d7c006882100ca3c9200bcddf030e39a2005c01b26a202b40038003003e00642e58a05019229940f880810346190c033802b17de052c44f8e69017e084c1428745086e002a006c213024a061c7268437018a002e43680fd1d29001e003801b26a24f7400c800b0bd20f7c29a80551081002e001801f0036005c01287eb0019001e0059091000e418a005d09100150096001801f0036005c793800d030e2994727400b80364f740018019000e002a00bd35127ba0d2c50281290591002e09e813b00b2040498d80370022027482b92872381001e001801b003217a409e82670abe0162001c01b00324f749a880072122002c0018f850bd20f7c7c38f811afe11dc04e8267092d000e001800b21220122001c03b0a3e002c848800700364f7400f8019004a00c400180171cfa13b42778f871ef200dc30b807f026a07c427b8695084a016a00bc031004a00ec00185230a3e002c00d8007002e4d443f592d500523bac06a88ad063a207430b403b800e047c08c8e7d0fd63baa018c00700364f7400c80b3034604bc73e84ed09de3e1c7bc80371f0201fc060848b1afd009600384371f01000e28f800b2122001c00d93dd003e00642e58003005239f427684ef004a3e1c7bc884f006e269c7c080eb00b201fc5ba8a4509ee13ec02991cd09d500a6003801f003604bc3f58a65199a010c10980288007006c003801700064f7400f80190b961edc02b886d104221540128e7d0fd62f2477582eb01fa0d6c014c43b1ec500962e584ed09de3e1c7bc80371f02133c234807e802f00b40158e7d062635fa001c03b00063812005c0070036007c00c8f81022a002c7c385e905fe05a400b8f85196e009466686c7025e16b473e8d7f25f202347bc4025895e158c03f4007a12200a40038019004a00c401783e50026024424c82ec80670dcc17640318036007c09484cd03a201d2012c029000e006c00c802502524a1466680df17d20732012c01b26a2001c40e8029003e0064017802507c200e40e882db0062012c06f81cd1572037c0e685eb17fe01fa014c033005100de98d81c88067424400d80c9034604dc0f880b5196e04c401380908053001c00f80190052424401b80df0066073201bc00721220fac2e3804a8053006400d80c907b1008e00d80c91136010402840078036001c05a801f003201d401e80230bd5001e01b8007005200f600d80190bd2492c8488031007a071c0e685c905762c2201ec01f06e600ce27b807e806317142e385bb038e0dcc58a4029806e006c00c80070bd2492c16c82eb00660c749a8801f0b9628140648a6503e202044ca81a3062e0444369803109f617142e385bb038e2c5401481af069100c60188e551dca3b9c76c8edb005a10dc06282130e8a0ca2018c03d007e22546a08e6d1cde39dc73c802b006100fe4b987d1104200fc7a890dd1ebd00fe4b987cd0f8e1f4c41787cf106e1f4441092dd007e3d3c04f8f4a807f00fc86e8f5c807f10dc06284cf061611a42868f5a800f00dc003801b0192068c09b889b132a007c50280510082146c01f8ba3092501060da82ad0af22c52003c03701ee007c00c803f2636049c84882d903a206d40038ab90bd500fe00c815d0b1a08a4a1e8149008100de18e801b27ba007c00c8009008a00d401b8011007e4c6c21193bd07fe011ca1e810d01ed011e004803700222d3439c824d0bd2005409c8cb70ac610640278195008e373a027cde11dc23b9452380fa807f002401a80370022006c0228019007e0242023c1130b9617a46ff8e01086e14043e5403781ba06c40388dfa806b0024170926f008a00cc00d9351019207c494180a90346020c09b839301ba00441a480e9064e024465b80268067006c01781f1006649d40044033803600bc0f890f88063084c3a28192804f4a8c1624025a90a37e200fc1ef18c2007c3b587690df21db400d93dd26a20094035879b025204d40af825a804b1da43b683e100121bdc66681a3019201b45f281951859007e00d801f19e631840c68189180602d4621401f8036007c0c8818f031630d405a8bf2803f006c6298197033230b405a8be48037006c5cb8671167a19a44af86d0803700642f880190bde007c00d868f004600241b6801901ba00dc008401fa122007a011c12d0049007e03f801b0d1e00c400f802727aa12ec31c8bfd004610fc33a89c4806304b4004802583a200945ef40278032006c347801f242600d4937803700b5007e00d868f00be036407380190a6a) (q (ReplayFast.packedGroup 4 0x6c9a893dd0006001c0c5818f000a002466684af018e157c0054009825204bc07b814f1b99001600080090006001c0c5818f003e006c0028ccd025204bc0178dcd007a23dc2d6814b00cd001600c8001001e002400d935127ba000c063800d005e0014029400d80364f749a8800f018e1b4c5ac84af0002000c00680210c6a01a4943808700220f940fa8077001500460008009007a001a006c01b27ba4d4400780010012001c530803d11ed0006007801b26a24f74000879723be020460f40018006003c00480190002001615d800a8003006c00f8a05000603240d18067026e07c453280b500124d449ee8007031600340118351004e100418b85590022045c000866d0d2204fc0b281db010200744ad814b1cca39640028e62802328140c8818b2506531c0ef86b915620074040829d03b5003e00d935127ba000c0038019002e003c0648027066a0582007c013212200ca004c003000e062c0c7801b00320024007801706da0a0c06e806f00ea005409c806b196e01342ae85631b9a10640a58d24801f002400180070316063c00d94050022003c06e81b1016a00d401c81a4802f4244009800c801f002400880dd036201d46f4400d855a199a005c13d00b1001e007800d0036002c0948ccd0fd6001c28f801927ba4d4405a834b00ea) (ReplayFast.packedGroup 0 0x1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31569 : (runProg 6 (evenMask 217) (s31569,get4 s31569 0) p31569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h77 h78 h79 h96 h104 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31569 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R (R Z7675 u104 104) u111 111),(R u1 Z6 1)⟩,⟨Z968,(R (R Z5195 u32 32) u96 96),Z968,Z968⟩,⟨Z1761,Z6086,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6927 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3775,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R (R Z5440 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1949,(R Z6338 u111 111),Z1949,Z1949⟩,⟨(R u117 Z2752 117),Z7068,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z523,Z4290,Z523,Z523⟩,⟨Z1319,(R (R Z5619 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2196,Z6622,Z2196,Z2196⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7224 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4476 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1470,(R Z5767 u106 106),Z1470,Z1470⟩,⟨Z2362,Z6779,Z2362,Z2362⟩,⟨(R Z3207 u128 128),(R (R (R Z7385 u77 77) u104 104) u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R (R Z7720 u104 104) u111 111),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z5256,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,(R Z6146 u104 104),Z1814,Z1814⟩,⟨Z2646,(R Z6968 u111 111),Z2646,Z2646⟩⟩,⟨⟨Z304,Z3830,Z304,Z304⟩,⟨Z1169,(R (R Z5512 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1982,Z6412,Z1982,Z1982⟩,⟨(R u117 Z2788 117),Z7098,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4372 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R (R Z5638 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2243,(R Z6692 u111 111),Z2243,Z2243⟩,⟨(R u121 Z2979 121),(R Z7269 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4560 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1509,Z5816,Z1509,Z1509⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6826 u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3270 64),(R Z7438 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3679,(R Z7773 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z6222 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,(R Z7006 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z347 4),Z3877,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1212 120),Z5565,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2032,(R Z6510 u104 104),Z2032,Z2032⟩,⟨(R u117 Z2846 117),Z7141,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1381,(R Z5669 u106 106),Z1381,Z1381⟩,⟨(R Z2289 u106 106),(R Z6732 u77 77),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3069 64),(R Z7316 u77 77),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z873,Z4671,Z873,Z873⟩,⟨Z1564,(R Z5966 u77 77),Z1564,Z1564⟩,⟨(R u15 Z2417 15),(R Z6866 u111 111),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3373,(R Z7474 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,(R Z7833 u104 104),(R u68 Z163 68)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R (R Z6284 u77 77) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z7046,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4137 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7180 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4449 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1422,Z5725,Z1422,Z1422⟩,⟨(R Z2346 u77 77),Z6753,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7349 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z916,(R (R Z5118 u32 32) u96 96),Z916,Z916⟩,⟨(R (R Z1602 u79 79) u96 96),Z6036,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u64 Z2471 64),(R Z6901 u77 77),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3464,(R Z7558 u111 111),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7693,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5232,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z6106 u77 77),Z1765,Z1765⟩,⟨Z2582,Z6933,Z2582,Z2582⟩⟩,⟨⟨Z228,Z3782,Z228,Z228⟩,⟨Z1151,Z5462,Z1151,Z1151⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z7073,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4318 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1328,(R (R Z5624 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2212,Z6636,Z2212,Z2212⟩,⟨(R u57 Z2949 57),Z7239,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4510,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1474,(R Z5776 u106 106),Z1474,Z1474⟩,⟨(R u14 Z2366 14),(R Z6787 u104 104),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3216 64),(R Z7393 u77 77),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7736,Z35⟩,⟨(R u68 Z1016 68),(R Z5269 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨(R Z2661 u123 123),Z6982,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z328 u79 79),Z3839,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1175,(R (R Z5516 u32 32) u96 96),Z1175,Z1175⟩,⟨Z1995,Z6422,Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z7114,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4391,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,(R (R Z5644 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2258,Z6716,Z2258,Z2258⟩,⟨(R u57 Z3002 57),(R Z7287 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4586 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1519 14),Z5829,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u15 Z2405 15),(R Z6836 u111 111),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3317,Z7444,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,(R Z7788 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z6236 u77 77),Z1871,Z1871⟩,⟨Z2716,(R Z7013 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1224 120),(R (R Z5587 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2053 u56 56),Z6517,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2898 120),Z7154,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4436 u32 32) u96 96),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1391 u123 123),Z5687,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2294 u106 106),Z6738,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3076,(R (R Z7329 u77 77) u111 111),Z3076,Z3076⟩⟩,⟨⟨Z888,Z4706,Z888,Z888⟩,⟨Z1568,Z5986,Z1568,Z1568⟩,⟨(R u15 Z2421 15),(R Z6875 u111 111),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3417,(R Z7480 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨Z1924,Z6310,Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z7050 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z453 14),Z4162,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u121 Z1280 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z6570,Z2140,Z2140⟩,⟨(R u57 Z2928 57),(R Z7184 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4457 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1430,Z5737,Z1430,Z1430⟩,⟨Z2350,Z6759,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7357 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z930,(R (R Z5122 u32 32) u96 96),Z930,Z930⟩,⟨(R u65 Z1689 65),Z6044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6907,Z2493,Z2493⟩,⟨Z3491,Z7579,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7702 u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z5238 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z6118,Z1787,Z1787⟩,⟨Z2602,Z6937,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3789,Z270,Z270⟩,⟨Z1157,Z5496,Z1157,Z1157⟩,⟨(R Z1971 u104 104),Z6368,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7078,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z546,Z4340,Z546,Z546⟩,⟨Z1335,(R (R Z5629 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2224,(R Z6656 u104 104),Z2224,Z2224⟩,⟨(R u57 Z2953 57),Z7250,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4522,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1497 u77 77),(R Z5788 u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2377,Z6796,Z2377,Z2377⟩,⟨Z3237,(R Z7408 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R Z7745 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z5324,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z6194,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6988,Z2668,Z2668⟩⟩,⟨⟨(R Z333 u79 79),Z3861,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1179,Z5539,Z1179,Z1179⟩,⟨Z2016,Z6462,Z2016,Z2016⟩,⟨(R u53 Z2822 53),Z7120,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1368,(R (R Z5651 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2268,Z6720,Z2268,Z2268⟩,⟨(R u57 Z3012 57),(R Z7295 u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4618,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1535,Z5852,Z1535,Z1535⟩,⟨Z2409,Z6844,Z2409,Z2409⟩,⟨Z3337,(R Z7455 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,(R Z7800 u111 111),(R u4 Z154 4)⟩,⟨Z1088,Z5372,Z1088,Z1088⟩,⟨(R u53 Z1881 53),(R Z6256 u77 77),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2724 53),(R Z7031 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R (R Z5591 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7163,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4440 u32 32) u96 96),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1398,Z5706,Z1398,Z1398⟩,⟨Z2318,Z6743,Z2318,Z2318⟩,⟨Z3098,(R Z7338 u77 77),Z3098,Z3098⟩⟩,⟨⟨Z899,(R (R Z5060 u32 32) u96 96),Z899,Z899⟩,⟨(R u15 Z1572 15),Z6002,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2460 64),Z6886,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3428,Z7493,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R (R Z5431 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1933,Z6318,Z1933,Z1933⟩,⟨(R u117 Z2743 117),(R Z7058 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4227,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1302,Z1302⟩,⟨Z2157,(R Z6589 u111 111),Z2157,Z2157⟩,⟨(R u121 Z2933 121),Z7192,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4462 u32 32) u96 96),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1442 u96 96),Z5751,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2354,(R Z6767 u77 77),Z2354,Z2354⟩,⟨(R u64 Z3170 64),(R (R Z7364 u77 77) u104 104),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z941,Z5131,Z941,Z941⟩,⟨(R u65 Z1700 65),Z6064,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6914 u111 111),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3500,(R Z7594 u111 111),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,Z7710,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1803,Z6134,Z1803,Z1803⟩,⟨Z2623,Z6946,Z2623,Z2623⟩⟩,⟨⟨(R Z280 u78 78),Z3806,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1163,Z5508,Z1163,Z1163⟩,⟨Z1975,Z6394,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z7086,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4368,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,(R (R Z5633 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2239 u123 123),(R Z6666 u104 104),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2973 121),(R Z7254 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4548,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1505,Z5801,Z1505,Z1505⟩,⟨(R (R Z2396 u78 78) u106 106),Z6810,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7430,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,(R (R Z7756 u104 104) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z6206,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,(R Z6995 u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1185,Z5557,Z1185,Z1185⟩,⟨(R (R Z2027 u104 104) u111 111),Z6497,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7129,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4425 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,Z5662,Z1373,Z1373⟩,⟨Z2276,Z6726,Z2276,Z2276⟩,⟨Z3052,(R (R Z7301 u77 77) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z849 65),Z4644,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5868,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2413,(R Z6853 u111 111),Z2413,Z2413⟩,⟨Z3353,(R Z7462 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3710,(R Z7812 u111 111),(R u68 Z159 68)⟩,⟨Z1100,Z5383,Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R Z6276 u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),Z7041,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3922 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2093 57),Z6542,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),(R Z7176 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4444 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1415 u32 32),Z5717,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2326,(R Z6748 u77 77),Z2326,Z2326⟩,⟨(R Z3102 u123 123),(R Z7344 u77 77),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z911,(R (R Z5102 u32 32) u96 96),Z911,Z911⟩,⟨Z1594,(R Z6018 u111 111),Z1594,Z1594⟩,⟨(R u64 Z2464 64),Z6892,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3454,Z7523,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R (R Z5435 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1940,(R Z6328 u104 104),Z1940,Z1940⟩,⟨(R u117 Z2748 117),(R Z7063 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4264 u32 32) u96 96),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1313,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨Z2162,(R Z6606 u104 104),Z2162,Z2162⟩,⟨(R u121 Z2941 121),(R Z7199 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4466 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1447,(R Z5758 u106 106),Z1447,Z1447⟩,⟨(R u14 Z2358 14),(R (R Z6773 u77 77) u104 104),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3203,(R (R Z7374 u77 77) u111 111),Z3203,Z3203⟩⟩,⟨⟨Z961,Z5185,Z961,Z961⟩,⟨Z1729,Z6074,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6921 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3542,Z7688,(R u1 Z10 1)⟩,⟨Z969,(R (R Z5209 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1762 u106 106),(R Z6092 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z6928 u77 77),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z213 65),Z3776,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R (R Z5441 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1950,(R Z6340 u111 111),Z1950,Z1950⟩,⟨Z2753,Z7070,Z2753,Z2753⟩⟩,⟨⟨Z529,Z4309,Z529,Z529⟩,⟨Z1325,(R (R Z5620 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2198,(R Z6630 u104 104),Z2198,Z2198⟩,⟨Z2946,Z7228,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z714 15),Z4486,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1471,(R Z5769 u106 106),Z1471,Z1471⟩,⟨(R u14 Z2363 14),Z6783,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3208 u128 128),(R Z7388 u77 77),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7723,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5260,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨Z2649,Z6972,Z2649,Z2649⟩⟩,⟨⟨Z310,Z3833,Z310,Z310⟩,⟨Z1172,(R (R Z5513 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1983,Z6414,Z1983,Z1983⟩,⟨(R u117 Z2789 117),(R Z7104 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4373,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,(R (R Z5640 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2245,Z6713,Z2245,Z2245⟩,⟨(R u121 Z2981 121),(R Z7275 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4562 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1510 14),Z5821,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2402,Z6830,Z2402,Z2402⟩,⟨(R u64 Z3276 64),Z7439,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R Z7779 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R Z6224 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z7009,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1215 120),Z5574,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2034,(R Z6512 u104 104),Z2034,Z2034⟩,⟨(R u117 Z2847 117),(R Z7142 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1384,(R Z5670 u106 106),Z1384,Z1384⟩,⟨(R Z2290 u106 106),Z6733,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3070 64),(R (R Z7317 u77 77) u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z875,Z4690,Z875,Z875⟩,⟨(R u15 Z1565 15),Z5970,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2418,(R Z6870 u104 104),Z2418,Z2418⟩,⟨Z3382,(R Z7475 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3721,(R (R Z7834 u104 104) u111 111),(R u68 Z164 68)⟩,⟨Z1107,Z5407,Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R Z6286 u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z7047 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4138 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5601 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6556,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7181 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4450 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1423,Z5730,Z1423,Z1423⟩,⟨(R (R Z2347 u77 77) u111 111),Z6754,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7350 u77 77) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z917,(R (R Z5119 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6038 u77 77),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2472,Z6902,Z2472,Z2472⟩,⟨Z3465,(R Z7561 u111 111),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7694 u111 111),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z5235 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,(R Z6108 u77 77),Z1773,Z1773⟩,⟨Z2585,Z6934,Z2585,Z2585⟩⟩,⟨⟨(R u14 Z248 14),Z3784,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1153,Z5476,Z1153,Z1153⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z7074,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z543,(R (R Z4320 u32 32) u96 96),Z543,Z543⟩,⟨Z1329,(R (R Z5625 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2215,(R Z6642 u111 111),Z2215,Z2215⟩,⟨(R u57 Z2950 57),(R Z7245 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4516 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1478,(R Z5781 u106 106),Z1478,Z1478⟩,⟨(R u14 Z2367 14),Z6788,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u64 Z3218 64),Z7401,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,(R Z7738 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R u4 Z1825 4),(R Z6170 u77 77),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6983,Z2662,Z2662⟩⟩,⟨⟨(R Z329 u79 79),Z3840,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1176,(R (R Z5518 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1998,Z6424,Z1998,Z1998⟩,⟨(R u53 Z2819 53),(R Z7115 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4395,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R (R Z5645 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2264,Z6717,Z2264,Z2264⟩,⟨(R u57 Z3003 57),(R Z7290 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4592,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u14 Z1520 14),Z5836,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2406,Z6839,Z2406,Z2406⟩,⟨Z3321,Z7445,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,Z7792,(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z5355,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z6238 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z7019 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2054 u56 56),Z6518,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z7155 u111 111),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4437 u32 32) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1392 u123 123),Z5691,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨Z3092,(R Z7332 u77 77),Z3092,Z3092⟩⟩,⟨⟨Z890,Z4708,Z890,Z890⟩,⟨(R u15 Z1569 15),Z5990,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2454,(R Z6878 u111 111),Z2454,Z2454⟩,⟨Z3422,(R Z7483 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3727,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R (R Z5418 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1925,Z6312,Z1925,Z1925⟩,⟨(R u117 Z2740 117),(R Z7053 u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4166,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1288,(R (R Z5607 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2147,(R Z6578 u104 104),Z2147,Z2147⟩,⟨(R u57 Z2929 57),(R (R Z7185 u77 77) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4458 u32 32) u96 96),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1435,Z5741,Z1435,Z1435⟩,⟨Z2351,Z6760,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7358 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z935,(R (R Z5124 u32 32) u96 96),Z935,Z935⟩,⟨(R u65 Z1692 65),Z6052,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6908,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3495,Z7580,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7707,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5239 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1796,Z6125,Z1796,Z1796⟩,⟨Z2607,Z6938,Z2607,Z2607⟩⟩,⟨⟨(R Z275 u78 78),Z3791,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1158,Z5500,Z1158,Z1158⟩,⟨(R Z1972 u104 104),Z6370,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7079 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4344,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,(R (R Z5630 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2230,(R Z6660 u104 104),Z2230,Z2230⟩,⟨(R u57 Z2954 57),(R Z7251 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4524,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1498 u77 77),Z5789,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2382,Z6797,Z2382,Z2382⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7411,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7746,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z5327 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1833 4),Z6196,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R Z6989 u111 111),Z2669,Z2669⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1180,Z5540,Z1180,Z1180⟩,⟨Z2022,Z6493,Z2022,Z2022⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7124,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z4419,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1369,(R (R Z5652 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2273,Z6721,Z2273,Z2273⟩,⟨(R u57 Z3013 57),(R Z7296 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,Z5855,Z1544,Z1544⟩,⟨(R u15 Z2410 15),(R Z6845 u111 111),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3341,Z7456,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3694,(R Z7803 u104 104),(R u4 Z156 4)⟩,⟨Z1093,(R Z5376 u106 106),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R Z6260 u77 77),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z7032,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3886,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1248 57),(R (R Z5592 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6534,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z7164 u111 111),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4441 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1403,Z5707,Z1403,Z1403⟩,⟨Z2319,Z6744,Z2319,Z2319⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7339 u77 77),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z901,(R (R Z5075 u32 32) u96 96),Z901,Z901⟩,⟨(R u15 Z1573 15),Z6004,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2461,Z6888,Z2461,Z2461⟩,⟨Z3430,Z7512,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3735,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R (R Z5432 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1935,Z6322,Z1935,Z1935⟩,⟨(R u117 Z2744 117),(R Z7059 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4248,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1305,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1305,Z1305⟩,⟨Z2158,(R Z6592 u111 111),Z2158,Z2158⟩,⟨(R u121 Z2934 121),Z7193,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4463 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1443 u96 96),Z5752,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u14 Z2355 14),(R Z6768 u77 77),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3172 64),(R Z7366 u77 77),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z954,Z5147,Z954,Z954⟩,⟨Z1706,Z6068,Z1706,Z1706⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6917 u77 77),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3501,Z7597,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R Z7712 u104 104),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,Z6136,Z1805,Z1805⟩,⟨Z2634,Z6952,Z2634,Z2634⟩⟩,⟨⟨Z281,Z3808,Z281,Z281⟩,⟨Z1164,(R (R Z5509 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1976 u104 104),Z6402,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2785 117),Z7087,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4369 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,(R (R Z5635 u32 32) u96 96),Z1340,Z1340⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6680 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 Z2974 121),Z7255,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4550,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u14 Z1506 14),Z5806,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6815 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7431 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3674,(R Z7760 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z6208,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2697 120),Z6996,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3874,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),Z5559,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6502,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2843 117),Z7132,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4426 u32 32) u96 96),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1375,(R Z5664 u106 106),Z1375,Z1375⟩,⟨Z2278,Z6727,Z2278,Z2278⟩,⟨(R u64 Z3058 64),(R Z7302 u77 77),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4647,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5927,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2414 15),Z6858,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3355,Z7464,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,Z7813,(R u68 Z160 68)⟩,⟨Z1101,Z5391,Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R Z6278 u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z7042,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3923 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6544,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R Z7177 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4445 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1418,Z5718,Z1418,Z1418⟩,⟨(R Z2342 u111 111),Z6749,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z7345 u77 77),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z913,(R (R Z5115 u32 32) u96 96),Z913,Z913⟩,⟨Z1597,(R Z6020 u111 111),Z1597,Z1597⟩,⟨(R u64 Z2466 64),Z6896,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3456,(R Z7528 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3741,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R (R Z5436 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1942,Z6330,Z1942,Z1942⟩,⟨(R u117 Z2749 117),(R Z7064 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4270,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1314,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1314,Z1314⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7205,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4467 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1448,(R Z5760 u106 106),Z1448,Z1448⟩,⟨Z2359,(R Z6774 u77 77),Z2359,Z2359⟩,⟨Z3204,(R (R Z7380 u77 77) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z964,Z5191,Z964,Z964⟩,⟨Z1734,Z6076,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6922 u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7649 u111 111),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3547,Z7689,(R u1 Z11 1)⟩,⟨Z970,Z5220,Z970,Z970⟩,⟨(R Z1763 u106 106),Z6094,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,(R (R Z6929 u77 77) u111 111),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z214 65),Z3778,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z5442 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1955,Z6342,Z1955,Z1955⟩,⟨(R u53 Z2758 53),Z7071,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z535,Z4310,Z535,Z535⟩,⟨Z1326,(R (R Z5622 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2207,(R Z6632 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7235 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4487,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1472,(R Z5772 u106 106),Z1472,Z1472⟩,⟨(R u14 Z2364 14),Z6784,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3209,(R (R Z7389 u77 77) u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z7724 u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5261,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,Z6154,Z1816,Z1816⟩,⟨Z2658,(R Z6976 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z317,Z3835,Z317,Z317⟩,⟨Z1173,(R (R Z5514 u32 32) u96 96),Z1173,Z1173⟩,⟨Z1984,Z6416,Z1984,Z1984⟩,⟨Z2806,Z7107,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z566 4),Z4378,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1352,(R (R Z5641 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2248,Z6714,Z2248,Z2248⟩,⟨(R u57 Z3000 57),(R (R Z7280 u104 104) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4572 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1517 14),Z5822,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2403,Z6831,Z2403,Z2403⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7440,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R Z7782 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5349 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),Z6226,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2709 120),(R Z7010 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1218 120),Z5584,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2051 u56 56),Z6513,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u117 Z2848 117),Z7148,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4433 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1389 u123 123),Z5680,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2291 u106 106),Z6736,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3071 64),(R Z7323 u77 77),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z882,Z4692,Z882,Z882⟩,⟨Z1566,Z5974,Z1566,Z1566⟩,⟨(R u15 Z2419 15),(R (R Z6871 u104 104) u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3384,(R (R Z7476 u104 104) u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3722,(R (R Z7837 u104 104) u111 111),(R u68 Z165 68)⟩,⟨Z1110,Z5411,Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z6294,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z7048,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4140 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1277 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6560 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R (R Z7182 u77 77) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4451 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1424,Z5731,Z1424,Z1424⟩,⟨Z2348,Z6755,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7353 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z924,(R (R Z5120 u32 32) u96 96),Z924,Z924⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6040 u77 77),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u64 Z2473 64),Z6905,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3488,Z7570,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7699 u104 104),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5236 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1779,Z6110,Z1779,Z1779⟩,⟨Z2600,Z6935,Z2600,Z2600⟩⟩,⟨⟨Z251,Z3786,Z251,Z251⟩,⟨Z1155,Z5479,Z1155,Z1155⟩,⟨Z1969,Z6364,Z1969,Z1969⟩,⟨(R u53 Z2762 53),(R Z7076 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4328,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1330,(R (R Z5626 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2217,(R Z6644 u111 111),Z2217,Z2217⟩,⟨(R u57 Z2951 57),Z7248,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4518,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1495,(R Z5782 u106 106),Z1495,Z1495⟩,⟨(R u14 Z2368 14),Z6789,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 Z3219 64),Z7402,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,Z7743,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),Z5306,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z6172 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),Z6985,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨Z1177,(R (R Z5519 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2001,(R Z6428 u104 104),Z2001,Z2001⟩,⟨(R u53 Z2820 53),Z7118,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4397,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,(R (R Z5646 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2266,Z6718,Z2266,Z2266⟩,⟨(R u57 Z3010 57),(R Z7293 u77 77),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4594,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1531,Z5837,Z1531,Z1531⟩,⟨Z2407,Z6840,Z2407,Z2407⟩,⟨Z3331,Z7449,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,(R Z7794 u111 111),(R u4 Z145 4)⟩,⟨Z1076,Z5357,Z1076,Z1076⟩,⟨(R u53 Z1877 53),(R Z6250 u77 77),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2722 53),(R (R Z7024 u104 104) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R (R Z5589 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2055 u56 56),Z6519,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7159 u104 104),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4438 u32 32) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1393 u123 123),Z5692,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2306,Z6740,Z2306,Z2306⟩,⟨Z3093,(R Z7333 u77 77),Z3093,Z3093⟩⟩,⟨⟨Z895,Z4730,Z895,Z895⟩,⟨(R u15 Z1570 15),Z5994,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2457 64),Z6884,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3424,Z7491,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,Z5428,Z1117,Z1117⟩,⟨Z1929,Z6314,Z1929,Z1929⟩,⟨(R u117 Z2741 117),(R Z7056 u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,(R (R Z4202 u32 32) u96 96),Z464,Z464⟩,⟨Z1299,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1299,Z1299⟩,⟨Z2149,Z6581,Z2149,Z2149⟩,⟨(R u121 Z2931 121),Z7190,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4459 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1436,Z5742,Z1436,Z1436⟩,⟨(R u14 Z2352 14),(R Z6761 u111 111),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7359 u77 77) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z938,(R (R Z5125 u32 32) u96 96),Z938,Z938⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6910,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3496,Z7588,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7708,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5240 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1797,Z6126,Z1797,Z1797⟩,⟨Z2608,Z6942,Z2608,Z2608⟩⟩,⟨⟨(R Z276 u78 78),Z3801,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1160,Z5501,Z1160,Z1160⟩,⟨(R Z1973 u104 104),(R Z6378 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7080,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4352,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,(R (R Z5631 u32 32) u96 96),Z1337,Z1337⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6662 u104 104) u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2955 57),Z7252,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4526,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1499 u77 77),Z5794,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2388,Z6802,Z2388,Z2388⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7420 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,Z7749,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),Z6200,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2693 120),Z6992,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R Z5544 u106 106),Z1181,Z1181⟩,⟨(R (R Z2024 u104 104) u111 111),Z6494,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7125 u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4421 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,(R Z5653 u106 106),Z1370,Z1370⟩,⟨Z2274,Z6722,Z2274,Z2274⟩,⟨(R u57 Z3014 57),(R Z7297 u77 77),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4622,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5861,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u15 Z2411 15),Z6848,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R (R Z7805 u104 104) u111 111),(R u4 Z157 4)⟩,⟨Z1097,(R Z5379 u106 106),Z1097,Z1097⟩,⟨(R u117 Z1900 117),(R Z6262 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),(R Z7037 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,Z3889,Z387,Z387⟩,⟨(R u57 Z1253 57),(R (R Z5593 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z6536,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z7167 u111 111),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4442 u32 32) u96 96),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1404,(R Z5709 u106 106),Z1404,Z1404⟩,⟨Z2320,(R Z6745 u111 111),Z2320,Z2320⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7340 u77 77) u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z903,Z5080,Z903,Z903⟩,⟨Z1590,(R Z6006 u104 104),Z1590,Z1590⟩,⟨(R u64 Z2462 64),Z6890,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3451,Z7514,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3737,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1122,Z1122⟩,⟨Z1937,Z6324,Z1937,Z1937⟩,⟨(R u117 Z2745 117),(R Z7060 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4261 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1310,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1310,Z1310⟩,⟨Z2159,Z6602,Z2159,Z2159⟩,⟨(R u121 Z2939 121),Z7195,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4464 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1445 u96 96),(R Z5753 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2356,(R Z6769 u77 77),Z2356,Z2356⟩,⟨(R u64 Z3174 64),(R (R Z7367 u77 77) u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z956,Z5163,Z956,Z956⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨Z2507,(R Z6919 u77 77),Z2507,Z2507⟩,⟨Z3505,(R Z7615 u111 111),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3583,(R Z7715 u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,Z6138,Z1808,Z1808⟩,⟨Z2635,Z6957,Z2635,Z2635⟩⟩,⟨⟨(R u15 Z295 15),Z3809,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1165,(R (R Z5510 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z7091,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4370 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1341,(R (R Z5636 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2241 u111 111) u123 123),Z6682,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 Z2976 121),Z7261,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4552,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1507,Z5809,Z1507,Z1507⟩,⟨(R Z2398 u78 78),Z6818,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3265 64),Z7435,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,(R Z7763 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R Z6212 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2703 120),(R Z6998 u111 111),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3875,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5563,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2029 u111 111),Z6506,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2844 117),Z7133,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z4428 u32 32) u96 96),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1378,(R Z5665 u106 106),Z1378,Z1378⟩,⟨Z2285,(R Z6728 u111 111),Z2285,Z2285⟩,⟨(R u64 Z3059 64),(R Z7303 u77 77),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨(R (R Z1552 u78 78) u96 96),Z5956,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2415,Z6859,Z2415,Z2415⟩,⟨Z3357,(R Z7465 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R (R Z7820 u104 104) u111 111),(R u68 Z161 68)⟩,⟨Z1102,Z5396,Z1102,Z1102⟩,⟨(R u117 Z1909 117),(R Z6280 u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z7043,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3970,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z6548 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z7178 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4446 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1419 u32 32),Z5723,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6751,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3105,(R (R Z7347 u77 77) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z914,(R (R Z5116 u32 32) u96 96),Z914,Z914⟩,⟨(R (R Z1600 u79 79) u96 96),Z6022,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u64 Z2468 64),Z6897,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3458,Z7535,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3756,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R (R Z5437 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1945,Z6334,Z1945,Z1945⟩,⟨(R u117 Z2750 117),(R (R Z7065 u77 77) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4283,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1315,(R (R Z5617 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2193,Z6612,Z2193,Z2193⟩,⟨(R u121 Z2943 121),(R Z7212 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4468 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1455,(R Z5761 u106 106),Z1455,Z1455⟩,⟨Z2360,(R Z6775 u77 77),Z2360,Z2360⟩,⟨(R Z3205 u128 128),(R (R Z7383 u77 77) u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z966,Z5192,Z966,Z966⟩,⟨Z1750,(R Z6080 u104 104),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6923 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,(R Z7657 u111 111),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3550,Z7692,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z5222 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),Z6102,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,Z6932,Z2581,Z2581⟩⟩,⟨⟨(R Z225 u77 77),Z3780,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1146,Z5461,Z1146,Z1146⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z7072,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4311,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1327,(R (R Z5623 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2210,Z6634,Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z7238,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4491,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1473,(R Z5773 u106 106),Z1473,Z1473⟩,⟨Z2365,Z6785,Z2365,Z2365⟩,⟨Z3211,(R (R Z7392 u77 77) u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7733,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5266,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R Z6158 u111 111),Z1817,Z1817⟩,⟨(R Z2660 u123 123),(R Z6979 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z323,Z3837,Z323,Z323⟩,⟨Z1174,(R (R Z5515 u32 32) u96 96),Z1174,Z1174⟩,⟨Z1986,Z6418,Z1986,Z1986⟩,⟨(R u53 Z2817 53),(R Z7112 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4387,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1355,(R (R Z5642 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2254,(R Z6715 u77 77),Z2254,Z2254⟩,⟨(R u57 Z3001 57),(R Z7284 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4584 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1518,Z5827,Z1518,Z1518⟩,⟨Z2404,Z6835,Z2404,Z2404⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7441 u111 111),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R (R Z7784 u104 104) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z6234 u77 77),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2710 120),Z7011,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),Z5585,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2052,Z6514,Z2052,Z2052⟩,⟨(R u120 Z2892 120),Z7153,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4434 u32 32) u96 96),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1390 u123 123),Z5685,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2292 u106 106),Z6737,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,(R Z7328 u77 77),Z3072,Z3072⟩⟩,⟨⟨Z885,Z4704,Z885,Z885⟩,⟨(R u15 Z1567 15),Z5978,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2420 15),Z6874,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3413,Z7479,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,(R Z7849 u111 111),(R u68 Z166 68)⟩,⟨Z1113,Z5416,Z1113,Z1113⟩,⟨Z1919,Z6306,Z1919,Z1919⟩,⟨(R u117 Z2738 117),Z7049,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z6562,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),(R Z7183 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4452 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1429,Z5736,Z1429,Z1429⟩,⟨Z2349,(R Z6758 u104 104),Z2349,Z2349⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7356 u77 77) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z926,(R (R Z5121 u32 32) u96 96),Z926,Z926⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2474 64),Z6906,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3489,Z7578,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7701,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z6114,Z1782,Z1782⟩,⟨Z2601,Z6936,Z2601,Z2601⟩⟩,⟨⟨Z264,Z3787,Z264,Z264⟩,⟨Z1156,Z5485,Z1156,Z1156⟩,⟨Z1970,Z6366,Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z7077,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4336,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1332,(R (R Z5627 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2219,(R Z6654 u104 104),Z2219,Z2219⟩,⟨(R u57 Z2952 57),Z7249,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4520,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1496 u77 77),(R Z5787 u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2376,(R Z6790 u111 111),Z2376,Z2376⟩,⟨(R u64 Z3221 64),Z7407,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,Z7744,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5314 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1828 4),Z6178,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z6986 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z332 u79 79),Z3859,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1178,(R (R Z5520 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2003,Z6430,Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z7119,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4416,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1367,(R (R Z5650 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2267,Z6719,Z2267,Z2267⟩,⟨(R u57 Z3011 57),(R Z7294 u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1533,Z5842,Z1533,Z1533⟩,⟨(R u15 Z2408 15),Z6843,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3333,(R Z7450 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R Z7797 u104 104),(R u4 Z147 4)⟩,⟨Z1082,Z5362,Z1082,Z1082⟩,⟨(R u53 Z1879 53),(R Z6254 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2723 53),(R Z7028 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z5590 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u56 56),(R Z6522 u111 111),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7160 u104 104) u111 111),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4439 u32 32) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨Z2316,(R Z6742 u104 104),Z2316,Z2316⟩,⟨Z3094,(R (R Z7337 u77 77) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z897,Z4731,Z897,Z897⟩,⟨Z1571,Z5998,Z1571,Z1571⟩,⟨Z2459,(R Z6885 u77 77),Z2459,Z2459⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3732,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,Z5429,Z1118,Z1118⟩,⟨Z1931,Z6316,Z1931,Z1931⟩,⟨(R u117 Z2742 117),(R Z7057 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4204 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1300,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨Z2151,Z6582,Z2151,Z2151⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4461 u32 32) u96 96),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1441 u96 96),Z5745,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2353,(R Z6764 u77 77),Z2353,Z2353⟩,⟨Z3158,(R Z7362 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z940,(R (R Z5126 u32 32) u96 96),Z940,Z940⟩,⟨(R u65 Z1698 65),Z6062,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6913,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3498,Z7589,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R Z7709 u111 111),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R Z5241 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z6130,Z1802,Z1802⟩,⟨Z2611,(R Z6943 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R Z279 u78 78),Z3803,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1161,Z5507,Z1161,Z1161⟩,⟨(R Z1974 u104 104),Z6382,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7085,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4364,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,(R (R Z5632 u32 32) u96 96),Z1338,Z1338⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6664 u104 104) u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2956 57),Z7253,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4546,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1500,Z5795,Z1500,Z1500⟩,⟨(R Z2395 u106 106),Z6809,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7424,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,(R Z7751 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5341 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),Z6202,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,Z6994,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,Z5556,Z1182,Z1182⟩,⟨(R Z2026 u104 104),Z6496,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7128,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4422 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z5661,Z1372,Z1372⟩,⟨Z2275,(R Z6725 u104 104),Z2275,Z2275⟩,⟨(R u57 Z3015 57),(R Z7298 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),Z5862,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2412,Z6852,Z2412,Z2412⟩,⟨Z3352,(R Z7458 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,(R Z7809 u111 111),(R u4 Z158 4)⟩,⟨Z1098,(R Z5381 u106 106),Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R (R Z6272 u77 77) u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2727 53),Z7038,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3890,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R (R Z5595 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2091 57),Z6538,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2914 57),(R Z7173 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4443 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1410,(R Z5716 u106 106),Z1410,Z1410⟩,⟨Z2321,Z6746,Z2321,Z2321⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7343 u77 77),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z908,(R (R Z5089 u32 32) u96 96),Z908,Z908⟩,⟨Z1592,Z6014,Z1592,Z1592⟩,⟨Z2463,Z6891,Z2463,Z2463⟩,⟨Z3452,Z7522,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3738,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R (R Z5434 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1939,(R Z6326 u104 104),Z1939,Z1939⟩,⟨(R u117 Z2747 117),(R (R Z7062 u77 77) u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,(R (R Z4262 u32 32) u96 96),Z493,Z493⟩,⟨Z1311,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1311,Z1311⟩,⟨Z2161,Z6604,Z2161,Z2161⟩,⟨(R u121 Z2940 121),Z7198,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4465 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1446 u96 96),(R Z5755 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2357 14),(R Z6770 u77 77),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3183,(R Z7373 u77 77),Z3183,Z3183⟩⟩,⟨⟨Z958,Z5177,Z958,Z958⟩,⟨Z1723,Z6072,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6920 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R (R Z7620 u104 104) u111 111),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3585,(R Z7718 u104 104),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,Z6142,Z1813,Z1813⟩,⟨Z2639,Z6961,Z2639,Z2639⟩⟩,⟨⟨(R u15 Z301 15),Z3823,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1167,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1167,Z1167⟩,⟨Z1978,Z6410,Z1978,Z1978⟩,⟨(R u117 Z2787 117),(R Z7092 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4371 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R (R Z5637 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2242,(R Z6690 u111 111),Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R Z7262 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,(R Z4556 u106 106),Z758,Z758⟩,⟨(R u14 Z1508 14),Z5810,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6825,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3267 64),Z7436,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3677,Z7772,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z6218,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2704 120),(R Z7003 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3876,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5564,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2031,Z6508,Z2031,Z2031⟩,⟨(R u117 Z2845 117),(R Z7134 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1379,(R Z5666 u106 106),Z1379,Z1379⟩,⟨Z2287,Z6731,Z2287,Z2287⟩,⟨Z3062,(R (R Z7304 u77 77) u111 111),Z3062,Z3062⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u15 Z2416 15),(R Z6860 u111 111),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3359,(R Z7471 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3718,(R Z7824 u111 111),(R u68 Z162 68)⟩,⟨Z1104,Z5402,Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R (R Z6282 u77 77) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),Z7044,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4126,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6552,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R Z7179 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4448 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1420 u32 32),Z5724,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2345 u77 77) u111 111),Z6752,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7348 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z915,(R (R (R Z5117 u32 32) u96 96) u106 106),Z915,Z915⟩,⟨(R Z1601 u96 96),Z6030,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2470 64),(R Z6898 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3462,(R Z7536 u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3763,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z5438 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1948,Z6336,Z1948,Z1948⟩,⟨(R u117 Z2751 117),(R Z7066 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,Z4286,Z517,Z517⟩,⟨Z1316,(R (R Z5618 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2194,(R Z6618 u111 111),Z2194,Z2194⟩,⟨(R u121 Z2944 121),Z7217,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4470,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1469,(R Z5766 u106 106),Z1469,Z1469⟩,⟨(R u14 Z2361 14),(R (R Z6776 u77 77) u111 111),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3206 u128 128),(R (R Z7384 u77 77) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z967,Z5193,Z967,Z967⟩,⟨(R Z1760 u106 106),Z6084,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6926 u77 77) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,(R Z7670 u111 111),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31569 ok31569)
