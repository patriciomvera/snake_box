import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s26472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794028) (lf 104464745218086) (lf 90117)) (node (lf 11342766245) (lf 139646432870446) (lf 11342766245) (lf 11342766245)) (node (lf 5704933397) (lf 9150666044325327929434) (lf 5704933397) (lf 5704933397)) (node (lf 2023603) (lf 8560181039900245147660) (lf 2023603) (lf 2023603))) (node (node (lf 1646745) (lf 100064484245558) (lf 1646745) (lf 1646745)) (node (lf 105015777091751) (lf 1116992771199516724) (lf 105015777091751) (lf 105015777091751)) (node (lf 794715) (lf 1022435872601735188) (lf 794715) (lf 794715)) (node (lf 2089087) (lf 7305766415188206534670) (lf 2089087) (lf 2089087))) (node (node (lf 10403111059) (lf 126452897726548) (lf 10403111059) (lf 10403111059)) (node (lf 8338874188302428700867) (lf 8043744286519220420662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 792723701014855716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 999883789738131478) (lf 3522863) (lf 3522863))) (node (node (lf 4228128791) (lf 126450682724396) (lf 4228128791) (lf 4228128791)) (node (lf 5167947789) (lf 123151745450062) (lf 5167947789) (lf 5167947789)) (node (lf 893029) (lf 972885278296047684) (lf 893029) (lf 893029)) (node (lf 3408231) (lf 114359544709146) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335431) (lf 9060335662) (lf 118759067680816) (lf 1335431)) (node (lf 3154468875) (lf 1080976068271767598) (lf 3154468875) (lf 3154468875)) (node (lf 135804653084887) (lf 639588119544446988) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 5903633721598635327502) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155085) (lf 1116992772072472630) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 139646433083444) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1022425977131155478) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 14899331086) (lf 3416479) (lf 3416479))) (node (node (lf 118209782161559) (lf 1026940570868416602) (lf 118209782161559) (lf 118209782161559)) (node (lf 47834057990211) (lf 8855473083357955145782) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 792724800526483494) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309881) (lf 91269531746326) (lf 3309881) (lf 3309881))) (node (node (lf 1843361) (lf 1026932871938015276) (lf 1843361) (lf 1843361)) (node (lf 12322920481182758551622) (lf 1144040757645852750) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 1044959922079203408) (lf 7449927759) (lf 7449927759)) (node (lf 3375473) (lf 7010555469509138186272) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1613957) (lf 131950321729582) (lf 999906882167013438) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 136347495596078) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 972854491970469900) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 7969687072256372719630) (lf 17114800375) (lf 17114800375))) (node (node (lf 9664848006) (lf 1035940073541779532) (lf 9664848006) (lf 9664848006)) (node (lf 172627486654490) (lf 1117012562409111604) (lf 172627486654490) (lf 172627486654490)) (node (lf 811075) (lf 828747000475746330) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 6789122476433113088020) (lf 3162383) (lf 3162383))) (node (node (lf 5972959257) (lf 1080989263955099748) (lf 5972959257) (lf 5972959257)) (node (lf 7047028805) (lf 1008918473160163404) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 1022424879364341808) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440975) (lf 999906879482658838) (lf 3440975) (lf 3440975))) (node (node (lf 92370051022980) (lf 1035945568885194796) (lf 92370051022980) (lf 92370051022980)) (node (lf 101553901350691461298487368) (lf 1117015860944044116) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192074449) (lf 6493893502061884063756) (lf 132507192074449) (lf 132507192074449)) (node (lf 3449251) (lf 7674728328156437577760) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598033) (lf 5637570567) (lf 118760409858116) (lf 598033)) (node (lf 31339638579221) (lf 1117018059967332398) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008925627905540248) (lf 1022425976594284558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456473) (lf 8560027918612425900046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940559) (lf 126452763508814) (lf 14026940559) (lf 14026940559)) (node (lf 1564857) (lf 7896125297933001785398) (lf 1564857) (lf 1564857)) (node (lf 134705543946405) (lf 1022418281220735008) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178789) (lf 999907978860085268) (lf 3178789) (lf 3178789))) (node (node (lf 14698111115) (lf 100059182383148) (lf 14698111115) (lf 14698111115)) (node (lf 6107537483) (lf 9371927886321861476428) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 936849884207251512) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 7231844337501482516506) (lf 3277145) (lf 3277145))) (node (node (lf 819747502366670982) (lf 1117018059967332396) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1080987069898653840) (lf 8486511197877514797142) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515)) (node (lf 3506559) (lf 101166076067876) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548871) (lf 126452897726508) (lf 118758396592166) (lf 548871)) (node (lf 11879653541) (lf 1026920777309929518) (lf 11879653541) (lf 11879653541)) (node (lf 48933972254741) (lf 8855464099248444571744) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 14899314700) (lf 1859795) (lf 1859795))) (node (node (lf 1812045835) (lf 963870384875814966) (lf 1812045835) (lf 1812045835)) (node (lf 105015642841255) (lf 963882476215304244) (lf 105015642841255) (lf 105015642841255)) (node (lf 794701) (lf 693636812631130134) (lf 794701) (lf 794701)) (node (lf 210015244632126) (lf 8560145012202737745934) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14161240211) (lf 136347495596039) (lf 14161240211) (lf 14161240211)) (node (lf 97926681079912863791333380) (lf 9150548930943806783542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 855774095798157348) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 6493974572352735019030) (lf 3309873) (lf 3309873))) (node (node (lf 4228079631) (lf 918834384642424876) (lf 4228079631) (lf 4228079631)) (node (lf 114912724033677) (lf 1080981565829988430) (lf 114912724033677) (lf 114912724033677)) (node (lf 892973) (lf 16845930564) (lf 892973) (lf 892973)) (node (lf 3539303) (lf 127553684439066) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597579) (lf 117656804573230) (lf 999903583229427768) (lf 1597579)) (node (lf 11068532859376786292772) (lf 123151745400878) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118211661586583) (lf 1022399588180606988) (lf 118211661586583) (lf 118211661586583)) (node (lf 16645005540) (lf 7010438366023221690382) (lf 16645005540) (lf 16645005540))) (node (node (lf 13758472331) (lf 112159246368844) (lf 13758472331) (lf 13758472331)) (node (lf 11511025036863824265240) (lf 126450682986548) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 124809469149206) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 6789077440436839301140) (lf 3383707) (lf 3383707))) (node (node (lf 7896026202252887867526) (lf 1144034161046044762) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 963880284776317062) (lf 9372026953419035902006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 882796793074057254) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473723) (lf 999895884366217238) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 125351037091884) (lf 11208532131) (lf 11208532131)) (node (lf 12322920480632667160590) (lf 1008923970718318676) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 1044953867785887832) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 7231952427191074488352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 136347495284743) (lf 114361960628286) (lf 319495)) (node (lf 11216124826914795094032) (lf 1117010363385823278) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103971162662587912732344344) (lf 16845471756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783975) (lf 6125039686479826386958) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731791) (lf 1117004866700378188) (lf 2214731791) (lf 2214731791)) (node (lf 4228309039) (lf 1080987063388209204) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 1022425977399590938) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 7969714097152671875092) (lf 3277077) (lf 3277077))) (node (node (lf 12416393367) (lf 1144039658738401380) (lf 12416393367) (lf 12416393367)) (node (lf 13490512069) (lf 1117004865827668044) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 972874283179769904) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 108861718052886) (lf 3211601) (lf 3211601))) (node (node (lf 125355601207428) (lf 1026940568519524396) (lf 125355601207428) (lf 125355601207428)) (node (lf 101553901350691461298454544) (lf 1117018059967332436) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856689) (lf 78074720927756) (lf 132507057856689) (lf 132507057856689)) (node (lf 3375485) (lf 108862389141536) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1187975) (lf 125353251864628) (lf 999917877820325958) (lf 1187975)) (node (lf 11363716797751741530148) (lf 1117024657037197358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454455960) (lf 124809469083662) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238713) (lf 8560036925811680657422) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11879587985) (lf 136348368306254) (lf 11879587985) (lf 11879587985)) (node (lf 12819243169) (lf 8486421108292781178934) (lf 12819243169) (lf 12819243169)) (node (lf 9003056068993060733092) (lf 1022425977802244128) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 114359142055956) (lf 3309861) (lf 3309861))) (node (node (lf 1319067) (lf 125351036829740) (lf 1319067) (lf 1319067)) (node (lf 13758980291) (lf 9371954907919625748556) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 1044936275599843384) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 87971265249306) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 1117024657037197356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 8855473100950141190230) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 999887087601975308) (lf 811091) (lf 811091)) (node (lf 136348368306183) (lf 8560181053094384680996) (lf 136348368306183) (lf 136348368306183))))) (node (node (node (node (lf 548883) (lf 139646903238700) (lf 101166881374256) (lf 548883)) (node (lf 15637815465) (lf 1144014369366392878) (lf 15637815465) (lf 15637815465)) (node (lf 48934106488855) (lf 9372026976508780085344) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 1008906381149601846) (lf 11476770955) (lf 11476770955)) (node (lf 135802505322647) (lf 1080976068271767604) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862875) (lf 738672808904917014) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148555360443678942) (lf 107761669537806) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10182981059645284720644) (lf 139647037456468) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 918844288368394372) (lf 9150566945342316298294) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755017) (lf 1022425978070679588) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408183) (lf 7674566193072293806102) (lf 3408183) (lf 3408183))) (node (node (lf 1288063580033433614) (lf 1026920777309929516) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 936861435992506508) (lf 1080983764853276750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676941) (lf 124809469542470) (lf 15906676941) (lf 15906676941)) (node (lf 3309929) (lf 7674584212968361459744) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 123154228576302) (lf 108863999754296) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 136347495546926) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191327264458147414166) (lf 738667311346778124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 82472901722126) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 112159246417996) (lf 5301739535) (lf 5301739535)) (node (lf 12416639145) (lf 981902372551442484) (lf 12416639145) (lf 12416639145)) (node (lf 123709622460577) (lf 10067140630) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 5903651739295679725588) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 1080987064797626464) (lf 1677910037) (lf 1677910037)) (node (lf 1035945575395639430) (lf 1008918473160114252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899593) (lf 1022435873809694758) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 999900282412793878) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 119852807913516) (lf 12013854883) (lf 12013854883)) (node (lf 44535523155985) (lf 1026940568519524436) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 16846094424) (lf 1974385) (lf 1974385)) (node (lf 3424627) (lf 999900283083882528) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 100064484048948) (lf 14899724350) (lf 1368199)) (node (lf 131953274978448) (lf 1080983764853276718) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709622509769) (lf 1022401787338113038) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 7231844330904412749838) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 117656670355534) (lf 3288473613) (lf 3288473613)) (node (lf 8523341871) (lf 1144039658134208564) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 10335576090) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 96766955749396) (lf 3211543) (lf 3211543))) (node (node (lf 14563877013) (lf 1117019160485757030) (lf 14563877013) (lf 14563877013)) (node (lf 14027399365) (lf 8855401037858544992332) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 138003608895536) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 999917874599100438) (lf 3424597) (lf 3424597))) (node (node (lf 88858040197222780681601030) (lf 1144034160575987756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132506252353741) (lf 1144040757645852756) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 7674512144379207122956) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3473789) (lf 118757993938976) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1187973) (lf 131950321729588) (lf 999917878491414608) (lf 1187973)) (node (lf 34638441930791) (lf 100060793061428) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066955) (lf 16845488142) (lf 122610245066955) (lf 122610245066955)) (node (lf 1121531563521933496) (lf 999895883829346318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 119855693643860) (lf 1204243) (lf 1204243)) (node (lf 12416589985) (lf 100061195911222) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 124809469231136) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 127553281785876) (lf 3391789) (lf 3391789))) (node (node (lf 1319061) (lf 100059182432300) (lf 1319061) (lf 1319061)) (node (lf 14698504331) (lf 9371972922318135263308) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 891817186468347966) (lf 2056395) (lf 2056395)) (node (lf 3277149) (lf 999895884634652698) (lf 3277149) (lf 3277149))) (node (node (lf 3825541159) (lf 112155286732846) (lf 3825541159) (lf 3825541159)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 7674638245168773726220) (lf 2023669) (lf 2023669)) (node (lf 100064484048940) (lf 14899511332) (lf 100064484048940) (lf 100064484048940))))) (node (node (node (node (lf 1335429) (lf 100064618266670) (lf 107763951239216) (lf 1335429)) (node (lf 3154485291) (lf 981896874993221678) (lf 3154485291) (lf 3154485291)) (node (lf 12618104419007622332438) (lf 137998105337868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131061) (lf 999880490666328078) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624270987) (lf 1080963973643681797) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 119852807864372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373654) (lf 828744801452490774) (lf 123160269373654) (lf 123160269373654)) (node (lf 9408965512754617893054) (lf 114358739402766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838659603) (lf 1080981567239487574) (lf 5838659603) (lf 5838659603)) (node (lf 1026932878649892996) (lf 9371954895824997842998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807456308923179341512744) (lf 124809469263908) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178809) (lf 999889287296352278) (lf 3178809) (lf 3178809))) (node (node (lf 1319065) (lf 112155823800364) (lf 1319065) (lf 1319065)) (node (lf 1062963875027648652) (lf 1080987063388209230) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 15235334214) (lf 8523751535) (lf 8523751535)) (node (lf 3457387) (lf 7231871362397781671968) (lf 3457387) (lf 3457387)))) (node (node (node (lf 565253) (lf 125353386082350) (lf 118759604551736) (lf 565253)) (node (lf 34637770711055) (lf 123151745450030) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798001593970114710) (lf 855760901658624012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 7010456380421731205134) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723237347941498886) (lf 1008918475777507404) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622809) (lf 1117010363385823284) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976446263456) (lf 1022405086678351898) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 999883789603913748) (lf 3244301) (lf 3244301))) (node (node (lf 2214797333) (lf 1035953267547095140) (lf 2214797333) (lf 2214797333)) (node (lf 5973286983) (lf 1117004865827618892) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 15235072038) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 7969849206241004863510) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 136347495596076) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412305) (lf 1144034160575987796) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 15570108515) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3252619) (lf 7674701306558673305632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 335879) (lf 112155286732807) (lf 8560181070686570725444) (lf 335879)) (node (lf 450611) (lf 1035951066443415598) (lf 450611) (lf 450611)) (node (lf 136903762043033) (lf 792711606386950158) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 87970459942926) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5436219409) (lf 123154228576334) (lf 5436219409) (lf 5436219409)) (node (lf 8523341879) (lf 1144046255204073524) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132901) (lf 1022408385615937568) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178785) (lf 999903580813508628) (lf 3178785) (lf 3178785))) (node (node (lf 7969822190145161576596) (lf 1144046255808168048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15638077641) (lf 8412697194487219961932) (lf 15638077641) (lf 15638077641)) (node (lf 13355938164704931299370) (lf 1022421581366280248) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490135) (lf 127553416003606) (lf 3490135) (lf 3490135))) (node (node (lf 100616656707747) (lf 1117015860944044076) (lf 100616656707747) (lf 100616656707747)) (node (lf 132506252353681) (lf 8486484176279750525014) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 999881590043754508) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 139646903238708) (lf 14899937368) (lf 1253521)) (node (lf 93696104730989123407855654) (lf 1008906378532012084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868826) (lf 1022421578950361108) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1121530463204868280) (lf 999900281875922958) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10134659219) (lf 125353251864660) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 1008906378532257846) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 15235022880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 7010456384819777716246) (lf 3359023) (lf 3359023))) (node (node (lf 2214813719) (lf 117653515960364) (lf 2214813719) (lf 2214813719)) (node (lf 5167996941) (lf 9150666036628746534988) (lf 5167996941) (lf 5167996941)) (node (lf 7584194661) (lf 12751495230) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 999903581216161818) (lf 3391845) (lf 3391845))) (node (node (lf 7046766629) (lf 123151745187886) (lf 7046766629) (lf 7046766629)) (node (lf 981902380672499858) (lf 9371972930014716657754) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 7674701295563557027852) (lf 2007219) (lf 2007219)) (node (lf 8926117932) (lf 96768163708966) (lf 8926117932) (lf 8926117932)))))) (node (node (node (node (node (lf 155653) (lf 125353251864620) (lf 107763280150566) (lf 155653)) (node (lf 11879653543) (lf 918834384642424878) (lf 11879653543) (lf 11879653543)) (node (lf 5973385285) (lf 9372026973210245202010) (lf 5973385285) (lf 5973385285)) (node (lf 2056419) (lf 108861046964236) (lf 2056419) (lf 2056419))) (node (node (lf 1646761) (lf 100064618463286) (lf 1646761) (lf 1646761)) (node (lf 105015777091735) (lf 1144014369366392884) (lf 105015777091735) (lf 105015777091735)) (node (lf 745557) (lf 124809469132820) (lf 745557) (lf 745557)) (node (lf 210015244697710) (lf 7674701296663068655630) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013723795) (lf 131950321729620) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1022413883442593828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 8559982887014198624278) (lf 3211569) (lf 3211569))) (node (node (lf 4228128783) (lf 131948911951916) (lf 4228128783) (lf 4228128783)) (node (lf 7315496973) (lf 131948912214094) (lf 7315496973) (lf 7315496973)) (node (lf 7315693645) (lf 1044942872669610052) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 999917874867535898) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 8926167086) (lf 14899609648) (lf 1597575)) (node (lf 352291) (lf 1144026463994478638) (lf 352291) (lf 352291)) (node (lf 122610110881943) (lf 1022395190134030348) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 6124994650483552600078) (lf 7852564533) (lf 7852564533))) (node (node (lf 9887652990688889487364) (lf 1144014369836744758) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772813353) (lf 117653516222516) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288977) (lf 1022431474689376278) (lf 6510288977) (lf 6510288977)) (node (lf 3482023) (lf 127552879132686) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 1035947770123173978) (lf 118209782145171) (lf 118209782145171)) (node (lf 56630687948871) (lf 9150620988537844842550) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 1022413883576811558) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 6789194535126662774806) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 1144026463994478636) (lf 15100813465) (lf 15100813465)) (node (lf 100949364581849158054887438) (lf 1117024657037197390) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 15235416144) (lf 7449927727) (lf 7449927727)) (node (lf 3408241) (lf 7674638256163890004000) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 131948911902727) (lf 999907981678657598) (lf 1105927)) (node (lf 1450033) (lf 139646433132590) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 1044912086344032268) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 999883789201260558) (lf 16712130791) (lf 16712130791))) (node (node (lf 9597698182) (lf 1080976069681348684) (lf 9597698182) (lf 9597698182)) (node (lf 172626681348122) (lf 1144034160575987764) (lf 172626681348122) (lf 172626681348122)) (node (lf 811043) (lf 855768598240018458) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 7231844334202947633172) (lf 3178773) (lf 3178773))) (node (node (lf 5973155865) (lf 1117018060839911524) (lf 5973155865) (lf 5973155865)) (node (lf 5973352521) (lf 1026932871938080844) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 891809489886953520) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457359) (lf 107762206408726) (lf 3457359) (lf 3457359))) (node (node (lf 1026913085091496068) (lf 1080981565829988396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 101553310987325458780586000) (lf 1144037459110920276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 7010402336126691033100) (lf 132507192074417) (lf 132507192074417)) (node (lf 3473785) (lf 999906880153747488) (lf 3473785) (lf 3473785)))) (node (node (node (lf 598057) (lf 117656670355508) (lf 14899773508) (lf 598057)) (node (lf 29140480991253) (lf 1144039658134208558) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454570648) (lf 936826794463068174) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456441) (lf 90169483231246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715085) (lf 126452897726542) (lf 10805715085) (lf 10805715085)) (node (lf 1564849) (lf 8043699250522946633782) (lf 1564849) (lf 1564849)) (node (lf 9003074085041039229124) (lf 882793494539173920) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 8560181044298291658772) (lf 3195173) (lf 3195173))) (node (node (lf 119857170497674) (lf 112155286683692) (lf 119857170497674) (lf 119857170497674)) (node (lf 5302214723) (lf 8412724216084984234060) (lf 5302214723) (lf 5302214723)) (node (lf 1941675) (lf 972878681226281016) (lf 1941675) (lf 1941675)) (node (lf 3293529) (lf 7674566195271317061658) (lf 3293529) (lf 3293529))) (node (node (lf 1035920284480454790) (lf 1144039658134208556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898621072) (lf 8855446079352376918102) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 7010483400919983849484) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 999903581887250468) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 131950321729580) (lf 14899527718) (lf 155659)) (node (lf 12416524453) (lf 1035927976698888238) (lf 12416524453) (lf 12416524453)) (node (lf 5704818709) (lf 9371972933313251541088) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 127552744914956) (lf 1859763) (lf 1859763))) (node (node (lf 1812062219) (lf 981884783251111990) (lf 1812062219) (lf 1812062219)) (node (lf 105015642841239) (lf 981896874993221684) (lf 105015642841239) (lf 105015642841239)) (node (lf 696397) (lf 1022401787874983958) (lf 696397) (lf 696397)) (node (lf 1720444884563640382) (lf 104463134605326) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 136348502523988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 9371909859828724056118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 1130507971080994852) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375413) (lf 6789122477532624715798) (lf 3375413) (lf 3375413))) (node (node (lf 4228046863) (lf 100061195714604) (lf 4228046863) (lf 4228046863)) (node (lf 130306155323533) (lf 1117010363385823310) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1022431477910601798) (lf 7315497005) (lf 7315497005)) (node (lf 3178857) (lf 6493992592248802672672) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 119852807602181) (lf 8560145035292481929272) (lf 1335443)) (node (lf 11068532859376786292748) (lf 125351037091886) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609976533143) (lf 693631315072991244) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 7231799294908138962958) (lf 2023543) (lf 2023543))) (node (node (lf 13758505101) (lf 112155823800325) (lf 13758505101) (lf 13758505101)) (node (lf 94300641405253634983526424) (lf 131948912214068) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025179345) (lf 138003608682518) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198214) (lf 1144034161180262490) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1035937878814244998) (lf 9372062982216054931510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915945) (lf 1022424878693253158) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 96767089967126) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 131948912164908) (lf 11476967587) (lf 11476967587)) (node (lf 1712209) (lf 1080981565829988436) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1044959922616074328) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 7305739403486046912544) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581639) (lf 136348502523950) (lf 999917877283455038) (lf 581639)) (node (lf 11216124826914660876304) (lf 1144031961552699438) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103972048106303450790821912) (lf 675618016075104270) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783959) (lf 6493974567954688507918) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473615) (lf 1117004866834595916) (lf 3288473615) (lf 3288473615)) (node (lf 516151) (lf 1117015860944044084) (lf 516151) (lf 516151)) (node (lf 1859747) (lf 1022431474957811738) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 999887088138846228) (lf 3293461) (lf 3293461))) (node (node (lf 14563877015) (lf 1080990363332509798) (lf 14563877015) (lf 14563877015)) (node (lf 14027399367) (lf 1144026463994544204) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022435874480783408) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 999913476552523798) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 1035947767908483116) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461164236816) (lf 1144039658134208596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 5903624713299868942348) (lf 132507057660081) (lf 132507057660081)) (node (lf 3391869) (lf 999913477223612448) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1253511) (lf 125351036878855) (lf 118760544075846) (lf 1253511)) (node (lf 11363716797751741530132) (lf 1144046255204073518) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 138003608616974) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 91268994875406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14027071633) (lf 136348502523982) (lf 14027071633) (lf 14027071633)) (node (lf 1515697) (lf 8855355989767643299894) (lf 1515697) (lf 1515697)) (node (lf 9003074083391570215076) (lf 1022431475360464928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 999917874464882708) (lf 3162407) (lf 3162407))) (node (node (lf 10403094669) (lf 126450682675244) (lf 10403094669) (lf 10403094669)) (node (lf 14698520779) (lf 8486529206778466173004) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 12348842040) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 7305649328194964455450) (lf 3490139) (lf 3490139))) (node (node (lf 1384489) (lf 1144046255204073516) (lf 1384489) (lf 1384489)) (node (lf 6107603027) (lf 9150666042126304673878) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 87970325725196) (lf 811059) (lf 811059)) (node (lf 8925855788) (lf 114360215797796) (lf 8925855788) (lf 8925855788))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456428) (lf 999903582692556848) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 112155421147182) (lf 15637881001) (lf 15637881001)) (node (lf 12618104419557713788998) (lf 9372026978707803340900) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 991349) (lf 6493920524759159963662) (lf 991349) (lf 991349))) (node (node (lf 13624254603) (lf 1026920779524898870) (lf 13624254603) (lf 13624254603)) (node (lf 135801968320663) (lf 1144026463994478644) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862871) (lf 747680008159674390) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678910) (lf 999907978457432078) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 83572884127876) (lf 1026938369496236039) (lf 83572884127876) (lf 83572884127876)) (node (lf 8412634141899923931268) (lf 9371927874227233570870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 936838889090973732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 7969714098252183502870) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 1080963973643681836) (lf 1318945) (lf 1318945)) (node (lf 8707800064226900869260) (lf 1144034160575987790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957302001868) (lf 1044943972181237830) (lf 131957302001868) (lf 131957302001868)) (node (lf 3342697) (lf 999889287967440928) (lf 3342697) (lf 3342697)))) (node (node (node (lf 106501) (lf 123151745138695) (lf 999913478834225208) (lf 106501)) (node (lf 34637904994343) (lf 139646433083438) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002144061571222) (lf 747674510601535500) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 5903651735997144842254) (lf 8121147447) (lf 8121147447))) (node (node (lf 43433863553039) (lf 963882479503720524) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 1008923970718318644) (lf 12416639129) (lf 12416639129)) (node (lf 123709958062288) (lf 15234940950) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293449) (lf 6493947549655459119124) (lf 3293449) (lf 3293449))) (node (node (lf 2214797335) (lf 1144037459580928096) (lf 2214797335) (lf 2214797335)) (node (lf 1646665) (lf 1026932871938031692) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 138003608813606) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 8560117995003019984918) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 123151745450028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53331750412361) (lf 1035947767908483156) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 127558247841891) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473779) (lf 101165807632416) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 100064618266676) (lf 127556100358206) (lf 1630343)) (node (lf 1466419) (lf 1117012562409111598) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 720654012348891150) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 7674566188674247294990) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957261) (lf 117656804573262) (lf 5435957261) (lf 5435957261)) (node (lf 1040447) (lf 1117019159478976564) (lf 1040447) (lf 1040447)) (node (lf 107598678076773038304280612) (lf 738678306463055904) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 7969822183543728963604) (lf 3326231) (lf 3326231))) (node (node (lf 12416458905) (lf 1117024657037197317) (lf 12416458905) (lf 12416458905)) (node (lf 14564270277) (lf 9150548943038434689100) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 1044959919931719728) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 118757322850326) (lf 3408215) (lf 3408215))) (node (node (lf 88859811084653856798556166) (lf 1026943867054456876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085556881) (lf 1117024657037197396) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 81373255860236) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3506557) (lf 1044957170078908448) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1253509) (lf 131950455947316) (lf 118761215164496) (lf 1253509)) (node (lf 34638441930775) (lf 100061195714612) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 1022405086275698708) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521802424) (lf 8560081961807954444302) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675923) (lf 119855827861588) (lf 1543675923) (lf 1543675923)) (node (lf 104465954111648) (lf 1008906378532208694) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798886) (lf 1044923081460310048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 5903651740395191353366) (lf 3440941) (lf 3440941))) (node (node (lf 1319053) (lf 112155286732844) (lf 1319053) (lf 1319053)) (node (lf 981896882577490058) (lf 8855473095452583051340) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056363) (lf 936853182742134846) (lf 2056363) (lf 2056363)) (node (lf 3318163) (lf 96767358402586) (lf 3318163) (lf 3318163))) (node (node (lf 7046766631) (lf 5234917422) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 8855446081551400173658) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 96766418878476) (lf 2056437) (lf 2056437)) (node (lf 112159112134700) (lf 127554355527716) (lf 112159112134700) (lf 112159112134700))))) (node (node (node (node (lf 1597573) (lf 112159112134702) (lf 8560181059691454447664) (lf 1597573)) (node (lf 368683) (lf 1008918473160097838) (lf 368683) (lf 368683)) (node (lf 122610110882003) (lf 137998776426518) (lf 122610110882003) (lf 122610110882003)) (node (lf 958565) (lf 8559955861018387841038) (lf 958565) (lf 958565))) (node (node (lf 11476885643) (lf 1080963975053443126) (lf 11476885643) (lf 11476885643)) (node (lf 9076626847213796245654) (lf 123151745400884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139653010940122) (lf 1022418280549646358) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162371) (lf 999917874062229518) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 1080981567373705302) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 1044925280483565604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 90170020102166) (lf 3211577) (lf 3211577))) (node (node (lf 15100813465) (lf 963882476215304236) (lf 15100813465) (lf 15100813465)) (node (lf 44535523139655) (lf 1144037459110920270) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 16845946950) (lf 7584211023) (lf 7584211023)) (node (lf 3506539) (lf 7674593220167616217120) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155205) (lf 126452763508782) (lf 14899675192) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 125351037141038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777753) (lf 882782499422896140) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7231817309306648477710) (lf 7986798679) (lf 7986798679))) (node (node (lf 79174434898054) (lf 1026932874152804428) (lf 79174434898054) (lf 79174434898054)) (node (lf 1116994424628641944) (lf 1144031961552699444) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709555343520) (lf 738675007928172570) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260685) (lf 6051252713483388846100) (lf 3260685) (lf 3260685))) (node (node (lf 3825410069) (lf 1035953267681312868) (lf 3825410069) (lf 3825410069)) (node (lf 7047028807) (lf 1144026463994495052) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 16845684774) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 999903580947726358) (lf 3293511) (lf 3293511))) (node (node (lf 88255274378863047984037892) (lf 139646433132588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434513) (lf 1026943867054456916) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992432) (lf 15571116136) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3375481) (lf 7969849211738563002400) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598023) (lf 8926117940) (lf 108864805060676) (lf 598023)) (node (lf 12282388643) (lf 1080987063388209198) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 1022413881966198798) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 6125057700878335901710) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956877) (lf 123154362794062) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 1144050653250650164) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 792721501991600160) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211553) (lf 8560145015501272629268) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1144050653720461432) (lf 1269787) (lf 1269787)) (node (lf 15638143177) (lf 8486484170782192386124) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1130507972423172152) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 6493974574551758274586) (lf 3178841) (lf 3178841))) (node (node (lf 127004935774371) (lf 1144037459110920236) (lf 127004935774371) (lf 127004935774371)) (node (lf 1080987069898653896) (lf 8855419057754612645974) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974965) (lf 82472767504396) (lf 974965) (lf 974965)) (node (lf 3408255) (lf 91270471270436) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1384593) (lf 139646432870407) (lf 127557845188696) (lf 1384593)) (node (lf 93696104730989123407855638) (lf 1026920777309929524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 1130507970007253012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089211) (lf 8560117990604973473806) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 125351037140999) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 1026920777310175286) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 16845635616) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 7231817313704694988822) (lf 3408175) (lf 3408175))) (node (node (lf 2214813711) (lf 119852807651372) (lf 2214813711) (lf 2214813711)) (node (lf 5436448837) (lf 9372026965513663807564) (lf 5436448837) (lf 5436448837)) (node (lf 925805) (lf 15235268670) (lf 925805) (lf 925805)) (node (lf 3424613) (lf 8560145018799807512602) (lf 3424613) (lf 3424613))) (node (node (lf 3825606697) (lf 125351036878894) (lf 3825606697) (lf 3825606697)) (node (lf 5973385299) (lf 8855473103149164445786) (lf 5973385299) (lf 5973385299)) (node (lf 2056439) (lf 999903580276637708) (lf 2056439) (lf 2056439)) (node (lf 9060335660) (lf 999900283486535718) (lf 9060335660) (lf 9060335660)))))) (node (node (node (node (node (lf 90119) (lf 125351036813319) (lf 108862791794726) (lf 90119)) (node (lf 12416524455) (lf 100061195714606) (lf 12416524455) (lf 12416524455)) (node (lf 7852466261) (lf 9372063002007264231514) (lf 7852466261) (lf 7852466261)) (node (lf 2056403) (lf 114358605185036) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767374980) (lf 100064484294710) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101717107859607) (lf 112155421147188) (lf 101717107859607) (lf 101717107859607)) (node (lf 745549) (lf 9932922900) (lf 745549) (lf 745549)) (node (lf 1720444884563640382) (lf 7969849201842958352398) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 131950455947348) (lf 14161207443) (lf 14161207443)) (node (lf 55531042086981) (lf 8486466144289054965814) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 828752498033885220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244337) (lf 84672461881366) (lf 3244337) (lf 3244337))) (node (node (lf 1812127759) (lf 136347495333932) (lf 1812127759) (lf 1812127759)) (node (lf 114912724082829) (lf 139646433132622) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 13154148420) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 118757591285786) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 9060384814) (lf 127555160834096) (lf 1204363)) (node (lf 11476942986) (lf 5637783598) (lf 11476942986) (lf 11476942986)) (node (lf 119311441649815) (lf 1022398488668962828) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 6493929531958414721038) (lf 7852433461) (lf 7852433461))) (node (node (lf 9887797105876965343236) (lf 1144014369970962486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136309) (lf 119852807913524) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288929) (lf 972859989528608790) (lf 6510288929) (lf 6510288929)) (node (lf 3514795) (lf 5682272796012252938260) (lf 3514795) (lf 3514795))) (node (node (lf 819738705199775878) (lf 1080983766262743130) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 98531217821732469624815622) (lf 9371981917422762115126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 828753597545512998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 7010555464011580047382) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 119852807864364) (lf 15100813457) (lf 15100813457)) (node (lf 12322920481182758551566) (lf 1144050653250650190) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 16846028880) (lf 8523735119) (lf 8523735119)) (node (lf 3441009) (lf 999895885037305888) (lf 3441009) (lf 3441009)))) (node (node (node (lf 122887) (lf 131950455947310) (lf 108864402407486) (lf 122887)) (node (lf 62125695688749) (lf 1008923970718318638) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769429) (lf 9396051980) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 84671925010446) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 1080976068271767559) (lf 1187857) (lf 1187857)) (node (lf 1414164371210584090) (lf 1026943867054456884) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1876195) (lf 1022421579353014298) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 7305631310497920057364) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 1117018059967332359) (lf 10268893333) (lf 10268893333)) (node (lf 7047094345) (lf 1035940071327039564) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1022425978875985968) (lf 909421) (lf 909421)) (node (lf 3490127) (lf 999907978994302998) (lf 3490127) (lf 3490127))) (node (node (lf 1026913085091496068) (lf 1117010363385823276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 101553901283135817486237712) (lf 1035953265466703956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 7674485122781442850828) (lf 132507191877809) (lf 132507191877809)) (node (lf 3187075) (lf 107762877497376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869320014184452) (lf 119855693643828) (lf 127556503011396) (lf 79791760605869320014184452)) (node (lf 31339638464533) (lf 1080990361923141678) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117012018962432152) (lf 1022431474152505358) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775325369) (lf 7305658328797149446158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 131950321729614) (lf 11879456909) (lf 11879456909)) (node (lf 1564833) (lf 8265060179407863906358) (lf 1564833) (lf 1564833)) (node (lf 9003074085041039229092) (lf 1022424878290599968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 108861583835156) (lf 3227941) (lf 3227941))) (node (node (lf 10805797013) (lf 5637521452) (lf 10805797013) (lf 10805797013)) (node (lf 6107553867) (lf 8486511192379956658252) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 1022435875017654328) (lf 1958115) (lf 1958115)) (node (lf 3391835) (lf 7969714100451206758426) (lf 3391835) (lf 3391835))) (node (node (lf 8486322021408760414342) (lf 1080990361923141676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8855446076609772716176) (lf 9371954913417183887446) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 7231844329804901122060) (lf 974931) (lf 974931)) (node (lf 9060122629) (lf 104464611000356) (lf 9060122629) (lf 9060122629))))) (node (node (node (node (lf 548875) (lf 131948911886343) (lf 127554489745446) (lf 548875)) (node (lf 15637749925) (lf 1080963973643681838) (lf 15637749925) (lf 15637749925)) (node (lf 102762974708232082422267924) (lf 8855473106447699329120) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 5534689832924518449166) (lf 1728691) (lf 1728691))) (node (node (lf 9597722763) (lf 981884783385329718) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 1008918473160097844) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305452923551820) (lf 720658410395402262) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 140204310257855) (lf 7674728318260832927758) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10182836929063844724740) (lf 139646903238740) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 125907571876035) (lf 8412697182392592056374) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 882795693562429476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 7010483406417541988374) (lf 3424565) (lf 3424565))) (node (node (lf 1288063580436119574) (lf 981884780365135916) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 130305886822541) (lf 1144031961552699470) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 972886377807675462) (lf 16175177957) (lf 16175177957)) (node (lf 3211625) (lf 6789140497428692369440) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 119852807602183) (lf 104465953177656) (lf 1597587)) (node (lf 11068532857727317475340) (lf 126450682937390) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804653068439) (lf 720652912837263372) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 7305586271203111387150) (lf 8523817079) (lf 8523817079))) (node (node (lf 918813498284261508) (lf 112159112200268) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511308765289750265880) (lf 136347495596084) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025179297) (lf 1044917583902171158) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 999881590580625428) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 1026943869403299936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 112155823816780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1022425978204897318) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 7674674279463350894614) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 139646433083436) (lf 12013838499) (lf 12013838499)) (node (lf 53331750412365) (lf 1144031961552699476) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 14496325720) (lf 17114734831) (lf 17114734831)) (node (lf 3359091) (lf 7674674284960909033504) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1171591) (lf 139646903238702) (lf 118760007204926) (lf 1171591)) (node (lf 16174686377) (lf 1008926169741606958) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 1022399588314824718) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783927) (lf 6789122473134578204686) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 8523341879) (lf 1144037459110920244) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 972862188551864346) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 87970862596116) (lf 3326229) (lf 3326229))) (node (node (lf 10805780629) (lf 1080990363466727526) (lf 10805780629) (lf 10805780629)) (node (lf 14564270279) (lf 8265105227498765598796) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 122057602654256) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 8560226081394077073430) (lf 3260753) (lf 3260753))) (node (node (lf 56628003266595) (lf 1080983764853276716) (lf 56628003266595) (lf 56628003266595)) (node (lf 123709085556937) (lf 1080990361923141716) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506789224625) (lf 6051198665889813790732) (lf 132506789224625) (lf 132506789224625)) (node (lf 3416479) (lf 114359947362336) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 126450682724357) (lf 14899789894) (lf 1384583)) (node (lf 11363716796102272647188) (lf 1144050653250650158) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586587) (lf 1044959917650018318) (lf 6107586587) (lf 6107586587)) (node (lf 136904835801273) (lf 7010555459613533536270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027202705) (lf 139647037456462) (lf 14027202705) (lf 14027202705)) (node (lf 1515681) (lf 9150503894947532996662) (lf 1515681) (lf 1515681)) (node (lf 1892455) (lf 972865487086747680) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 118757188632596) (lf 3309863) (lf 3309863))) (node (node (lf 1269909) (lf 136347495284780) (lf 1269909) (lf 1269909)) (node (lf 13758980235) (lf 8855464088253328293964) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 15235219512) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 91269800181786) (lf 3539291) (lf 3539291))) (node (node (lf 2751782949) (lf 1144050653250650156) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 9372062999808240975958) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7674584201973245181964) (lf 679987) (lf 679987)) (node (lf 9060073516) (lf 999917875538624548) (lf 9060073516) (lf 9060073516))))) (node (node (node (node (lf 1138821) (lf 8925904942) (lf 104465416306736) (lf 1138821)) (node (lf 8560118009301034123428) (lf 112155823800366) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12618104419557713788950) (lf 9150666050922397696102) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131109) (lf 6789068429939049660430) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403045515) (lf 1035927978779656246) (lf 10403045515) (lf 10403045515)) (node (lf 7010591510958326464662) (lf 5637783604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612375) (lf 792716004433461270) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443547838) (lf 8560181040999756775438) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1237015) (lf 1026938371845161046) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 8412724203990356328502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 972867686110003236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 999887088273063958) (lf 3473719) (lf 3473719))) (node (node (lf 6509830169) (lf 1116992771199516716) (lf 6509830169) (lf 6509830169)) (node (lf 1062963875027697804) (lf 1026943867054456910) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 1044959921408114758) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 90170691190816) (lf 3359083) (lf 3359083)))) (node (node (node (lf 172037) (lf 123154362794030) (lf 114361557975096) (lf 172037)) (node (lf 26941189316623) (lf 117653516222510) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 792710506875322380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6493947546356924235790) (lf 8523800679) (lf 8523800679))) (node (node (lf 43433863536651) (lf 981896877879017548) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622839) (lf 1035945568885194804) (lf 16711622839) (lf 16711622839)) (node (lf 123709958062240) (lf 16845553686) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326217) (lf 6789095454835348815892) (lf 3326217) (lf 3326217))) (node (node (lf 3825410071) (lf 1144037459110920199) (lf 3825410071) (lf 3825410071)) (node (lf 4899528773) (lf 1035940071326990412) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 1044926379995193382) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 101165136543766) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 125351037141036) (lf 1351717) (lf 1351717)) (node (lf 62127843434569) (lf 1080983764853276756) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 1859806) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506547) (lf 7231979448788838760480) (lf 3506547) (lf 3506547)))) (node (node (node (lf 139271) (lf 112155286732805) (lf 7674737355146901635140) (lf 139271)) (node (lf 3691421747) (lf 1144034160575987758) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 1022405085873045518) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 7969714093854136991758) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 119855693643854) (lf 3288604689) (lf 3288604689)) (node (lf 4228309039) (lf 1144040757645852724) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076771388835266596) (lf 1022407286104293408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408159) (lf 7231979442191768993812) (lf 3408159) (lf 3408159))) (node (node (lf 14563942553) (lf 1117024657037197319) (lf 14563942553) (lf 14563942553)) (node (lf 15638012101) (lf 9371909871923351961676) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 15235153968) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 1044957169407819798) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120682653817520134) (lf 1035951066443415596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178579089) (lf 1144046255204073556) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 5903633720499123699724) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3539325) (lf 14899478560) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384581) (lf 136348368306228) (lf 14899871824) (lf 1384581)) (node (lf 31339772698647) (lf 963870381587218484) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 1022413882368851988) (lf 122610245001371) (lf 122610245001371)) (node (lf 9187586568371679461560) (lf 96766553096206) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812111379) (lf 123151745449991) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 1080963973643878454) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1044959918857977888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 6493947550754970746902) (lf 3457325) (lf 3457325))) (node (node (lf 1220749) (lf 5234917420) (lf 1220749) (lf 1220749)) (node (lf 1679437) (lf 9150621000632472748108) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 972881979761164350) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 7674674281662374150170) (lf 3514795) (lf 3514795))) (node (node (lf 3288670245) (lf 5637570606) (lf 3288670245) (lf 3288670245)) (node (lf 14698569923) (lf 9371954915616207143002) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7674674273965792755724) (lf 2007267) (lf 2007267)) (node (lf 112155286667271) (lf 6789194543922755797030) (lf 112155286667271) (lf 112155286667271))))) (node (node (node (node (lf 1138823) (lf 112159246352430) (lf 108863462883376) (lf 1138823)) (node (lf 3154468899) (lf 1026932871938015278) (lf 3154468899) (lf 3154468899)) (node (lf 119311441748119) (lf 137999715950628) (lf 119311441748119) (lf 119311441748119)) (node (lf 958549) (lf 81373390077966) (lf 958549) (lf 958549))) (node (node (lf 13624369291) (lf 1080963973643681799) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 131948912164916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139653010940118) (lf 882787996981035030) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195139) (lf 118756785979406) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546404981246148614) (lf 1008926172358901850) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 47834058006599) (lf 9150611981338590085174) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205353373736) (lf 1044959919126413348) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227961) (lf 7305658333195195957270) (lf 3227961) (lf 3227961))) (node (node (lf 1319057) (lf 981896874993221676) (lf 1319057) (lf 1319057)) (node (lf 44535523106831) (lf 1117018059967332430) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 1022435876628267088) (lf 7584210991) (lf 7584210991)) (node (lf 3539307) (lf 91270202834976) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1220741) (lf 126452897726510) (lf 127555697705016) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 126450682986542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348821) (lf 891789698677653516) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 7305604285601620901902) (lf 7986798647) (lf 7986798647))) (node (node (lf 79174434898054) (lf 1026932871938015239) (lf 79174434898054) (lf 79174434898054)) (node (lf 172627486720042) (lf 1008926169741606964) (lf 172627486720042) (lf 172627486720042)) (node (lf 827491) (lf 747682207182929946) (lf 827491) (lf 827491)) (node (lf 3293453) (lf 6125039689778361270292) (lf 3293453) (lf 3293453))) (node (node (lf 5972893717) (lf 1080989263820882020) (lf 5972893717) (lf 5972893717)) (node (lf 5436416069) (lf 963882476215369804) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 828759095103651888) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 8560145016600784257046) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414891845003001860) (lf 1008923970718318636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62128917192781) (lf 1035951066443415636) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225344864161882050265136) (lf 5682236762817187397644) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3408249) (lf 999903581618815008) (lf 3408249) (lf 3408249)))) (node (node (node (lf 204817) (lf 9060335668) (lf 999913479639531588) (lf 204817)) (node (lf 12282388627) (lf 1117015860944044078) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 828740403405979662) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466033208) (lf 7305649321597894688782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805715087) (lf 125353251864654) (lf 10805715087) (lf 10805715087)) (node (lf 17114325175) (lf 918834384776822838) (lf 17114325175) (lf 17114325175)) (node (lf 134705812644005) (lf 1022413883174158368) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244321) (lf 104463537258516) (lf 3244321) (lf 3244321))) (node (node (lf 745499) (lf 1144050653250650119) (lf 745499) (lf 745499)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 882806688678707256) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 6789122479731647971354) (lf 3211609) (lf 3211609))) (node (node (lf 127005875314855) (lf 1035953265466703916) (lf 127005875314855) (lf 127005875314855)) (node (lf 1008921229187940496) (lf 9150566962934502342742) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958563) (lf 6125039685380314759180) (lf 958563) (lf 958563)) (node (lf 3441023) (lf 7674638258362913259556) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1646737) (lf 139647037456436) (lf 15571075176) (lf 1646737)) (node (lf 93696104730988573316399126) (lf 1035927976698888244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020317460381850) (lf 1022425976996937748) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056411) (lf 101164599672846) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 125353386082388) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 1080963973643927606) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 747687704741068836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440943) (lf 7674539171474529533974) (lf 3440943) (lf 3440943))) (node (node (lf 4228128795) (lf 123151745187884) (lf 4228128795) (lf 4228128795)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 16845881406) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 104463939911706) (lf 3457381) (lf 3457381))) (node (node (lf 7046832169) (lf 131948911951918) (lf 7046832169) (lf 7046832169)) (node (lf 48933972369429) (lf 9150621008329054142554) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 104463000387596) (lf 2023651) (lf 2023651)) (node (lf 8926167084) (lf 8560118003799113007142) (lf 8926167084) (lf 8926167084)))))) (node (node (node (node (node (lf 155655) (lf 126450682658821) (lf 114360350015526) (lf 155655)) (node (lf 15637749927) (lf 1008906378532012078) (lf 15637749927) (lf 15637749927)) (node (lf 5973385237) (lf 8486529217773582450784) (lf 5973385237) (lf 5973385237)) (node (lf 2056371) (lf 118756651761676) (lf 2056371) (lf 2056371))) (node (node (lf 1006739467) (lf 963870384741597238) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 112155823800372) (lf 135802102669463) (lf 135802102669463)) (node (lf 794709) (lf 15234924564) (lf 794709) (lf 794709)) (node (lf 210015244697662) (lf 999903580410855438) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12013756563) (lf 136348368306260) (lf 12013756563) (lf 12013756563)) (node (lf 97926090784102505085681668) (lf 8855401025763917086774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1022418281489170468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 6051252714582900473878) (lf 3260721) (lf 3260721))) (node (node (lf 4228079639) (lf 139646432870444) (lf 4228079639) (lf 4228079639)) (node (lf 130306155323589) (lf 1008923970718318670) (lf 130306155323589) (lf 130306155323589)) (node (lf 893005) (lf 15235317828) (lf 893005) (lf 893005)) (node (lf 3506535) (lf 14899429402) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1335435) (lf 117656670355502) (lf 7231979461982978293816) (lf 1335435)) (node (lf 26941055082509) (lf 119852807864366) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631447) (lf 675616916563476492) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 6789077437138304417806) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887797121270329483268) (lf 112159112151116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 66524279119897) (lf 123151745450036) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510223393) (lf 122055857823766) (lf 6510223393) (lf 6510223393)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 1117012563281772634) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1022418281623388198) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440955) (lf 7305703369191469744150) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 123151745400876) (lf 2617548835) (lf 2617548835)) (node (lf 12322920481182758518798) (lf 981902372551442516) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735087) (lf 124809469689944) (lf 8523735087) (lf 8523735087)) (node (lf 3457393) (lf 96767761055776) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 136348368306222) (lf 999913479236878398) (lf 188423)) (node (lf 11215841098488869093392) (lf 1080981565829988398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 15234859020) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 6051252710184853962766) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973581) (lf 1080976069815566412) (lf 1140973581) (lf 1140973581)) (node (lf 1564735) (lf 1035951066443415604) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 882790196004290586) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925))) (node (node (lf 10805780631) (lf 1144039658604183652) (lf 10805780631) (lf 10805780631)) (node (lf 7047159881) (lf 1080976068271833164) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 936845486160740400) (lf 893027) (lf 893027)) (node (lf 3178833) (lf 8560181045397803286550) (lf 3178833) (lf 3178833))) (node (node (lf 125355399856260) (lf 1008926169741606956) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298487312) (lf 1080989262411497556) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057856721) (lf 999877191997177868) (lf 132507057856721) (lf 132507057856721)) (node (lf 3219847) (lf 999907979665391648) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1106053) (lf 123154228576308) (lf 114362497499206) (lf 1106053)) (node (lf 64324987297813) (lf 1144040757645852718) (lf 64324987297813) (lf 64324987297813)) (node (lf 9150593986187843141784) (lf 972855591482097678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 7674593210272011567118) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14026940557) (lf 131950455947342) (lf 14026940557) (lf 14026940557)) (node (lf 12819308705) (lf 8412634131997808754742) (lf 12819308705) (lf 12819308705)) (node (lf 8707908163813707907236) (lf 891800693793931296) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260709) (lf 999913476418306068) (lf 3260709) (lf 3260709))) (node (node (lf 10805797005) (lf 123151745138732) (lf 10805797005) (lf 10805797005)) (node (lf 5302214667) (lf 8855446073854818779212) (lf 5302214667) (lf 5302214667)) (node (lf 2056431) (lf 138003608961080) (lf 2056431) (lf 2056431)) (node (lf 3440987) (lf 999887088541499418) (lf 3440987) (lf 3440987))) (node (node (lf 1035927981128999046) (lf 1117019159478976556) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899)) (node (lf 100064618266629) (lf 999907979933827108) (lf 100064618266629) (lf 100064618266629))))) (node (node (node (node (lf 286739) (lf 136348368306220) (lf 8560118009296671146032) (lf 286739)) (node (lf 12416589993) (lf 1116992771199516718) (lf 12416589993) (lf 12416589993)) (node (lf 1761367) (lf 9371981940512506298464) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 5682263785514463297550) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403029131) (lf 1008906378532012039) (lf 10403029131) (lf 10403029131)) (node (lf 105015642742935) (lf 1035940071326974004) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 1022405086409916438) (lf 123710025195735) (lf 123710025195735)) (node (lf 140203773386943) (lf 999906878945787918) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182981044251920580612) (lf 139646433132551) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125907840311491) (lf 8855419040162426601526) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 891802892817186852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 7231844335302459260950) (lf 3473717) (lf 3473717))) (node (node (lf 1288063580436119566) (lf 1008906378532012076) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1062963875027697860) (lf 1008926169741606990) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 1022435875957178438) (lf 16175177933) (lf 16175177933)) (node (lf 3260777) (lf 7305649331493499338784) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1597603) (lf 119855827861550) (lf 999907981276004408) (lf 1597603)) (node (lf 26941189349415) (lf 131948912164910) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 1022405085738827788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 999881590177972238) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 112155823800327) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 139646433132596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025113761) (lf 1044959918186889238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 82473304375316) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 1035945575462789254) (lf 981896874993238092) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388457) (lf 936839988602601510) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 7969822184643240591382) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 117653516222508) (lf 11476983971) (lf 11476983971)) (node (lf 62127843434573) (lf 1008926169741606996) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 15235481688) (lf 17114718439) (lf 17114718439)) (node (lf 3391859) (lf 7969822190140798730272) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 139647037456430) (lf 1044957172092174398) (lf 1237127)) (node (lf 16174686353) (lf 1035947767908483118) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297449857048) (lf 693632414584619022) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 7010483402019495477262) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 9060384846) (lf 2214731789) (lf 2214731789)) (node (lf 516143) (lf 1080989262411497524) (lf 516143) (lf 516143)) (node (lf 57731139018789) (lf 1044919782925426714) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 7674638249566820237332) (lf 3162391) (lf 3162391))) (node (node (lf 12416393365) (lf 1117019160351539302) (lf 12416393365) (lf 12416393365)) (node (lf 15638012103) (lf 8486466156383682871372) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 124809469362224) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 114359276273686) (lf 3342673) (lf 3342673))) (node (node (lf 56628540203047) (lf 1117012562409111596) (lf 56628540203047) (lf 56628540203047)) (node (lf 132505178579145) (lf 1117019159478976596) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 7231790286609372577804) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3441021) (lf 999917875270189088) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1646727) (lf 126452763508788) (lf 127556637229126) (lf 1646727)) (node (lf 1499191) (lf 918834384642424884) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 15234875406) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933528) (lf 7674638246268285353998) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7674638256168252850316) (lf 117656804573268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450145) (lf 9371864823832450269238) (lf 1450145) (lf 1450145)) (node (lf 57731273252903) (lf 1022435873407041568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 14899380244) (lf 3375405) (lf 3375405))) (node (node (lf 1269901) (lf 139646432821292) (lf 1269901) (lf 1269901)) (node (lf 14698504387) (lf 9150611993433217990732) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 16845832248) (lf 1859755) (lf 1859755)) (node (lf 3244381) (lf 7010555466210603302938) (lf 3244381) (lf 3244381))) (node (node (lf 3288670247) (lf 100059182432302) (lf 3288670247) (lf 3288670247)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 13651122103079349665842) (lf 7674593209172499939340) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 8925904940) (lf 118758262374436) (lf 8925904940) (lf 8925904940))))) (node (node (node (node (lf 1204357) (lf 100064484048942) (lf 7674728336952530599984) (lf 1204357)) (node (lf 1400875) (lf 963882476215304238) (lf 1400875) (lf 1400875)) (node (lf 12618104419557713690646) (lf 9372063014101892137072) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121131093) (lf 7674512145478718750734) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476787339) (lf 1035927978913873974) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 117653516173364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144037465621479638) (lf 1022413882503069718) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1148555359906676926) (lf 108861181181966) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5838675991) (lf 1035945571099918422) (lf 5838675991) (lf 5838675991)) (node (lf 1026932878448541828) (lf 8855446061760190873654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 1022435873675477028) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 87970996813846) (lf 3522871) (lf 3522871))) (node (node (lf 1297089471455625232) (lf 1144014369366392876) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1062962225558880396) (lf 1035951066443415630) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 13288366150) (lf 7584211047) (lf 7584211047)) (node (lf 3391851) (lf 6789149504627947126816) (lf 3391851) (lf 3391851)))) (node (node (node (lf 303109) (lf 125353251864622) (lf 999917876880801848) (lf 303109)) (node (lf 34637904994319) (lf 119852807913518) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061472918) (lf 828739303894351884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 6789095451536813932558) (lf 8523800663) (lf 8523800663))) (node (node (lf 5301985295) (lf 981896878013235276) (lf 5301985295) (lf 5301985295)) (node (lf 16711622825) (lf 1080981565829988404) (lf 16711622825) (lf 16711622825)) (node (lf 123709957996704) (lf 720660609418657818) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195149) (lf 7674539170375017906196) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 1144037459715145824) (lf 5972893719) (lf 5972893719)) (node (lf 5436416071) (lf 1080976068271784012) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 1044959919260631078) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 7231979443291280621590) (lf 3342661) (lf 3342661))) (node (node (lf 55528357437477) (lf 131948912214060) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192783) (lf 1117012562409111636) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 2056414) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539315) (lf 7305766425083811184672) (lf 3539315) (lf 3539315)))) (node (node (node (lf 204807) (lf 112159112134708) (lf 999907982081310788) (lf 204807)) (node (lf 434227) (lf 1026943867054456878) (lf 434227) (lf 434227)) (node (lf 136903762043081) (lf 738668410858405902) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 999887087736193038) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5436088337) (lf 119855827861582) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672815) (lf 1117024657037197364) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132933) (lf 747685505717813280) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490079) (lf 7969849205141493235732) (lf 3490079) (lf 3490079))) (node (node (lf 14564139161) (lf 1144046255673950320) (lf 14564139161) (lf 14564139161)) (node (lf 14564335817) (lf 8265123241897275113548) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 16845766704) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 14899396630) (lf 3473751) (lf 3473751))) (node (node (lf 88859811120685952419553286) (lf 1080987063388209196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132506252353737) (lf 1144050653250650196) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367650955440) (lf 7010438364923710062604) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3359103) (lf 127554087092256) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646725) (lf 136347495333895) (lf 127557308317776) (lf 1646725)) (node (lf 34638307581975) (lf 981884780365135924) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 1022418280415428628) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1121531562716496056) (lf 7674674275065304383502) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812127763) (lf 123154362794068) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 981884780365381686) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 10738229280) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 6789095455934860443670) (lf 3522861) (lf 3522861))) (node (node (lf 87971266199692) (lf 5637570604) (lf 87971266199692) (lf 87971266199692)) (node (lf 5167996997) (lf 9371981929517390020684) (lf 5167996997) (lf 5167996997)) (node (lf 9224444023323630321834) (lf 1022435875420307518) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 7969849208440028119066) (lf 3375461) (lf 3375461))) (node (node (lf 3825541157) (lf 117653515960366) (lf 3825541157) (lf 3825541157)) (node (lf 14698569875) (lf 8855464095949909688410) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 101164465455116) (lf 2007251) (lf 2007251)) (node (lf 112159246352428) (lf 8560081975002093977638) (lf 112159246352428) (lf 112159246352428))))) (node (node (node (node (lf 1204359) (lf 8926117934) (lf 114361021104176) (lf 1204359)) (node (lf 385067) (lf 1035940071326973998) (lf 385067) (lf 385067)) (node (lf 122610110881991) (lf 138001460781118) (lf 122610110881991) (lf 122610110881991)) (node (lf 958517) (lf 5682272792713718054926) (lf 958517) (lf 958517))) (node (node (lf 7453250302387237781643) (lf 1080963975187660854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 136347495546932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652943790294) (lf 891795196235792406) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293443) (lf 1044957168870948878) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 1026940570734198874) (lf 100615582834835) (lf 100615582834835)) (node (lf 56630151028807) (lf 9371972910223507357750) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 15235055652) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277113) (lf 999890386807996438) (lf 3277113) (lf 3277113))) (node (node (lf 15100813457) (lf 1008918473160097836) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 1144039658134208590) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735143) (lf 124809469624400) (lf 8523735143) (lf 8523735143)) (node (lf 3285391) (lf 6789194540624220913696) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1351813) (lf 131948911902725) (lf 7969876249829001691198) (lf 1351813)) (node (lf 91277957943850287122137102) (lf 131948912214062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526426882133) (lf 1022431474018287628) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7674539167076483022862) (lf 7986667575) (lf 7986667575))) (node (node (lf 79174434898054) (lf 1035940073407561804) (lf 79174434898054) (lf 79174434898054)) (node (lf 172627486720026) (lf 1080983764853276724) (lf 172627486720026) (lf 172627486720026)) (node (lf 843875) (lf 792718203456716826) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 6493974571253223391252) (lf 3326221) (lf 3326221))) (node (node (lf 3825475609) (lf 1080989262411497479) (lf 3825475609) (lf 3825475609)) (node (lf 5973286981) (lf 981896874993287244) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 1022418282294476848) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408207) (lf 104463671476246) (lf 3408207) (lf 3408207))) (node (node (lf 125905424130211) (lf 1026938369496236076) (lf 125905424130211) (lf 125905424130211)) (node (lf 62128917192777) (lf 1080987063388209236) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 5903597691702104670220) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424633) (lf 104464342564896) (lf 3424633) (lf 3424633)))) (node (node (node (lf 335889) (lf 8926167092) (lf 114362363281476) (lf 335889)) (node (lf 100067571941522) (lf 1144037459110920238) (lf 100067571941522) (lf 100067571941522)) (node (lf 1117015867454570696) (lf 882783598934523918) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643491687329514818043960) (lf 7674584203072756809742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11879456911) (lf 125353386082382) (lf 11879456911) (lf 11879456911)) (node (lf 17047216310) (lf 918834385179476022) (lf 17047216310) (lf 17047216310)) (node (lf 128108474179749) (lf 828750299010629664) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 107762072190996) (lf 3277089) (lf 3277089))) (node (node (lf 14698111123) (lf 3490037804) (lf 14698111123) (lf 14698111123)) (node (lf 5302231115) (lf 9150566957436944203852) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 891813887933464632) (lf 2056429) (lf 2056429)) (node (lf 3227993) (lf 7010483408616565243930) (lf 3227993) (lf 3227993))) (node (node (lf 127005875298467) (lf 1080989262411497516) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080978823225868432) (lf 8412724221582542372950) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547)) (node (lf 3473791) (lf 96768029491236) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1384601) (lf 918834388602028086) (lf 1384601) (lf 1384601)) (node (lf 101717107957911) (lf 1080963973643681844) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 936830092997951508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25502318700) (lf 7231979438893234110478) (lf 25502318700) (lf 25502318700))) (node (node (lf 14161191059) (lf 126452763508820) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 1144014369366638646) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1022408385884373028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 7969687076654419230742) (lf 3457327) (lf 3457327))) (node (node (lf 2214780943) (lf 125351036878892) (lf 2214780943) (lf 2214780943)) (node (lf 5436448781) (lf 117653516222542) (lf 5436448781) (lf 5436448781)) (node (lf 7584194605) (lf 1022425980218163268) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 999913476820959258) (lf 3539301) (lf 3539301))) (node (node (lf 7046897705) (lf 136347495333934) (lf 7046897705) (lf 7046897705)) (node (lf 5704933445) (lf 9371981937213971415130) (lf 5704933445) (lf 5704933445)) (node (lf 2023635) (lf 107761535320076) (lf 2023635) (lf 2023635)) (node (lf 119855827861548) (lf 101166210285606) (lf 119855827861548) (lf 119855827861548)))))))
set_option maxRecDepth 524288 in
private def p26472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312465a8d3b04ea35ba69dc0511a75312621d88a5111a225c441859f1892114c44483ed06464582624c48111211c766be8bb1189217ec2f9871d0ce617346c490b28d631ac40324d899b62355c30285fb009e01340288053196a31c469d8d9b086a08d4208882899f731ac087875d0d8b1f1c3624c499762125c6be871d01ce03ac1ec83d5189131ae19f844e989313346d88cfb18d631226b3c6b70d5934ce36e819698d70c646c48403070212945a0471d8e3a0f646db867d0cf6126a490c48122e11c7633685cd0a6e1c74255916f009e32ac0268c6b1a66013c2fd860700a20a6c6b389211aa145d613a88189a6701446995173975e122c5ab5171890a120c5a0471d8e3a0134028804f0bf6181c14d8d6f1aae32d46388d3b124309d411a88188e3b19f433d892101091c1638e8704a2df11748b6c3d901091c9607582f28e231c443e6872505791c4e3e087128f631f043d885ee8ebf1ee43af46c18f8a1b028b3c6350b3e10d418d868b221e13c28b2c7850e51458631d841321fa13c2861c7490d6f1f1c35b40e982aa03a40424d7d8ace17442f985fb22bd2ec62fd85670be614d42e7891f86ae19ba41cc1570ce1125e2fd85f3107219cc24b891f02aa33ea48fc4970be617ec41c86710a6a14dc8b08cfb123e159c2ea8da522ce03a404290c3009a366c638839d11bd125e2f985fb107219c48b08567092e2ec42ea91650bf617cc33986710a6a35f28b2c4a71b492ec629a8537123f19f45d8867d0906121c8b7891e892f17cc2fd88390ce6117422c8496976345b42408bb0892f19f433d8496a17b1174490c459092f125c6db491f9242247c0424d7d8cfa35f422e8bef09062eea6bec67d217a120c6be50bd9242247c8ab4d7d91fa23e48ab4839a2ca19b46d885250a6a084c8b0856705c20bb417582b9056a35f467d85d51aae12948b790bd107234ec1198836907319ec15c894921660b4441c516f8cfa0f541ec8b63090a2fba358c6b1021e1e7c36450e580ca43943b0516d97622eec24283d1168545a68b486aea2d71d7c8b4c7b90e95459e6d28571008200ec1c98d8918920df445d51658ace458e17585d08dcb1ee43724949928e252404251618bf6159c2f9852d0ba2457e1758670a2bb0384042515b85c617528acc1570109455e127824d0109455610d82c0a2a704d40a184148e570b04395846ea2a30fc417f8328a29f0a7c14b81010292049a395c72b0e5e1db28a6c67b0c9216bc3494463859a118a899c63f22651d563e087548e7f166c1d785590e7e0e823a2c7750e89452e0ab820f229303b404251478e5e1caa8a2c7150f0b1ea43c250fb859a43ea8a1c25905960af28a0c7d70e4644fe34285e7057944f63ec87d70d0544ee169908aa27342a43e450ff897e43fa89bc6350b3e1a0a89ac56d0c1211f2899c11b04f944c619184f0a25f037c05e512d86aa0212895c17b047944a60e78240a24f439403247978dba1c763dc871c8e7f1e5c3e6873e8ec71d8c390c7730e4144962cc86828f331e642ac51238b5a1a42890c64b0d21447e191906ca23b187455646a18d421f2a354c6a90f9219fa88dc5a50d1144662d6869688c718e4343445f820204b221bc45f0102118a218c4370bfe10c288bc6350b3e1a1227ac4bf09e94456103820109c91e5626384cb03c51dae35487950ab11a96352876aa2271f343b2511186da0da4018510fa2021f72886c4c9099600c2885c6370d0544263e587cd0f45441e2c88576a20b0eac12285bea10743bc3eb4701897e420a351c4bf0e4a1ca435086a30df61e043cc824109ea0e7c2ac46a78d4e1c02881c6fd22031f043c150ff864613d287ec7850f521d5a87dc259057943e610f8259058943de0a58124a1eb0fa420950f38186030404a80dd01be3e8479281791edd43c61f6836508dd43be3ec87c88dff1ea437f50ed843e0b44120868b0dfe1ea43ef50eb818603040128079024d43a607c8112a1cf0ab4032871f21cb1e7c35850e385ee0caa0e1c03f0402070a870c3f108f1437e07f80fd0c1d43760928653024d436e1a583dea1b31804306842e8843106c210860ea1af00f40a78084a18f13ec1a790c6a1ab131c27e8576838706a40e150d180a64342869c5910b1e14f2868c2fd0651433e0d78224a19b14ec197834906960e3a000c00d0002102c18350c780a2431a865c4750aed43261b58576a18f0794017832ca18b0d2c1f150c380a60d3c04250c19fae16dc7e646e38f8e1b8a85fc20100a206a40f250bd80a208140f28019010942ee028820303cd1ce63e28738a1730f340424191858a064485bc7250f9a1b5285ac2cf016e063a859c2b705720212858c359010942be2a3854b0bde0af4856c7b10f821c9a855c07908c142a63ec8722a14f096c15881d9052d429612c8639058a0f86847868487b70f6c03e83e0a10f12f43118585210d428e26284e2a143194c307509f8cfa0dac23e509d86a619ba84dc15d0589426630f90978b1219fa84ac6870d12179c849c5510579422e84586a90f92421439286a121231f6c34386890bb6151433f5085857e1784842508f8fb642363e68724a1171c8c3eb82bf0bce1a1a844c2570579421e0dc84d4a10b0b042a5867ea1071a142ac87db0f9a1e5a840c2f70692189c18a507f8fb21f5a29dc2fd066114e629c80830a75) (ReplayFast.packedGroup 6 0x1dd436b47998f521e623c9c7a90f4d1dee3e087be8e1b1f0438647518f821d4239bc7c10ef51cb639687368f231cb43c9474f8e5a1d3a39ec72d0e791dce3b987908e131dcc38446ed8ee61bb2374c7730dd11a763e3869c8e631f1c398469b8f8a1a6a375c7c50dd517be3db85ee8f3b1ed42f7479b8f6617ba35ac7ad0bdd15663ce85588d671e6c2ac40658d6a0192356c6b300c91aae35680648d3f1aac03240138d3e004a34ec69d0025466e3f186848ecb0b4c0ae82bf0bda0b042ab85e70aa21a143ed87cd0eca11ba269c4bd09a5135625e84d485fb014c17e517b809a45ea87bc04f21ed43be33d90ee9a7719ec69d512f809a44ba5d8c4c7176138f62c78e3ca2a3014c8a851198cf64462891c67b2245448633d9120a1bb013c86e5115898a4452874c03d21d1438e02990e288bf013c22f51838b4a442a870c67d21c1431e10390c683c301440f041e380a2078a0f2c05103c907a602881e8865b014c196433180a60cc2195c05306550ca60298328865f014c197453b80a614ea34ac67b0d291a4e33d86928d2f19ec34b46918cf61a4234cc67b0d31079e02881e688f719f423d44798cfa11e223fc67d08fd11de33e847688fb19f423e41b3899606ca180c4c90601030e02680c28a0f131c2834127809e049a094c04f025104b6027812c8257013c09540c1809a030205ec04d017902b601d80ac822700f40894125809e0492272c4c509c913a626284e88a0b131c2824503898e140a280c4c70a01070601f81c0839300fc0e441c5807e07120e3c03f038d0c4e020831286230104188431780820c5a18ac04106290c66020831889cf131427344eb898a13aa89ac04d23053ede01f8fb68f0716343c150818cfa44d23cac0510f291f5e02090808d172834594868b0fae1f643e48993213229fa345c2db0d15466605b83231d2d1a6e34d80128c0f0364303519795fa12442418b0ea32b1f24391c7d90e4642228c9cd9b0481181e19b8606a32305ec73a40bb8176025c04c85768f971f343e5867ea31f3db47ce817b1cd54636751817b1f11462e0e7850f2019462681290210cae40428c3c32d09920bfc3074cfb827a00e467d518587ba12441b9518381c245ea17ec2fd065546062fa85fd0cdd45ee04c80bca2f3189c296866ea2e316140dc82288d17168c31a868aa13b3a2c11a90009cb7396c83244e38c4e427427146798c8a10cc2fb86728cef19dc2f886789893116c62450bd829605243394f939f263b2c1328fb09fb73b1c708839d1d893ede036802103893d867738e19073a3b82728cfb71c9e0e747dc4947809e014414f48a79ca23c3c0c28f6090d30b4416488a290071fc416487ea817f12fc2d1863d1fb5019e24b80410f06019c87780bf102a21a443c85810fdf186c1cfc21f0ddd02fe24b806721de01043c1861f017e16241cf8837128e0864377c2d123010e7e24b8067017e06e4877839f109a0b4c8b8439f859e00fc0dc8fe4817f1fac167880280cf01043c18067003201d416387ef04de078481380bf102a21a44378581043e096415e81cf0c7a168c351885a817f019c03a80190fde09bc0f09027058e01043c191790b1202fc41b8939043242240e7863d0b461a8c46e40bf8fde45e412a82c7037245ec3f79179037212f400c80150b12187c033807504de078481382c700e200ec00d803f008201dc10c90890e461f643bb86ef217a135411685690b5a0e0405f832b072e22fc453839f11993f6e0e784f28fdf0b1c02087830fde16247ed881510d2214410c861b05ba21e48c0c5a71fb145fe09d90e69fb70b1c02087831fb620dc8bed0890e461f643e490989fb70b1c0dc8fdb04ae45ee10d82bd0e461f6438588229fb706e400a807100ce02ec00c80751fb6078c17190029fb700fc73182e31fb608d47ef47ef8fde45e616388038c3e01043c187eb100642242c086a8a2ef17dc20e8672a2e300fc7f2470b8c36160425e87770e161354205826ca2d3186c8a0c5810cfd409e2639026a1df190469d50bd897a1ddc37784d30452142412185d08deb1ea437a50ad83723f8271ec03b00820f441cc486590de005c00a8067003601dc248849310ca058c196886310b6057405b83231c79422610f9088a04f14943218bb0a00714942d585d09fb319fc87791408e871ea43a146a98d521c8a67dc40919f5396e80184ef20b536c612f860e8efb087c16482bc8e1f09a43be87a90e1d1bce3bd87c10de5366e37f87289b133b5413290269afb42b42f746f98fb21be26b7c1ed1a6d359e6b380649a7716b43494cb58fb21c8c15e439f843216140dc839e976316ac28147018c8a114c337439f8c6a169416b81cf1cb63f641cf8700916b0ad432386708f07131445a47418f061f043a048b58c4e14b42714497892e00ec0208571072e19f445a48f18f521df245ac8b5115a121447848b58cfa122c24188b48e3b167c27846af8f721abc0324607879217ee8b480648be71dec3e087ce8acf05240424497892e35f438e86070ace17545d8867d0cf617ec2f9824f22ae42cc85e86728d9f1f143674c4988ba0212303c5250a1212f402680530c0e19b46248d3b19691ebe3e687af0bdd34ee6d28d9b073a31c265ac605009e014c2fd843511a636c42088d9a9893013c65a460780a2013c33e867b0c0e17ec2f986730536)) (q (ReplayFast.packedGroup 6 0x44b25f8c08d01592ece5f88bbd09022eca5f8c48709062fc290cc3f10865485e6be9088a42b1ad43dd45f38be61342909c0cb01923e8a1e3c0d7019a392a1e0c3c100c20f1a908cd8f1a6213bc6d5520f880e043a906c2830255147635687730a39482e1f683e9177148262c4861d0cfd481e9038adb0c4a2f5a903c6170c322aba38ec635222e443c38e47c186921f02902c1470255480e06e80c08da3043436286d0a343169c3424e4f830a393a79cc3e91e71160e2c191a0a40318b434351ffa3fa2eac2228beaa3fb110421e8bd2a3f7040409351f9843222728fbc11b04f5134e0dc862309a547d616d8686a3e30b6c2d38688a3d718bc3d851cf84b6078a8e4c2cf043e426a8e2c15d058546d60dc8268a3430c1426a519f86ca16a41d45153839e44ca8a2c0b706be09043538558831f189c0c751418c821a5288ac08d00613d4632185069e73046c594c43f08292c3e31f863317d52bf608d832308312bd60e780bf228a09e2575c4bf0c7a1ec23e6c5a90f99283610d9142913b02dc2d4823c913305e40be8f388f3b1ad43e4478d84b244ca3a8c79d08291cc61b280b70b520e9215fc259057d1c160a5812a8d1708140f345fb8e0a092a294c07907c914667a8817f1d3510360a38124878b01e423443b18b220c52190c21b04ae0b0a184c5fb0789046604b80c2816302c408c91b5161e2bf42fb831d23e902c657e8309164e46d4587868b02322bd410e8b290c5a169434187df0fba1f6c3a187510eaa1dec350848b15d60c741f88b0701620ec2184c65506110c761b5847686131a2c5938643234214a408c889f11362bf42458aeb034212dc25a83d3189242cc2958670831f190c0c7423f8c1e088617d8310843b19242d78690831f148488a41198d162bd48e491eb165204648cf8b17091e184458391830fc21b5c3ee877b0eaa1f7c37f86370bee17c42d28899113a2bf41f48309164e10fc32c865d0826105428481ff06360c8418e85010a0a15a40e5847d141a056c16d80b70482063c11f821d0442035408b4309960e2bf41f486370c22189c53f8b1b097a473a0edd1dd0d0504668e491a115ea47ac59485a503b62c9c31686830fb61a843ee877b0eaa1d443ef87430d16184c08c830887631a843098309a2822c6a08ccb27091e2c1c57a8afd0163133430984ed1132227421f83e90cb2197420984150676454c0ff8321023214643c687730d8a1cc435680b106122bac1af83b107490c262668375061210348e2810ca22b1404282855b222a47c28f9c15b2275076e0ed91a0a3bb420c33f51b78f9241fc8ee4471835a07020edd1eb165247242478b070c6e2bd42d291b72392123c5838afd07d2187434586430a5247ac59486370cfa131c44f889b0fba1d548f98b1b097a1ec4129860f07ea0fdc2389151062a076c8fac48b15d5076e32185290342076c33984bb07a642ca0edc64308ba12ac1c8838f015202ac2ad8031010a076c28351f38c861484337867108760adc209831b0a0214142ad91f183c206a427251ef84ae47a28f6c2f7065147ae8e48491234147a633f9139057d1e763ac879ca3cf16bc324834d06b614028f2c5af0c92141c28082070a85478e0ae846ea3c3067c25d452988b614a433751df865200bc0f051dd85a61a228edc1791e7d47667e68fc9073a39628ebc20703c147560d881e0a3a710247774b21860e1cb4032468b96421a2c8d044e38a62138a8e8c1a10975473e16982570d0a1ebc3ed51cd8d421ef28e5c0b71d25469e080919782920492590caf5141a469c05b807901823a82345cb21232e1a2a8e4d1b5161d471e109853ca38b42644c951c386ca0fb43c0878722261d143ac846f0752061420c47098e121ab28e0c2d307c21d928dfc095018546f67eb8fd10cae3eca8ddc6ad0e120922875c58321d51f163e2907ca3733cfc208904ca36f0b4c34250ed8c8a01fc22c867721da19ca8dac48315f946ce04a912ea363025405e51af8c821a428d6c63b0fbe1f743c287550e3a104c284843b0ced46ae12b82c4a353038406051a7941a2bd405b8ea10182030c06e8025012a3f5409291a59f0e05e47ab51a39cb2060471851a195fa121c58b519f890e2bf28cec209039145de108853ca2df040409251618c2619fa8a7c6ad0e12092a898c48f21f30fc423b50ed8c4e14f2875c30509a1433610f82c4a14b08240e0494788223d623ecc0df01811f3610c87988f8f4024277906a8f8b40ec32b90788f830bdc1964117822e046434d869e8f7f10fc32c46a38b521a8a303c04b0c0d1cfe1af873e8177013405d47b9897e45823dbc3d722dd1ed64a3914e89c7131427147b38c7644c23d6c5a721d91ea602990cc8f4f0b34852479f8bfe45da38ec4bf0e391e3e02790ea8ef30b2487c44d1897a1342086c035021913c625f84f0837700dc0dd41bd806e06f2184c03906110c1e01c8306861700e418540a38066028a052c0330149029e01980a6823b011c08e40b9808a02e20e9c04903a5075602481d483a301240e84111806a04420ebc04903ad043e01a810e864b012c19244f3897e13ca378c7cd0de11dd63e687788d6b1f6435a47358f3e1cd2373c79f0dcd1aee3cf86ba8e9b1e7c3c747078f3e1c1a399c79f0e991cbe3dc87328d8f1ee436347178e5e1c5a37bc72f0ded1d663ba87588daf) (ReplayFast.packedGroup 6 0x2121c5c38b17e124864909173090e122459f530b88161b321c2c0e7070a024c056530980fe020427d8540a60f13740e153058296108c09353038d5a1c84154530180920cec27786ad25ff1bb40ea523f80fe020c91f8314a5fb109c0828126a5f7040487b52f9865e0cc403e8029017942ae03e90aa837b07b40d381bca5ef0f8c1ee92f58b1e0e5a8f6c34923d942c607690b0a5e7078c01380bca5e3104465752ef809e014491252ed98e604f467752eb8a1e2f1296ec4c725d64b741828b7916eb142c5ba52eb8a2a14345b98305179935be9708d6f1a394ba60a0813919014b9e067808901454b9626284cb24394b8e0a88468a5c307e40f98cfea47b033c06b8c3e9aa71abc35586b90d8a48f269bd2e11aa607bc69b52e183fa07cc6914cfb81ea33ea96fc7990e520b0a96ec4c5098e2f4c5e7cbc90a162f3a96dcb49168a14345a1521b898a132c90d52d9a5b2301c28a8c0ca5b314342878c0899cb133c67252d78096011c650514f81aa453a96ac5fd0c12131c264832b08694b4e6dd8daf0cae35b2966c4a7094a3672939c4c5099608340e2523799ca10246775187898a132418a47738ee61ab2872c3510625431e13a8c8ea17f0d4418a4da7898a131c037806d0a791c263848246995314d42e7491f8bfa17d41ac891e98e3188c267826892bb338466a826518e525166c88da7082232a2303c39d0c0d242626284c710ef020403f853c90c303b41f144ff82c2057c018428d808e0a3471842ffa1ca1122146c0491cd613fc1428e7d051a012c74b90e91c3a218474e814b084a0d3423287d70c4e199c74881c305fe3a8a430d0e91c3a012473584ff050a39f4146804b1d2e21842048e91069221da430c0491cd621841328e63038613743138ea30cae242243bd0e91c3a0a340258e970fae0bdc42484db10ee3a8a47dc0eb07b9212617b831489ff012c74b884909fd21ae39a876089ff13fc040812a89ff13fc74e804b1d2e012473590c71d4621ac09481450292387473e86770cae242420491ed1d2121ae146804b1d2e00b401580f9065a38744358877851a012473592731cfa195c4848877081209947488e6309c20c52435c04b1d2e012473584fd0be21f5c31392cd1d22398c20484cf11f513fe0258e97009239ac8638ea3051a052c1a6812908ca03e43eb866b0c4e38747488e7d03860bfe7318265099e21aa146c0491cd6012c74b8c7118de0bfc0a58425069a11941468129005a49ec27f832c851b013c149828d050a19c427d918685ff0bfc0258e97109310ac75042ff9d3a0124735804b1d2e0bfc27d84ff246e3a8c4a2828f050a3a2c8a68e7d0cae212416d895c928b31bc6388913a4f604b217fce9d009239ac0258e9718e231bc3e08e9125a60bfc85f90c71cc613a475184cf11f6244c21f894485ff0a4c146860f05fe0cc2969d2d5218e4b4c0a48676a5ab0a4c1428672a5a704a4863802b0cee4b4610281e4a46f13ec27f866ea1bb437491b8124a1d3051487452cf83520702966c1c50386083428152cb8a0e475c28052c989d6083485152c7877a0edc50952c581ba46c2961c5cb0b8a15da960c36b08f54afe1f6846ea57b175c1788676a57742cc04285370ced4ae60928430a27b18e434247bba27a1eea95bc02b03894ad63238298a5674acc33b845b08ba17668ab85d78bb2156c2eb52b387b212ac1eb90b30ced4ac62c783d10b9d1ece25f87b28d33125434c52af829204aa956c7d10f2616e2955c3f1085d34ce3578d32a3a7418c8e99078a5531f743bd8658a54f123c87052a583c60a5a951c48f0639424e849868487fb1c343bd87b104d60ff432e52a18a3e16ac2e7529f8b5a448294ec7990f354a6e2488690a53308340e4529786aa0c6294ac7430741177e2f085db0bbe1844389875504f61054150843b0ce54a4e19187b8a523086c15e528f83520782946c15b21154a2e309861f13fd4a2628584d0a50f187c33f528587e2427a8eac0bf039e1e2438b827c8a5714ac8ea8506883b49fc0a5812721ee10741458660a5074a0c243848113614a0e4d992818906271a93fc103020a198633386610c1d49f6094927b820a040c30752798ab615a41c94f518a7a3d442a14399873215841c8410d821a49de15492758e421b2a366c33505ea043c3668306800b001405252738292081414282baa4e3135c1c3831289ef13dc195526f8b8e17042bb524f86aa163c927526d8b1a14fa369c73d0da549ae02580471e8949a62d78698a4cf12a483c472d860e1cb435f52658a8201fc23352638f8e41ea930c0e707c5497e1a7832ea4bb156c2b48394937326e42228441135d26e64dc843d13891b3639686cca4b716dc83e5259810601ec1f152578cda150292ac26f023648147a9429d870a0e2c2bb4295853a180414a52538712039c01480aca4a31e143cd524f89ae0c4a926c0db17e1492e26f8314a493041c3075247804a491607080bca48703cc087524189ba071291fc02d022548f6086800b014548ee13781d4a47310948f64287850e09fc3075237851a183a374c1bb0d7b1ba435e523589be0712919c42b065148c6362810ea45f002c052522d8dd21b2a915c275034e0752914c4db0629489e04680db0179489630585fd0535488e2f185eb24431a1490fd08f0579487610481c4a437082c0e2512d8082))) (q (q (ReplayFast.packedGroup 6 0x5e47c2543f8b3215ec8ee50938a9a17bc3d891470fba424a2a6c5550a9950f60b78394a87717dc21c5439863650a2a1bc36b26b550d632584950d2950ce7e88e9d02fe3d4aa18c43f137950be1e78314a85b1254890542b8c9a1a4aa11cab315362b1c1f4843f0c62508a9fcd38d06b64fe2a14c5af0a01485631892150f7d509e1a98318a84b010401f84ea87ef0fdc84f54238646104a594c3e9165150861b58394a3d712fc8f5541f8916120c5b053e5872a4f941cb541d8c3a5062a0dc61d16aa2ddca0cc3e927e5505e2aa85eb0579505622986452431504e04083dea82304540e5829ea593189c964540f8a163d1a8fbc63f23ed50363218500a81716a43cc540980a2014c28354078106078a1fec63304aa0ff2861d0c3078550162cb850f0c5e13ca9e3c50f0c5e196a359c63b097e0d9419193c70d654fce25f93f2a8071bb40094db1805a00bc6d85401897e16843cc53ff87e2183a955c48f25554ff612e80308f7f185c3df4505a3da141232ec6170cb94fee18a83988f7f18c43df53f980fe150a9fbd24d02ed4fd62a987b0a7e718ec3d851038476440c27953f183960a8414b53ef8b5e192428153ed81f6044a162c7670eda1ec48a3855505890ff630b83fca7d746c40bb53e986a60c42395c15d0e55470e19191c30f654f269e48162a7cf072c2814b298c622ca29f2c3cd06294f8e0168162a7c349240b150c98b1e43229efc0e501594f762c587989e63101c7e74e799f6239e47984ed788163b5a9edc55b27b315a41c742f985f20c5a9ebc35306294f56181838ea7a71394274834905ee1644188465d8c6210fc32e53d182a2044a9e7c20503c54f360418464a797052c09353b5a76a11da86cd0d921ee10e227ac5a10646470c27a53c980520fe29e3c75908314b2627592c903814f163c284f4a787073c13c823b27831bfc38a515184b205741f68d7d057d43468a890d108f94efe9dc84ff08f211ec1fb93bd86e200c29ddc1df03654ee61fa836f08ed4ede263890122194ed63048576a1730f4c85c53b38cfe44e48a153b1843245c29d7c6410d254eb68ee8cb58f92154465a454f82ba1a2434385510a9e179439553ab8c4614549cc52a387e24a8a9d4c55b0be21a4a9d3c6f70fa947768ee8684a2db0f5c8b65195a32a4a1a948c25725214bae28a92eaa7330a94319865aa28b16a48a24117808e045a986c1392619459e25f9166a70b15ec9cc486b867e21aa225c13d08954c5e19a9316a60307cc980410d82760432295c6010a551cfe2be873ea1e7013487943e18c720f82932c143270941c63169070a4470d6c93251d58c7a47522a6c54d24453ce631f8f38a1db0204876539b8b5e4e6a89ec5992279113e1a3844ea74b04e408752578426495a9d1c35308c948d61069234a4e30d649385241841a490298fc155263d0e2e06d838aa6470514991530f89564c3a9a0c21326814b3e1aa92cea67f081c99f48fb896223ea9d0c14f022513de1a784f68f6716843d952a18b1a4a82919c34b246548a61aa9228a427033490943c781b20f1a906c14924194a3e10181e284030804947428d808a0a32424c34910914e7e1a99186a4d31924934539d86960bf224bc55f092d438e1a490e287c30b341f090faa73719249654e7982fe39e29ccd1dd22794e5e3209122a72b16244d953938a8a152c91053918a5a189c45a538f8ca2141a9c6c35b08d145661079158a6930c449a48314a7170d0c06c869ea7130d5c232538786960cba9c2c65705594e0e3278504a703189c272537f80a200c40ef8124a6fb03848d8443188a610c2907c0f5027a483a9bdc1430d5d113e0a18657089d002601c872f0d5e002418353798d761dc28f2d1e50a714dde0118314a6eb137c94c50b1842242c29b9c09d013615da9b8c0ed04221734128536f81d60f92388c02f038909f612c871104f921ae4358306a6db192c69d536b81be02ea9b4c5f70bfe19ca3cfc4310c8a1e7c217536786960caa11ec59d04794d9625f85970ed54d8e23d847d07e212729b0c5250ced4d7e1d8839487230e441ca859110914a262bc9288a6bb4bf48fd847ca6b70fc424a8476a6af0edc9ab53598bf20a629abc0b71d314d562bd9286a0e3184c0ed50699d3641c41ce9068a6a70d4c1c752438262490a141c149050604929a8c76108994d3e35b932aa69b16342725249821249229a5c087018e02929a4c59109c94d1e01c833d224d4d161a68084a687199433590dea46316c41ed475d804a02f2071c35b01c51b4e08e86d30649038e0aa80e28897112c918875c90d721ac224534182ae19b415d533f89f6079299ec4fb069e0caa99dc35506294ce61a58328a66f055c336933586b61192999c34f06514cc617b834906214cbe1a98460a65b034c1be80a4a6570224052532984260212993c52d0b1a1742148d27b024d0a2e14582910c1d4c961a68328a64703e409353218c9a1a5298fc3570962119a98ec017003e021293ac1ad04bd1cb600a801d0109004693a81108017004400583810e5a029298dc38101494c6693d930491f70d5c47d531780960bd45905315842614fa989c091012615da988c42317e14c3e1ab814b08461182986c035032e1b6c36e86c50d5e001c08752cf89be0c4a925c355249545ce10092ce8d6300d43584bf1829647ea071c03b01c6) (ReplayFast.packedGroup 6 0x495a79cc07b0a851c3e2c284d303721c3a55ac58f0ba127de248855b0ac2272e94d85ff08ed2166163911890ab15a423b43278b1a147c1934501933a185454543278c9e16ac2e885cf0a02093c19383dc8cbb0d5c1ee46178c9250a2289c3d1072a0e6492e836926764ac2288c3d10ba90ff61e891f90966066c9f343eb939609bc12c863307d60ff428982a503421442289c43f07d2185c32a865c8a230ff41f489f707d6185ca4a86330caa09641378ab10906122c545885910aa124410e948b151e27c403f812f283a4a04a2682c9043e168c0e781e70dfa144428994770476453c7ce4ab189162a4a1fec3eb13ee0ff42458a8893ef27dc4e5465d8cba1ef43d78d6b1b5a055c9e682ba93ef3ce4a5783eb0c2e120c1fe863304b22ac40d08491043a0c748fc8ab513ee0f9ca538ab6a963124418e54af9e720faca4a83fd15753ce621f83e907d6185c319825904de046c79c87530f5e36b43828cb0a8bb0204a2e53d384024f4a8a1d0a9228552b61e891d0a28715548a143eb87d6513c4e583eb292a4a8c24583fd152552ae28f84e6a953100c76f54a580f20f721e2c07d0789517603c83dea3d7166c1db85b887d752941f594a31397121c8f543eba94a0fac3258259090e1e9c24981a1043a1a4434a84b70b2a0b1c1d59477139a15ec4e5850f28ba1e942dc54a78a1e5132a52c3eb292a529490489d0a94b1f248548a0d13a11df612c877ca947124c94f54a1843e0af2a4fc34705fd0c4e17b8312a93b16642dc5235835248d2a4dc569072d185630a8259054a06e49489483a9061c9a9ccc6192731526610d857f0f312cce1db83bd1665525e1de8a84a7cf11949ecc58f07a20d6c1a993d925611d9684693e68a9f1d94847854ea92b18cc30982cc953b169454e54938b4a1a12a42c15102ed0b3612c82cd272619fca429486a923522c0ab84b4a91f15842b485d0a91b01ec03c82baa91712d49c484b6a9130f442eb544d897e494405f51f987a212da8bec24523f1281e054836d07291efe0a281288f4f1efc8f587a7140e0b1c4c7917d14f1467e05b919e9f435134a1643fd854a0ff42a585471f42450aa43d39323b952163e48551215243ea894c6ff225151fe1b59362a8f3007ca3f50c98b5643228f5c3eb04b21e9c8f582c728f14f9e0ad877887fb185c152928727661f3c2aa83fca70b16649c2535b8b5e19249f343f7825a117c1fb51eba3d61a049ad51eba3d61e9aa41c70d04d14d6e24587a7058e1954a42836b29064d6c21b948704b251dc4b389bd087e046c05b8f530f1e3a72a41d48313b5521ea4189a6a90b267ca41c25928ed52062ad925d072e0d441f1547f80d6044aa3ec2d5097e5202a3dc07904a10f8610d83e0a8c31f7434247a78f4e1efca2fc2cb059e281a940c4bf250150c616582d316314f169e28756a7171a6c9c552818a1e485289ec77922ca02fa3d3c7a7250143262c6945e9af70d641ee47a7a8f61e9c32a90c88f4f50c4a3d947d0f4e51dc4eb89db227a15ec3ed86a128c11e9e6bd947f0b5651dc24587a6a8ff51dc1f8848b28fd50c6a3d8655286a432621b904d28ee50c23d3c3f10cfa276c4cf89a7213e43242d2815b042e1e9aa40c1cf228951fe4ed89d5133e445c84f87db02b642343bc8966a50351eca3b9280a8fb51ec3df9477131d51ee12c87bf04ae29e21f5c6330c2e0faaa3cc9c728ef086c904913905794f761af93dca8eb073ca0243eb859609641f5815d28e611bc2a9c5570aa635f484d5473859609640ae82c4a8e3143c27851258c5a4492885c5992215485630b83e9242951be1679088a8db131c29c8dbaa8d715e412284d328d31bcc8b8546784860a84179546585a64a42910c2d10b4e087c9105463a1521dda9fac15d23920b1439393f508dd517e28f85d0a8b316a41af876aa84706e4385540b86ca502a5f2c64d09321a523dfcbe50f7e47aea1182c70c5a185c8f589f90b4e1a143ed86a128bd508e5668a5f28aa16244ed53658b1a428a5f2cbe526ca18b430b942305a610fc32a9365086e1efc24e904aa84747ac5594301861e0c029ded3b9277a11da9d6c16106e211fa9b2d36517ca185c245862d23d60fc45468d7585a64a3484f4be58f7e19549d6843717ca2b3412b8d750f9e508a6bac631087e0fa430b87b11aea50e61678a5ea75b1efc2458b69275a4d941f8909f02b62b3412b82c3228e1f54a11d09913b54eb610d89da8ddf086c2c486eea6cb1efc30b848317ea2af431691eb85a6095c9c993ad250d1efe16e9459286a193469d91eb28ae15eca3087cf0eaa1dec9b283e9087e18c43df84130a1250e29b2cab328aa29128f5c64d1a76515c2bd94610fa21f3c3e487850f261d5432a84370c2e4d94a1183e9087e18c412b87b123d635d41678a58a8c34a1ca2fd20912f94d965c389bd17c2166c10d862f0a1e4d942dc839b09e151763bd86170c5e143c8f583fb0cb1516e16780b71d091e7612b879d250d5166a2894570af6120c52694551579515e4eb8ac914b61624a2ac2cf2329514e10d82cf048a2272a28c64d05ba34eaa25d44b15194ff612d93fca89f4d6c2b4942ca89b15a4a21544b95920ebc54d5449892a4a7aa23c21b2765511689c9154a8870fc424a847e9f430ff439346998c961a62736cfa11e4a05fc7364bb18ca22ec2a20cfd11ea6)) (q (ReplayFast.packedGroup 6 0x131c2648425065934ae67f84cf1a5553de24384891695489626384cb251e4892672cce519a953d612b9291043605f416154ef84ca0432a72c56d0aba5392a76c35b1ea113fe26584c909fd0aa606a82a8a9d7165c2cd8ba0a9974f049124d4184ae09a263acc7508123502a35cd1f1aaa089c62353c1840e1e529c5c4c5098e4de603e807b0a7913fe27f9080a68b16dc6aa46b387da1aca18bc395062d4ac6339835b22ed4aa60dc89eaa3fb080c1794a6b859e29aa8f1c5fd098a131c2fa8539040e4576339835b0a7944a61e290f186ae0f8a86cc21928d543361ac921ea143124c34a508586ae45b4234507386ae45727f8cff12046089c7044df99f2a37ac1138fa69beb1e9c4ec4defa03e3fac1138e0483bf00bc0ef832a982f129c2529072982b4ff48504c018a6a14dc0424beba0ea41b41ce8ea097a70fc418e4ba38c960fc43ab46838c5a4aa42d28682964f07049c04b0f8b5e1924a044a69a31a3f5a4aac5252819254e20380a526f21232102cdef1bf237d4140820503c11f1e08a92b1074d1d5e027805308711a6647388e5006114ee30090d888df194c12d860e8887189c29091e2882f0b4c8fa908f21990fbe13a81d48767014c9a243a797a653b43e4907f022e305c16994ee86cf44cc9e0824086c7510c2b48698839b0964a65411794d214ec1b387270eaa1c4c39487430dfe0b3c10f846f12aa254c5f583a7174616a405b889d0482072c08b8c150b5e4534283831b039a2c3c16e8b26839b2fac393875506c5045e0f780b70b5218ec19181cd022d0e9e3268649164e30540e7878c86cf0d9c3be8b2686cf0d9ca6d8c1486cf0b3c10f846f094213b45d180b7210a072c29d8beb06ce1d5c3c287b3086e47f474e92f90f8d0d9e5d18beb0c760c8c1b1c46f17a647f487a4117874e0ea41d983b906ce0d8c08b8419082e0fbc221938a8a7714eca278c00a10b14ec6008ba3016e168c12086fd22022974a278bea93d305248fd453b890211be23789d90a76153c600446f9746276460b9085164e0b2c29d8c0102ba11bc5f58493224229a410e8595043e02dc3bc8c1522521ca2237c9d90a7630041b28c17210a2c9c12c82cb02ba0fb4237876d228e426c10d89e8a10b0b74878423b8b4608ea5bcc21b05a22b5e2d385da8a7714ec60b8b79091e2fac5d182d313d2539c56b4f45a50213742814b7996f2056c29d8c1705a653bc3ed908d0d4242125bcd2c117a6122c5bc453ba9d62e8c2b484912536513c10e85ff0c9a2fac60a853b08f22c9c191845f02363d12a75c491277244c423d8beb043a2e8c60a8331064629a45d191bf239543c6340864d21e21da43a194eb17d62e8c34a8693229a29a42488595182a300419180b706ca0ea2a75c49329d51e36165878ca9e712449df4e8782f63a1aa78d20505e553be88d8ba2a9db48244f454eba4d2305434a932114d2192c5938ba317d643fe0e78a5d0f0242343be50f1982e43c434a849102ba3002878cc170d2a124c2488beb180243c45d14bc186960cb2565c6370d0917862f0867e84fb046c13e4a5d8c7643fa4ecc9d91782297456594e984ae51daa23c589288d4e3e0ef938ea9cf4a4484793baa9cb02a41cb46a98d520b0aa6cc21f29b1487e26384c50a7d3f6647884d28bb73f642ed85e1243d176e34285db1fb1520e8a681e2a81715ec33f4d9b8bc20b0a11dc2c90efa073c6cd823aa7ff15ec8ca53d384ae422430f9482a1ff168487f53938cfa4ffa65ad393290e32d433f4a5d859e29728f1c6490b5e185c9e98502a27344e4a5051c99cfa3cd40bf8fb2a29f0fb48f1479782ba0d94a0587290ed21cc63cb91c88dab0b3c0ae83650daa1cc4394876929c91e5e2f6846e8e63065405b85a906ca0b3c10f84bd0dfe1d0ca058797113a0904398857903de0ecc8a746d582ba0d9485a86d522264234a72c46f0bda4332a71c7c922d11e5e25e8796a9c3163c1e894df86d60e3aa6ed019099e3f7a8e6d1cd22c1536e16e914ca12b08b406882288f9b11143d347978b0a1f32154c13f032e1e5c154508385a64252344d0830d11536616782c0a9af056c10d82d305815046a088418a817087ca0554d5866e0f2a162c2c508dd534e1e884ba8da303cc09886d0a27f16941af87990e521f7c89f53c5a78a106287dc2591afa43eaa68c1a1096d533e2cc8688847b0864122823ca99b0fa421e875184b2046c31f8750a997046c0c851c38c76470a9f8c0ed07bd0b3631c82cc89e71f3c3bd87d10f0a18bc30885f90be213cc9f8865aa88b511490454c98b9215daa63c1cb0f5953160e782d52001530e2d6929aa5d7166c2ce8a32978f2f1c5e9850d17992f3e9758bcea983020403f853d0ced138e31384e2a97f12441fe54bd8a5a175a271c5ad0c82138aa5dc57b03b54c9e1a6832ca2970b745f244e38b1a14b4993917909c6173c8a58670a9734dcc9f054b7804a049aa5ac101012b02540b154b3873a3d3aa57c3d10731529e16e9320a6530d6499454939d4205fc7ab465da1561972a36c2b50c8e19ca341c62d0d05513612a86250f5d50a63a183a8a83b04ac092864524f550568108ed108124062288c58f0a214f9e07986b08a9f0b4c2a753cd898a51b2932c1ff24c94eee31b94928b0718842c152b1891e5052875c62121d54a0612d93ba89a71614269525786b6) (ReplayFast.packedGroup 6 0x51125e0d0a920fe420a5a7cecb1dce12a47754b1d807e01042c884ea92b7011c9f341db8c3e076a4a2c03b008224fe1b592f4927323e41f58892918b1664a5d48bd8c7243ea134c2a504aa09a2406c03b0082382c832837d20ed201663890868feb143c49c473b8c2609948e644fd830a3c5226bcf5f1c9e3c32224c13f1da50e36325921887170c8c87a4387914624341f5895a862700fc020859106250d26a3484d28627509427386270a8108061698257290d025e9a5839d2185016e024804524d63c7c717809700b63764100858f0b22070c1c58f191eaa19d47948227101a201439d84cf1e960e1c7a04201812e49ac1a4858d04020c4c7a580491e3e025c1a4858d03863c6402d8dd906fa1fd445e8227099e3ca42e48f548627012478f8097069216340e18f1900b63764935834b0b96171c1898f291eaa3d0411384cf10090d260228e2f24d60d247a580e121b50d2602d8dd924d60e347aa873b118a0d2427e438d871a016c6ec8097008a38bc0248f1f040e135c26c8f411e320df43fa822708923ca227ec05b1bb249ac462837d1e820bdc188438d80b637640248f1f24d6070c1c58f191eaa1cec49f88c5099e0d241898f408717081c1a784fb0a79016e0228e2f012e015402d8059249a0e2c0b98175071a3d2c78a8ead1e82129c205930c86930d2c1a48f4b06fa3d02100cf4106920c4a04bc0451c5e025c0708f4b01b6376406f8f2900f6012478f926b128a079c10084fd09f63c647aa85d3044e1cec4064945808a38bc04b807b00fa012478f926b1956251402281191c5d25160ef81e321aa026604c80c2812f011471780491e3e49ac65580968e771cec2db8f28812f02f40148027012e026486a940706551cee2d880491e3e011471786758406112606f8250855307ec154406185ba428202fd05d073a415a007c00f02ea003c02f816f02e6308c6268cb880bf003ca94805d8076132c2649114801f311c0688449128a2d3c5e0800f1a8a325c6a58411062e0c0c2b6855d072e48f2007c94508922d3c5e08c23062e0c0c26284c72a4619d4007826f2a2a0bc46478cef19ea543c674841117ce4b94672400f8f2a19d44a2952308922d3c5e08c2300ba018402f8317163a0bc46778cd92a1e33a417a8411064a1b4c39d800f25fd2c7633a8c2305e2323a33ac9450892308c62d92252a2a17f4a9185f50cea2d3c5e092e525a613142638b1d16462c2468892f098b74894a8a90c718b632cc13a8d3898b74894a8a82e91ab12d3e2fe86091a5610d24a2c945188d112662380d31b46112462380d1018e03141ab8b4f02aa31bc62d804d07c636746518015017936760aa8468994715942ae8c010ba131be1778b4f984633e2224cc47184611244a284b1095633c24a2c0d31b45112662380d30bfa182422484352a66368a224cc4701a2308c18b8c6f19464b544a284491b3a323a4a2c317098e33bc6a584af2a461e544a2921107022d3a96ac31706061d6e2b6855d072d112625080d1184601740308317098a131c96a8cdd19d2548c3ca82f50822543c1928b4f17ce1ce4182875b08914b5618b8d9d895e251491e4ca398de311c0698317060615b42ae83931946362c6ce84111b3a0c5c91ec38108062cf2695c34b25a931be26384c90661308e63780cf0192308c8d4923c98df03249138c6e9a230c5c1818d1109de34aaa99c4c709924d9aa91c3592a450c1e00683069b0f03540cb43179b0e4e7c18b553198ca05fc651552f866e449a90ec4c5099634dc90e8d6ea69f4d3c355552d9a5a35fc96b552b81ea1ac268ec1c51a39549626384cb279d546e26284c70a2a143c49d52d9809e546a18bcd87098a132499d8316a59b012c19c8d32862f361ca928316a303104417f4d2d809601246964317862e4b340c985650aba12ec8c089d90b9e4b646dd4d65827e3592a8bcbbd0a1a2eea978cdab25e236526accd272a2e3562a94c6090c1605bc08550d78426435aa93cda1073a36523f7c5850fdd0c5e6c383172a4a368a9f3c13127cd548e26284c72a454dee19c937aaa4b0d448c355238b9a45da6bfc2851afd0c5e67c8d87075605cc2b684c50aba132418b53458b6214f26cfcdbb268a368a6c8cd9f073a3642a7cc34d29f154862fe86092a3f013c0298434aa3b4b644ec5115809a445296cc4c5098e4b62a8dc0f922192f0626384c917811e5610187948147022406880a2810f021c05154fd817a009409253c18aca1574a7e93c10ba1433610390ccaa330ad46bf55138bfa17d48f18670a213143428583a6989b544c0bc817b189916ee2dd91092815545e13b8c9aa56317f426284c70bea4ac43385515898e132c10181e4a18f431c6705513991e061462a550baa16302aa88c4c70996081c0f250c7a18e3362a87cce919b213bc67a52d1aa1e36ea6bfc4c709964b42688cd7f099e3442a87cd3909de366291bd23718e554366dd8d87099e347a954cce519e931d663a8d4a9827304c9548ad8aa17518c4ed550995de2d2c1f58b7caa0f1bdc116546389a6518c94848139022204c600550386b6540aa82c2132199540e108921ea2c715942ae9162aa0330bc66e822719a947368e6865a991708d466c4c51991631440bf8cb8a9ff081c0f14d0383ee07ec68154fd898e132c12681e2a9f717f42fa8672849707ec06a824aa9f3)))) (q (q (q (ReplayFast.packedGroup 6 0x5c00d8699070e0b1c10f822f8d46422205ac01900ea45349f782dd03c102ce0058117127a12f400c8015002e006c34c884106f20e1c039807500ee08bc250806703c60cac29e894b04620e9c05989190c96124c030889b0576073c1528ffa816718bc1c3861f040a005403880bd007a00ec01f87b306461e147008ee31d2a3fa43e18263016a02cc132865f0f360fb44a9423180160de41178067129601d408b80770a7a006c1958019002a005c34c884100e202f41518919064602dc74a422f801601c403b83e3045d045e102800b11860de403a807718b60c4c8a682dd022d08be020803b040a002c1cc88c2840b081400588e5045e0ef446c807100ee0dd41ef837900ea019c470823104ce23a42a0850f1019099e1c3837900ce238425f861f0032010432092c90546156c4688693253618ec16382dd11aa45444404231840a238400588e500e201dc1ba83df00ea14f446e850b101908be10287f9040a207c00588e500e201dc1ba83df0076010403a824504a237c41c09016840b01c403b800b06ea0f7c01d803f00ea081442083af04a237bc3f54205845e162c10c823106be0de41c3800b040a0ebc84c87d1280208744a5420580e2002c03a825100ee0dd41ef8015017a0e1c01d82670502089c1028dc484cf162c10c8071001601d412885a900ee0dd41ef8387007a00fc7678fdd1a8e099c9ee87d10cfd08c61d180b7046108be005822f10150e8e1bc800b075e0eb44988491090a2492102c03d0076006401f8dd11bda37c41328237046a0812118c071001601dc1ba83df002a02f41184281801601c403b837507be005405e803f016e397a117c57d070e187c117867e846300ec0208e8d07023712117c3af0afa16a41af807100ee002c1ba83df06f2005405e8387003201d43e887c90e861e4c2df85b90a1208c41d18c630636516430b822f03c6399a118c3af0afa00f400c803f00ea08dc118823528b234bc6b98c7f1a26078414082651ac10de61bc800b12ae15ec426859d007601043f487d10f26243424588cd0732441440847f1848a4ec23f4c3790016255c2bd9287070d1dfe2bd94548ed715ec358c2c9232913ce0c1818b1e1113561328f8a870f0e1c433800b10e22054038801500ee02f41f1935710b50e1e26a881506f221e40388015003201d41c380bd10b6019c03081e310de02dc42881cf1cd513560058871102a0de443c801900ea01dc32486410c9a078c43788750a82462c428438790c620541bc887900e2005400d8077017a216c0338329233221ba151c64100ee006c033832b00e6005c030849308a64ae2033c019003601dca6d84f32735002e1bc800b00ce163c1519451119a122c48642a38016215c15187eb0fe2200c3fe825518dd0a8e03a801903c2409c033858f00821e0c151882311fe23e4456877f11910a8e15190ef058e019c2c7848b04ae31bc40d42a386f22134451825510d231ba005c3790016514448682a3090624a2151c37928a20a8c243893285470de402094e109162332005c00b10ae0de4039803f008201d415d82a3070e224c45088a30b1a2514273944904ae221444a8509110e12fc90a4387854609543b582a5127218cc1bc807300ee1634a12838709aa17c4a6184690f9a40e2151c2a30d621dae42389430efa459464b46b184aa0a9431983eb09ab00fc02088f9104616344a284e7059223fc2848af48547222c24188848017002c15188570b025152151c379109a514440b400b90ae188c00c807504de09540f0800b108e0a94151870f0fd50a8e1bc884d0a1214349f7883a801701d4039826f0576215c12a8623099a217c3f48581043e1df4164880f0e521c9c854876b037223c437a870d0e16135413693d3045a42541a0813b0546002c358485f854a00fc856858104de200c8ca485786f221e4a28885710ea21441f5885e90af0de443c945100ea00640f0881500e200549cb8067204e163c05e885710ca122443348c98b460dda3fac64d05ba1a4a11dc21f0475045e08b889b07d6240a3f9c5590fe91fbe31191b48eff087c10d87ea8ed7250ca31880e80bf017c74745598a2a14344a544f3843a124c194439f84ae48821bcc4f30ab20de42bd839f0fd60de4377c57b0b32086c16985da8ab3184430e861b163a23e2279c4f31036122c41144f386f215ec275c2d111910de627588710c3e32aa1bbc587097a06e41bc908706ee0e04a83855886f3161c3bb877f0ed61bdc1bc822c89d71bbc2c387f3007e010449387ef0f0616342738c7110be241c41187fd09d6142447f90990c5a169c8ee82c705ae13cc44247ef8fe6208c3fe87ef11f11bbe3f986ef0ff925562d589549193087c56b46ef91921fcc37790990f9241fc4838d2b10451bbe65186ef1029328e309861f10e923263f988c9124f187c42f48c99946019c2c789268fe7187465988c900ce163c24587f3124f1bbc40d48c99a9635143168927091623224a2c58d18e1249e2418945124d352e3ed908d0916352c40d8d1110ad352e2438e3d1be9351616991a10d0a169440f4d2b8c5a47d2688c2d1211132ce30e8cab9016328e377884098df01043c180670b1e5284854848b0fe631bca1188ba992f00fc020858d09ce31c428480bf129d31c601f8041295531be033858f10ad1fce2c787f298b7189c58e4c4785a6) (ReplayFast.packedGroup 6 0x240c4e4849511f226a44df81cb016e046c9f7834f065200a401680c3025a38c2481c6fd1322096410f82d521361ca43a1919f135123fe37e899104b2087c2d786492736141c013802b039623e44e4816302ba26a447280b71c8923e637e899105aa1de424a89a9137e16a405b836691d3073c2d182d5043e09648c9909a91cb030c060802711ab01ec0f046fd85ba45344ee945113be1bf44f085390a1e25a416790528dfb193416e86930aca1de433d82b50dfa072c14b82950bf24c6433946fd8c9a0b7434989a90b2a45344ee8969043e1de416780b704821bf48808a5d137e12543e1c9c9090626d23bcc779294e26423bcc21d13ba25a42d181cf0f86278432091410d220b1c4d48569016e087c12c824106ce1bec4df908d0ef2426c0ad944313911f0e4b4821d13ba073c2d187c3253e44644df82c7043e096446a47c392d208744ee89df0a1e51d43c287c3273225fa46ac8d506cd2386249912091bb07ec69948d9843e0b4416048d5816e26a2468d2950ed123363208d3b229a45743384529810214a2464d40912a1230e32986510f8122fe11392e685f70d5417d8314917711f407f8112915b03d4a77438987120c42451c0d326551cfe25f83230e7d228610d94990e520b0244dc4c50c4e183a44ac151265d190e32185211127189c3384527a62602b20eec1dd0a4e2ec2445c19d03322172443c52d0b9d2216320867291030f648f048798c82530a43ac323239521c63d9910f230521be2cf929290db437c9e84869854219da1b9c2d706e5219e3ed86a12815201e32292aa845b21b44038589006600dc84c87d10dea086c116486581a207bc6b380a28017002c96c4863801641ca27fc00b09fd217e005908490bb002c600485b801653ca1d9c00b0765215e0058c1489c7002c27145d980161762428c00b27f9213600593bc908f002c85c484180164efa41dc00b276d20de005916c9063002c9bf4827801642c2411c00b2575207e00592b29037002c62440e9801603a23dbc00b0f6d205e0059156902b002c888481180164432018c00b006102160058084901f04dc8c0480d943e284c3f98a1886e7073c406409d813a0dca406ca5d221e4eea345c1e70d16081c33b46058c1217fc30285f712251a26344940a9017002c1ab91489007468c0c581831e2d073616581cc8d671684359457d809615f2400c2d522a50e8e2c483a28ffb012c9bd453b8c1a14ea039c3af00e5018632580608693086c1a447f98c3e3502237c4cb08dd1fce2d091c2871b12541c647eb8c9642823f4c59925d5016e023805a8f3712545d1476b859e4fd2289c58f0a251d062b494808e77103c92a470f8c461c3a39bc67d27691b3601c93168d634b7418b46a3850a465a2bec0d72a5d159e7ea905103063a822acc6a1211a095c943854b0579150e240848711e50eb61d68937090e2442273c40b01e604c436643ad875a217427387db0d4242643fd44e7a3e220821d6c053009a0eb424e8bea875b0eb42a184e7090e0fc46ba88b08a87122427344e980a6013c1f8854289cf0eb446d84e7093a13a447b45438c8a10d2274c3f1091622e484f880102b6311a273c053009a2faa1d6c49b00a601341d68beb0902235a1d6c49b00a601345f588da8747086c6cd867e8743108c382428782924bf41438125025610b493d4387801642ca1bcc00b26510c4e1a99238861737dc70586571c0d0a8e17a833506150a06105860f248213742a193150b564e3a133c07d00f61502118c4f10e820e82108c295239e0a62102c613022f187c88e40b5819e4caa059c33d068a416203bc0350066372a03ac77b0e2618cc152939904f214249ad407386be166c1d040719796161403884d30e6e1f3c94340719796161448792870083086c12b81b90c4616143e887cf0f9223c437a870d2152421c11490951a8209b4161834103f604eca95403f9c9a3e5c11a8f9e807b002c0429159042219c201dcfad1c9a0e747d5401b8b1a14b49c040198016013c2b3401780520db450390bf072d00560bf8dbc801708141bc8387007a00fc0598017229a002c00c801b002a206c41d857b0076211c3178ef10e763fca00cc03f008213a49d484e6802b002c00c807506f2005c8a681e300ce0052005c379002e45340058019008201d403b853d0a824ebc2ad92c880cf414c11c900c80370de400b914d0166081400587f3003600ec4a7850b128500ee00b803b06f1006e45f850b1175005600b801500e202f4744801900ea0de400b914d03c6005403880bd070e00f401f8e691cc2386c11982651ce60bac73d4017816615ec00b80b50d620e1a00bc07500e60de416e801b05760e1c05a8255002e049416380b3002a01c405e8847251615ec15291e91cfa061479a401b870e02d412a837905ba01cc00b8125058e02cc00a8071017a002c03b801b07c6019c40f88310c3e15ec1db8f4f23d2061474c406781661dfc1c3401b816a0de416e8073002e049405980670546045c03b801b065608140058075103e206c41d882718b60c8c08d88370a7a503a08bc76b070d02d61bc82dd01660e1c3bf881681670de400580b305ba08c444d40b3801602cc08b893d06f2142405a8559074e0814461803b807601049d782638ab6526a118c00b10820de40598509016a252c0e7863d022e24f42c08019002a)) (q (ReplayFast.packedGroup 6 0x79614781e48a2b14542878b6a8e5b31fc396434d869a0cba6ffc21b25bd1dde2cc94ea86fb4c741be4723835a49d444d44d18c46134439187769bef2a04a2a8a0e9be30d0419d90549bdb193414b4de79bce3b1a26acebf09aa3e7a6f3cfad04ca3e426ecc04b009201147324dcf806a00e40198dce9a27344c6ec4c1580963052396c72d1d4e04d47604de19bc205f40bc8f249bc33dbc0c08ef49bbf16c4a2583b7292d377624a81629b97372c099813f1e4616dc799400587020012689c0d51a25376668980d901a2379a6e6c035006e00cc6e64dd180524f8a144c1b10512097a4e5d013209e16dc82340b3866e02ca481d22709af272c26b4111822208922dac5b5120e0914481945512e5372e099813f1e59371632682109023042c4084db1899236c26c4c0471b1136fe71d817f1df5368e06b83451a65366e01c80d71b4527260238d9a878f03541e344d789ae2724719818b1de5032e06583c6994705e40c08f7898ff04e463f4b2199463ca2357c1f503f63e32065c0d9019500160048005001b00e435786b907024c6c0068b20800b1ae40024dbda6e600c20d6c1ad038e132c3074da3867a34ca008c1f704ca00424abc92502c503ce079838112ad366e02580491e39362602480451c4500560bc801493bb011c4ee4d7580a2080c0424d7384ca3c1a6b0c40f23d9354e6a98f729ab339d47b981851e55354e7d381791e55352e75f8eb302f6384a6a2d16f18c7200c7458fbf02fe3cfa509cd4518c527760228e20889325a4224470f9dfe06047bb4307804e0446015816280ef32cc03b89dd02223a9c7638ec11d863af409a8275067a07c498141118e5a0444364870f060e3e6c7888fad03e2284a387cf0f1f523e64079827503e20432183c7350d760cf49a383070e1d1cb609d813902623c2a1bec72d02c50c1e1be83072659351e39680ac9a8b35140bd81791c19351675381851c21272e4e489cb0306060470f4d41833a0f8a508c2cb14210aae13a82aa9a5f34bc83b833b20cd34be1a2833720dd34ae0ce81a121e1344e68980cf01ae37c2689cddf01a63e8a0cfc19f1c96031c6ef4cb39966344c06980cd1b7d344e6f380c71ca532ce06780d701923712655cf691cb2061478b4ca382fe39c264bce9902fe3d3a63fc13f02663aa2638c04d01b6021256bcad71d990f1e90983c71cdd067e06780c91b81066e0cd819f010916ee2bd86130b7524de73a8fa702fe3caa342c9370d0915c62af8571072917ce8b4861b0be531be7638eb702f6385a49ec1351279316e7c08c5b1f992c1609c8b04802304ec00882ae98c7383c758817f1d49241e2d892c7120e286a065c0cb1ca5284e13a8a1298b705e47a74c499c7e05fc77e4c47844e029a60ac0451c59300606580d11b7d0476079811c901f011c4074af581aa2bd25e5cf5902fe3a8a5d1c17f1ea92de60bf8eac963b05fc6ec4b05827a04c47894afd826605047554af58196396256bceaf02fe3872094c10102512a762d883e2942704ec93b811093c7189c85149e182aa4cba4efc28f0249277602480451c91274e4e989dd03fa07bc7fe49dd93a63fd40f9900e93a707c40ff81fb1fed1cae7ff81ef20211c3e6ee81f11bc10d2612b834928ce1c3a1b0c3610e55272e77c8f5f02fe38e24e4c9c9031205f40c38e209393135c0bd81791c5113f64e484fd02f238ba4e4cf6709fa395a4dfc9bf06fe0dec6ff49bfa0be0e0470249b59c3a0e7477249a983ee07ec7ef49a188163d0a2abc1cf0646155a4c8c7a523d525fe2d092928dfb18042fc86710a6214cc04245e1843616242f082bc86f31bf41eb83d90f6e0e1c12682f282a7054c07583788bb7086c2ed48638b122de238ac5750ad612444e54557816e16a489983670e2a155ca14472f809a218a000c37b067a034c1e1874b0e921cbc35b8001263506ae0d581c092d304f40a081431d811c4601a8d5289bf137c38892ce92af04c4985495382aa118227ec17b09f9254603f947a929f12f41f48750929738d47ad817f1de91bce25e84bf034a190c4ea4583837245c437985828f5f0fa431f8afc8ea70c8c3d7875321e924960138924928b263c08d89bc92873f041c08de6927b04ec09f8ea69273095c12c8a82926f18e431a8637160924ce2548f80926309645374903877a240a494c59915391c969b88724924f013c0288294924b009412f491980a2081c042491383924a6415b8676835b06b40e3490f8b3a166c2cb8a2c921b499c83a490794b60ebc5144903875e269a47fc07d0106094247ccf731f0216dc7c44071955e01c44dd48e98a16518a434c2e10ce5208e2848868900b095ca3192910a121ca4393867711e21c3415088049003258c87589648f8700b4017825e8f13020c03f84608ef31de42678d888ef33b6c132902a8e2f0b3c500431b8c3e0b320d2c7c30e2e0c6c4f1877913424a8c4df863705a6069434347798636278c2c389a912fe16948db92868e2f274c24389b4834b1f6c2ac897e834706940d1871710ba116c25885d88e2f06940d1882310ba0f5c95e46fd87b20f5c1c386770b9a0bca0d3c1a703da06ec9169242863725a44d4831b13ba1c5c4e486fd132202dc47447178dfa26440e7863d0b461de424a89bf1352046c52e8323278a1e242f6871710010c6e37e89910ef2087c12c88ff0636) (ReplayFast.packedGroup 6 0x80c255849101c619ec2d88dd127ae0e6404e859326e604442bb40778c8219c410184ad01c64c44396845d08b612ac24884a10cf616c46e893250386373426c84c5062e4e7c96b800f27164ac4a8994ed236207ac4ab8c731a96102c03b4957862e34cc6cd83351b15136610193af01c6190433884910cf649244a7866105ba255a0e1c20d06fa4e2ca5c84d9038653b2101c2030b622d9685590f0969b03240678dc8966709d47a448e982d20bca295ce9102fe3d0a101c0e302de080c33d85b106b6118448480e30c82199c924895311d2253c33082dd0d1e1e244ab8475166650841c8852b21a52cce2d880e304060d6c4a9846112a242ac8d893110c231844715494f88e64f22474c66d12a20bca41cc0d301b203346e04203840605bc07146118b6a24da101c2030c82038c98885b10f1242ac8d88cb30932381c1a68e3d182a079c3088b6528420b1c5a6859104a219ac7168e0513a61cb40198c97094e34cc6d1833711d2406a308c7891c0e038c9888e3d215646c41018641087620e45998b4d0c22189c1718e2d129e325e64b8e2c969b190417086709667038c98890ab2362080c631455785aa155a4a7c9bf1666129c4a78b4c9c57325c7e64b65a4ba1a4a1d8c2e70ce1080e0b480e396ca038c25684ab04060ec43468e2b2646054423283531c660e62715c67b08b6388c73492271c5639be333886c9c57388c63f8e2a9cd34c8c6554e679f663c5c13a8f9c9c570e646f6c315005a4f4263fc62721be4e8433843b181c6080c0a884ab095a2d941d88c7f244e37669d1839898ff4c8c26b43b189564ebc0ba925c840738ac07184ad244e080c16e8c7e840738ac5b280ab01c612b491384ab1bb20bac1d884d704064c1438281031bd93766071914d1c56489c25584ad0b620bcc92b8dd88763135c982814b0e0a4c74326835307611c8e39193489ccb16dc82f4e2b81c612b40bb40e38b6242ac87884370c8242ac70f8b6501c60e1c1a993db05c21a4a1d8d3db0d25038e21b878907622d94320922701c638ac65540e38f12387c21b80e30ce217dc84f8498928b0dac24c43b196ca0ec424c43f5826204ec79a43b1a13e0e64a1083f506a60ec2277c4ef204923a6474825712fa09144fc48e9928a091452c89f911d2295a4a2c945131e259c8ea89d498a30b940bb4c4d989a3142645cc8b18a9300606a8c009cc33d6479585b71e9d13be7fc84ef20390f1e2db905281970f1c0654e5f84ee09d48164e4f9e7e3c841388f349c0f381c8a64e3d856a0b746e24e2b8c824c14382802b02060ad416e8e3c8ed723e43b58dcb9ab216dc7ac81851d4520e61a9831908c2189c41c476b9d323e040c28f4e81cb0fb43b5403d81ca00f2665ce2d11f205e462d8d530b6e3d625b2cb651996372c71584369c17394c7b48f17030e3efa6e5cccb02a216c45b284671c9e1284256933526460544232835302ea38b447c8d131c161adc36d819718ca0b846e54e0b9c0a26fc05a4e059be6382c2db8e049ca7394c7be81811e09394e0be91da9c9f2d9421b4e3da9060a5a6f0cde11da1332e71e82ef199538f62d88b6508ce10dc2568e170b6205dc9138dd91c26453416e8e3d015937667168dd91ca616dc8c64e49a44e05da632cc651c59119e1ab84ab0a52119a6f0cef10b6e3ba26dfc17b1d1531fe3828caa98cb23e46f08c7f02fa16dc8244b6598ca2d946df8e2ba64612b417181510226009489784d69b7f2d942d88789215609424a7cae5129e2d025b2c5b116ca12ac1ed4b6598ca2d942568dbe967f2cfc5968b3d0fe62d126dfd32302a2044c0128dbe96cb31949918151112a1e2485584610766479c1ad88f902e205d44908e2d16ca22ec8bd8c4896cb26fc2538b31169a2d940bc83231e4e16dc7a34dbf818632aa453c8a71b7e05ec0bc8e2a9c7f3b4420590189a9738b433692991f663b341328f9498cb38fc2568c65199705dc92693df004a4f2c17184d698cb38fc22e84ab095a190433d8177244e38e4982870525fa00b4081889b264a352c6ec927f18ca33ac0bd8cca9bb338b447c817b1d31352e25584ad094219ec724868f051e37647278d4b0b6e46348c7927f03de0c5c64381391b35352e7278dd90b62352c09c8e5324fe53b418b81eb1b35394e8c888f89c9f38b467c927e9c9319ec9d7856524fe38b447c817b02fa3a2a71cc1771c67489c65543e586ae0f92624ce331c72312271fc5b121561e2412884991c7e16c41ed90ab1c9205dc05680252796316a724c0c102ee02b401293cb0b6a252a71fc64112a60d6c17282ed0ce21a4c2fb856908f938f60148027264a4e6a71dc20d08e132ae6558e391c8a05fc7824e3982f605e4718494b929638e40bd81791c4938e672581851e1138d606f803c9c673c4472981851ec538be17286928a7b021498e853d0042097c44d4e2da1823e9a63fcc7f1ef605e479e4e29806a34ca5d1cba31d3d023e04780ac9c474e7c710436d873200a41b6935e9c0f0b747034e218aba15b41c748118c16182440847bf81f21efa70fc06f00d6118260ac0471829383e0418e0e9c3701bc03584649c2f01f403c84649c270d6c2a08e0f80fe1192706d3b91ba104a60a581289c0f479c30b91df27dd380679481791ee10e4e87883928577055c15d4c7f82fa06047814b3396662e5459983af16c5))) (q (q (ReplayFast.packedGroup 6 0x112609c84488a77034462344f58b0217ca276c63b09e9137e0f6922a823b04c408e446f82722bf2210c20d09bd0e261a8838887e7114c403436785aa0d9a118c5a10461025e06980968403187c10041b187e219f423b8841277215a423781b1112614ea1b6c57106da21b49f0817683af115c2d881d707b6498459a43018a162fba0ebc4570caa16c420783db128649841f1925916660fcc33e83f1286e2ce41b5909f083e108c0b6816102be075c31386670cd607241798dcd0e5a30540798937239207ec5e582df04de0ab4873871906761b3c7a4811d1dc9075e211841f0842075c1708c6283af191432a82f30ce20a24396806901e60dd42d88937239207ec35782df04de215c15683010e321c6c9bc86eb0d6e13b40eb8245046a029c6e446af9f3a3c840bf8e6a89e739b42798e250302392a1f9c5b107b62ccc22b92611286191422c83f30cf61abc890869504c60b745d987d710da2e8a5d9d41d21ee189c01693d6974705dc29592fb02091abe211852b126d0fce24d83f31aa214ae94182450e9d0fce24d85b112862ccc1f984ef85c2159a1f9c49b0b62250c59983f302da43a427e43f387e616c459982f3083a250c5d143f38b62115c9308b3305e605dc1f9842525f60a3c9c1928317661d3c12284ee87e7191433886270b622ccc24d845724c2250c079925907e6373c0e4872d093639e40cf8fd5051a26a429583410d561b14357840b1ddd2e8e24d92830e9e091408243c7878e412235fcf811dd203d435f4b799bc223e407a8dcb0d7d2dd62348b6f86ae0d4c1cc892096cb3bbc09c902320da418c06a86cc8e9f1d3c51c8481146d2ce65e983da8e4736c43914b35a73e1d6a48ec6270a6619c21f9d3d710920fcc21c45438a8623dc241891c96670d5c6a04b218be250ea526c61328152786205876a8faf19142fb87d70871250e07090f09127140c19548399ae63a9a40acdd5044e3c1a3b5d0651cca40623a7c48709062932357ceef24863d5a348d07524b6408a2dbc295123222d22bcc9db048a297a28ac6af1f1607dc7cf40778a2a01da29ec99d048a2862071c0e31285145e01a917e857715e42bf81a4816746947ea407796ea2dba000c07700020aec21b81510166522a272c3970aea06cc40a42bb800205d4000816d000201dc8d785650ad2156c320867b05760e5413183571cde31fc6f64393805a0c5215dc0b300ee46bc000856908f64c8c49084b7235213f2059c171000300043828077294d000600092270166070e0b78caa816701dc05982e922820aea059c077043a02cc98f8001244e16c40b381a124461daa059c07705ca4502052c0cd01b239d2000c077014a0004059814b0e0a1934348846506a6098a059c0770002029421b853d09ca08741a68c15291604bca4884a11c1e16c4709839312a203cc0e182dd03ce274c49b819f23923f542d98d330a2e0cec059453d82aa4c7c6ec44e5a35212da1c9c0350066374a000c0a50b6200047078e1704a10aee0d08436800301dc05285b1086e385c000948b282612da000c077014a385c0608437094216c410e8e131c1e386c1a68155263e02141a98000816702cc6fb41c3a6420aec179419f97463f4a062cb791c3900066f08e0520ea26fc5f5800116722cd42879064817f40f42db903481672ccc80240a580ee450417180770b6246bc05280b3017e46fc0bb40bf80ee087405285b1235e02cc1319141018a0b8416e83530ad2156c48782c70c8219ec21d81c316ca05dc22e83d302b638349f2819f0c4e13942848533108e14f41f38105017e22244419293112d02fe15f87290f0a02fc41088290f6620f205fc245017e20220e1c077235e4974052419fa7ae492c449410596423e92079cc01033d0316320867b0296049c01681050206070a059c5690ab602cc85589e1072502ce258925c814b01dc8a082e3014a01dc8a091bf016608741a68bf105c238349f48e790e5a373c2d888390942116c25b83df018a03cc0cb86db0d6e305449b852b03f634cc3a7833507024d2c74b40f39bd23b2c7e18fc701e63c5241cc5b107b618423a7c52b066a380a059c0b306b606844a940b380ee46bc2b491410c820b9c33885f7034211dc49040a582ee01dc8d78569016617dc313942708fe199c8a082e901491afe4df90351dd2419c82f813b2615029603b920311f608741a689211c0a23e42508089014a41d2059c0b302ed0ec60608caa816701dc8a081a107610296702883906fe029435f874f01662fac1e143b18c82254c1ad83b089fb13f47c349819c023e924b5c357073113664c0919512d5038e1bf837b1bc901de071816d00ed119e0d5857680ef038c0b780e308ce01dc70b91b088cf119c03b80e30b62325c26c84ab086d136670986490b5e131c33d83991a9647b426c4d4b8732164426d94212971325e03b80e3262210dc25684ab18c60b8c1014bcb97963f5a26cc35b23c9119e07184d909220c1c6e89325095a12842d8807708ce4c448df8cb3182a383c9f48dcf192e1a3434782e105ba0b8c39692cb03c6384c4e98e2d1a6602cc74c8df102fe3d3264bc4ad18c5164e1718c6289b310dc03bc0e302de01da101ce2d179624dc2db8e2a8387226c9eb40778406038c256807726220b840e14077840612b4071931100ee1a3c0e1d1bf18c501de03b86270bea) (ReplayFast.packedGroup 6 0x313220dc66d22c506b624d80ef03621d3c3048645098a180c2fa81ad0b6906c620d80ef0ada115c87c849503620eb427f441b81de106c38dc2eb2561106e22b80ef230e15942b6855d0bea191438d93af05c2106c338838f271643c238dc0ef0c12191426286030bea06b424d85b588ae03bc8c383170c1219143ab8d4f1a3207d449083750eb653940ba816f02e620446418cf129f2102c5b243c5892a4e5a077c45708b203bc1e285b504860bac171824f102e249c6ba8891106a409c11d892e8b6b0f1406985b501de090c171943514b6304416d821f1592344439486ff113a2e622dac45708b203bc38d83c501a616d22c9c16309f90f162c98645078a34ec17180ee878b164c077864508ae0bbc171841b0fb21a4c1fa886108460f122c9c59301de1d3e22b84590e3b0bbc1718817009e0134631471b85de0b8c1278817049a0df4027804d09ad0dde1bb8bd48af3187c55344718b1e14b442e83d501560da212fc58f07aa02ac93c85d481df03bc12f841ba89e248212fc0ef0cf61164322845708e216b489194510b1e2ad420d85d50a6e19841ea885d263a008412f447181de034ca1b84710af22efa238c0ef286e034c243848317e50b262c081a4847f122c51140ef88b2115c11f82c90bae52f4284866d01de1d3c17982c708e21c6c38e8aa71366518c5dd471b88ae1164077871a8e9f0eb444540efa97a175c2c785d50ad20e3c3258315033a02ac01480ee8593034c164874f177e122c5b3474f81a616de2438489168d0b26164859301a62efc2418bf323e64a122c9c2c901a6121c1bbc9b70b1213ac51f42c981a616da11fc2c907b6164c24b864508ae0f7403d823f0e361c7455389b316822e045dd821b0b4a0dda38ec71d0916267a38ec48b151a2d8c12b81b90e1642a46888a1a8e37121c38d848913311c6e2c484eb09122852020c7d100823f6235fc5a50b16086c948913f228e178c8cd459385920f6c24b864508ae0f7403d823f08e301c4245848716d108fe00d86270f0611c411f42c988b2191422b85930b1e125c1ea82c907e20dac84f815b02de057c1cb86bf062a008c1c388e90e360b1c845471b80e2193c52f8acd13b6302ca6c82570dfb06e4854870a8d7f006c44d939124e9192e296937710b90b26164928310c61d3a164c64b05921afc338862700e2121ca1c46bf8a5a2174038848312550b2615a8387109e0b24452464b8c961afc5e1848317e91afe35f8671070e24ac24189108d7f189c327c48700e1192e28485370a5a2174409894928c621f22c9cb3301a6164c1f8909f02b616dc84582c705e60ad416580b08b27034c2c946118c3e186c56745938b2616d22dbcc11090e2f522dacbf309062efa2c9c4870af312045da4543a5a224ea299c20908e10da61b4839489cf013471a436986d24fea1dac17d20a1034e1da87d901a5129e83a84a71fa90f1626b85690ab650f21dac3b508460f121fac64b0d290f1606983bf85de164a1dac0d305c60bbc2b34391a13a08cc11b8e6a86db0db41c88187031238c21c8ce4503163c121b6ce8b1e7e06147be42fb8e720c92144c5b124b103be06180ee83af00a4061419585be0bca069c5b101a606546cf8da7062e0c0c7108688832b034c18b83030b620d5c0eb819502e61d6c9b741b1862e0c0c930875b07b5065618b85b11aaa33e49e681fd184654740ca8487091236d4366841f1b31034e06981b106b63674144816f05f606c4069938d029602ca17dc28902de108c71942f9a362080a144c5b101a606c4894835b078a4e349fc807f02a2052c2a081770c9e0a248d88610851315c492e8d4a8407524c7ea41b18362080c0b9816f0fad080e0d8871b03621a440d880d3078a106c20f820302aa0bb40b8816908d22dd423e83530721080e0d880d3078a332c8d882028363034c07ec5b12251034e14480d30cda0bcc07e842302d24384295902281fb0a24069866d05e6199c0eb845908ae05cc0b88169033a16dc22b864508b203f4336866712420fc4a1a939308f24d8c1d686fd083e0be48bd86bf0b6a356207ec66724ba0e642b88693075a021429982fb1b624f5a069c1d701fa1c6c06940fd85121164322817102260bcc07e866b27260db2069c1d70512191422b8de101a60ad4176866b056e38b41b6867d07e250d49c98db1075a11c49a48c6502de057c0d8841f1cc21dac4df818109ce41121b6c66b05da075c322845712421f5c0b7836c81a7075c22c864508ae0bcc338817302d206742fb862701a650d423c909f26c6107ca138391a2f62de2069c8f91bc224842a1928306ea0e64042884927ae07ac01781c71c0a00d473083f51bde34bc02380d31ace228a144c1d70c8a115c32a82e105ca201c33388510cfa0fc4a279393083a21b4449816f02be0a241c882e503ae46fc30843919a261cb433e8509058e16c41b5925d07320e446a593750a0e27249eb8f511b9a4de43e181eb236209bc8e489371c56439c1df83b5066e15e438e8b969127427c9fb8caa90a3201c33382e503ae191422b889302de2142449c4570c8a075c17288070cce224c4a184231b6e10724a1c2e51c71224e0ba885186da2482403c2e503ae1c6c3eb91bf04051f5e665871b88461a42367c85105311abe7bf817d208d1a2627f89208be7166434440178152005a04bc337012d)) (q (ReplayFast.packedGroup 6 0x36466e4019a9f6017400c860b829e4fb200cccc50976128418b83030bfa131426385f50cde247ca918213238e0f64a9980192a5a315400792732a3231e467f8cd518ea31aa085c317098a22cc4778305122901762fe85f50ce612ec02e814f0bfa131426385f50cde247c10991c707b220dc00c804d189901762fe85f50ce605dc25d80e70c1217f430585f50cde247c1098019021601746264c559aa20c5a04bc317060633ac61780e319d2025c62a4cd599aa07b466c4d039a3e07b469c4c6b8caa0c5c01c81971a661b743af8c6b1a2e07b46984c79998a195418b8039224e34cc3b08cef18f231aa67dcd911a0607d46834ce199c235946774cc5a5d24bb263cc317060648da630c655062e35dc63c8cfb19890abe64792d7001e0c5c01c82af0d5a0cd46308ca102fe33a2157c721055e35b2670c143028233826c8cd031a7d31a66c88c689b8b489c6264cff83ea07bc67f492f93b21e9ca8b492d93b224b4286892e9b835434a3581a4993701bc036921e991f326c6708135191d326e099813f193536f62d68d549b4737f47f2822720290c269508d5482330e7418440998b5a163c08c80989b3b4124254904c9b37170ca6442779c9e09cc13b4aeb8b5a2baa6c7c58d0b1e493c87285d694bb0d0c52e474f827e1d3a60ac67d21951cae60a872a97a72f4c0c1817d1c89362e24d92850939026604c85768e9f04d40a18f12853f1d3c14f8e4d030a3c2a14fc17b02f2389a14cc29f053124ce4998f849ae7400472f8f3e9acf229c1bd8c489ab3051c0814d558bae49b42ea4d51866a0cfc6c74d4f8b1e50825eec5d70b5614fa49fd42f127d2bf61698bdc92872ccc57e89431f5d352e06980009a5f12649b6849a99170b7c0f1865305352fd60d591070391040e093812b0056040c95243c39ca20f0a5a6c1f703fe3fca13bc2771ffd279e5a68bf51bd526566458cdc872326544b6823b13cd08e61c890151ff208e473a4d198c8a4da421a467988a619e2689c0ef0cf133c619c833f20b5328e27d94fe960b1294a4f446f88de2c1260bca7715812d4e01a80371d752c165828c17026e3a9a133cb5309f6099a4b4c22703751126224896919452cce0a08b32999725dc4c283eb12e1328e7d7813b027e3b2252ec339067e41521e1c343078645ac52e445788b2115c04249e38a42278a64bc9d9159a525453c4c83841a070252ec3430899119e94c820d0b22119a4c8c15708c10e2e31d838a8a9344042a4899087cf18341f383230c761d548808a5c94fb2aa41f58a7c94ef2a941f58a7686930d24a314309866e0c225eecbd5129325244dd48878b1a221a196c02f06590b5e31b82d6964b18ec31f8b24974f184c30f8ab895d716342ea42d78b4e0b5c12a8aeb28c12c065808ba707d62f721a4c2c7069108ae2bf8245043208aa3ccc6130cb116ee0a4927c89e319dc9b882f287770fa41cdc2570c4a485a18fc3232359088e313866e83a312fc2bd86130a1e18bca0585bb0fa21f3c3c287930ef6501427885b9278e19640f7831f07760e6c0a186ad0f320bfc376821f04460fac0e8407584aa01d252ed41114b9311e1688c468c031804339429fa79e0a7a118c323046131fe514877d15e531961f492508f3b187c3ce45798c3a15e23d8c63f04b21ec2623d1a1211e236261fc575036515862b085690b9d2b3e3008670924f17dc2ff8670878f0f1c80a4899959e22647de46cf924e1b3a60bc46f160a3b2260ac1f103f63fe25facb4d018e39625a9c34f261224624a7c109129d111624483e397ea1112088c08107c5026e04d8110888b2cf42228b528e1f1c3c7b28fbb030e3c4a499c9331ed124364868fd497672ecc60a8fba876b0ed47ea4c1597663d940c48e54808b012c0228e92959f22645674c098c8e19cc2fc829a86ab0d5448c429d803a0084112829c980330040be8e8698033de40c18e42913322646518f008cc719a4331860e97eb110421e8b4897a73da472c81891f7d22660be81791e750f6e96183da8e1f22643874bb397663ddc0bd8e84976705f40c18e40974741440c08f5696f32a6c5598373158d2c766f48b1d1b8d2dd633b86730c4e4a5a495c509054224aa5b2d3690572044a2f9c61d0be52d8e30f82570d512ce676b903e966b102c77643e380f20f8a599c13702863c2a57ec13f02663cba567cf67030e3c52535c07d1e7127261658996933f187c30e8aae8423191c108496b85a629aa4a4c2451485250e09a8f128593162416442b185660ac4042492b8c321eee31687bb0cb524466d784a519f123de84686a10bc123a62fb85ff0cdd23361ea83cf010922e604094a4914b127423c4893a09a12947df487d982e3f442518fcc90a3039c29348499faa129483c464b8a6a192a238c53508e1204e2b085690ba9201e16e914d1b8a47f414a47d7862e0e041bd8c3e8f870c1c6e881011b791d3e77b8e3702fe3d72392c58904361aa2301ce31046a3c822dac35b06ae175a20dc35312d5097e18b8341066a36520d8c8f7125a0c1445c41ad98120c145b340ef836203bc20d93c10aca157422c8457035a0f1438e85d50c8a03bc2fa867108ae461c2b6860b21f2108c14d82df05e61c940b992f6835b06c432280ef0bea106c3388537098a116422b81ad119a4e5c17182e5084615742b285d50e5e461c490825f06fa) (ReplayFast.packedGroup 6 0x2e005801909fe003c0068317060624840b9875a801f0684006c00b062e0c0c26284c70996003c036805100a6326c006950f19ea24ec0e28ce4801b003c005806b00da01bc00684c5098e132c02e892d094a0704234800b1936014c0288317098a131c68b9211099e24ea03bc06b00d201b40378d4680bb002c0078c9b009e0134657817f18d900f617d869e801f00340058317060600f40078e2106ae4b8c00783170606539401e8e2106ae1d6c006800b08d2052c0b78810807b003400584c7098a00f4488892e807b00f40068317007213142ae84c719ea36ac61181b1067e100c0a08bbb11ea13fc5d78921090a4a0c02e82ff0d9a103c3d48d9480bb131426581eb036e347201ec00d00160c5c18184c5098e132429c800f06ea38841e795232a0a4334195891119c203644ec87a7177a2e046cc82f50d9a0c8c611886b19dd003e344800d801617f4304800d00ba003c25587571c35003e0058c9b00a6013c2509521001e0f4403b810b25e2122c00f801d0016131441d890b0a1a23f2007c00b1936014c028804f062e17f42b284e7243a003c01e951b08064844464400f84be003c18b80391b5632bc04f8d9480bb002c0068c9b0aca15742e7805c80ef014c027800b1936548408592f100a2131c46588c101e210fc908405d801a0c5c1818e21009e013402e807706f654c4675405d809a014c18b83031c42002c64d8da118da0deca9388a8801b017400684ab1b6901de00584c7098a01dc5b6910916e501760d685650aba173c18b83031c42002c27f805d279906b6006800b2a0606b2078c00b098a131c96d409786f60f2a02ec00b098a00f4358848b09062d62006c4b509760abc249800d264646a40b68c4c801b0abc27f84bb01e20f4402e8cc50bfa159434984b5092654cc62a84a10016157426384cb012e17440f787d925ca4a3c6b7800d241a4b4c5db84851691003618b8039001e3134893800d02de1b24612924318510abe25d84ff096a54cc2fe8609055e127c8748434855f12ec27f80f1096a54cc25085fd0c12127c207843500ba33142d88c550aca157404b85d103de4b9418b803919f236bc6dd830518462c146bf92e0812f331462a800b219a49cc696809681e30c5c078800b055d006664d805300a213147db801889cf54840058c9b00a6013c26284c7123625044a6910925e10c169698ce1062e00e41818cf91ada36eca868c23169a147206cc0d91a4607ec69342af807a4f320d6c00b0aca13142ae84c70baa14e201ec00b098a131c5e7803c812f0c5c01c8cf91a06308c699403d801613142638bc68017025c01e800b01de06b42588e1e835b025c077803d00a60134037800b062e0c0c710817312a612b43eb8c69115103c62018dae813f100c407403d8016025c0aa80ef007a12c41ab8460807b17f42fa809f007a19c204fc09701de002c18b8303098e1424710817102e613fc3eb8b3f0816321a04bc03d29f501764598316807b0bb40054019862e0c0c26284c72a1a150a005c3170606025c182805d0bfa17d48af801901de002c04b815106b61182005c019012e05442fe85f500ba116c273803d02da15bc2b6809f0016313204bc05d003217f42fa80971c46548c8af4097803203bc0d685fd0bea03c404b91630ce1025e00c805d007a05dc22e85fd0bea116c27384a1098e1324077932703de4b9418b80390cda548c25b809719664c4463092252a2a340c4ab40f18e36017201ec45b08ba17f42fa803d003a4f7a02ec05d055e006407780f106ae0544230430582ea1d6a157c01901e20d5c02e80ef1c3e11840a582af062e0c0c3ad816f29ca2042157c01901de01740d6ce1f0d1103c62ae856501e2174c18b83031c4201746cf85b7035a2efa078c05d003203bc2b2855d06b61754484846080bb17f42fa805d01e219c40ba921b0f2903c600c805d02da128426384c901de4c9c18b80390cda49cc67d8175123e43a464792d7299654440788cdd19d232e4617950119b20cd443240f1a5ae0c5c01c8d33066a32840bc8cc880bb006425084c7099203bc9938317060617f426285f500ba19c490d825f2a5a549469b8c8708162f1418b8039184604e4699405d8aca006402e84ab235e116c077866d01e214dc3db92ef032903c69398cfb0942131c2649327062e0c0c2b684c50aba132c6d3938b23c634b41ef93e529ca00c491380f1055e31cc4ae8995081627d2157cc2318c20c5c01c8d33032e0cd436d8c7d0d8a102c9d2405d803203bc2fe85650bea0174338921b055e4ebc90683051b8a05da182c16f0f290abe00c85650aba175418b83031c4201746cf82af09fe12dc077849e855f0c5c2628905118e0c144a0405d896e017418b85650aba175400c84a1098e132407793270caa00e433692731b4e4e2c8f18cfb09fe34b424f93af05ba1c14060872d055e255c4ae40ef88a603ba0d6c317098a06b2630c139027e31da48ac0ef08c11e5618b8303098a37020f7c7951a5903660f881ef1a7d00662fa85fd0ce600640a793ed062e0c0c2b6855d122a0e5c84080d8922b05d400c41b1894a36aa00cc915003224442ae8317060615b4262816f072e06c43444915922224525e2d2a92a1e2f1248fcc2319ba034461749158032159415a82e1275e50c463048b38806102c64040d98032248202ecc2319d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa840b88ed101ea4084a0a833f001a09bc902840f0896462448c82711ff106f60a3804f0502407c07580851ee609fc365872102e23b441419021037a04ac137800d801a49947ef820d204906f67b98283037909c6138834385ca40520dec40f2042051c0278281203e03ac042827f0d921b9c15081711da203d481188f3080e112c8c4820d12323f7c7fc800d04ca06f413784cd07260492141c281203e4c3c811427f82e23b4407a8281203e051c099810f1c7e483c1a8827f20410a060b88ed1028e04cc0b48f7301ea0bb4808813b02e637cc1bf88a30d721b1c087920f1c7e40841a9827f92a6079607784688353051c0928025202a06740c480bd1ce9060e1ac8918826706847d380d781ae064c49b91bf1aa5035e81186b1204212943589021068610ac80e90e91da200d40c18339009604cc06b8d328307033c0648df3244e39d206bc343084e10b406b8f730c96355c0c190110e5607fc4d49025260e139c263812124e9060e1a1842d084e10ac3258d570506465c351827f202a3fe40c181ed03e639d47ef90250bb60a0403e91b081af1ac41a1842b203a10b4325817d202a0a0c0d480d721d23b4206bc17b1cea408406b84a903c9035e810813301ae07968d4901e835340440f5872b03fe26a40d481e5051e409427c92ca81af035c01a92cc86870d0c80f91a90d6240841a1901f11e64c8c325812702923b44096828d1cea03240c19015051e1cac25288c691e70cfc19c9019203a232e17b9232918f00d40998d328687192c0938079068640540be81831ee646c473a43438d6240841a184a90c96049c0a49323025a04cc1478ff90e56012406b8e291da1192e080864a8d63408c98893050c973dcc012817b018639d2289c423204504ce09f8133027240447958ed101f24e82274c4a320f10fce254903685e3173425d420f88a619141f987010bee547c33b820f0d62175a107c45307e619dc10786450e0217dca8f82b9106e0bc21f9c3f309d2149429a85372946114c1c784970336220425d83870b8e170404f81ad0a4e144c68c832b005e322a289d0e90b9e05da1f9c5350a4a0fcc17e913089d3114c1c784e90a26121424588f28a2722c424188b6881318f4463438fa95a144c1c783d10b1e117420494df0156192a204c513071e14dc20480ab103510262048513071e14dc29a845d18e2114c1e8849f1196235c24188ce9197014c5f544098c8216b42048d3a9193013c65548178c820b8c69d4513871e14b4289440985c6144202fc05f1ec21024834438f902e068c1e885610b1e0e3c037802311924e0418a48c9804201b40e0481787a215842c7838f0976205c036802300424f5c0e0801a902f52241e884bb08ba116c40b46b384321aca178c67705e212ea1ddc63f0775231e2d181cf220522ce73582751c611816302847c915b114c436c493096921ae8d48caa8f4f0094096473182ba0d94398473f88a600022bcc1cf1ed913fe4ec83e78f4e0a1a148d0bd052108a62c49097274e08a21b1c4ff02590a1e5539395250e1f2483f828717860b4c4354287a72a4a1c3e490a90af20d8c12b89b3043628343548af902b60a1a1b1c257272a2ebc0ae85790d52086c4d9428785ba0d8ca288bbf0c9a0b745d4914b229a28e45538bbd170218ec191828702b6087c167873f1682427c84483e70e4d0a1e5c08a39016e0b748a68bbd154e51445df886d043e0b3c12b81912356045439488070f0a0ad414389d890db2e0451c8193043e0b3c85a90b7235521ae88d8b80883f189c3228521031e107c33746bf85a21afa236c5a1097e0d942c4821b1bfe11b494e48658c2618b4a1f483b951220ec5aa885785a621465e085590f92424241dc83b151251445a8877f142d20ee5708a890c3e511c4cd4831897e18ec63287b284fb087c31d81cf04f920467e88f85101f05ec74e43bd877a0edc59747d7800227423e1c25913dd1ebe3d784071d351ebe798817b080e3e0a3cace1902f63ae23aec45108aa205a3adc75d27950ed61da8f868eaf2f6c5c88bfb21fe294238dc2cf14210a5e2fc82968d8b412c82084091db11ac6170809e8d1316242c3899c8cf3122c50c46638c4e23fc8bb4661856a19da18fc31f2775196e31d82308bf707ec2fd82ac8c1f04048b7919721d918269be820285f30be4059400b80163052300c00b24dd17f60058d9a8beb002c5fa409980160262233c00b08cd16ee00585ba853b002c14e43db80160f6a2edc00b0cc50a2e005828a8ba7002c42845cf80161f0a148c00b0521149e00585268aef002c436428180160a022b7c00b10ad15b600593928acb002ca5c455d80164dca2a1c00b26d5147600592488a33002c9a144ff801649ea273c00b21b91076005841c899f002c33040bb801602ea265c00b21bd13260058576898f002c30744c58af6527221ac5890b0e268a1bcc7af21fa1eca17ac2f506490c5e096812b004a01e405e43058e9a4d4217fc25903210bee2c685d2855f117c63142ab84aa155a062c0c51d950a1e2cb947084bf14647e741ef859e29b20e2c56906e220c428141b78c5a196a0d8c1b118023d9c0c48e56836330047de41ad8bf21802085c00b0cd20a1a07fc2c717a503c633c8d1281b303fc5b2409f83460de2007c135001d017631b8b24803316242ed400f83e20aaa006c1f71159) (ReplayFast.packedGroup 6 0x134464401d80a2013c587806d1c7a06840218119161e01ac034801f003a0084011806d00de0df424884b50e7e253448d889f0d3243fc422404380de010c03483df009e068402684fd09ae1a3c029806680a301dc2d694512946010c1e88b0f075604c4028849129861c544fb91190e6e18ac14a85d1058e0d740ad85090316238c48b8809112e20f405b811b04360bfa0c5c18b227a20a411888208317220c118888880a32c3c0c58b0f090a230441d87f71152014440e85890d65062e49187ff11ae22dc344888d105e0864a3e413180ee16b402183d10cf601a400e8021004601bc2e582e32232461411284c880ef01a40368251008606840358077096a04c43cd93888263068419f407780de01a40d0806b009a013c036849106fa01dc17084d680ef01b4248806b00de01a40d0804307be0df433d82f30d1e0a74033d47902ed014e33d829d0085014641d811b10fd003e026800f00a2236c05b883480a3121c026800f119e02dc412404380860144029895910ae21ca029c051075a01440d0836111da013402781a11956056c4018361299e1f6c84691550ff501460218051161e014c03394a711c6208444181cf2015019e4738077161e014400f801d009a238c0078131030a019c441811b11a637742bc882080cf01340078b0f11c60144027806d00de38f416e88210a8223ac28780668263013c79f813105ba220a098cb0f11c601440278f21039e2082029c04300ee014c026800f075e0d8420683b9016e0b9c16e917507150466029804f092610c203bcb0f00a60134036806f00ee19542a082cf108a20f4287800f20de41dc1ce882080ef2c3c027806d059e212c1658e3d1031010e03b818b0086046469d864d11060b54410411991da0b6c410404380ee41240299045009a003c06680512002013c79f818b0b62010c010806d28f23b7401a8131084e04640f681c11fc9109e0299045066e013400780cd0b62109c3a584890791109e0278f3f0d8e122c921440d809a003c029804f0819062e03b8053009a013c00783b903161036a598f48877341241ce9044872716043cb407780ee0e941c982c707720ebc2d6804d001e01ac034802300da01bc17185d5001a163c6c78235103a351c4df43b98b5a221c46f85810c365144441882104b204721d7c04d001e014c0289005073a401a1c9c07707260e96476804d001e02dc427439380da01bc58782e31b790d86026805323b2003c0278e2b02fe0e747a4407780ee0d841c9804d016e003a1c9c2c70b4a00643f6438ba06a0e748184361858e23ac90087db0d4245a446f92a111c61fec2cf82c7003101de3408077071e0eb203bc393041e008c037831100a6255416383610fba1d543ef878500a20e942848077137e20ec46088a91162396c201838a874b0e942458901119e21c447743a5907623043d988a887271a041d64361a26e446c471434389160a1a19fc04d009e007c00e859281cf039c056432d890e37d217ac2570f850ba63ea935485471894a0c4295892211ec23c85690bfe4a6a141c5a715950a062cd835f075e0e9213fc27f05022b041418491294e08744ff8a8115a6087c16785a304b2073c54f80b70aae090455c86fb0eca3e82141cadb153e0b4c2d28019130909fe13f89d88503120c556427f890e2ab212fc25f080609c67e18e8f02fe3d020dec13f01aa23720d4c2d30e35051e6ce8fbe827b0b941b641339f7e36fc7be412784360b4c1b0411da27219fa052c1010819003e00780a51cf9035e173836c814b0bb472c800f1cfa013c71882e103023a2a007c051009e38c4459800f014a51e406b8e1c814b008403681330149003e0278e3100a63a5c035806f081e104474e8ea1023a003a052c1c11cc5003e007804f1c62014c74b84111d3a103c02888b31cd607c409a806b00de051c38f84650caa0ab2007c04f1c62014c74b84111d3a103c70d8127001e013c150805100461954323829b28f217e470e867104ca04f4731924b1d21003e093800f0149051e0298e971d320cdc028804f11661f9c7188ea108223a7473581f1026a0a342be91271cb212b444883b911050296028804f1166214a007c04f1c62014c74b84111d3a103c74c8e1b00a63a5c19b804f00a20a8414a8e311cd607c409a828d0caa003c38f87e5014a449a09ece99009e014415082951c62014c74b8e6b03e204d41468039027a003c38f9347014b15f405282e91cb104f602782a100a20a6c0998e3b1cc504ce13294791c39049e0298e97009e38c42088e9d00de01ac2078ea1023b12ac23040d78da20472006c0d71f4e003479581271ee6061c1a1412781ae3e9c09392c51ce9049e06b8fa7001a3cac0c5834281eb24542344083869e328c27d832c801b05a4140901f02e23b44006813d027640848088357024d00360b88ed11ee603d4140901f028e013c006901102a6409409383570105049e7b982e70502407c075804f056206a2041d021068e3b44041835106964064a0a901d021e1b0c36487390e6a0a8c26694dd024e103c225850d05e9049e95b8126801b05c47688f7301ea0a0480f82a104fe1b2c390800d06660d5c1ac835120425054812918924ca112c137840f24090036140901f01d6051c0278133010a00342898788801b06f480c8147009e0a0480f80eb010a3dcc13f86cb0e42)) (q (ReplayFast.packedGroup 6 0x9d4156830502da04d408a81f9088e361a182c0c70942361a0f2c305186a0cec192803306b203ac033820d1a0205940f28cbe86770534192ccdb062705e40b68cbe860b02140a682e319ee06046bc424b83e2130c25f83ee80a33614028808d188901460468051190a43a4125817102da0c1466d8cbf02f23252182ccb101a200cc26184c1008e04dc182808902f203dc679869d068e07f43554305996e05fc8d48c4e849705c41258351018e12ac0b693d1248e13f2125cca519da07560b681d484131214245842683ff04fc06784c3097a089c27381bb06ea1b8c36d8703032e092c25085b10a5107e665281d582f233320dec17119ed05060258339037901960ea826f024901466dc8c8500a205c40a8836104120d5c0768d7505d6311401980650282339c66f8ce319ae334c0b68313196e32340f2c08903c90506622805105d605046ae835701da05446ba8d2906c20824686803302da331c04481e521d232720f2c0490986130425f84df01ee500a0a0c16d19a20d5c06384ab02f2329c1898d9680cb3214622805102e205441b082eb00ca337c0b68cc102f243a464c406580ca33da063c15103ca2252032c33b009600cc0f584c1097e12f4067813f00ca1cf43c883250a36103c32a8e0e80a30bac0fc81ff00a230dc6208c3b0aae30f40a184cb0cae0d1c3a68761094a3584226405182e2014406384b51b0a232c6cb40c79b5a014433b80c70282276432b8d6a8283365c215857923da338a063c6771ad6195c42489d880a305c401980511b1a357c64f8ce7068e2ccc02380cf0add01460198141191a33b466f8051008e132c289878b018e1334629937d196d05060a08305194a011c0678141006605fc633817926fa14ea182c0cf0066164c17b84a5060a32642bec57d02f24df46604305860a103c99c45939aba327402385128afb05fc62e4579894a36b229dccc1199a144e1a3856e83ff07e46c18d9302e207fa266c0470066130c26084cc83ff33cc0b68ccf02f236cc4658cac83f30bac07681f91886360c6d48d6900660d440a1851303fe033c0b88cf28a2707dc0f88d1b22e634d20ffc3390096130c25f86ad007a1434376840f195a05143df8d7504de075469a41f985d603b426184c1097e0cec28983510a7607e461b8c4103fe132c3c587390dd60c94271840f184e05143df8d7504de075461941f982820cec02580ed0066033c6d6856f0af207cc0fc8d2522e634122bcc04b067615bc261803d0a1a103c64c81450f7e35d413793011a49050609f81411ac515be0ff87730995155e0b88c2c8a7714ec0b88cec8a770cec26084bf02e2337c265878b0e720c94271840f26463232289c33b098212fc6ae8d8109961e2c39c832509c6103c9918c9c8a1b011c208803c89f312946c344e7898612f411381bb0dca1ae429d406b841201aa272c56b0a4d0e261ab84b112a502360b9838919c605bc663817b18be02349224389a4a60e22271c4c1097e104419244cd811203dc34d403d898212fc19c803c835f0bdc27b9271267e13ec0d7939d09910c1632b8347060a132e25f84bd0cae07fc1a3851a895b126423e8569275e127223dc479124111c60958caa8897376c6e4817f1bd50b16167836502ba1e5c2f485dd0bc617ac16243e387a20e3c5ee851083b3095c38541b383b206ca17dc52d05f50f161f484bf0c761d4a1c9c5f126b1013e0278fb0855701042bd8a1528aa2a1a100c2d30031010650a839316920aac5a58041168a18bc2d18200855701045a28a15168e0aaca2894a315be2cf412c855716590e4e1558041168a12fc5a3844b1696074443c8b43142a109c1c98b2c855724840208b45168e0f1459e8a8710ae2d2ca288adf142a0aac59643c5968e0f8c1e28b4b089701045a2859f0c6a08061008a8687c70a1c1f1844b168e16b4a1684578902109a1f1c287168e2cf421b83e3064e2d2ca288adf02361cec7a98fd1025a04ac22f802500f23e1405e880e80832d1c020844b96960c9e42b8a86808301042d588ab115e528c1438327285a28545968b430daa109a020c44b169651444cc844b16961924543804116922b7c69d82c705c6432430a8b4288972cf45438b2d23061f6c3509099133101064aa93310f062d0c5438581115e4a1c0208998885b068c2eb84bb049e09340364229843608a2213c42717722a942168af728a22ed49aa87c92152112c94889b088970b3c51b4431a28e1f54943442d954a187ca2389b0884f215c552440d9782538a1f9c0e91aa90f7e07080ba8773093c14e43af89964e82007c00f0eb9054e0078152875b003c22b43a5801e2332158c00f05610e7600785ce8717003c2384387801e13920cdc00f0335027e007809e8347003c0d1437d801e222a1b0c00f10150cfe00790d685ff003c42f429d801e2172128c00f10b508c6007856e83db003c2ec41d1801e138a0c5c00f109904c600788408233003c42340e9801e20da042c00f104d01de007881e80df003c896406d801e206a035c00f01d101a600787b68063003c0184067801e0212029c00f070d01463a78b331f5d013e1f99032809b412c254904680873d4c78b84a91e9d008e95691608043166c0e8401f8b5a132200ecf21200a1044804400f801e068400f815b2276003c1d281a100a2007443c806d00d601bc034837d003f) (ReplayFast.packedGroup 6 0x448c24884890685025ea288093289219048918491002e16b402f8525281a409c2eb834b06520f7401788d48127005ca2881d10126248421388ad0c3a122c5718a1916b220ec3be84bd07d21ec43934093802e16c424184850081005e02f85ad0b1e175455a86410a6e0e941c7912321de0b1c0e88017092a116403282870906271c55e880517dd01962438456802f16b42c781d10c820e3c24b9123013251444a2849909920fdc00b8225005e070c032405f902e017a048c5f9159d023616a827c81130cf404b40878ac61392041c61904d101b612e802b02020a62032c93f1a9d018e17d830880bf093c02f82eb05de0b8c0b7824d00ca01b404180630296240a031c58f049a1c74031835327b632a2041c497015a024404985fd124e021a02fc0650106017c04482ef02ee04a4171824f2362318a044c06505de093c12682eb00da020c0a888950772018c493856102da05d497a808788fa2482032c2ef049e093402f82eb00da19dc2e6852d0a6a172414e85c301060b8c9b4849700ca056405d845f095a06c2032c2e302da05d41b4806480db01b4178867681070bac126824f075a19148bc820f00be125c177867726c2170c14e85cd0b9214d41718083017605bc659812f0c8a103c32a816d0352056443e8369050e2dd4043842b0112065c36e875f16722974226408999663eec7dc80e30785021e3cf8e0d0655020e171824d049e0eb433b85c90b86125c1778083017606c2041c2ef05c6093c02f824d075a19dc2e485cd0b86125c2a18677053a04bc322820f081e125c2d886551a5e4a145ba85271966135c21581a91766051c52e844d0ec21d7c39986dd032e3ee472883c880bf0b8c15a82ef0c8e4e44126824f010e0a742e685350a4a084485e8121028a052c01e808325e653fc01783150976127448682870d8a017c1698b9a810f0ad4323824d049e22d433b8393029603bc1d9895502050216169871680cb12b423d4063810a0d8433b405184ee35ca023d02d209a195c829403d8be20a5a01bc2d303dd00ce2988676802b05449d140138c8a03bc3394003811a32140288d85000643a41ac8015002600cc0b6833f02a632dc070818518a500ce01984c3097e12f461b8cdf01d605340c1806f1a4a07ac1068d05044e06ec37086eb099a074c6608235258a3172019c0331a7a337c0a680848067053c0a9808519b5004e00a801303260d642be816d029e0cfc04280e11295004e26184bd01aa00cc0fa8037044e004c0dd86e50d7200f40b68cc0807b0d640b6833f01c2021a01bc359186e05b419f8c2b01c205ec610403382da05e49ba8cba802b0d6464c816d067e054c64480e1191a05ec6254013898612f40fa82270dd222fa001cd850006004c00a8171191900560a28085002a05c466d4015898612f40fd8557008e4dd400a822703761af4051401582e2334a009c359027e004c61380f9028a021461a8033002a30cc1aa80e1184205b40bd8c2a80671bac36c830509f2310200ac1fb00c5004e09f8033019e004c00a8037028a02140328d2103e200f46a188cb1a99019609f84a51b0e1b6436d86eb0d6e01940b68cbd117e02d467e8375084101960fd814501f2018e26184bf00c900f602484c3097e0ce401e86ad081e1bb491d87be806f004c6499371192a07c460d8033027e130c25f84a51b0e050436c8c9f0dd60bdc27b81d324e208d41ef8c4a802b004c0678033027e0a8491a8015006e018c64a85cd010a12940cb86dd0ffa03dc64f4063a46a324400a84c3097a089c0dd86e50d724b9c0b68c88806f033c26184bd028a02141aa80e1006e05b4031822703761b9435c92e7010f021c627406398b205ec65f4037828a0d54070923518ae05ec01b401583ee075464881450109004e1ac8013018e0052009c013002b43a46524013895643a465340039b0a004c0de800302f205b465e40039b0a000c0de8015026a48d417181d5040e018c0bc84a502fe03240448d86819332fc9be8c5881131b6c371816d098612f40448cbe80c705e40b68ccd02a21cbc0bf8c4e806f05b465d4015a46a000c0de8037010a0d540ea80e1062603240678033022a0a841ac84c3097a089c0dd86e10dc6133436d8703048e06bc0c08063183e00520d7c135035e08dc1828c66835f05b46614063826a14340c08d70806f48d40de8003006e018c0ea81af05ee4cf20eac1f703f634020d7c0cf006604d42868d4303fe343a031c1511a9234540fd81fe806f054491a8003037a00dc0ea4015802a330a01bc5cd019e00cc09a82a1006e1ce426680630a1a365c07bc4fb04ce43b43e04063822a0a8403181f709c6307465d80151a1d00de06780330e3200dc0fb80c98302342201bc5cd026a143401b82ad04de09cc60f81af1ae100de32a82671b2d005617b84f7035e49c42ae88c30d9d000e00983591866081c0018c2d01d605340334003802630cc103800318820544397816d0029000e0098c33246a30c40fb8037026a03dc61a85cd05c630e41398003019219d461040f7983204d406a850d000630f413781ae8007130425f80f7187a0ce4286841100061b4a07bc2f709f64d9a009c1e5188a092c376835903f2004c023408992d232ea023c16d02e232da009c033008e130c260808901ee004a0fcc03304961bac0f88135008e034434f86d90e32))) (q (q (ReplayFast.packedGroup 6 0x188c10d82570e521c9c47886f50e1a421c8b890950fde09b41a081fb0a2d069612b821b034a4a42080c101166a41820d9c0bb1a65062e1b885750bf2029422a80e903ba4e745908123036600c20b8d2a7091e062c0b841afa3f64c8c0bb4105930246fc08241a5830e0b0a0d1d387097504b6095812d00fe00b401581e1011906561678323016e3a020c9c5ff2961062e306825b020e062a0c1cb2b288e27b2052c48f254e029495381a1091e1824a68405180a202c20c0cba31fa9029605292fb096903ae1ac80eb00cd05c6329856c829b096416583ed0aa6453c1f69472828b28bc53283650646234495f40238af6008a0a0c3a7136e0fac4c9413581d635ea099cfe11fde195c7f941298252121c57d4129962a04cc58d8129163e16b457d8135161a4a6c2ff94b109162b9a09ac48315f504ce504857b28aa29ea094c85714f5049e3578fca823f08340334113853a175a088c0ff026503e60bf8e6281ab396c116401b803619da051c5b10221027e2518407050d01de9cb821d26f1001620583410009007e33d801e80bb017c179404d809a3ef200dc1a309760f641eb80528007006c0348003071e0aac242842710f20b7c04f401b80060e3c1558485084e10b429b8535033612ec336806910f2017c0ca40038346047c25d805f01f2044c203840300060fec2028017041e035403b85250a120bcc163806900360e3c24580a3107601745778b7706f22cea02ec069002e20ec02e8127289a22f43ed85510d09049e574831f15b9047e21d8113802e083c0d180f901aa01dc292850900d2006c1c7848b0c3a20ec1f48113023e1d44577411f87d201a408f8ae910de2b7208fc3e90c3a1d42089c4bd097e2daa06ac0d5096903e60d1820f05720adc07c80e9266e12ea080c407295101ae79b8e7f02fe3ed200dc52d003601ac33b820b01f30ae4074842c80d701ac296845d08b612ac0f640f79b86375c0bf8de280d70e3c3c1801b0a5a03c418680f700d6035606a84b680d7006c258806b297903de25a86770416066a078d3e906220d4425940d5841e12ac1c480d517e2182206ac20f071203540bb84ab041e0e3c1c4924d09fa01a438240d5a1d212ac22e83d9041e0e2427e80bd004a044a00ac0150a324f4205ac3e90826101c2018ee523da3b7a04cd1bf1d41024e3208222811b141c999850280d30ad400b805f2722026406a82c7012602341c7806913ea122c4f84069871e083c163843b092e191c0789147016a52840e58253053610749e585d7005601a40e3821481e31f8c07182831546122c41d40e395622aba05ac21f282e5284a6c85ed0bce038c05a8a93086a451455040e3843e20ec1649145152d02d614187dd0f5a1d540c28414811b035416380930132017c2da843b016a005c15a8647159a27e40778ab3011a0a0c31b87dd0fb61d5484694a111b217b4129841505360614a6340d580be02642da82b505e603bc0d189528127026407780928193095c37e92908127032428480d50132017c2eb838901250356064850900be0ad4493948f01324e4400b820f071e038c03b847701aa507c03840d581aa0e7c078859f238219e421340d58bca18d431b89c11076049c5ec40c98132017c06480d501c714940ee80690bad032606480d5813202d49c8801701de038c06a8a5728c6259a06ac38f01aa03c488b87df0fb623c4846946510020692078ca3d0916287a071c0ef002e42248a387e301c60e3c07880d481c7038c141950a81c726f4a318bde81334e4402f8017056a19dc9b0850906fa0bcc1638099041e0e3c05180d501c603c6688839f0e5218d431b88f117ce134c4e040e381c6122c51d880512c9038e50e880512c50356038823f04ae4224245941b0e4d028e1c7820f002e12ec1d580a300e22a8c554832701c62a52051c0d501462aec5508a9301c70d7c32d40d589162a3a051d1170fbe1e14245883b0f662a1204cc2b500be19dc1be82f3058e005c29b850926d24d8405a93910c8e0a1c06a80e3159a2b1c051858f013212748b381210715038e0718c0b180e18d41cf40e3850e12f440289d513b618d4164839b07fe134206aca5712ce033e40289f8817733c4830833520d502d605a9391059213ac05d40c980be0ad429285ab26c2175c55a80ef0cb902d605a88570175031e25e861f04ae0fa435a81d881774e4400b864e816b4e4400b8a01081a27ea051c48b1519026615a80930cee14d49b4809901e21e7c091832b05fa00a423b80c302c6028a04cc2b5012619dc29a93692722072404c8079016a02ec063878f0145031e15a8c0903c6009c06184fc817747ec18381e3181102d69d6831d01860c6423c91fb1092097c1434099856a19dc29a9369035a017c1799391053a030404c80a390920a1c27e87af21d21e54765409982de05b40ac8e0d051e047c18a83871242062c61f84768127017c00b85b501de023404980790182025e24e8202812703bc02f85b508c102360a58460802f005c1be85ad00be2ad400b90ef05ce017c2eb88fb0ced005ea288641224607442d8801701261244a248099107602345018a1d1436186c25e94cd0081023600b80932892026441d80970c8243bc16381d1011a514404c86412246024c248801715ca16c42438040811b087c3be808d02361c9c5b585df0b024eca04cc0930c82) (ReplayFast.packedGroup 6 0x3f9a024c0492015015602a8057202640a48258dfb1fc6413c4e582270cae17ea027c05b084a12e411a804f21d2037c5a78f9304ca12a47f640df85a621ea028c6310c7e2bb2018c051041a00c41718243240e037c08189db090e26ea081c25705de065439240df930e1c5c500821b11ee1bec44e8aa080a30bbc17182eb00ba0834018824312a2037c081919d00a20b3c7df8fe51826087c16781170fa21f242ce86ff215244ac16041038c8e190c313891d0422004c081420d85c60bbc169908b032b056c3ec811080a328044b7805114c5048e25e91710dee17ba08bd16926aa2b42028c61b00a103b6077867680a306e4114403185c6045c09187d90fea0bbc01880510caa0b8c11f80ed09fd048e17182ef01bf254406f405185c6014408bd36d28a2093c177820d236602f43d38e0a80a30b8c8a68243032a01441d381171a9603b43fa839081db19ec17182ef0ad615a43ec811102de21f4076874107b50146171914d05d60bbc09180ef1a96097440390bb00a10976320914d02961e24081423f98c64c44088419585c6453417589d90fb208fc0778d4b069a2f8c52d8c0d032a2e6211fd14d0247221433186768063048c01882e305de06048fd83b4824701e417182ef076a46c42b3403185de0b8c1da803105c60bbc09194b50acd048e17182ef030100c617182ef030208fc27f825d0ca6048409182e321f20bbc1b8836f0062212425390a706c109761f882e305de097423f8371225e06c212ec23f09fe0bbc97d8848847f0fc417582e305de017432280ef002610bc33b834f10c20c7411f415582e6096c07781a101a60bbc0aa84ff08d216d420d85b684b706840aa846102d2068421b835b04960bb40b98927114a2dba125c2e503420bb421b895322820d6c49381690959059e0b3922706d9091e5eb861d13da162410d90970f9242a413f929116c60684163815b1c1604448748e488337066c25a407f8c820b7415a807f05e5077e24a94a71f420874307419383264a6a0e2c575005600bc94084dd0389047e2b485750ca610e4219845105fa077c7a240338cee244c019811e847f17dc25982ef05c624849d6912f0acd01de03b8676846f26ac4f28875138508d649a82d1106508b64fc8acd10c625f2103d4b70179070601381c0838712f40e1418f93c647b40c741f3a8b61e3c8df92030e1d05162298222819b0514066896c81bf037c6a2811081bf25448d980df29fa382a0d1c2e3001905160a2857f02c7515413f4145822e1bbc5364117822e01b44ec80cd090e290208bc2e305ba00341228a0f022e511a09bc9c5026e2fb4100813717da16945c54137949203341d39451161227145d39446819b1dfc13f40a9a0de251c83d406d8fd601b42d6942b048e1e3c8df92031c1501b6066806d229a1fac09b82370eae2f6c5288bfb01620c8c05b942b2642051490184af015105160a2834d0345051674b8fc90f1e46fc7294137819a01b411b8b90819b01b40668483170503363f5914d00da0d940b18a65107e291c421815d0b421fcc31d83ed028a0c8c276914f068a07cc3b487670eda1a943a18755228e1f4c1d4841308320e8c05780cd026e04543848c6305de00320b1c0b7059e057474591bf1ef902a62ad8a51172202a416780b723da1ea47418e7f06f62d72054cbdb14a22e440ca8bfa80ff0ad4330946d035a4ad401e82071ab101b63f58001229a19ec0ee8237047e1934a1581a109760444631806d13d247ec040807f28ba37441838163290602a43da803d045a098c11a85330a824d2211fc7eb0002077411f42478fd608fe0d0820c846f124434a86970bfe215211ac1a105e6077463189e9022108b614881af13d2189ca604223834221b2107c60901650836157811082e30444902836c811305c4052400980121d2c044420ba9ee0d0c5b441ff8b5a456a0fcc35b02ae019a0fbc101050d054e33981530cdd07d62d1863d278507c659c8403080e3b520c3c78f237e22620c1c1ed04ae0fa431281830c620fac0fa81f1030e07bc21882bc83eb152c2aa879c83e31aa416185471af9061e0c183eb03da07bc94387cf0eaa061c5944183890e13fc0f6825707d218940c181f1092208740fa863f03ee4a1c3ce91430f9107de2bd90af10b20e9a0fac3e9081e2c8c25f863b0f3a161c2bd8aed07fa0e9a0f8c1f109062c420f8c6250906511c4e7418383da095c1f4862503062cac31b82d32125060e0f686250636060a0f7c58903a907b60f8827f03da121c1f341ed84fe07c41f58a7103de07b40fc81f514ea07dc2418c17298612443248a7d069a447a0fbc27f03de07b40f881f507d629d421f81f683f307c413f81f507d629d421f81ef03da29fc000848714f207de24190790922305a0fac1f1065a07c40528483182d07c613f8a730c26511c66541ef84fe07bca4a8a7283df09fca4a81ef0906305c052848714f107be340827f03da525453a827f292a29c48c187db0d42482466541ed95060fac55741e58c9a530a0f0d0f309e507768d49203097507669be92c5097507560ec898f03aa264c00181e103ba265c4c5848b09062624a5f898c83c307644c780a5131a120c4c541dd90ae25c20ecc487131507564b0877f12e1074e274907483a30fa414341c387d218843d841bb8376518a0decc63237e382a0ddc1b90b0a)) (q (ReplayFast.packedGroup 6 0x72c5e685af025a02340eb860280b3017c016404180b200b4020805f80222f5423182d90fb623dc4db4041802209bc0528287091250dc020402d805a017c02c405b90ae0b4c494805a80bf02c40088aab10ae2f5416e9434805b00b402cc011084d00b600880b1005a01641bb405b8032260a02cc491294d00b6a2b8011155600b442b8bd4805b004401682dd23fe10dc5c181f3147d015e0ef80ef07190046243805700b2004431b805700b20b4c42886870fb623dc4c140118022015c02c82d3138653a455b405780be120c02b801100b629441288491005e08741988a65223e28ba02dc48300ae016c0ad8295139a017c03682c700222afc94882dd0e4e02c41f581c30eae0e9c2218bf680b7087c02f8057090601b40378b91016e073402d406f80ae094401380c309220874008802f066201b41639445046d017e02b848300da0b1c0088bdb052a12440ad821d148e2fa45c485a3043e02dc02f87290dfe09040e7805a80bf45544e1405b85ba02c202ccad912d6095ca3b89ea8023120c02c80570022300c951848b16f5004602d82d30021016e02b8abf2546122c548401180ae095c245805b25464a9c59b8a2102b602dc008405ba9d2273202cc057028a0e9c02c83eb016101660308056805b0b74016405780b22c5c02b82c704b251dc4eb405989062fcc2458b6700ae0b1c02c943718222144564405994b62e6405b82dd28fe127404c405789062fcc2458b6713ae48243e4907f2152015c608805917c6535c9424059a3062e6202bc01d09fd01560dc80c68023087c16d8417032218b43e3400f8062015400882ef07a2003c25d4055808e00442c7824f05c60bbc01883d129a212ec50393d9017a1c740a5849f284205bc26b404785c6015a01ec62d0c6e04da008c01105c6093c17780c102210046018816d0022003c5f891b3077d0046171803100da0bac12682ef096a12ec2e680e907ae056401e867d093e0c1c6e88121214a0c440d48d5b008e31ec0f880111a1500f601882ef096a0bac12684bb01d205641eb85c50b961734171806d048615741ce848f0016117c10b81ab044a433c017803d06224d3402a8047059e0b4c4b78a631486288c2c1871680ab017c171827f006e07c47f287791791013e07c8f1a809700e406a401d80da4534877804b003a0154000824b148e2fa402682b5160e013ca624055a29a015c02c868b003a012c0368049037a480c11c8a45090e28d2016c02d00ae0162027c78903cd00b6025802c809b00c4179401d80960074016c24b228201b485580c1047d0076027804d009619048a6867b005a015c00680590d1608e490182f30cd200742dd823300a90166025914d00fd007633482b50b761a2c00e402d8cee4534016804d0cc20ae415b868b00ae003411c805900ce037407081470466402480384a91f39016603e80c080af01b4018404f809a012c877914d25f20cc4197925f005e19dc9e788ff047100b6025914d00da00b40268057009601b48a690ef009e30340008b97009a02dc167904d1d1610443c78f3e809f012c8a6806d009e00b692f802c809f01b48a690ef0c821a4c2ca804f00b2016c33d828707d21874241848b00de0c8c4bf883120de101c12986691dca0364263406f80961904349856900da2e3c598806f11d202a44f4847c80df190434991410cf619a408581bd02a6059c92e405b8c7612fc320867b035a19dc9b4889b050e4de443b83e900b60c8c5cc8a9b0af61e7202dc3e90f72100c203905b1dca48fc0374059809e012c877806d087600045cc81d112fd013e02586410d2615a4877914d00da19ec284804f064600b402c843b0002016c0489031124e226c14390ab0c22120c24583c521e22b245f98b6704c2497423e816b1dc9016e00085690ab60a1c24590ab13222d9c878935280b314244748677012641ac1438483080e3b94305847d06022fca016c331069a1f040168677274207da02bc2cf2089013e2848b990002142c0498b94809b012c02680010c8201b402786930ab615a48a68a591452015c3d987810eea0c8c3c3874500e6286c2ca857b22021e942dc83ab00b2295c31386730eb218ec33d8287075e02d202cc61b27aa4a2202bc5090a16024c52b404f80960134000914d009e016402b85090a16024c2438a3a80b3121c51e4057876e196c2a487b2809f01348a68a2d009e27ca02ad1b92089013e31d84bf0af61e741f48a24809b43bc517914d14ca01b452d8a3f087a18741e2825713f9012e025804d05da06f2026c06d0062012c179920302d20db2025c06d006250d4320869321de012c0b9819d0e822482025c2f3056a465c8d3802501860442024d2af29e1001e024805b11ca0a3c0618027018201ec0f192690f1e46a490180070876012c026804f0852410c25c8234809f012402d88e5051e030c01380c100f6078c93491a9240646fc093829304de1e3c02b800708761f64913842f194607040278054809b012402d88e5051e030c01380c100f6078c93491a9240646fc093878f00ae001c21d804b095201347e381c1009d015e024805b050a2392003c04900b6037c1378285020643a400384250f1d001e0258ee1205e012c024800700b2043413280568207016c874804900b6037c142903704de001c02c8eeb021a09948b98fec81bf23940244057a2e6) (ReplayFast.packedGroup 6 0x50cc32b91c880df0014043802b091e2eb40379337087614240d0800f05e6000c55782c717ae156431887bd0f31021e015848f00de0d6c255843b0a120684002800308ca385c0a8814b010e0c6404d924d27d5026e56b840b13423f140bf8e90810f05040608ad7195638ac200816f08960dfc59d883b12fe2dda037c509034212ec1d5810b010e01ba044c48b16fa10fc41d4087800600ac247800509162df441d8a9304ae10fc6d6921480df1424015848f09220aac5c28bad06be196c5e8816b00e100ae0d0802b01124ee48988131096e12d422984550c5201bc0c581bf03ad01be01584b508aa44c409880a50ca6022422992a30c520fc408f81c5096e0d5c89a83ab06ba4a9c0ad944f041a1ddc2b3800d058e15ec066826909b22284122854d14cd018600084b4805700ac0988027017a038425b402b840604c401593cb0969017e45d8176808b0144022806f084e060c5804045819a184c028805f008a01b42418b7f0c62053416e8af080bf033402886130af61204162848309fe28d403682dd0c6205345024051819a00840ae805100da0b1c309857b23de0b740f640518042011624084fe8043008454c877f144d00860668427065a103c25088e10b5e0114527882d10560082022c57b28aa018453b4009a32a29b2002c1a1035601b406b80df0cf60014346805100be05dc913800f0322005c17081bd001207c405685270052009449280d507f20a12004c0df001e06f40c884a109560e8402280cb142631244a5872d053e509c0fd88a71ace0cf4205800880bf06ac9918051001e017c435807c80bf005c0c8800f0356037c02f81dd2352239406080c3042e011403d8029011a14fa02fc1ab264632ac028c16d01ae37440d5805109764ce402f8617060e12ec04881f1035601b406f800f032201fc22f81e901aa0b840e38159042a019a02fc0050cf6035c02884bb035a374402f809b049d014606b806d000a1a3406f867b095605bc04e8087137e0142043cdd12452051c2b24051813a1424002816f002e06ac06b8dd1264a12ac183806d058e037c130883b05c6021c06a819100a24e6c4068205018a03945ac8b5f0a022b8a062c2571261027600284ab003f003c03e40058356035c13b84b50e0a001400f80fb012a080a00fc277096a00140a881ab0e0a08740b380df09fa003c10b827504b9001600281ab04ee12d438284fd00da489c6284005835609dc25a8705032a01b406b867b1ba2003c0b782e1096e026c39691bf020a027400f824f018a2c7473c80f303f609440cf800504e1035e06b81a101ae1244007821d03ce07940d580df032612d410b87051c1e119412681512352031414a93b901e205bc138840b05560e0458e40d781be19ec1418121092a035c23a800f0322005c22f84ff02d205bc43e937d021a070c2338017001e50cc4dc84a51bf1043600b84ff088a50ca06bc0d7021a054c2ff909e821b04840c8849501ae003c06f80d9010e46a417283f71955035e0c8800f0242125414180df01ae04d406a804503fe01fc45c810d01d611c206bc00f01ae054c02685ff033a11f40f18d7b046904d600b862909fe064433d868d06c6111409a40d7824212540c892af030a035c6554185802e0644a4680c0826b51047a98f852406061474e408d8c920232090c16709fe0a0c090800f0bfe212423b836b046a04d40f142858c52131a141c0df285a005c21b427d9cce37e40ea42778c9a048213ac07b018107fe8d481fe821f12343b787710d8e1aec917810e84e738443038ec4814f279c053844a84db2c64a2389da84d3165c287802284cf378403e4263878e01f202bcb3b1542086c2c58b62802316c402b400f801e00420ffc1ff002107960f280108317062c00840038006004200fc01f0021017602e80108227044c008401b80360042034c0690021005e00b801084c352bc008405980b2004212fc3e3002109761f9801084a70e3c00842519b1e0042127c601002101160228010849b3554008406380c60042125c5b115f909062d88d40846f1584008423590260042119c5b114d508a61d28010842f16d400842118b6234aa106c5b127e107e62d883e483eb16c443b41f386fa00420f8c8810021079e43c801083c7523c00841df976200420ebc2ff002107369b2801083872ad400841bd8a2200420d6d4d3002106aea518010832b47e40084191a8a200420b5d0c9002103a6074801082cf4e5c00841539a7600420a3d24f002105069508010826f45e40084127a0060042090d1230021046e2d890c4822f147c008410d8a5e0042085c5cd0021040e2e3801081f3170400840df8b5a004206ec5ab002103662c7801081ab163400840c78a6a004205ac3d5002102c61e88010815316c429c409987b20042049c3cf002102461eb8010810f1754008407f8ba2004203ec5d7002101ce204882303e901be16e806d17c9017e23a809c80b715cc0434059801e5222022c00f15d5010610981f8800f001c022402d8cfa2482008c01100b60162008c02d0022010484c89b6805b00b40ae87c92152017c03682c705ba0afc058405f805a1204a2b405980222f52020c011155500b602083a70c2600b41379447028101060088a3f008200445d58011170601040168059003a046c10f82e3001a09641378641002216a405b90ff06ce)))) (q (q (q (ReplayFast.packedGroup 6 0xb7422f80f31ba20c1c99d91d71b12017c2508061097601bc999808d011207ac13e89430365017e0fb9433094a09f2029c64100260004339402185ca480c0b48053033204f497e805f0fea15a423e802080bf05a4029817100b71254010405382d20b94a5383f5240605c200fc1fb088e12944ad89dd102a20e43888dd4802b00545f8805304b6007c0c381b0803f0b1c00f401580b6096c0298015040602cc0c08db7012a0b8c0848107099e014c9be869080b7014c12d8e1705f210dc029814b27125342029c0150002127a00fc01500a6016c2f98426802b000400a849d002a007c12d867d00be02140478031009a42ac96084fd03f21074348408f802a42ac3ad808f04b60214059408f802a000424e4085802a42ac0b080bd002a096c5f88001012d013e225800d044e013c6fc405f886e005600a808f00be00ac25584a104b6000421d8085013e09fc17982df04de028428480a710ca0292053c27f0f7a1a8452640a1801a38b415480be811f017c01584ab04b6000442b80150af64d543e490a9011e142404f82f31c5a0b1ca7a919512dd027e17187d9047d023e00093550f9e1dec102857b0876033432c94550c62292a02fc05f10ae017c30f857b0002095c047896f059e0472047c05f04ae096c00f80010876023c16790890e521c9c37a86ff0fe2514c04f8b85171a190c1518ba0811f095c30f8a431466292c04783c514c6190c533405f84b6117400080a71542261c071836b1402514c37d908d0de25364115815b0142017a053c599014e08044bc40a78c6e442c46287db0c3a4234350897705a61782052cabb0c621e6204fcb9f28a6298a047c257069206e424585090e16006449390a9013e427a02dc25b00a61f5c000821b1586095c213857b28ee2d8c163815b011d014e12d800108d6153c0298437093e522c25b8fd50296524c9be91a480a7000400f805300b6120c557405b82ba267c12b832109061c9c0388bad0c86482c9f98bd080a7153c24189ba805b082400c401f802a055c016801f06ae000c230401f802a4cdc00f402d802a055c99b9389003d0056052802d002a26441a9835700b5005615b82b50cd619940ab82ed266e014c22d8119096e02ac2b88399002a05dc4a7851d0e4502960ab846506a64e24016805b85d6029a016c157005a11941a99389003226fc1768437266e016c171920d0ed6489c1bd8e2a80b700644df82ed096e493402d402d82ae0bb415b802d06ae1cbc23084ab09dd00b617582b7056a19ac33280ad00324cdc016805308b602943b5942727d200bc05d855f164d02ee1108db0814b4cdc1768e2d07020dec70280db1d3236942dd817f1cc100b699b8287132200b41a98577014902b62448018814f0e6499b82ed1c5a0b840b7826302fa23e2029c45b00a502964f08266811f04440478e0a813f056c190405582f63dd2010c01d008900660108019013a001403682dd0556011430e873f028a031441d83e905c22214313848315c6286429e8a8b133a2d6431f821f0245006600c8a930032187c12b809f001e02940348b7d0556120c5b0804b10762cec318843f078a2ddc0b58b7100aa268a052c09f0032000ca84409f80321dfc51140218042006410540218042027c240857b14360b14598409f802e13fc2408021813e0294010801703222d7c5718613014d0086545802115c6187c053d4471339008616e801d0041029604f8b5710762cbc24c80a5043a2d6c50c90ff03222b8a052d231077a41d204fc2ab01ae15ec24384ff003a0b1c50d919515190276248802a80330b4c04f809d10a201a42cc801912e5027e428827f24021f6c47b8972813b027418d8a850b4a0f844b9409d90ae29ba04dc0d907290266033849881230a24075408986b24d12037c68f0039019e033943700de022427f80d7000200741709368811301bc06b80010756019c044887c811f4c8c724408982e617fc92e8e2e80df019c0378169213d01be03380d700020eac84f816f24ba05b43fa83f7237e50cc04f8ad680cf035c2bd890728aa377a02dc23f0975012e247802a8053124c000800480370684015848f011e4c8c03784bb012207c403384a1003604440bb90d1241a016c991844902ee0444146867d001e068c073838515ea00a4044824f062209bc1478a6903be274c05d804b020220448dd8d33013600fa00dc02b091e023c991811500de019c00d84a102b6117c4f4816f0892279c007806905e6068c01e82c7051e1a1c39587e10dae06340cb86df0e0e311c124408f80de07c4033801b0056123c23588031956000c01e86870fb61a84047844b13ce000ca198cab094205b456b846f080e043c1c1805680df019c00d802b091e128421d84ab000608fc037803d058e32ac71586870fba1d540b78cab02b6279c225837f055620ec87a833707961d2435b9445014d019e00781dd034200ac913848f0006383c70b82172362521403340898c0a32aa037c14b08ca4d741ad823680af081433f401b80de00ac24780050342003c03e81e301220264255801b240e0274052815b03b202b404484350cfe015c3e787c9016e1d548548a4b14da25bc50081a51651015e02b89ac8113022474e40ad85562abc4dd8a430b165152052c17721d20ec204ec16f02ea11f42fb8221039a0404038409b889e1d8c93240879796) (ReplayFast.packedGroup 6 0x15ec0088163012d0046309940b0fa21f2437f87432152007c00c803900be021404c8011050100e62bd9455059e01948be806c803f184ca0587c920fe15ec003801f0072120c0239455004900e62bd807b28aa037a011c05328aa013a00fc04b002a02bc309940b0fa21e4c2bd81a103ba12ec1d583d3079a09a401185bf056200e4284824301b61944043801f26460a3c28281008073027ca2a8066803b4eac30c801c803f0bcc63182b10091001e07180e1003e022402682ed04820d44831803905de0034051809120fa07f40ce811b20da001c108907906660dd481d814302e6382406880cd0d9a3e1c0b291d2819b03449a7404d803e02240708fd5009a3e1c0bd91a91d410136051800526fa05bc101884901a606ba00fc01f01c20394073801701a6001417088930062003424380d6803f038c070867d0192057c0b080e501ce005c069847326fa0dac0518005009a05bc0d180a1003e03342c88397061e08c427084db0af603aa00fc0e301ca013405080e101924df40b789e70cfa039c00b80d302da11240d184730512001431481c9019a0a2ca198ad7003e4722075c2c7237a021c1858133094a10ac4ef822724c64e0c26c40e7800a03f442440e581ce038a070c0e301c20394073c169019103960708005011205540e940e1800a038425340e3815a0012070c017000a034c43e40df94a6449403c4009801e01a415c811300fa4d040ce887c8003000400440db8002252206bc001049503560008246819f00040d440c9800251fa062c0010e35030e0008434806f000401b40bf8002481a05ec0011b1502ee00089c880e3000403840b3800224e2057c0010fd102a6000920a814f000457f40a580022a0a050c00105bd027e0008a66813b000455d4099800228ca04bc00114d902560008ba4811f0004602408d8002127a044c001093502160008a0081070004585407b80022b0a03cc00114a901de0008bfe80eb0004589406f80022e4a036c0011541019e0008ad480cb00044c34061800227b202fc00112dd016e00089d080a70004531405180022fe2027c00115a1011e0008aae808b00044dd404380022e12014c0011759009e0008bd0804b000452140218002215c4d6400589fe0a1c0028069000208b40138021252251bc4b34021a28e0084012402780020b4ca1c40218fc6533a002c00128620f9c1438005004a00844478a7903aa06eca324021850e00143108020804b00040028acd0192276a010c001059a09b200bc0010939001600284ff00d215ec010861f002e19fc3e490a909d651944b34021800a13fc03480170b3208044be40178002001456684ff00d21dfc52f4005800a005a00ec255054a18cc3868713010609ac13d81a704f1005e00b89d90002184c13640178002325c00089d90c5a184c12b9431196900160028001003a2b344ed801728be4a448a382e8803b000400e80170b32008430f9431270900861f0897c803b075400080170dde2c6200bc001001e03540939431002e009400e8acd13b6297c6078b9b0b1208640e7863d045d00760078127003a00842c48639001e049c30f802717c229145c38219039e08ba013c00f024e539c5148b9703a20b5a012c00128622c640ea8af31606539c53c402196f227e200ec9d5134e259c1b989bc802f19140778136800b00040948c0b06362b12000c001000a007400b84fe803b000406b80648003011c0108001003a01b416e91bf01860774012802921ee02ca00ecd4b004e010c27f8641003a189c43440438086009c6a58047000201144ec801d05c201dc0604045804e0f9a021c02709fe009c0238001015e007403787f5058e0b84143804300c2120c24a89c68087352c00e82e10cee1424029862705760a1c16380850b3a091411e86a70f5616f424180670119009e6a58047000200849138045003a0b8416e91bf23520304061867711ca24cc03c8027004a320c0214045808e00040108045009e0144051937d01c2081c70540519a96008443e404f808e000401082dd237e0c5c8d480b30132316a022c0470002489c6a58021008a0b8416e91bf11ca46a406080c3126601ec03c80250382010e092827d02f2010a022d43500a1007e3e6801e80234a440c4832080030084000806d009a318c088856700b627a2000c2e10022000407680cd00be352c3e284950089000600882dd05c20b1c01080010cee0034066804f0a1e16cc04493ef039629343e490a90f9e1c4c16e82c7011e075403a878d12f1023e122821b05ea0af2044c4d9048a086c30993b31415013e5e5845f14d10046008804f00bf0274022404f802213fc0088045289e019c00880cd0a12013c4878022809f019c008800d00be352c06682dd004219ec2d78649043a148c0968cab1c5650cc0b78475246211043e685f5009e26ba02fc021015208cc2d786490a56019ca1680891c560d6454e401185c2014c333805f04460044295800c811b02145f790d91579017e02f816f0119017e02f808d85c2014c3138641004232ac044c2dd025607d42d7812c80bf0b8402986670c4e244c28482dd058e008422f805f013a019c044804f090e25dc9ff896481130aec1438061010a167412285bd0f461e8484686f922fa31fa042c0cf14ad018637981d512fa26f41dd896680bf0b8402986670c4e244c0b68dcd0042)) (q (ReplayFast.packedGroup 5 0x68400780350276099400a84d51bce145472386071f1d00560028001000e099409d81a1001e032c0cb86df0e6600547f5801d800a001ca6a40159ed605ec72e4013807a0e7a008c0010342385c25d400980360232001c00700060002002c4a10003001c002800f00220004004949500260bcc15080170a12005405640178c2606dc3dd87bd0a8a1f2a00ac00701b2003c03e807f012602d42ca82b103de41c2009c00500020024163920110a21f6c889908d11ee122400c897512be1cc44bd928d01910026004827f10ae00060048001065a0112000c0010026001424380468027001c30990970f9242a43e7870d04361624007801116c64a440ad82c705e60a843fc81b502fa03fc9138df88003002413f8009006e00042c480608023001c009800f000a0674060801102e60b940b4823922e612247f880bd0031004e002800900221624240816900ae1f245e080790912032400c4011833a03040088013016e0b3c1728e8a802700844ba401180be215c4af4009800e001400882b9056e002411480ac801b001c0064011800e0014008801303e6212406380f50296083c25340138cee03bc003800f0cee01f4034838901420172008c0110cee03bc00b4011800e07cc006c05d00d20282003c01f002201c400380150c4e003429088b4801b005400f8011004e001c15a862700220034235801f116a51b42848013087600a4054897f0085005600f80070c4e00440068481090a001400c859101b60094053823b004e1484380818e8023120c006c007001a03bc00a400d8af6007c003800d056a51b433093690c4e142403880110046122c27a80190606427c0b681008023007c03c805b00f64364028400d803e001c00e800d0342012c25d80c50142004415c82b7255e0464175801903c2122c06d401189e2001a006c01f000e00c40cc819d05de003406280a100220bb49ff81730066368c02f4031800a007c06280a11125007600f807900b6091400e80310019007600f807500f20b5402d82450432001c0d084b500f609540398077003a007c03a800700f6095402d807905aa107c213806f00a245f40dc86f90e15007e00f84870b32215c1008976803f001c00281a10072012c00a84bb07560b4c2cc820110ae533c3ef87dd0f261c4c2628509003e19dc15081d512f209648fb40398a9e1664100885712f5007e00382b50cc203b400a401d8342005404684b4802301941228084800f081400382d310ce533c003c011040a001c052944700c9001e00880b3000e0354102940b0f9e1f243aa90a9003e1dec05d81d507d6007200fca0d043606948e280750096020c59480a68023) (ReplayFast.packedGroup 4 0x2fc162808f00ee18bc32f87bd211a51ba009c007000200440028213034203a425d835b001e097c00c8013002a00040d085090692121402d4015890a0142009c0070002001410980e90006068425d800f06b6097c00c80110026005424289ce8027001c0008003000a084c0d080e909760d6c008800f04be006400982a10a120d2435f801714c100560038001000a084c0d080e909760d6c008800f04be006400985a51255004e00a8001000606842848013069218b45ce4015890a2692008c001000e000c0028213034203a425d804100960042009c001034214241cf83491455001600080070026001400d4013805a00160008007000a06840078375016206f406e925d27b602ac913816f02ea4dd487180cb0026005426a803b1bce14547268b531eba3eac1e0808b0c0e1d1c09786c106aa00fc05c4015802a04e470a817b1d6900560008005000e068400780cb032e1b7c3998015003a40c200ac0551ced004e00080070342003c05881bd24ba489c06e93db21c64dd40ba816f06ea0054009813f18de001400080070342003c06581970dbe1ccc4da83c080270004002800706ea02c400781bd24ba489c0d0816f02ea4f6c9ba80dd21c600540ca81ad000613546f3851516a63f6c13982a7127a02545188423002500560008007000a))) (q (q (ReplayFast.packedGroup 3 0x1c00081a1000a000c0ab81ad01020acc0a4814f005a000400381a1035a00648e8810301f2084c0cd867d0ba60b840bb91a902c2002c0088311005e0892008c0cf01ee0e0403540038002001c0078005042603a411a81a109760d6c02080110026045c0318595002e006400a8587000a0a8400185090c3e1eec00e848517f9007631a81da802b001c0008005042603a40078235034212ec0208017003200440618015090a01ba00bc0070156026a00ac011002a016c162805e802b001c00180110026045c05f8257002a01e404b809f0c5e11b200ac0070002142400180050542084c0d080e9097610ec0088013022e) (ReplayFast.packedGroup 2 0x160048001000a001c02c80b1035a08d400b80408017000c023800300da000c003800100120014241848b00f600640258059037a06b404e850901ba10ec1f4897f00cd00260d080008007001c000800300b2002c00380010012000400c804b0411002e00380010006016400c802b04110016003800e8007)) (q (ReplayFast.packedGroup 1 0x640018001001e0024005800704a601640d6820504fe142421d86828023003c2d2800a801f000c005897510c627ca002c0070002001400c801b0411) (ReplayFast.packedGroup 0 0x28009001a000c000800b002241c413f40018b0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26472 : (runProg 6 (evenMask 217) (s26472,get4 s26472 0) p26472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h46 h47 h62 h64 h78 h87 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s26472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4164 u86 86),(R (R Z7604 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R (R Z5207 u87 87) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z2143 46),Z5832,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2938 121),Z6867,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4326 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1372,(R Z5324 u90 90),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6150,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3211,Z7002,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z424 65),(R Z4572 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1706,Z5473,Z1706,Z1706⟩,⟨Z2660,Z6353,Z2660,Z2660⟩,⟨Z3543,(R Z7185 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5083 u86 86) u90 90),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u46 Z1942 46),(R (R Z5710 u103 103) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6609,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3786,(R (R Z7387 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4212 u87 87) u103 103),(R (R Z7681 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1039 53),(R Z5254 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2221,Z5953,Z2221,Z2221⟩,⟨(R u57 Z2954 57),Z6902,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z228,Z4358,Z228,Z228⟩,⟨Z1394,(R (R Z5372 u90 90) u103 103),Z1394,Z1394⟩,⟨Z2454,Z6206,Z2454,Z2454⟩,⟨Z3331,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z529,Z4628,Z529,Z529⟩,⟨Z1776,Z5499,Z1776,Z1776⟩,⟨Z2694,Z6401,Z2694,Z2694⟩,⟨Z3586,(R (R Z7226 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5132 u86 86),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1998 u47 47),(R Z5746 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),Z6666,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3826,Z7425,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4238 u87 87),(R Z7773 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,(R (R Z5274 u87 87) u106 106),Z1155,Z1155⟩,⟨Z2248,Z6009,Z2248,Z2248⟩,⟨(R u121 Z3026 121),Z6927,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4496,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5394 u90 90),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6249,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z564 4),Z4680,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1834 4),(R Z5665 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z6462,Z2717,Z2717⟩,⟨Z3683,(R Z7269 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5160 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2051,(R Z5771 u106 106),Z2051,Z2051⟩,⟨Z2891,Z6719,Z2891,Z2891⟩,⟨Z3861,Z7462,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4275 u90 90) u106 106),(R (R Z7811 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1291,(R Z5300 u87 87),Z1291,Z1291⟩,⟨(R Z2290 u106 106),Z6074,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3086,Z6957,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z367 68),(R Z4534 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5445,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2606,Z6306,Z2606,Z2606⟩,⟨Z3488,(R Z7155 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5058 u86 86) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u53 Z1879 53),Z5686,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6509,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,Z7299,Z3729,Z3729⟩⟩,⟨⟨(R Z964 u87 87),(R Z5180 u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2080 u103 103),Z5797,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3885,(R (R Z7521 u64 64) u128 128),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4172 u86 86),(R (R Z7626 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z5216 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2151,Z5839,Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4336,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1378,(R Z5354 u90 90),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6169,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7007,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4579 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1735,Z5478,Z1735,Z1735⟩,⟨Z2666,Z6365,Z2666,Z2666⟩,⟨Z3550,Z7190,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z719 15),(R Z5090 u86 86),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1963,(R Z5721 u103 103),Z1963,Z1963⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6628 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3792,(R (R Z7397 u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4220 u87 87),(R Z7702 u47 47),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R (R Z5261 u87 87) u103 103),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6908,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4472 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1415 u32 32),(R (R Z5377 u90 90) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,(R Z6222 u47 47),Z2472,Z2472⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩,⟨⟨Z543,Z4646,Z543,Z543⟩,⟨(R Z1813 u103 103),Z5505,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2700,Z6417,Z2700,Z2700⟩,⟨Z3594,(R Z7235 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5142 u86 86) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2003 u47 47),(R Z5754 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),Z6681,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3830,Z7436,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4243 u87 87),(R (R Z7786 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5282 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2264,(R (R Z6028 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z3036 121),Z6933,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4502,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u29 Z1564 29),(R Z5399 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6266,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7077,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z580 68),Z4692,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1848 68),(R Z5669 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6473,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,(R (R Z7277 u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5166 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2055,(R Z5776 u106 106),Z2055,Z2055⟩,⟨Z2898,(R (R Z6730 u64 64) u128 128),Z2898,Z2898⟩,⟨Z3873,(R (R Z7473 u64 64) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4290 u90 90),(R Z7824 u47 47),(R u68 Z160 68)⟩,⟨(R Z1310 u30 30),(R Z5307 u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2294 u106 106),(R Z6090 u47 47),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3093,Z6969,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z377 68),(R Z4542 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1640 96),Z5449,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2610,Z6322,Z2610,Z2610⟩,⟨Z3495,(R (R Z7162 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5067 u86 86) u87 87),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u117 Z1903 117),Z5692,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6525,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R (R Z7306 u64 64) u128 128),Z3738,Z3738⟩⟩,⟨⟨(R Z969 u87 87),(R Z5187 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2086 57),Z5807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),(R Z6790 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3963,Z7550,Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4186 u86 86),(R (R Z7642 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5221 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2198,Z5849,Z2198,Z2198⟩,⟨Z2946,Z6886,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z207 65),Z4344,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1386,(R Z5359 u90 90),Z1386,Z1386⟩,⟨Z2430,Z6177,Z2430,Z2430⟩,⟨(R Z3258 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4588 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1760 u106 106),Z5485,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2674,Z6374,Z2674,Z2674⟩,⟨Z3574,Z7196,Z3574,Z3574⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5096 u86 86),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1972 u110 110),(R Z5728 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2785 117),(R Z6642 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3799,Z7405,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4226 u87 87),(R (R Z7717 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1132,(R (R Z5265 u87 87) u103 103),Z1132,Z1132⟩,⟨Z2237,Z5973,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4476 u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1425 96),(R Z5382 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2498,(R (R Z6229 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3355,Z7053,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z548 4),Z4658,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1817 u103 103),(R Z5656 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2706,Z6430,Z2706,Z2706⟩,⟨Z3633,(R Z7245 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5149 u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2034,(R Z5762 u106 106),Z2034,Z2034⟩,⟨Z2859,(R (R Z6688 u64 64) u128 128),Z2859,Z2859⟩,⟨Z3837,(R Z7441 u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4254 u90 90),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5288 u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2273,Z6038,Z2273,Z2273⟩,⟨(R u121 Z3040 121),Z6938,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4518 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u29 Z1568 29),(R Z5407 u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2581,(R (R Z6289 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3424,(R (R Z7117 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z587 68),Z4700,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1857 68),Z5676,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R Z6484 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,(R Z7284 u47 47),Z3710,Z3710⟩⟩,⟨⟨Z938,(R Z5171 u86 86),Z938,Z938⟩,⟨Z2070,(R Z5782 u106 106),Z2070,Z2070⟩,⟨(R Z2907 u128 128),Z6742,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3877,(R (R Z7482 u64 64) u128 128),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4298 u90 90),(R Z7834 u47 47),(R u68 Z164 68)⟩,⟨Z1346,(R (R Z5316 u90 90) u103 103),Z1346,Z1346⟩,⟨Z2332,(R (R Z6100 u64 64) u128 128),Z2332,Z2332⟩,⟨(R Z3100 u128 128),(R Z6979 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z387,(R Z4558 u106 106),Z387,Z387⟩,⟨(R u96 Z1649 96),(R (R Z5454 u103 103) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R Z6338 u47 47),Z2634,Z2634⟩,⟨Z3528,(R (R Z7172 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z5073 u86 86) u90 90),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u117 Z1917 117),Z5697,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z6573,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3746,(R Z7340 u47 47),Z3746,Z3746⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5196 u87 87) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),Z6823,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4130 u86 86),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z4130 u86 86),(R Z4130 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4196 u87 87),(R (R Z7666 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z5250 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2215 u47 47),Z5874,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2950 57),(R Z6898 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4353,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1390,(R (R Z5365 u90 90) u103 103),Z1390,Z1390⟩,⟨(R (R Z2449 u79 79) u103 103),Z6189,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3263,(R (R Z7026 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z506 15),Z4606,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1764 u106 106),Z5493,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2689,(R Z6390 u47 47),Z2689,Z2689⟩,⟨Z3581,(R Z7212 u47 47),Z3581,Z3581⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5128 u86 86) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1976 u110 110),(R Z5734 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3806,Z7415,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4232 u87 87),(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,(R (R Z5270 u87 87) u106 106),Z1146,Z1146⟩,⟨Z2241,Z5993,Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z6923,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z304,Z4488,Z304,Z304⟩,⟨(R u96 Z1439 96),(R Z5387 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2505 u128 128),Z6234,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3375,(R Z7065 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z557 4),Z4674,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1827 4),(R Z5660 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2713,(R (R Z6446 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3642,Z7260,Z3642,Z3642⟩⟩,⟨⟨Z882,(R (R Z5154 u86 86) u106 106),Z882,Z882⟩,⟨Z2039,(R Z5767 u106 106),Z2039,Z2039⟩,⟨(R Z2880 u64 64),(R (R Z6709 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3854,Z7455,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4267 u90 90),Z7801,(R u4 Z146 4)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5293 u87 87),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2278,Z6053,Z2278,Z2278⟩,⟨(R Z3073 u64 64),(R (R Z6945 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4526 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u15 Z1572 15),(R Z5414 u90 90),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2599,Z6298,Z2599,Z2599⟩,⟨Z3469,(R Z7142 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z595,Z4720,Z595,Z595⟩,⟨(R u68 Z1863 68),Z5681,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6498,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3722,(R (R Z7292 u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨Z945,(R Z5175 u86 86),Z945,Z945⟩,⟨Z2076,Z5791,Z2076,Z2076⟩,⟨(R Z2911 u128 128),(R Z6761 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z3881,Z7494,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4310 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1363,(R Z5320 u90 90),Z1363,Z1363⟩,⟨(R Z2344 u110 110),Z6134,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3104 u128 128),(R Z6989 u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z5466 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R (R Z6346 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3536,Z7179,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5079 u86 86) u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u46 Z1933 46),Z5702,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2754 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z7367 u47 47),Z3776,Z3776⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5201 u87 87) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2131 u106 106),Z5827,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),Z6850,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4146 u86 86) u103 103),(R (R Z7577 u64 64) u128 128),(R (R Z4146 u86 86) u103 103),(R (R Z4146 u86 86) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4166 u86 86),(R (R Z7611 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R Z5210 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z2147 46),Z5834,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2939 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4328 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1373,(R Z5326 u90 90),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6158 u47 47),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7003,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4574 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,Z5474,Z1712,Z1712⟩,⟨Z2661,Z6354,Z2661,Z2661⟩,⟨Z3546,Z7186,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5084 u86 86) u90 90),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u46 Z1944 46),(R (R Z5713 u103 103) u106 106),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u53 Z2759 53),Z6621,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R Z7389 u47 47),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4214 u87 87) u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z5257 u87 87),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z6904,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4366,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1396,(R (R Z5373 u90 90) u106 106),Z1396,Z1396⟩,⟨(R u46 Z2465 46),Z6210,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3335,(R (R Z7036 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z535,Z4632,Z535,Z535⟩,⟨Z1782,Z5500,Z1782,Z1782⟩,⟨Z2696,Z6402,Z2696,Z2696⟩,⟨Z3589,Z7227,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z803 96),(R Z5137 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2000,(R Z5747 u103 103),Z2000,Z2000⟩,⟨(R u53 Z2819 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3827,Z7428,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R Z4239 u87 87),(R Z7779 u47 47),Z88⟩,⟨Z1182,(R (R Z5276 u87 87) u106 106),Z1182,Z1182⟩,⟨Z2249,Z6021,Z2249,Z2249⟩,⟨(R u121 Z3027 121),(R Z6929 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4498,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5396 u90 90),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6257,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z566 4),Z4682,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1836 4),(R Z5666 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,Z6465,Z2718,Z2718⟩,⟨Z3684,(R (R Z7271 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R Z913 u86 86),(R Z5161 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2052,(R Z5773 u106 106),Z2052,Z2052⟩,⟨Z2892,Z6722,Z2892,Z2892⟩,⟨Z3862,(R Z7465 u47 47),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4278 u90 90),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1296,(R Z5302 u87 87),Z1296,Z1296⟩,⟨(R Z2291 u106 106),Z6077,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3087,(R (R Z6958 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z371 68),(R Z4536 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5446,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2607,Z6317,Z2607,Z2607⟩,⟨Z3489,Z7156,Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5061 u86 86) u87 87),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u53 Z1883 53),Z5687,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2741 117),Z6513,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3730,Z7301,Z3730,Z3730⟩⟩,⟨⟨(R Z966 u87 87),(R Z5182 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2081 u103 103),Z5798,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2920 57),Z6784,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3886,(R Z7536 u47 47),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4174 u86 86),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z5217 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z2154 46),Z5842,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2943 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4338,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1379,(R Z5355 u90 90),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6170,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7008 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z436,(R Z4580 u106 106),Z436,Z436⟩,⟨Z1736,Z5480,Z1736,Z1736⟩,⟨Z2667,Z6368,Z2667,Z2667⟩,⟨Z3563,Z7191,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5092 u86 86) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1966,(R Z5722 u103 103),Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z6630,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3793,Z7399,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4221 u87 87),Z7703,(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R (R Z5262 u87 87) u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2233,Z5965,Z2233,Z2233⟩,⟨Z2999,Z6909,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z269 78),(R Z4473 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1418,(R (R Z5378 u90 90) u106 106),Z1418,Z1418⟩,⟨Z2485,(R Z6224 u47 47),Z2485,Z2485⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩,⟨⟨(R Z544 u79 79),Z4648,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1814 u103 103),Z5507,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2701,Z6418,Z2701,Z2701⟩,⟨Z3596,(R (R Z7237 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5144 u86 86) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2030,(R Z5757 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6682,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3832,Z7437,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4244 u87 87),(R Z7788 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1208 u32 32),(R Z5284 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2266,Z6033,Z2266,Z2266⟩,⟨(R u121 Z3037 121),Z6934,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4504,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5400 u90 90),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6270,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R Z7079 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z581 68),Z4694,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1851 68),(R Z5671 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6474,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R Z7280 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z917,(R Z5167 u86 86),Z917,Z917⟩,⟨Z2056,(R Z5778 u106 106),Z2056,Z2056⟩,⟨Z2901,Z6733,Z2901,Z2901⟩,⟨Z3874,(R Z7476 u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4291 u90 90),(R (R Z7826 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1311 u30 30),(R Z5309 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2295,(R Z6092 u47 47),Z2295,Z2295⟩,⟨Z3094,(R (R Z6970 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z378 68),(R Z4544 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5450,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2611,Z6326,Z2611,Z2611⟩,⟨Z3498,(R Z7164 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5068 u86 86) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 Z1905 117),Z5693,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,Z7313,Z3739,Z3739⟩⟩,⟨⟨Z970,(R Z5189 u86 86),Z970,Z970⟩,⟨(R u57 Z2089 57),Z5811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4122 u86 86) u87 87),(R (R Z7556 u64 64) u128 128),(R (R Z4122 u86 86) u87 87),(R (R Z4122 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4188 u86 86),(R Z7657 u47 47),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z5247 u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2210 u47 47),Z5859,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6889,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z208 65),Z4346,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1387,(R Z5362 u90 90),Z1387,Z1387⟩,⟨Z2433,Z6181,Z2433,Z2433⟩,⟨(R Z3259 u128 128),(R Z7019 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4599,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1761,Z5487,Z1761,Z1761⟩,⟨Z2675,Z6377,Z2675,Z2675⟩,⟨Z3575,Z7197,Z3575,Z3575⟩⟩,⟨⟨Z758,(R Z5098 u86 86),Z758,Z758⟩,⟨Z1973,(R Z5731 u103 103),Z1973,Z1973⟩,⟨(R (R Z2805 u86 86) u126 126),Z6645,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3800,(R Z7408 u47 47),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4227 u87 87),(R Z7720 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R Z5267 u87 87) u103 103),Z1134,Z1134⟩,⟨Z2238,Z5977,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z6917,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z291,Z4480,Z291,Z291⟩,⟨(R u96 Z1426 96),(R Z5383 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6230 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3357,Z7056,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z551 4),Z4670,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1818,(R Z5657 u103 103),Z1818,Z1818⟩,⟨Z2707,(R Z6440 u47 47),Z2707,Z2707⟩,⟨Z3635,Z7246,Z3635,Z3635⟩⟩,⟨⟨Z859,(R (R Z5150 u86 86) u106 106),Z859,Z859⟩,⟨Z2035,(R Z5763 u106 106),Z2035,Z2035⟩,⟨Z2872,(R Z6701 u47 47),Z2872,Z2872⟩,⟨Z3839,(R (R Z7443 u64 64) u128 128),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4256 u90 90),(R (R Z7796 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R Z5289 u87 87),Z1235,Z1235⟩,⟨Z2274,Z6041,Z2274,Z2274⟩,⟨(R u121 Z3041 121),Z6940,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4520 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5409 u90 90),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2582,Z6293,Z2582,Z2582⟩,⟨Z3430,Z7123,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z589 68),Z4709,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1859 68),Z5677,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z6486,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,(R (R Z7286 u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨Z940,(R Z5172 u86 86),Z940,Z940⟩,⟨Z2071,(R Z5783 u106 106),Z2071,Z2071⟩,⟨Z2908,(R (R Z6747 u64 64) u128 128),Z2908,Z2908⟩,⟨Z3878,(R Z7486 u47 47),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4300 u90 90),(R (R Z7836 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1347,(R (R Z5317 u90 90) u106 106),Z1347,Z1347⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨(R Z3101 u128 128),Z6980,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4560 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5457 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2635,Z6341,Z2635,Z2635⟩,⟨Z3530,Z7173,Z3530,Z3530⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z5076 u86 86) u90 90),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R Z1919 u103 103),Z5698,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2750 117),Z6577,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3756,(R (R Z7342 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5197 u87 87) u90 90) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),Z5819,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4142 u86 86),(R (R Z7566 u64 64) u128 128),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4206 u87 87),Z7671,(R u65 Z23 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z5251 u87 87),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2216,Z5886,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6899,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z218 65),Z4354,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1391,(R (R Z5366 u90 90) u103 103),Z1391,Z1391⟩,⟨(R (R Z2451 u79 79) u103 103),Z6190,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3317,(R Z7028 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z512 15),Z4608,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨Z2690,Z6393,Z2690,Z2690⟩,⟨Z3582,(R (R Z7214 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u78 Z797 78),(R Z5129 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1978,(R Z5737 u103 103),Z1978,Z1978⟩,⟨(R u53 Z2809 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3808,Z7417,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4234 u87 87),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R (R Z5271 u87 87) u106 106),Z1151,Z1151⟩,⟨Z2242,Z5997,Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6924,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4490,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1444 u90 90),(R Z5389 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6237,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3376,Z7068,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z560 4),Z4676,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1828 4),(R Z5662 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2714,(R (R Z6448 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3649,(R Z7262 u47 47),Z3649,Z3649⟩⟩,⟨⟨Z887,(R (R Z5156 u86 86) u106 106),Z887,Z887⟩,⟨Z2040,(R Z5768 u106 106),Z2040,Z2040⟩,⟨(R Z2881 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3858,Z7456,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4270 u90 90) u103 103),(R (R Z7802 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u121 Z1276 121),(R Z5294 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,Z6054,Z2285,Z2285⟩,⟨(R Z3074 u64 64),Z6946,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4528 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u15 Z1573 15),(R Z5416 u90 90),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2600,Z6301,Z2600,Z2600⟩,⟨Z3470,Z7143,Z3470,Z3470⟩⟩,⟨⟨Z599,Z4726,Z599,Z599⟩,⟨(R u68 Z1864 68),Z5682,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6500,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,Z7295,Z3725,Z3725⟩⟩,⟨⟨Z947,(R Z5177 u86 86),Z947,Z947⟩,⟨(R Z2077 u103 103),Z5792,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2914 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3882,(R (R Z7500 u64 64) u128 128),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4311 u90 90),(R (R Z7848 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1364,(R Z5321 u90 90),Z1364,Z1364⟩,⟨(R Z2345 u110 110),Z6136,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6990,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4567 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R Z5467 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R (R Z6348 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3538,Z7180,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5080 u86 86) u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u46 Z1935 46),Z5704,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6598 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3778,Z7368,Z3778,Z3778⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5202 u87 87) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z2137 46),Z5828,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2935 121),(R Z6853 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4148 u86 86) u103 103),(R Z7585 u47 47),(R (R Z4148 u86 86) u103 103),(R (R Z4148 u86 86) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4167 u86 86),(R (R Z7617 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z5212 u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z2148 46),Z5836,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u121 Z2940 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4330 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1375,(R (R Z5352 u90 90) u103 103),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6165 u64 64) u128 128),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7004,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨Z2663,Z6357,Z2663,Z2663⟩,⟨Z3547,(R (R Z7187 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5085 u86 86) u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1954,(R (R Z5716 u103 103) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2760 53),(R (R Z6625 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R (R Z7391 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4216 u87 87) u106 106),(R (R Z7687 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z5258 u87 87) u103 103) u106 106),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2224,Z5958,Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z6905,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4368,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1398,(R (R Z5374 u90 90) u106 106),Z1398,Z1398⟩,⟨(R u46 Z2467 46),Z6213,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3337,Z7037,Z3337,Z3337⟩⟩,⟨⟨(R Z540 u79 79),Z4634,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨Z2697,Z6405,Z2697,Z2697⟩,⟨Z3591,Z7229,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5140 u86 86) u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2001 u47 47),(R Z5751 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3828,(R Z7431 u47 47),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4240 u87 87),(R (R Z7781 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1186,(R Z5278 u87 87),Z1186,Z1186⟩,⟨Z2254,(R (R Z6025 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u121 Z3028 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z334,Z4499,Z334,Z334⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5397 u90 90),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6258,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7075,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z574 68),Z4683,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1837 4),(R Z5667 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6466,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3686,(R Z7275 u47 47),Z3686,Z3686⟩⟩,⟨⟨(R Z914 u90 90),(R Z5162 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2053,(R Z5774 u106 106),Z2053,Z2053⟩,⟨Z2895,Z6725,Z2895,Z2895⟩,⟨Z3866,(R (R Z7467 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4282 u90 90),(R (R Z7817 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1302,(R Z5303 u87 87),Z1302,Z1302⟩,⟨(R Z2292 u106 106),Z6078,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3088,Z6964,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z372 68),(R Z4538 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5447,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2608,Z6318,Z2608,Z2608⟩,⟨Z3491,(R (R Z7157 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u53 Z1885 53),Z5688,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6514,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3735,Z7302,Z3735,Z3735⟩⟩,⟨⟨Z967,(R Z5183 u86 86),Z967,Z967⟩,⟨Z2082,Z5801,Z2082,Z2082⟩,⟨(R u57 Z2921 57),Z6785,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z3910 u90 90),(R (R Z7538 u64 64) u128 128),(R Z3910 u90 90),(R Z3910 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4175 u86 86),(R (R Z7632 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z5218 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2160,Z5843,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z6884,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4340,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1381,(R Z5356 u90 90),Z1381,Z1381⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6173,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3256,Z7010,Z3256,Z3256⟩⟩,⟨⟨(R Z461 u14 14),(R Z4586 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1741,Z5482,Z1741,Z1741⟩,⟨Z2668,Z6369,Z2668,Z2668⟩,⟨Z3566,Z7193,Z3566,Z3566⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5094 u86 86),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1969,(R Z5724 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2780 117),Z6633,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3794,Z7400,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4223 u87 87),(R (R Z7704 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R (R Z5263 u87 87) u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2234,Z5969,Z2234,Z2234⟩,⟨(R u57 Z3000 57),Z6910,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4474 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1419 u32 32),(R (R Z5379 u90 90) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2487,Z6225,Z2487,Z2487⟩,⟨Z3352,(R Z7050 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R Z545 u79 79),Z4652,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1815,(R (R Z5653 u103 103) u106 106),Z1815,Z1815⟩,⟨Z2703,Z6422,Z2703,Z2703⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5147 u86 86) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2032,(R Z5760 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2834 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3833,Z7438,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4250 u87 87),(R (R Z7790 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5285 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,Z6034,Z2267,Z2267⟩,⟨(R u121 Z3038 121),Z6935,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u29 Z1566 29),(R Z5402 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2560,Z6273,Z2560,Z2560⟩,⟨Z3420,(R (R Z7081 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z583 68),Z4696,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1853 68),Z5673,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R Z6481 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,Z7281,Z3692,Z3692⟩⟩,⟨⟨Z930,(R Z5168 u86 86),Z930,Z930⟩,⟨Z2067,(R Z5779 u106 106),Z2067,Z2067⟩,⟨Z2904,Z6734,Z2904,Z2904⟩,⟨Z3875,(R (R Z7478 u64 64) u128 128),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4293 u90 90),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1313 u30 30),(R Z5311 u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u46 Z2302 46),Z6094,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3098,Z6973,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z379 68),(R Z4552 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5451,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2613,Z6329,Z2613,Z2613⟩,⟨Z3505,(R (R Z7166 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5070 u86 86) u87 87),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u117 Z1907 117),Z5694,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R (R Z7331 u64 64) u128 128),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z973 4),(R Z5191 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2095 57),Z5815,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z6800,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4124 u86 86) u87 87),(R Z7558 u47 47),(R (R Z4124 u86 86) u87 87),(R (R Z4124 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4190 u87 87) u90 90),(R (R Z7659 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5248 u87 87) u106 106),Z1018,Z1018⟩,⟨(R Z2212 u47 47),Z5863,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2948 57),Z6890,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4350,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1388,(R (R (R Z5363 u90 90) u103 103) u106 106),Z1388,Z1388⟩,⟨Z2439,Z6185,Z2439,Z2439⟩,⟨(R Z3260 u128 128),Z7020,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨(R Z1762 u106 106),Z5488,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,Z6381,Z2677,Z2677⟩,⟨Z3577,(R Z7199 u47 47),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z765 15),(R Z5099 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1974 u110 110),(R Z5732 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,Z6646,Z2806,Z2806⟩,⟨Z3801,(R (R Z7410 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4228 u87 87),(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R Z5268 u87 87) u106 106),Z1135,Z1135⟩,⟨Z2239,Z5981,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6920,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z297,Z4482,Z297,Z297⟩,⟨(R u96 Z1427 96),(R Z5385 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6232 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3359,Z7057,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z554 4),Z4671,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1822 4),(R Z5658 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,Z6441,Z2709,Z2709⟩,⟨Z3637,(R (R Z7247 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z864,(R (R Z5151 u86 86) u106 106),Z864,Z864⟩,⟨Z2036,(R Z5764 u106 106),Z2036,Z2036⟩,⟨Z2875,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2875,Z2875⟩,⟨Z3840,Z7453,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4265 u90 90),Z7797,(R u4 Z144 4)⟩,⟨(R u57 Z1239 57),(R Z5291 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2275,Z6042,Z2275,Z2275⟩,⟨Z3052,Z6941,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z351 4),(R Z4522 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u15 Z1570 15),(R Z5411 u90 90),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2585,Z6294,Z2585,Z2585⟩,⟨Z3462,Z7137,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z590 68),Z4711,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1860 68),Z5679,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,(R Z7290 u47 47),Z3719,Z3719⟩⟩,⟨⟨Z941,(R Z5173 u86 86),Z941,Z941⟩,⟨Z2072,(R Z5785 u106 106),Z2072,Z2072⟩,⟨(R Z2909 u128 128),Z6749,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z3879,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4302 u90 90),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1349,(R Z5318 u90 90),Z1349,Z1349⟩,⟨Z2336,Z6122,Z2336,Z2336⟩,⟨Z3102,(R (R Z6981 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z392 1),(R Z4563 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R Z5460 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6342,Z2639,Z2639⟩,⟨Z3531,Z7176,Z3531,Z3531⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1924,Z5699,Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z6581,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,Z7347,Z3763,Z3763⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5198 u87 87) u90 90) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2126 121),Z5822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),Z6833,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4143 u86 86),Z7567,(R Z4143 u86 86),(R Z4143 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4208 u87 87),(R (R Z7672 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1036 53),(R Z5252 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2219,Z5898,Z2219,Z2219⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z6900 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u65 Z219 65),Z4355,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1392,(R (R Z5369 u90 90) u103 103),Z1392,Z1392⟩,⟨(R (R Z2452 u79 79) u103 103),Z6201,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3319,(R (R Z7030 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z517,Z4624,Z517,Z517⟩,⟨Z1770,Z5496,Z1770,Z1770⟩,⟨Z2692,Z6394,Z2692,Z2692⟩,⟨Z3583,Z7220,Z3583,Z3583⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5130 u86 86),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1984,(R Z5740 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z6654,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3809,(R (R Z7422 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4236 u87 87),(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1153,(R (R Z5272 u87 87) u106 106),Z1153,Z1153⟩,⟨Z2243,Z6001,Z2243,Z2243⟩,⟨(R u57 Z3014 57),Z6925,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4491,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5390 u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6241,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z561 4),Z4678,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1831 4),(R Z5663 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,Z6449,Z2715,Z2715⟩,⟨Z3651,Z7263,Z3651,Z3651⟩⟩,⟨⟨Z888,(R Z5158 u86 86),Z888,Z888⟩,⟨Z2044,(R Z5769 u106 106),Z2044,Z2044⟩,⟨Z2882,Z6715,Z2882,Z2882⟩,⟨Z3859,(R Z7458 u47 47),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4272 u90 90) u103 103),(R Z7805 u47 47),(R u4 Z152 4)⟩,⟨(R u121 Z1277 121),(R Z5295 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,Z6057,Z2287,Z2287⟩,⟨(R Z3075 u64 64),Z6952,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4530 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1586 96),(R Z5443 u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2601,Z6302,Z2601,Z2601⟩,⟨Z3471,(R (R Z7144 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4727,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6501,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,Z7296,Z3726,Z3726⟩⟩,⟨⟨Z952,(R Z5178 u86 86),Z952,Z952⟩,⟨(R Z2078 u103 103),Z5793,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2916 57),Z6780,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3883,Z7506,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4312 u90 90),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1367,(R Z5322 u90 90),Z1367,Z1367⟩,⟨(R Z2346 u110 110),Z6142,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4568 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),(R Z5469 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6349,Z2658,Z2658⟩,⟨Z3539,Z7182,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5081 u86 86) u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1937,Z5706,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z7369 u64 64) u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5204 u87 87) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2140,Z5829,Z2140,Z2140⟩,⟨(R u121 Z2936 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4150 u86 86) u106 106),Z7586,(R (R Z4150 u86 86) u106 106),(R (R Z4150 u86 86) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4169 u86 86),(R (R Z7622 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R Z5215 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z2149 46),Z5838,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2941 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4334,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1377,(R (R Z5353 u90 90) u106 106),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6166 u64 64) u128 128),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7006 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4578 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1734,Z5477,Z1734,Z1734⟩,⟨Z2665,Z6358,Z2665,Z2665⟩,⟨Z3548,Z7188,Z3548,Z3548⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5087 u86 86) u90 90),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1962,(R Z5718 u103 103),Z1962,Z1962⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6626 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3791,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4218 u87 87),Z7697,(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5260 u87 87) u103 103),Z1088,Z1088⟩,⟨Z2228,Z5961,Z2228,Z2228⟩,⟨(R u121 Z2974 121),Z6906,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4470 u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1410,(R (R Z5375 u90 90) u106 106),Z1410,Z1410⟩,⟨(R u46 Z2469 46),(R Z6221 u47 47),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3339,Z7038,Z3339,Z3339⟩⟩,⟨⟨(R Z541 u79 79),Z4638,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨Z2699,Z6406,Z2699,Z2699⟩,⟨Z3593,Z7231,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5141 u86 86) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2002 u47 47),(R Z5753 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2821 53),(R Z6678 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3829,(R (R Z7433 u64 64) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4242 u87 87),(R Z7784 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1203 u32 32),(R Z5281 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2259,(R (R Z6026 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u121 Z3029 121),Z6932,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4500,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1553,(R Z5398 u90 90),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6261,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,Z7076,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z577 68),Z4690,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1838 4),(R Z5668 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6469,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3689,Z7276,Z3689,Z3689⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5165 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2054,(R Z5775 u106 106),Z2054,Z2054⟩,⟨Z2897,(R Z6728 u47 47),Z2897,Z2897⟩,⟨Z3868,(R Z7471 u47 47),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4286 u90 90),(R (R Z7822 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1308,(R Z5306 u87 87),Z1308,Z1308⟩,⟨Z2293,Z6081,Z2293,Z2293⟩,⟨Z3092,Z6965,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z373 68),(R Z4540 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1638 96),Z5448,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2609,Z6321,Z2609,Z2609⟩,⟨Z3493,(R Z7160 u47 47),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5066 u86 86) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u53 Z1887 53),Z5689,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2743 117),(R Z6524 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3737,(R Z7304 u47 47),Z3737,Z3737⟩⟩,⟨⟨(R Z968 u87 87),(R Z5184 u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3914,(R Z7549 u47 47),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4178 u86 86),Z7641,(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5219 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨(R u121 Z2945 121),Z6885,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4343,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1384,(R Z5358 u90 90),Z1384,Z1384⟩,⟨Z2428,Z6174,Z2428,Z2428⟩,⟨Z3257,(R Z7013 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R Z462 u14 14),(R Z4587 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1744,Z5484,Z1744,Z1744⟩,⟨Z2671,Z6373,Z2671,Z2671⟩,⟨Z3568,Z7194,Z3568,Z3568⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5095 u86 86),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1971 u110 110),(R Z5725 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2782 117),Z6634,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3797,Z7404,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4224 u87 87),(R Z7715 u47 47),(R u65 Z33 65)⟩,⟨Z1130,(R (R Z5264 u87 87) u103 103),Z1130,Z1130⟩,⟨Z2236,Z5970,Z2236,Z2236⟩,⟨(R u57 Z3001 57),(R Z6914 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z281,(R Z4475 u106 106),Z281,Z281⟩,⟨(R Z1420 u32 32),(R (R Z5381 u90 90) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2489,Z6226,Z2489,Z2489⟩,⟨Z3353,(R (R Z7052 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z546,Z4656,Z546,Z546⟩,⟨(R Z1816 u103 103),(R Z5655 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2705,Z6425,Z2705,Z2705⟩,⟨Z3620,Z7243,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5148 u86 86) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2033,(R Z5761 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2843 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3835,Z7439,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4252 u87 87),(R Z7794 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1228 96),(R Z5287 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2268,Z6037,Z2268,Z2268⟩,⟨(R u121 Z3039 121),Z6937,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4516 u103 103) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5404 u90 90),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2576,Z6285,Z2576,Z2576⟩,⟨Z3422,Z7112,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z586 68),Z4698,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1854 68),Z5675,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R Z6482 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R (R Z7282 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z935,(R Z5169 u86 86),Z935,Z935⟩,⟨Z2068,(R Z5780 u106 106),Z2068,Z2068⟩,⟨(R Z2906 u128 128),Z6740,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3876,(R Z7480 u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4294 u90 90),(R (R Z7832 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1341,(R Z5315 u90 90),Z1341,Z1341⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6098 u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3099 u128 128),Z6976,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z384,(R Z4556 u106 106),Z384,Z384⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5453,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2623,Z6330,Z2623,Z2623⟩,⟨Z3527,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5072 u86 86) u87 87),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u117 Z1914 117),Z5695,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3745,Z7334,Z3745,Z3745⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5193 u87 87) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6812,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,⟨(R (R Z4126 u86 86) u90 90),(R (R Z7560 u64 64) u128 128),(R (R Z4126 u86 86) u90 90),(R (R Z4126 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4194 u87 87),Z7661,(R u65 Z21 65)⟩,⟨Z1023,(R Z5249 u87 87),Z1023,Z1023⟩,⟨(R Z2214 u47 47),Z5870,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2949 57),Z6895,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4352,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1389,(R (R Z5364 u90 90) u103 103),Z1389,Z1389⟩,⟨(R Z2448 u103 103),Z6186,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3261 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z500 15),Z4604,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1763 u106 106),Z5490,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z6382,Z2683,Z2683⟩,⟨Z3579,(R (R Z7201 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5101 u86 86),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1975 u110 110),(R Z5733 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),(R (R Z6649 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3803,Z7412,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4230 u87 87),(R Z7724 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R (R Z5269 u87 87) u106 106),Z1137,Z1137⟩,⟨Z2240,Z5985,Z2240,Z2240⟩,⟨(R u57 Z3011 57),Z6921,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4484,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1438 96),(R Z5386 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6233,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3373,Z7062,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z555 4),Z4672,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1825 4),(R Z5659 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,Z6442,Z2710,Z2710⟩,⟨Z3641,Z7257,Z3641,Z3641⟩⟩,⟨⟨Z877,(R (R Z5153 u86 86) u106 106),Z877,Z877⟩,⟨Z2038,(R Z5765 u106 106),Z2038,Z2038⟩,⟨Z2878,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2878,Z2878⟩,⟨Z3841,Z7454,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4266 u90 90),(R Z7800 u47 47),(R u4 Z145 4)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5292 u87 87),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2276,Z6045,Z2276,Z2276⟩,⟨Z3072,(R Z6943 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z352 4),(R Z4524 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1571,(R Z5412 u90 90),Z1571,Z1571⟩,⟨Z2598,Z6297,Z2598,Z2598⟩,⟨Z3465,Z7140,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z592 68),Z4718,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1862 68),Z5680,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨Z942,(R Z5174 u86 86),Z942,Z942⟩,⟨Z2073,(R Z5787 u106 106),Z2073,Z2073⟩,⟨(R Z2910 u128 128),Z6755,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z3880,(R (R Z7488 u64 64) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4303 u90 90),(R (R Z7842 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1358,(R Z5319 u90 90),Z1358,Z1358⟩,⟨(R Z2342 u110 110),Z6126,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3103 u128 128),Z6986,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4564 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z5465 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R (R Z6345 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3534,Z7177,Z3534,Z3534⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5078 u86 86) u90 90) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u46 Z1929 46),Z5701,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2752 117),Z6582,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,Z7365,Z3775,Z3775⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5199 u87 87) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4144 u86 86),Z7576,(R Z4144 u86 86),(R Z4144 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4210 u87 87) u103 103),(R (R Z7677 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z5253 u87 87),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2220,Z5918,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6901,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z225,Z4356,Z225,Z225⟩,⟨Z1393,(R (R Z5370 u90 90) u103 103),Z1393,Z1393⟩,⟨(R (R Z2453 u79 79) u103 103),Z6205,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3325,(R Z7034 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z522,Z4626,Z522,Z522⟩,⟨Z1771,Z5498,Z1771,Z1771⟩,⟨Z2693,(R (R Z6398 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3585,(R Z7224 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u78 Z799 78),(R Z5131 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1990,(R Z5742 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2817 53),(R Z6662 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3823,Z7423,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4237 u87 87),Z7771,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1154,(R (R Z5273 u87 87) u106 106),Z1154,Z1154⟩,⟨Z2245,Z6006,Z2245,Z2245⟩,⟨(R u57 Z3015 57),Z6926,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4494,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5393 u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6245,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7070,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z563 4),Z4679,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1833 4),(R Z5664 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,Z6450,Z2716,Z2716⟩,⟨Z3682,(R (R Z7264 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨Z894,(R Z5159 u86 86),Z894,Z894⟩,⟨Z2047,(R Z5770 u106 106),Z2047,Z2047⟩,⟨(R Z2883 u64 64),Z6716,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3860,(R (R Z7460 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4274 u90 90) u106 106),(R (R Z7807 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5297 u87 87),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2289 u106 106),Z6069,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3076,Z6953,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z366 68),(R Z4532 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R Z5444 u106 106),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2602,Z6305,Z2602,Z2602⟩,⟨Z3472,(R (R Z7151 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5057 u86 86) u87 87) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u53 Z1874 53),Z5684,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6505,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3727,Z7298,Z3727,Z3727⟩⟩,⟨⟨Z958,(R Z5179 u86 86),Z958,Z958⟩,⟨(R Z2079 u103 103),Z5796,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3884,(R (R Z7511 u64 64) u128 128),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4324,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1370,(R Z5323 u90 90),Z1370,Z1370⟩,⟨Z2347,Z6145,Z2347,Z2347⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7001,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4570 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),(R Z5472 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6350,Z2659,Z2659⟩,⟨Z3540,Z7183,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5082 u86 86) u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u46 Z1939 46),(R (R Z5708 u103 103) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2757 53),Z6602,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3783,(R Z7385 u47 47),Z3783,Z3783⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5205 u87 87) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u46 Z2141 46),Z5831,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2937 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4160 u86 86),(R (R Z7587 u64 64) u128 128),(R Z4160 u86 86),(R Z4160 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26472 ok26472)
