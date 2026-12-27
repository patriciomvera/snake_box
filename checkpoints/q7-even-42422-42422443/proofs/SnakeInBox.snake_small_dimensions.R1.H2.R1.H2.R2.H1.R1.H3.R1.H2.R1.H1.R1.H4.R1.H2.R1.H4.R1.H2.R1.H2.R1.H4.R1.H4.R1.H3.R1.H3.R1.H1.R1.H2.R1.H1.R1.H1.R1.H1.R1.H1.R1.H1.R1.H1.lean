import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17473 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (node (lf 1405189058262794264) (lf 122056125710362) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1144037465621381278) (lf 3195173)) (node (node (lf 1543675923) (lf 1022431474957811738) (lf 1543675923) (lf 1543675923)) (node (lf 118211393151171) (lf 14765309990) (lf 118211393151171) (lf 118211393151171)) (lf 892971) (lf 3457387)) (node (node (lf 1302559) (lf 84671790792716) (lf 1302559) (lf 1302559)) (lf 43435743043599) (lf 13577312605488510992432) (lf 8486466131094915432478)) (node (node (lf 11879653541) (lf 118756785979406) (lf 11879653541) (lf 11879653541)) (lf 12618104419557713788950) (lf 136905775456441) (lf 139651667968076))) (node (node (node (lf 1006739467) (lf 139654083887216) (lf 1006739467) (lf 1006739467)) (node (lf 1548349) (lf 14899429402) (lf 1548349) (lf 1548349)) (lf 843875) (lf 3359035)) (node (node (lf 5838725143) (lf 1044959919126413348) (lf 5838725143) (lf 5838725143)) (node (lf 5973352521) (lf 1044938474622795836) (lf 5973352521) (lf 5973352521)) (lf 1859755) (lf 3449251)) (node (node (lf 122606218043535) (lf 9395748876) (lf 122606218043535) (lf 122606218043535)) (lf 8781650092566125297862) (lf 2023669) (lf 9371972897029367824414)) (node (node (lf 3288637453) (lf 120956211429396) (lf 3288637453) (lf 3288637453)) (lf 122609976533143) (lf 2089211) (lf 1966192))) (node (node (node (lf 13691363466) (lf 124803965501452) (lf 13691363466) (lf 13691363466)) (node (lf 69823216607263) (lf 507936) (lf 69823216607263) (lf 69823216607263)) (lf 108203214782563847118798918) (lf 3457359)) (node (node (lf 3825410069) (lf 15235317828) (lf 3825410069) (lf 3825410069)) (node (lf 13758980291) (lf 7969930296323065118788) (lf 13758980291) (lf 13758980291)) (lf 16175177957) (lf 95668115193886)) (node (node (lf 11476983971) (lf 5682272792713718054926) (lf 11476983971) (lf 11476983971)) (lf 101553901350691461164236816) (lf 8389599349) (lf 8264979110216524578862)) (node (node (lf 131403519221903) (lf 990906277163565076) (lf 131403519221903) (lf 131403519221903)) (lf 136904298930391) (lf 1720444884832141422) (lf 139654889193596))) (node (node (node (lf 2214731791) (lf 1022418280415428628) (lf 2214731791) (lf 2214731791)) (node (lf 6778626117) (lf 11006361636) (lf 6778626117) (lf 6778626117)) (lf 136905372803303) (lf 3318163)) (node (node (lf 837756402512576650) (lf 2056412) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 114912724033677) (lf 15571058792) (lf 114912724033677) (lf 114912724033677)) (lf 8523735087) (lf 131951999451166)) (node (node (lf 126455515512999) (lf 78069486583822) (lf 126455515512999) (lf 126455515512999)) (lf 8855446076609906966672) (lf 8523800663) (lf 9371954891426951331886)) (node (node (lf 16174686353) (lf 7674593214670058078230) (lf 16174686353) (lf 16174686353)) (lf 138553499295948) (lf 3211529) (lf 8412643151291691417676)))) (node (node (node (node (lf 1597587) (lf 8855446079352376918102) (lf 1597587) (lf 1597587)) (node (lf 34638710399003) (lf 101165404979226) (lf 34638710399003) (lf 34638710399003)) (lf 193520556769360) (lf 3440943)) (node (node (lf 12013707411) (lf 1044959918455324698) (lf 12013707411) (lf 12013707411)) (node (lf 963883583378350274) (lf 11811668016) (lf 963883583378350274) (lf 963883583378350274)) (lf 614443) (lf 3408241)) (node (node (lf 18144022421519) (lf 120955674558476) (lf 18144022421519) (lf 18144022421519)) (lf 122609573945547) (lf 132507191877809) (lf 126454441230366)) (node (node (lf 15637815465) (lf 127552879132686) (lf 15637815465) (lf 15637815465)) (lf 119311441748167) (lf 136905641107641) (lf 131955220676686))) (node (node (node (lf 11476770955) (lf 8486529217773582450784) (lf 11476770955) (lf 11476770955)) (node (lf 1024061) (lf 11140382752) (lf 1024061) (lf 1024061)) (lf 1859779) (lf 3506491)) (node (node (lf 118208171532435) (lf 15235072038) (lf 118208171532435) (lf 118208171532435)) (node (lf 14027399367) (lf 14899707964) (lf 14027399367) (lf 14027399367)) (lf 9224444023323630321834) (lf 3391869)) (node (node (lf 122056462254222) (lf 990906276626694156) (lf 122056462254222) (lf 122056462254222)) (lf 8781650092566125265038) (lf 2007219) (lf 9298239963929923944478)) (node (node (lf 1433647) (lf 96766955749396) (lf 1433647) (lf 1433647)) (lf 8191327264458147414166) (lf 14020088513050675347516) (lf 131956428636256))) (node (node (node (lf 96217938927759) (lf 124809334849548) (lf 96217938927759) (lf 96217938927759)) (node (lf 1540280) (lf 13288128544) (lf 1540280) (lf 1540280)) (lf 9076870068535266394278) (lf 3260753)) (node (node (lf 5973155865) (lf 16845946950) (lf 5973155865) (lf 5973155865)) (node (lf 1679437) (lf 8560262135479863541828) (lf 1679437) (lf 1679437)) (lf 15906676941) (lf 95668115193886)) (node (node (lf 1315106069458231330) (lf 990874390923231246) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 132505178595529) (lf 1024117) (lf 8486430111093989425198)) (node (node (lf 8781442908838841073806) (lf 14765162516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 136904298930377) (lf 14093884496544902529086) (lf 117660227125306))) (node (node (node (lf 3288473613) (lf 1022435872601735188) (lf 3288473613) (lf 3288473613)) (node (lf 112163609419970) (lf 14899511332) (lf 112163609419970) (lf 112163609419970)) (lf 136904835899561) (lf 3490145)) (node (node (lf 102264984453258) (lf 639588115048153100) (lf 102264984453258) (lf 102264984453258)) (lf 130306960629957) (lf 16175194319) (lf 8264979101420431556638)) (node (node (lf 3288670247) (lf 120955808776206) (lf 3288670247) (lf 3288670247)) (lf 5839151171) (lf 974935) (lf 1523770)) (node (node (lf 12550824099) (lf 101165136543766) (lf 12550824099) (lf 12550824099)) (lf 140202833862871) (lf 3326217) (lf 8412724216084984234060)))) (node (node (node (node (lf 1188989886728962064) (lf 139653010145376) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 94905178124557991190806554) (lf 972862187813453850) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 123710025212113) (lf 3260721)) (node (node (lf 14161207443) (lf 15235514400) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575865442498) (lf 14899609648) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2056429) (lf 3359091)) (node (node (lf 34636696870935) (lf 96766418878476) (lf 34636696870935) (lf 34636696870935)) (lf 114912858267791) (lf 132506789224625) (lf 139648580960286)) (node (node (lf 3959808043) (lf 82473304375316) (lf 3959808043) (lf 3959808043)) (lf 122610110881943) (lf 1121531563521802424) (lf 125358687682646))) (node (node (node (lf 13624270987) (lf 1022398488668962828) (lf 13624270987) (lf 13624270987)) (node (lf 4228341791) (lf 12348489760) (lf 4228341791) (lf 4228341791)) (lf 107598678076773038304280644) (lf 3195205)) (node (node (lf 117658348617879) (lf 1022435875017654328) (lf 117658348617879) (lf 117658348617879)) (node (lf 14564270277) (lf 13288128574) (lf 14564270277) (lf 14564270277)) (lf 7584194637) (lf 3506557)) (node (node (lf 6509830175) (lf 14765096972) (lf 6509830175) (lf 6509830175)) (lf 62127843434573) (lf 2023603) (lf 1425454)) (node (node (lf 34637770711055) (lf 990895282047123476) (lf 34637770711055) (lf 34637770711055)) (lf 9076798001593970114710) (lf 1711436585663037500) (lf 138553766936676))) (node (node (node (lf 113811198828687) (lf 16845471756) (lf 113811198828687) (lf 113811198828687)) (node (lf 4765294659) (lf 14899970080) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 3490133)) (node (node (lf 12416393365) (lf 15235416144) (lf 12416393365) (lf 12416393365)) (node (lf 12249124496039062568972) (lf 14899789894) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584211047) (lf 9371729702649489375262)) (node (node (lf 15302172834) (lf 693632412101591054) (lf 15302172834) (lf 15302172834)) (lf 132506252353741) (lf 16980549861) (lf 9371909855430677545006)) (node (node (lf 1450033) (lf 990876590483390486) (lf 1450033) (lf 1450033)) (lf 1117015867454570648) (lf 140204511707358) (lf 125356808634426))) (node (node (node (lf 5436219409) (lf 16845537300) (lf 5436219409) (lf 5436219409)) (node (lf 125358017413317) (lf 7674674288259443916838) (lf 125358017413317) (lf 125358017413317)) (lf 9150666052579048063144) (lf 3457381)) (node (node (lf 1812111373) (lf 666609714825691148) (lf 1812111373) (lf 1812111373)) (lf 8707854109071898132676) (lf 16040911023) (lf 9371864810638310735902)) (node (node (lf 3825541157) (lf 91268994875406) (lf 3825541157) (lf 3825541157)) (lf 5973368901) (lf 17114783975) (lf 138550948364346)) (node (node (lf 3825623079) (lf 118757322850326) (lf 3825623079) (lf 3825623079)) (lf 140202833862815) (lf 3162391) (lf 126457662455886)))) (node (node (node (node (lf 1384601) (lf 136354877866086) (lf 1384601) (lf 1384601)) (node (lf 1126003273486450842) (lf 114359544709146) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 123709958095056) (lf 3522871)) (node (node (lf 10201768082) (lf 2056224) (lf 10201768082) (lf 10201768082)) (node (lf 5973286983) (lf 118759604551736) (lf 5973286983) (lf 5973286983)) (lf 2056431) (lf 3252619)) (node (node (lf 10551816850382935736334) (lf 990895281510252556) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 113813078204559) (lf 1085498367650955440) (lf 9371954882630858309662)) (node (node (lf 12550758563) (lf 84672327663636) (lf 12550758563) (lf 12550758563)) (lf 122609976631495) (lf 1024123) (lf 138552827412566))) (node (node (node (lf 630797) (lf 1022407284762116108) (lf 630797) (lf 630797)) (node (lf 69823216705567) (lf 12616957984) (lf 69823216705567) (lf 69823216705567)) (lf 9003074085041039229092) (lf 3375437)) (node (node (lf 2214797335) (lf 16845832248) (lf 2214797335) (lf 2214797335)) (node (lf 15638143177) (lf 1802302) (lf 15638143177) (lf 15638143177)) (lf 893029) (lf 3441023)) (node (node (lf 2617548835) (lf 666610812324053006) (lf 2617548835) (lf 2617548835)) (lf 53331750395921) (lf 1859795) (lf 139649654702126)) (node (node (lf 97318524510375) (lf 120956211675156) (lf 97318524510375) (lf 97318524510375)) (lf 66526963769431) (lf 1139548161054703804) (lf 139653412798566))) (node (node (node (lf 927837191354318991) (lf 16845488142) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8338874188302428700867) (lf 91270471270436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129454227529) (lf 3490135)) (node (node (lf 1269787) (lf 15235481688) (lf 1269787) (lf 1269787)) (node (lf 121509793849541) (lf 14899871824) (lf 121509793849541) (lf 121509793849541)) (lf 8523735143) (lf 117658348077086)) (node (node (lf 127005338427555) (lf 999883789201260558) (lf 127005338427555) (lf 127005338427555)) (lf 132506252353681) (lf 8121147495) (lf 136351119769646)) (node (node (lf 11879702697) (lf 972859988789952534) (lf 11879702697) (lf 11879702697)) (lf 139103322218701) (lf 3514795) (lf 138550948364346))) (node (node (node (lf 11879456909) (lf 1022418280818081818) (lf 11879456909) (lf 11879456909)) (node (lf 12027736546106405347394) (lf 972868784883220518) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9150666052578913616040) (lf 3424615)) (node (node (lf 4093911061) (lf 675616914080448524) (lf 4093911061) (lf 4093911061)) (lf 8707854107422429315212) (lf 9372026984762097385646) (lf 8855364983772758523934)) (node (node (lf 11342766245) (lf 972855590743687182) (lf 11342766245) (lf 11342766245)) (lf 1761367) (lf 66527500640313) (lf 125358016593996)) (node (node (lf 4228177943) (lf 84666556350490) (lf 4228177943) (lf 4228177943)) (lf 140202699514015) (lf 3490077) (lf 8412724217184495861838))))) (node (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (node (lf 16711622825) (lf 10335027226) (lf 16711622825) (lf 16711622825)) (lf 1144036915261587614) (lf 3375405)) (node (node (lf 1812127763) (lf 1022435873004388378) (lf 1812127763) (lf 1812127763)) (node (lf 127007486173379) (lf 101166881374256) (lf 127007486173379) (lf 127007486173379)) (lf 909387) (lf 3506539)) (node (node (lf 18144022454295) (lf 792710503452639244) (lf 18144022454295) (lf 18144022454295)) (lf 12322920481182758551566) (lf 13577312605488510795824) (lf 8855401012569777553438)) (node (node (lf 12416524453) (lf 122060555796494) (lf 12416524453) (lf 12416524453)) (lf 12618104419557713690646) (lf 136905775325369) (lf 1687630))) (node (node (node (lf 1812062219) (lf 138555109113976) (lf 1812062219) (lf 1812062219)) (node (lf 499771) (lf 127553684439066) (lf 499771) (lf 499771)) (lf 811075) (lf 3391803)) (node (node (lf 10256777031044749778962) (lf 15235055652) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7047094345) (lf 114361826410556) (lf 7047094345) (lf 7047094345)) (lf 2056395) (lf 3187075)) (node (node (lf 87421510402190) (lf 7674728317161321299980) (lf 87421510402190) (lf 87421510402190)) (lf 8191291231262545068174) (lf 2056437) (lf 8855473070163815612446)) (node (node (lf 4093943821) (lf 122055723057172) (lf 4093943821) (lf 4093943821)) (lf 135804653068439) (lf 2056379) (lf 2031736))) (node (node (node (lf 13691388045) (lf 1022425976460066828) (lf 13691388045) (lf 13691388045)) (node (lf 12685090993) (lf 891820483057057824) (lf 12685090993) (lf 12685090993)) (lf 108203214782563847118798886) (lf 3490127)) (node (node (lf 5972893717) (lf 16845930564) (lf 5972893717) (lf 5972893717)) (node (lf 13758980235) (lf 990906280384790596) (lf 13758980235) (lf 13758980235)) (lf 16980517101) (lf 6862972508620426952734)) (node (node (lf 12013887651) (lf 675618011578810382) (lf 12013887651) (lf 12013887651)) (lf 123709085573325) (lf 8121131109) (lf 9150422825756193669166)) (node (node (lf 131403384938639) (lf 114359142055956) (lf 131403384938639) (lf 131403384938639)) (lf 123709622509721) (lf 14093884496544902529086) (lf 112162668904506))) (node (node (node (lf 3288473615) (lf 1022420479438716948) (lf 3288473615) (lf 3288473615)) (node (lf 11953940561512800755778) (lf 107763145932836) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 132506789404873) (lf 3375457)) (node (node (lf 86871821664394) (lf 1859806) (lf 86871821664394) (lf 86871821664394)) (node (lf 130306960662733) (lf 15571075176) (lf 130306960662733) (lf 130306960662733)) (lf 7449731119) (lf 139648580960286)) (node (node (lf 126455515504802) (lf 882783596853854222) (lf 126455515504802) (lf 126455515504802)) (lf 8855446076609906933904) (lf 1040503) (lf 8855473078959908634670)) (node (node (lf 1080961229026295952) (lf 91269531746326) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16913244364) (lf 3227913) (lf 9150512914241415659596)))) (node (node (node (node (lf 1597603) (lf 9150621006130030886998) (lf 1597603) (lf 1597603)) (node (lf 94905178124558541550665770) (lf 846761396502233114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 193520556769312) (lf 3457327)) (node (node (lf 14161191059) (lf 15234973722) (lf 14161191059) (lf 14161191059)) (node (lf 1035941177416278210) (lf 114361021104176) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 109412288176133264657432618) (lf 3441009)) (node (node (lf 34636831121431) (lf 122055186186252) (lf 34636831121431) (lf 34636831121431)) (lf 114912858300559) (lf 132507057856721) (lf 131951999451166)) (node (node (lf 15637881001) (lf 675621310113693716) (lf 15637881001) (lf 15637881001)) (lf 119311441748119) (lf 136904835801273) (lf 136353267253326))) (node (node (node (lf 13624254603) (lf 8855473106447699329120) (lf 13624254603) (lf 13624254603)) (node (lf 16980091067) (lf 936845484885409824) (lf 16980091067) (lf 16980091067)) (lf 1859747) (lf 3522875)) (node (node (lf 86871620378770) (lf 16845684774) (lf 86871620378770) (lf 86871620378770)) (node (lf 14564270279) (lf 972885277557686334) (lf 14564270279) (lf 14564270279)) (lf 1941613) (lf 3416479)) (node (node (lf 122056462221454) (lf 114358605185036) (lf 122056462221454) (lf 122056462221454)) (lf 8781650092016033906830) (lf 2056439) (lf 9372026940224896368670)) (node (node (lf 34637904994343) (lf 7969822183543728963604) (lf 34637904994343) (lf 34637904994343)) (lf 9076798002144061571222) (lf 1711436586065756220) (lf 138553498501216))) (node (node (node (lf 113810124972175) (lf 124809469067276) (lf 113810124972175) (lf 113810124972175)) (node (lf 1540272) (lf 120960238354464) (lf 1540272) (lf 1540272)) (lf 9076870067985174806694) (lf 3342673)) (node (node (lf 10268893333) (lf 1022435876628267088) (lf 10268893333) (lf 10268893333)) (node (lf 12249124497688531386436) (lf 14765555780) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980484301) (lf 8264925058224903012382)) (node (node (lf 11275640994) (lf 999881590177972238) (lf 11275640994) (lf 11275640994)) (lf 132506252353743) (lf 958565) (lf 9371873826633658515502)) (node (node (lf 1071953480082866318) (lf 14899380244) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 136904298930329) (lf 1148555360443678942) (lf 8855401027962940342330))) (node (node (node (lf 5435957261) (lf 124809334915092) (lf 5435957261) (lf 5435957261)) (node (lf 1026932878649893058) (lf 127554355527716) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136905372803273) (lf 3514795)) (node (node (lf 2214813717) (lf 7674485122781442850828) (lf 2214813717) (lf 2214813717)) (lf 121509793800333) (lf 16175194287) (lf 8855274911780210950174)) (node (node (lf 3825541159) (lf 122055320403982) (lf 3825541159) (lf 3825541159)) (lf 14430134467) (lf 17114800375) (lf 123157785346106)) (node (node (lf 12550824083) (lf 936831191234363414) (lf 12550824083) (lf 12550824083)) (lf 123710025162911) (lf 3162383) (lf 9371954907919625748556)))) (node (node (node (node (lf 1253521) (lf 126459138850916) (lf 1253521) (lf 1253521)) (node (lf 103916399648923) (lf 120956614328346) (lf 103916399648923) (lf 103916399648923)) (lf 123710025179345) (lf 3309873)) (node (node (lf 12013756563) (lf 16846143520) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 936849882932035640) (lf 1646665) (lf 1646665)) (lf 1941707) (lf 3391859)) (node (node (lf 34636696870927) (lf 101164465455116) (lf 34636696870927) (lf 34636696870927)) (lf 131406606508239) (lf 1085498367919587536) (lf 8412724190796216795166)) (node (node (lf 11745452195) (lf 693635708623208468) (lf 11745452195) (lf 11745452195)) (lf 135804250415303) (lf 9187586568371679461560) (lf 126458199326806))) (node (node (node (lf 11476885643) (lf 1022399588180606988) (lf 11476885643) (lf 11476885643)) (node (lf 8523341883) (lf 103358254252064) (lf 8523341883) (lf 8523341883)) (lf 107598678076771388835266596) (lf 3162439)) (node (node (lf 117658348609682) (lf 1044959920468590648) (lf 117658348609682) (lf 117658348609682)) (node (lf 15638012101) (lf 13959299134) (lf 15638012101) (lf 15638012101)) (lf 925805) (lf 3359103)) (node (node (lf 6509830169) (lf 14899314700) (lf 6509830169) (lf 6509830169)) (lf 62128917192783) (lf 2056419) (lf 125356003328046)) (node (node (lf 91277957943850287122169894) (lf 999902481301864468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1777753) (lf 139104664395965) (lf 139653278580836))) (node (node (node (lf 783713206245908618) (lf 1022398488803180558) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 13356277955) (lf 1802272) (lf 13356277955) (lf 13356277955)) (lf 66528037642343) (lf 3408215)) (node (node (lf 14563877013) (lf 16846028880) (lf 14563877013) (lf 14563877013)) (node (lf 12249124497688531337228) (lf 8560262142076933308496) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523751535) (lf 102265185058846)) (node (node (lf 15302197413) (lf 7231817309306648477710) (lf 15302197413) (lf 15302197413)) (lf 123709085556881) (lf 138555110105316) (lf 125356003328046)) (node (node (lf 7583703087) (lf 84672461881366) (lf 7583703087) (lf 7583703087)) (lf 1117012018962432152) (lf 1148555360443678942) (lf 126456320278586))) (node (node (node (lf 9731956877) (lf 10067140630) (lf 9731956877) (lf 9731956877)) (node (lf 1630279) (lf 101166210285606) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 3506533)) (node (node (lf 4093861909) (lf 990873291277369356) (lf 4093861909) (lf 4093861909)) (lf 8117504253868195217548) (lf 17114718415) (lf 113260301500446)) (node (node (lf 7046766629) (lf 7674638246268285353998) (lf 7046766629) (lf 7046766629)) (lf 5973254165) (lf 17114783959) (lf 139650460008506)) (node (node (lf 4228325415) (lf 14765178902) (lf 4228325415) (lf 4228325415)) (lf 140202699579599) (lf 3227927) (lf 131955220676686)))) (node (node (node (node (lf 1646745) (lf 138553901154406) (lf 1646745) (lf 1646745)) (node (lf 1126003273486385306) (lf 118757591285786) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 123709958062288) (lf 3211577)) (node (node (lf 1220754) (lf 1022408385884373028) (lf 1220754) (lf 1220754)) (node (lf 5436416069) (lf 14765457464) (lf 5436416069) (lf 5436416069)) (lf 1958091) (lf 3375481)) (node (node (lf 87421577519247) (lf 999902480764993548) (lf 87421577519247) (lf 87421577519247)) (lf 122609439694991) (lf 1085497268139327664) (lf 8486529181489698734110)) (node (node (lf 12550758539) (lf 828743699054985236) (lf 12550758539) (lf 12550758539)) (lf 122609976631447) (lf 1040507) (lf 1835104))) (node (node (node (lf 112709673787531) (lf 1022408384273760268) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228243487) (lf 118753161887776) (lf 4228243487) (lf 4228243487)) (lf 9003056068993060733092) (lf 3440973)) (node (node (lf 3825410071) (lf 16845865020) (lf 3825410071) (lf 3825410071)) (node (lf 8560262142083443769540) (lf 127558247841854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389501005) (lf 3473791)) (node (node (lf 11208532131) (lf 666610814337318926) (lf 11208532131) (lf 11208532131)) (lf 101553310987325458780586000) (lf 1859763) (lf 7600896323561772761134)) (node (node (lf 97318524510351) (lf 122055723302932) (lf 97318524510351) (lf 97318524510351)) (lf 8120967257) (lf 1139548161054572732) (lf 138554572243056))) (node (node (node (lf 927837191354310794) (lf 1022401787740766228) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1613893) (lf 846766894060372004) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 3178841)) (node (node (lf 3959676955) (lf 16846094424) (lf 3959676955) (lf 3959676955)) (node (lf 112713566560397) (lf 14765719640) (lf 112713566560397) (lf 112713566560397)) (lf 7449927759) (lf 1294366)) (node (node (lf 95668787273890) (lf 84671925010446) (lf 95668787273890) (lf 95668787273890)) (lf 8855446076609906966728) (lf 8121147479) (lf 138550143057966)) (node (node (lf 11879702673) (lf 120956345647126) (lf 11879702673) (lf 11879702673)) (lf 138553499295948) (lf 3547567) (lf 139650460008506))) (node (node (node (lf 14026940557) (lf 1022420479841370138) (lf 14026940557) (lf 14026940557)) (node (lf 12027736550504451858498) (lf 120957419634726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 909421) (lf 3457383)) (node (node (lf 4093911053) (lf 82472767504396) (lf 4093911053) (lf 4093911053)) (lf 8707854109071898083468) (lf 1974385) (lf 9150512888952648220702)) (node (node (lf 11879653543) (lf 120955809021966) (lf 11879653543) (lf 11879653543)) (lf 48934106587207) (lf 13872496543863466164312) (lf 126457528238156)) (node (node (lf 11437512784544570687526) (lf 882790193923620890) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 1144037465621446862) (lf 3408159) (lf 8855446074954330406990))))) (node (node (node (node (node (lf 1597579) (lf 138552827412566) (lf 1597579) (lf 1597579)) (node (lf 16711622809) (lf 747682204699901978) (lf 16711622809) (lf 16711622809)) (lf 1843297) (lf 3457325)) (node (node (lf 10134659219) (lf 124809334964250) (lf 10134659219) (lf 10134659219)) (node (lf 127008023044291) (lf 103365904662576) (lf 127008023044291) (lf 127008023044291)) (lf 909355) (lf 3285391)) (node (node (lf 18144022454287) (lf 76969974956044) (lf 18144022454287) (lf 18144022454287)) (lf 12322920481182758518798) (lf 132507192074449) (lf 9150548917749667250206)) (node (node (lf 15637749925) (lf 14765113358) (lf 15637749925) (lf 15637749925)) (lf 12618104419007622332438) (lf 136905641238745) (lf 125358150811726))) (node (node (node (lf 9597722763) (lf 139654620758136) (lf 9597722763) (lf 9597722763)) (node (lf 8389107771) (lf 11006148640) (lf 8389107771) (lf 8389107771)) (lf 1876195) (lf 3440955)) (node (node (lf 118207768879251) (lf 1044959919260631078) (lf 118207768879251) (lf 118207768879251)) (node (lf 7047159881) (lf 118759872987196) (lf 7047159881) (lf 7047159881)) (lf 2056363) (lf 3219847)) (node (node (lf 999886538786652302) (lf 107761535320076) (lf 999886538786652302) (lf 999886538786652302)) (lf 8781587041621250719886) (lf 2007267) (lf 9150620975343705309214)) (node (node (lf 11068532865974057385996) (lf 9932374036) (lf 11068532865974057385996) (lf 11068532865974057385996)) (lf 135804116066455) (lf 2072701) (lf 2064508))) (node (node (node (lf 43433863667727) (lf 1022431474018287628) (lf 43433863667727) (lf 43433863667727)) (node (lf 12617973936) (lf 936856480001851424) (lf 12617973936) (lf 12617973936)) (lf 108203214782563297027211302) (lf 3178833)) (node (node (lf 3825475609) (lf 1044959921408114758) (lf 3825475609) (lf 3825475609)) (node (lf 13893198019) (lf 8560226106682844512324) (lf 13893198019) (lf 13893198019)) (lf 16175177933) (lf 7600842271570151194654)) (node (node (lf 8338730055520019054755) (lf 675618013592076302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 132505178595533) (lf 991349) (lf 112161863598126)) (node (node (lf 792729753094504590) (lf 118757188632596) (lf 792729753094504590) (lf 792729753094504590)) (lf 136903762043081) (lf 1720444884832141374) (lf 113262180548666))) (node (node (node (lf 5435957263) (lf 1022425976996937748) (lf 5435957263) (lf 5435957263)) (node (lf 112713432342723) (lf 118758262374436) (lf 112713432342723) (lf 112713432342723)) (lf 136904835915977) (lf 3408225)) (node (node (lf 102265185853586) (lf 2056414) (lf 102265185853586) (lf 102265185853586)) (lf 121510062301325) (lf 16175194343) (lf 7896044219945569435678)) (node (node (lf 1384489) (lf 936826793187606542) (lf 1384489) (lf 1384489)) (lf 8855446076609772716176) (lf 7986798679) (lf 9372062977818008420398)) (node (node (lf 1466419) (lf 96767089967126) (lf 1466419) (lf 1466419)) (lf 138553499295948) (lf 3260681) (lf 9371873843126332932172)))) (node (node (node (node (lf 106663500726410) (lf 131956428636256) (lf 106663500726410) (lf 106663500726410)) (node (lf 94905178124558541550600218) (lf 103364428267546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 193520556703776) (lf 3506479)) (node (node (lf 10403111059) (lf 124807186710560) (lf 10403111059) (lf 10403111059)) (node (lf 1035945575462789314) (lf 118759067680816) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1958125) (lf 3457393)) (node (node (lf 34636831121423) (lf 9395503116) (lf 34636831121423) (lf 34636831121423)) (lf 122609573945543) (lf 132507057856689) (lf 136350046027806)) (node (node (lf 385067) (lf 6789077440436839301140) (lf 385067) (lf 385067)) (lf 122610110881991) (lf 1121531563521933528) (lf 139651802185806))) (node (node (node (lf 10403045515) (lf 9150621013826612281444) (lf 10403045515) (lf 10403045515)) (node (lf 16912982202) (lf 11811553312) (lf 16912982202) (lf 16912982202)) (lf 1876069) (lf 3350935)) (node (node (lf 963857191877664914) (lf 15235153968) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15638012103) (lf 122058944577598) (lf 15638012103) (lf 15638012103)) (lf 7584194661) (lf 3441021)) (node (node (lf 2214846489) (lf 118756651761676) (lf 2214846489) (lf 2214846489)) (lf 1712209) (lf 2023651) (lf 102266258800686)) (node (node (lf 26941189316623) (lf 101165002326036) (lf 26941189316623) (lf 26941189316623)) (lf 9076770979996205891734) (lf 1711436586065690684) (lf 126459138850916))) (node (node (node (lf 113810124955787) (lf 1044959917515800588) (lf 113810124955787) (lf 113810124955787)) (node (lf 1507504) (lf 13959299104) (lf 1507504) (lf 1507504)) (lf 1908841) (lf 3375445)) (node (node (lf 12416393367) (lf 1044959922079203408) (lf 12416393367) (lf 12416393367)) (node (lf 12248998395249496195084) (lf 990910678565584966) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1135039063399366860) (lf 9150368773764572102686)) (node (node (lf 125355601207458) (lf 82472901722126) (lf 125355601207458) (lf 125355601207458)) (lf 123709085573265) (lf 16980582645) (lf 117659421818926)) (node (node (lf 1071953480082833550) (lf 127553281785876) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1117015867454570696) (lf 140204511772910) (lf 9150548933142830039098))) (node (node (node (lf 3288604689) (lf 124809469132820) (lf 3288604689) (lf 3288604689)) (node (lf 125357748953282) (lf 792724798043455526) (lf 125357748953282) (lf 125357748953282)) (lf 136905372803241) (lf 3375461)) (node (node (lf 2214813709) (lf 7969633027961332547596) (lf 2214813709) (lf 2214813709)) (lf 130305886822541) (lf 17114718439) (lf 9150422816960100646942)) (node (node (lf 7046766631) (lf 9529720846) (lf 7046766631) (lf 7046766631)) (lf 14430134419) (lf 16712130791) (lf 125356808634426)) (node (node (lf 102266595197074) (lf 10066837526) (lf 102266595197074) (lf 102266595197074)) (lf 140202833862863) (lf 3244303) (lf 117661569302606)))) (node (node (node (node (lf 1384593) (lf 136354743648356) (lf 1384593) (lf 1384593)) (node (lf 103916399583387) (lf 122056125956122) (lf 103916399583387) (lf 103916399583387)) (lf 123709890961617) (lf 3424567)) (node (node (lf 14161240211) (lf 811040) (lf 14161240211) (lf 14161240211)) (node (lf 4899528773) (lf 12348538936) (lf 4899528773) (lf 4899528773)) (lf 1941675) (lf 3424627)) (node (node (lf 34636696838159) (lf 846753699920838668) (lf 34636696838159) (lf 34636696838159)) (lf 122609573945487) (lf 1085498367919587504) (lf 8855446048566051340318)) (node (node (lf 12550791339) (lf 693635710636474388) (lf 12550791339) (lf 12550791339)) (lf 119311441649815) (lf 1121531562716496056) (lf 131955757547606))) (node (node (node (lf 13624369291) (lf 1022401787203895308) (lf 13624369291) (lf 13624369291)) (node (lf 34638576082975) (lf 120958896013344) (lf 34638576082975) (lf 34638576082975)) (lf 130307766132933) (lf 3260743)) (node (node (lf 1253401) (lf 12348842040) (lf 1253401) (lf 1253401)) (node (lf 14564335817) (lf 14496235582) (lf 14564335817) (lf 14564335817)) (lf 8389501029) (lf 3383707)) (node (node (lf 6509830161) (lf 127552744914956) (lf 6509830161) (lf 6509830161)) (lf 53331750395977) (lf 2056403) (lf 131953073193006)) (node (node (lf 91277957943850287122169870) (lf 103364025614356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6510288983) (lf 139104127525053) (lf 131956831289446))) (node (node (node (lf 927828394321764490) (lf 1022431474152505358) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 14161584323) (lf 1818656) (lf 14161584323) (lf 14161584323)) (lf 62129454243913) (lf 3424599)) (node (node (lf 14564139161) (lf 1044959922616074328) (lf 14564139161) (lf 14564139161)) (node (lf 121510062301387) (lf 122060556337232) (lf 121510062301387) (lf 121510062301387)) (lf 7584211023) (lf 112160789856286)) (node (node (lf 1368103) (lf 7969687072256372719630) (lf 1368103) (lf 1368103)) (lf 132505178579089) (lf 2023543) (lf 126455514972206)) (node (node (lf 7583703081) (lf 828744798566613014) (lf 7583703081) (lf 7583703081)) (lf 9150593986187843141784) (lf 3416479) (lf 131953878499386))) (node (node (node (lf 11879456911) (lf 16845553686) (lf 11879456911) (lf 11879456911)) (node (lf 56630687948871) (lf 891803990382592038) (lf 56630687948871) (lf 56630687948871)) (lf 9150634525732254580904) (lf 3359079)) (node (node (lf 4093861901) (lf 999880490532110348) (lf 4093861901) (lf 4093861901)) (lf 8707800064226900869260) (lf 17114718383) (lf 8412643126002923978782)) (node (node (lf 3825606697) (lf 990888684574605326) (lf 3825606697) (lf 3825606697)) (lf 1531287650886631492) (lf 16577781975) (lf 113263388508236)) (node (node (lf 4228325399) (lf 14899396630) (lf 4228325399) (lf 4228325399)) (lf 122609976598687) (lf 3277079) (lf 136353267253326)))) (node (node (node (node (lf 1646761) (lf 136355548954736) (lf 1646761) (lf 1646761)) (node (lf 9224218816401005428890) (lf 122060555894810) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709823844560) (lf 3277113)) (node (node (lf 1245333) (lf 1022418281489170468) (lf 1245333) (lf 1245333)) (node (lf 5973286981) (lf 936852081955291196) (lf 5973286981) (lf 5973286981)) (lf 1958059) (lf 3408249)) (node (node (lf 122606218076311) (lf 103363488743436) (lf 122606218076311) (lf 122606218076311)) (lf 122609439662223) (lf 679987) (lf 8855464062964560855070)) (node (node (lf 837765199679471754) (lf 81368021467156) (lf 837765199679471754) (lf 837765199679471754)) (lf 118211661586583) (lf 1007675) (lf 1867876))) (node (node (node (lf 9664831626) (lf 1022418279878557708) (lf 9664831626) (lf 9664831626)) (node (lf 8523341871) (lf 14764458016) (lf 8523341871) (lf 8523341871)) (lf 9003074083391570215076) (lf 3457357)) (node (node (lf 5972893719) (lf 124808529051710) (lf 5972893719) (lf 5972893719)) (node (lf 5302231115) (lf 1818686) (lf 5302231115) (lf 5302231115)) (lf 1024109) (lf 3506559)) (node (node (lf 11476967587) (lf 7969660050658608447502) (lf 11476967587) (lf 11476967587)) (lf 101553901283135817486237712) (lf 1728691) (lf 7896044228741662457902)) (node (node (lf 97318524477583) (lf 9932619796) (lf 97318524477583) (lf 97318524477583)) (lf 103972048137830297584074776) (lf 1139548160517701820) (lf 139654083887216))) (node (node (node (lf 1187857) (lf 124804502126612) (lf 1187857) (lf 1187857)) (node (lf 5167980613) (lf 882795691482005540) (lf 5167980613) (lf 5167980613)) (lf 132506789404901) (lf 3227993)) (node (node (lf 102815008776339) (lf 1802339) (lf 102815008776339) (lf 102815008776339)) (node (lf 121509793849485) (lf 14899937368) (lf 121509793849485) (lf 121509793849485)) (lf 7449927727) (lf 125354929586206)) (node (node (lf 1035923583082487970) (lf 747675606019473422) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 8265082710607389065360) (lf 991351) (lf 139649654702126)) (node (node (lf 16174686383) (lf 122055857274902) (lf 16174686383) (lf 16174686383)) (lf 15034196172) (lf 3383707) (lf 9371954898024021098554))) (node (node (node (lf 14027202705) (lf 137999044558874) (lf 14027202705) (lf 14027202705)) (node (lf 118211393167559) (lf 11140579366) (lf 118211393167559) (lf 118211393167559)) (lf 893027) (lf 3539303)) (node (node (lf 4093812749) (lf 693631312589963276) (lf 4093812749) (lf 4093812749)) (lf 1695823) (lf 62129454063665) (lf 9298086841542593069086)) (node (node (lf 12416524455) (lf 122055320649742) (lf 12416524455) (lf 12416524455)) (lf 48934106488855) (lf 13872496543863466164280) (lf 131955086458956)) (node (node (lf 11437512784544167936022) (lf 972862187813208090) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1008928926440472734) (lf 3244321) (lf 9371954909019137376334))))) (node (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (node (lf 136351858360472) (lf 96767358402586) (lf 136351858360472) (lf 136351858360472)) (lf 53332287299617) (lf 3408175)) (node (node (lf 10403094675) (lf 138003608715290) (lf 10403094675) (lf 10403094675)) (node (lf 127008023109831) (lf 120958090723376) (lf 127008023109831) (lf 127008023109831)) (lf 811051) (lf 3375473)) (node (node (lf 34636831121435) (lf 936825693675978764) (lf 34636831121435) (lf 34636831121435)) (lf 12322920480632667160590) (lf 132507192074417) (lf 123155906297886)) (node (node (lf 12416589993) (lf 14899331086) (lf 12416589993) (lf 12416589993)) (lf 122610110882003) (lf 136905641238713) (lf 126457662455886))) (node (node (node (lf 10403029131) (lf 139654889193596) (lf 10403029131) (lf 10403029131)) (node (lf 8389107771) (lf 91263626166304) (lf 8389107771) (lf 8389107771)) (lf 1892579) (lf 3473723)) (node (node (lf 118208171548823) (lf 11140882470) (lf 118208171548823) (lf 118208171548823)) (node (lf 13490512069) (lf 14765490236) (lf 13490512069) (lf 13490512069)) (lf 1663147) (lf 3375485)) (node (node (lf 122056462254230) (lf 108861046964236) (lf 122056462254230) (lf 122056462254230)) (lf 8781650092566125297806) (lf 2007251) (lf 9371981904228622581790)) (node (node (lf 11068532865973654683660) (lf 91269397528596) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 9076798002144061571270) (lf 1711436586065756268) (lf 2080894))) (node (node (node (lf 9961593097067841052682) (lf 1022435872064864268) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12617973936) (lf 13153894432) (lf 12617973936) (lf 12617973936)) (lf 9076870068535266394310) (lf 3244369)) (node (node (lf 5972959257) (lf 15235334214) (lf 5972959257) (lf 5972959257)) (node (lf 13893197963) (lf 114362363281476) (lf 13893197963) (lf 13893197963)) (lf 16980484325) (lf 7895990176750040891422)) (node (node (lf 1351717) (lf 7969669057857863204878) (lf 1351717) (lf 1351717)) (lf 123709085573321) (lf 8389566565) (lf 113261375242286)) (node (node (lf 1071953480082866342) (lf 122060555845652) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 136903762043033) (lf 1720444884832075838) (lf 9150512904345811009594))) (node (node (node (lf 2214731789) (lf 1022431474555158548) (lf 2214731789) (lf 2214731789)) (node (lf 125907840311491) (lf 14765293604) (lf 125907840311491) (lf 125907840311491)) (lf 136905372803301) (lf 3440993)) (node (node (lf 102265185853578) (lf 15571116136) (lf 102265185853578) (lf 102265185853578)) (lf 130306155323533) (lf 17114734831) (lf 102265185058846)) (node (node (lf 2751782949) (lf 972855590743441422) (lf 2751782949) (lf 2751782949)) (lf 712787) (lf 974951) (lf 112162668904506)) (node (node (lf 483379) (lf 7674674279463350894614) (lf 483379) (lf 483379)) (lf 123710025162959) (lf 3293449) (lf 131955086458956)))) (node (node (node (node (lf 598033) (lf 136354475212896) (lf 598033) (lf 598033)) (node (lf 94905178115550791936065562) (lf 882790193923866650) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123710025212121) (lf 3522863)) (node (node (lf 12013723795) (lf 15234220064) (lf 12013723795) (lf 12013723795)) (node (lf 1035945575865450695) (lf 14765391920) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1941731) (lf 3482023)) (node (node (lf 17044242358287) (lf 7674638245168773726220) (lf 17044242358287) (lf 17044242358287)) (lf 131405666967751) (lf 132507057660081) (lf 138549069316126)) (node (node (lf 483371) (lf 7969669061156398088212) (lf 483371) (lf 483371)) (lf 135804653084887) (lf 1121531563521933496) (lf 1753174))) (node (node (node (lf 11476787339) (lf 1022395190134030348) (lf 11476787339) (lf 11476787339)) (node (lf 4228341807) (lf 972878680487821344) (lf 4228341807) (lf 4228341807)) (lf 57731139018789) (lf 3547567)) (node (node (lf 117657945956498) (lf 124806918291512) (lf 117657945956498) (lf 117657945956498)) (node (lf 14027399365) (lf 13153894462) (lf 14027399365) (lf 14027399365)) (lf 8389533805) (lf 3473789)) (node (node (lf 2214846481) (lf 122060555780108) (lf 2214846481) (lf 2214846481)) (lf 53331750412365) (lf 2023635) (lf 112161863598126)) (node (node (lf 34637904994319) (lf 846758097967349780) (lf 34637904994319) (lf 34637904994319)) (lf 9076798002144061472918) (lf 14020088513050675347516) (lf 131956697071716))) (node (node (node (lf 113811198697611) (lf 15234859020) (lf 113811198697611) (lf 113811198697611)) (node (lf 12617973936) (lf 14496235552) (lf 12617973936) (lf 12617973936)) (lf 62129454243941) (lf 3424597)) (node (node (lf 14563877015) (lf 13959454800) (lf 14563877015) (lf 14563877015)) (node (lf 12249124497688531386380) (lf 14765572166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1957999) (lf 9297942726354516951070)) (node (node (lf 125355601207458) (lf 6125012664882062114830) (lf 125355601207458) (lf 125355601207458)) (lf 132505178579145) (lf 16712114405) (lf 9150548926545760272430)) (node (node (lf 1071952929991475342) (lf 693636810148102166) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1008925627905540248) (lf 140204511772894) (lf 123157785346106))) (node (node (node (lf 5436088337) (lf 1044959918052671508) (lf 5436088337) (lf 5436088337)) (node (lf 125358017388738) (lf 990888686185218086) (lf 125358017388738) (lf 125358017388738)) (lf 9150666052579048063176) (lf 3424613)) (node (node (lf 4093911067) (lf 78074720927756) (lf 4093911067) (lf 4093911067)) (lf 130306960629901) (lf 16040911055) (lf 9150503881753393463326)) (node (node (lf 3288670245) (lf 990883187016384526) (lf 3288670245) (lf 3288670245)) (lf 117661905731730) (lf 16712130775) (lf 131953878499386)) (node (node (lf 4228325427) (lf 114359276273686) (lf 4228325427) (lf 4228325427)) (lf 123710025097375) (lf 3326223) (lf 125358150811726)))) (node (node (node (node (lf 1646737) (lf 131956831289446) (lf 1646737) (lf 1646737)) (node (lf 1126003273486450858) (lf 10335272986) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 123709958095064) (lf 3473719)) (node (node (lf 10201768082) (lf 1859616) (lf 10201768082) (lf 10201768082)) (node (lf 5436416071) (lf 114361557975096) (lf 5436416071) (lf 5436416071)) (lf 1958115) (lf 3506547)) (node (node (lf 10551816850933027127310) (lf 7969840193544191967244) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 122609439695047) (lf 1085498367919390896) (lf 9298167906335885885470)) (node (node (lf 11745452171) (lf 990876590349172756) (lf 11745452171) (lf 11745452171)) (lf 135804250415255) (lf 1121530463204868280) (lf 136353804124246))) (node (node (node (lf 7453250302387237781643) (lf 124803965255692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 69823216705583) (lf 122058407641120) (lf 69823216705583) (lf 69823216705583)) (lf 9003074085041039229124) (lf 3342663)) (node (node (lf 1677910037) (lf 15235219512) (lf 1677910037) (lf 1677910037)) (node (lf 15638077641) (lf 14899970110) (lf 15638077641) (lf 15638077641)) (lf 7315693645) (lf 3408255)) (node (node (lf 10625756950164884619280) (lf 5682263785514463297550) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 62128917192781) (lf 2056371) (lf 138550143057966)) (node (node (lf 91277957943849737030778894) (lf 882786895388983316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8120901719) (lf 1139548161054703836) (lf 138553901154406))) (node (node (node (lf 927837190414786698) (lf 15234875406) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 13624729795) (lf 15570108448) (lf 13624729795) (lf 13624729795)) (lf 66528037642341) (lf 3473751)) (node (node (lf 972878684850667668) (lf 14496325720) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 114912724082829) (lf 14765654096) (lf 114912724082829) (lf 114912724082829)) (lf 7584210991) (lf 113260301500446)) (node (node (lf 6912598055) (lf 990876589946519566) (lf 6912598055) (lf 6912598055)) (lf 132506252353737) (lf 8523817079) (lf 131953073193006)) (node (node (lf 11216124826914795094032) (lf 82467533094934) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1117015867454455960) (lf 3482023) (lf 136351925076026))) (node (node (node (lf 14026940559) (lf 124804904779802) (lf 14026940559) (lf 14026940559)) (node (lf 12027664488512367419458) (lf 936839987327385638) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 9150666052579047833768) (lf 3408231)) (node (node (lf 2214764557) (lf 81373255860236) (lf 2214764557) (lf 2214764557)) (lf 8707854109071898132620) (lf 16040714415) (lf 8486430102297896402974)) (node (node (lf 7046897705) (lf 96766553096206) (lf 7046897705) (lf 7046897705)) (lf 1531287650886631444) (lf 2039929) (lf 1671244)) (node (node (lf 3825524759) (lf 127553416003606) (lf 3825524759) (lf 3825524759)) (lf 140202699579551) (lf 3326231) (lf 138552290541646)))) (node (node (node (node (lf 109962438312080) (lf 138554572243056) (lf 109962438312080) (lf 109962438312080)) (node (lf 1126002723126591642) (lf 14765211674) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 827491) (lf 3309881)) (node (node (lf 1237015) (lf 124805576114212) (lf 1237015) (lf 1237015)) (node (lf 7047028805) (lf 972880879511126076) (lf 7047028805) (lf 7047028805)) (lf 1859787) (lf 3424633)) (node (node (lf 122606218076303) (lf 122055186432012) (lf 122606218076303) (lf 122606218076303)) (lf 131406606491791) (lf 111830139851395718072385586) (lf 9150611968144450551838)) (node (node (lf 4093992997) (lf 972858889278324756) (lf 4093992997) (lf 4093992997)) (lf 135804653068487) (lf 2072827) (lf 1884262))) (node (node (node (lf 112159850864778) (lf 1022420478901846028) (lf 112159850864778) (lf 112159850864778)) (node (lf 8523341855) (lf 14898675744) (lf 8523341855) (lf 8523341855)) (lf 57731273252903) (lf 3490125)) (node (node (lf 2214797333) (lf 16846143550) (lf 2214797333) (lf 2214797333)) (node (lf 13893214411) (lf 7674737355146901635140) (lf 13893214411) (lf 13893214411)) (lf 893005) (lf 3539327)) (node (node (lf 12013838499) (lf 81373390077966) (lf 12013838499) (lf 12013838499)) (lf 101553901350691461298454544) (lf 9224480056518695862450) (lf 102266258800686)) (node (node (lf 131403519221927) (lf 108861583835156) (lf 131403519221927) (lf 131403519221927)) (lf 123709622509769) (lf 9335178535360133824700) (lf 139654620758136))) (node (node (node (lf 1140973581) (lf 1022413882368851988) (lf 1140973581) (lf 1140973581)) (node (lf 6778593349) (lf 122056797044772) (lf 6778593349) (lf 6778593349)) (lf 136904835916005) (lf 3277145)) (node (node (lf 102815008776331) (lf 1859804) (lf 102815008776331) (lf 102815008776331)) (node (lf 121510062301381) (lf 1818844) (lf 121510062301381) (lf 121510062301381)) (lf 8523735119) (lf 126454441230366)) (node (node (lf 126455112851618) (lf 792711602964267022) (lf 126455112851618) (lf 126455112851618)) (lf 8855378520966094717072) (lf 8523800679) (lf 8855446057362144362542)) (node (node (lf 16174686377) (lf 10066591766) (lf 16174686377) (lf 16174686377)) (lf 16913268957) (lf 3178761) (lf 9372062984415078187066))) (node (node (node (lf 1204243) (lf 1022425977399590938) (lf 1204243) (lf 1204243)) (node (lf 127008023060679) (lf 118758396592166) (lf 127008023060679) (lf 127008023060679)) (lf 893003) (lf 3359083)) (node (node (lf 1279055281669750796) (lf 990876589812301836) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 44535523106831) (lf 13577312605488510992464) (lf 117658348077086)) (node (node (lf 15637749927) (lf 9529966606) (lf 15637749927) (lf 15637749927)) (lf 12618104419557713788998) (lf 13872496543863466033208) (lf 136353133035596)) (node (node (lf 1515577) (lf 120956614082586) (lf 1515577) (lf 1515577)) (lf 1144037465621446814) (lf 3277089) (lf 126458199326806))))))
set_option maxRecDepth 524288 in
private def p17473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf4197830296e725fc0d68a7c93b7281c07689108b2f26b40758a088b2b1654290859691ff1074355c3c90d55239607580f711fd234e06780cd0b2123261e5841a918713a415f83269177271c07b892e917327fc4ed810f12d122ae27483450a2d0d26274846b0692144a2d7c5990b5d188621084dd0ace1882354cb730d5118860ab84428bbb177431046098c1206ca44cc547096a16a62cc85a890a3109c42848758ad617fa302c68f0c0921c607888768b5716642d54859934a03c4486485188c215b42f547b1921a03c450146a388c2139428a46418d1e19022d7c5af0c4119c60f6853e8cbb16740c8822f0415192630586268c8f0f9c20d464582ce22922ffc4e70b9917ae27284488bc713ac0ee8514886f10942a78467086d14ce3478670893304dc32486850bfd0cfe2f1801082bb2e3c5c588bb08da12645c885170f62118421685370a66129427d833f0b16078400f80cf03ba054c0ae8b170289148e33786a10d59057643a88b902ba07dc455433f91a6148c295889900de15dc2c888db0542031c203833f0c8e191434c86a30cba17ac1de837910a20a34004825311860dcc590887090a30de42d084a3093223241be887511ca033400f807900ea214442c83250042100c0808046973b033400f4b8f85fa2e4424c851717161684295852303c22e1c5878591078e0f2c5c74395871a0e540954b7f826e2dfc1de4b9b8cb617c635185f08d570f2c00f46938d561a4c28f4b9191762e2c5c8852b0a462e6c58785908bfb17f42f94b9b97362e461ac835517212e6e2368b9717220d145cd40818102028a5cdc5a1003e0f1c5c741a98352075a5ccc0cf01552e5e1e58b9586b2007a30ac6a10c291a5635086950a3d2e4e35185ea96ff19742fec6990bf92cde2b2837f166e110245dcb8b0a56126429185150a26163c5c98b7e8f632e2c29584990a4622ec3d884670a2a144c5bf858e971714ac24c852308d6144c15a858c8f632e2c2d187b091772e2c2d18b9308ce1ec645d87b1044a1db25c9c52b0a46163406a858e97230f6c4704b8f87f623925c6c64d06ed2e2e2d1822c8bc7178c34c86469713035400f40e783ba0932072c0e7000203925c3c1e103be007a589c5a116252e162d0857109da17325c1c59d046619a20fec56903f92da65b485cc8cab1a8432a46438cd6190a5c0c42f14d12dfe0c38b7d80fa007a33dc68f0cf52dee1f88ae4966b16741198b3496f316740f3823104152dde143844696eb2c1435345bb845616ea5b9c6ab0cc92ce62108b3896e3157c26c85c096df01d402a41fd814207f25b6c27508812bf608f802d01c516e626185b88c3f12fc01c8b008b77168c2dd85bd0a522bf22f2c5e50021180e330861e8ba3168c2e845dd8bba180a5b5c4c50a252da6298821696cf134c2e04b6589d6145a5b1c0391265172e2b985ca8bab17543544b618b46065410d4b5f832a12a25aec051064d2d4e5a986548b8f166c2e345bf8b4616fa5adc4e70ba119a62b185c48bb317643344b59811a038a5abc08d016516b62698b3e87a312f42d643cd879a006c1e84b5584560f7a10fc5a3043d0ebe2d185730b9d0ea61d7852f0751170e270859b0ac608f42e14b538d421ae2163c2c7058a0032222c42108892d4621384ef050e15d422545b18a9216c25a7c4270856057233fc5dd0cfe122a5a6c3eb08352d2e16182c100192d2600480e2968f19e435c4b45885210ac0064b438ac2170231ec68f0c792d061ec84cb0b790b3e2598331057a00e41674b3f8ac6170259ec5010d521aac3444b318b36170a359c4250aa2131c21c45ad8b5a1a9c340c5dd0d661702311ca41137a183e07b89208c0f06540e545d796621aca180c4210c46189c2ea85d70c0e19dc34081b7088a0c0424545db8bb6183a304c6090cf31a8433c4b3b832206ca59cc27508892cde33d868f0cad2cd60f3820a842306440f3821096670d9c1bf45c18b361702598c6b50d4d182e347860a965f016c02c8001002602b2596c15b09e2057a2f2c6850bc92cae129828a829b05e40a6408b8116022429f4b29870e0e3c29f414d8276053212bc257057e0a2218bc4c9098a11ca148c291062e0a3c146830d04a60bc218bc2a705520bc2148c31705212c9e27782bf09512c960be801e812f021c04b4b23810e2c860688096963f0e7c1cc853e963b0ab400f4b1b94ae13f452646018d4a180258cc1790276057a58bc17b02c118ce3518632962b16842b58b128233084408c85fb8c461aac2fd45af8bba1a9c2d74b1389ea173208bc235008a045a588c59f098e15442dc4b0f8406081400f45c98b36158c11f85c8961b0adc00f447d88fa16bc35385dd0c421a4410584870a3d11f623e84810a3e082c34a86a10c492c2e042809a9607166c11c8b0315e92c260d3848905a12c1e00983ce8c7f18fc24585d90d050cae27b832a960b1ad43104b0395da170a1b0caf108110d6e1ad801706c12c0619782bd059d2bfe197840c834f12fc0d34afd892a085a57dc3b508112be621284368b7f086410d8529092a16fa57bc5f30d3217b257ac59b0472036c111818f04192bce158858c95e311c43314aef8b3e16ea576c6b715d71aac31141a78072069a574c59f0b712b9e2f586a30c892b962d085d0841f079c10744718d6a1aca148c257052111be237801d08e1) (ReplayFast.packedGroup 6 0xeec578c55715e2102a64ec50f0a1212a264dc4e508c2144a64ccbe90b81146e5c385198a36123428c4c97898a0d44289466b884219aa64ac54d0b712f562d38bd50af5324e2b985ce97bb1354210845317b9324606680b08c6b18d43534c8f88ae15ea646c02704352c9e2138b2699172cc4242820a8d1715f4330868a991315d4223445d88ba13942894c878786106a2e5c4e70b952bce13882b315e532160c2815299070fbc20c4c81895e16c263ccc790d7531fe11085b098fb115c2184c7b889e10c263cc66f0a0131de25785a695e32bc42e04c758a92169a639c46d003d02460038001014a312a047c091011e14fa638c02500e600f22f7c6370bdd0bee246849b05e90bce17d849305e531be17782dd095131b60f481990439142e003800301d114162858505095117de2608474865318dc2fb432386460ca2635c40715b931a603e836498cf004c1ea4c6585ca0d92631c07b06c53186246849b05ed098e2278262973302345cc45f3895e17ca16bc2d705ce12a262fc31100ad024e0498027042603a262ec0930a7d316e2c5820698b3009c01f4c57804a01cc02a4c5596622bb41054b3d8302053a2f9cb3d0b4d17b608480b9189a020c2f685f30145314e23d8b3098a317a434d45238a4610c2627c06300c228aa626c023008d257e037806512bd233615088cc98970db41d5468d854e1a32624c6610d7117ee13682f0822f08d40c881170bf60832623c0d3013931162eb85b0988707ac10e4c41804e038a61fc4e1166125860878960987b087c0f580b28cb3108432c4c3b832a2c4c298821e987315042d54c37845230a21c0c367070130d610c821b0a6212742e64433896e10ca619c195043d0dbe04a836f000a038a618c4bb0b6130be24e821e9843155c6104c2d80260262615c4ef0aea0a1c2234669847e19a22e2c2410b8930a62a485aa861308ac601830915d1309e2ac8694886709842194c25842614fa611c2c7095130862d385d70b8930062e78ae50a62300260fc56b0b9d1d8e2708762983b08a42d54c1b89be17221c0c0a1076e0e0260cc3b706e9305e05082750709305606580aa982710842b3869498230ba425441b5808a138c0da4c0f803a303600c83d69817055c53e4303808a138c1814bb38a822eca604c0cf0161301e3dd82270edd30160be81608613123424a83089807148429485cd1803127410b4bff80260d925fec01307ad2fee0c7820c97f313dc2544bf789b208a41e8433f854605dc19ec33f06792fd635b85d50b4d2fce25a85470b4d2fc6017805a8bf300a401e40ff8bf203fa5f7c53f04aa09a22e9c57109da174a5a9cb5307011996332866317db175423885a708f617021bfc27306fd2fae00181ec97d3175c2d44be7827e052a144c25305112e5e5d9832f0d632e5c3584bad81b62eb232cc6590a3d2efe1ec8bbe83af040c4f6416f82de075a5f2ca4d14920bfc4b64be382fe056a5f0c4c70aa216da5efcb9f06492f76335857b17b718d434d4bc1898e2f025ecc02d00a52f5e2a68b69057216425eac5d50d392f4e0468bd1819a02aa5e7c34d08352f36004828a9797062c2394bc9831611da0c9c1cb039a064c0af4bc7832a085a309c02d00b5075e2f3861303ad1a8625b86a0978b0d0c5e1c3d9083117c62f885de9783154457c46a58ade00641e385950d4a16425dfc4cb0b6d2ef6016805497770d0c15f83209773076c0ec801e976f13d4572467386ea19443394bb587ba16da5d9c4bb0b4d2ec62b98b12975b06445d64baf84562c425d6c2270b522dd41064bab80ee01625d4c4cb15d12e9e27985ca972f17642044b6d9442040c4fa494d92da042c4a64b698a9a163a59bc18908e51afe04680aa8d6b15141dd857a8d4b153c23946a184c210c234fc3b90af51a660c0814a8d2f062423b469182122952347c07500b10c8e24d83228d1b094c1464685876e15ea180c4e3060104662ce811888fb166423e468388422cda1e8c59907a119d61ab8b968cd715945b643098b422da216ac2d50611084611782108cd3166c334420d8b3a0832218c41f086111062108440841f167410745c58b361712221c421088517a635a85e88c6b1ad433a46118d0a1842317c6850c6917ce34c85f28c3318bc30c46598cd61962328c66b0ca117e633585f88cdf1a3c34646618d421a7a327c6a10c9d192e350866e8c5b18b432546378c5a18da309c6610c2518c635286308a3f1a5c28f45e98d22147a245c683091500462f480108bcf179c00845e18bc200422efc5df002118ae315862f0d7e2cc2105c59d0415169e2cc85a68867107c21948758b4221d22ffc5a10bfd17ae21385ea91870d1446148ab898a22aa0aec59f02b92d6e2d08b5a8b73167c2dc45d189ea17422e5c5a10b952e9603c803c9683167c5a04ba389be2d0a5d0c0270079173e2d085ce8b9b16842e645d38b42174a0a2c42b0289096621482588897109c2254439884a10e221dc425087511262138448888f109c22342178b46085a10cc5a30431086e2d1821a843b168c10e443d884a10f22dec59f0b7916de2cf85b6971f16645c74437898210da5cfc053005e2a9601884a886db0dac1b6800c954728e4551840715490c26184841106b90c2e03b830b172300c402a4b8f8b3a1f625c5c54f08ce16325bbc56f09d2109c2308b768607)) (q (ReplayFast.packedGroup 6 0x2d9a5a1c4d3168536160ee88aa9b0733e40744d23868a348a675c54506ce33aa6c0c42708de239a6aec3671ab9356e0e881ff04992de62f4864d0d36356a4d8ccb7049112e601c8261097214cc31e86050d420b4c4d8844d065a2de25b2c1dd16c9271607589c481c333e40704b8d8a8a0d9c1db85e917190dc622b841f0aae166c2a286bb0d7214cc33083710d2916f626185bc9aff138c15e867e9afb17342e784f307f9339625e84e119c935ee25e8ce498a7314c2d3426784ce09626bcc237187d20a622b88289a53089c2d54439829634a421c46219a2234dc28b40cb831e1882042c0cb010935de143857509de2f8a6acc3451ab228d26bac4d319c935ce0958127005a015a6b8c527076135be039812499e333c44554b5f8b4213d45af4d6d8aa210f26b5ccb7139135a652989c901ee24c26b3c3f70b9d045e06d81169acb036c5014d63842a12a251ac4c5068a28d22f5c5710bd535861a282bf05e917c62f880a29a8333e46a04d5f89da111a675c55b18a21a12138c2b104e118fe31f8cea984f10846134d5d876e356e3428af995f20dd26accc71064911f60f3854908f9355e15285e496bb0fbc5ae447d86ce11f26aac01b06bd354e2a78d249aa309846754d4f89ee0c9a57cc44d04b62be25aec34316b935362b6844698fb1324685447d8ad211f21b8c57b06e231f21bbc0eb06ed110e26884530ab2110a6a5cbbd039535262648af89a8f114c2ac857c9a8b022c04d46718012002c3384431897210c228fc3750ca2147a342c5450d0930661b38c189a87098463e46858ab61a126a0cc5d01d134fe00d801908f10bb627982ec9a7b030c2f242ed857e0bb251ac2bf05ed26c601c84bf034924664d8891901ee28d269dc0fd14690bb61a1832685b70b6c17684a8807f05e401f4d398bd219b25aec2bf16b934de03c80429a6b123424d82f084d334946948268969300145a44d3382f22e92698c0110c5a0cea142c285001934be03d8ba09a5b071c0e284f717792f7e24e84a1094e2f7a695cc5d01c52dbe0e38b6f039d347e0f48d1f043d10e623b8438830b061423b8af89a53349400e82b3029610e2259c4b303492f762a28bdc9a4f0fbc02881289a4b10f40c2814a888b19ec2224d23898a13a415f88c3064231c412982f496bb13dc5ae4d21804e0102056c60b0c2d021604280ac96f3074428c46218b522dd45bc460982ae18243104c79898617fc2908ae8895b134c2568cad08ae31e268fc003000e038a345c24b049207440ff868b0a0132360208029191934766248cac97d32fa45984b9586ae2e52310c44f0c41346e0ff824698e711ac6394d19895e171a315c5630c5533860328ce099cb155c6724c15810a30521c0c56907011a9600d86a497eb079c5fa4ba780ca2e9a643c3eb190d2f3e1f78bce99970ac41e945fd831617f2132c2c104c931f62568c7c8cd7136c335445d89821172627c065189d257e038895e810302dc04042118b3a0842129c2a704a501ce0398cca98ab0ac465e4289854e0a220aec49102b92cae1538b2a966b13dc02881ce8c5708cc3158b3497eb063c119820a8b8f2fd42e3447b88f6120462a4d1785ca145a68ac2b907ad2e260c38b889a27062423c4d1180f6010a687c2b507a53436154830d051d342e2a784388387065c0e18aa49a1301dc18a8d07823e2ef2682c4f70649340e62d80989a0301e45d04cff80ea2f62573cae7067533f603d82e518b133ee03b8056961b06245864cf9806a00cc2544cf789d20afc67ac4c5095133ce2b985fe99e3131415f88c319df06ec676c075173d33ae15e82ca977f15345df4ce98a4e14bc2c84c6785520a2a0e6c01718cd07160e6849d0389339e230859498f712b463d4bdd8aca0edc5ee4ce58a823262341c52f0a4e163232fc27508a21a0a2f2c5e50cbe0ef262ec09518b9338e155801e974f008c5d34ce182262e9a43dc07b10f5337e18a807700a93376194827a98b7000401e45fd81aa316a09bc5fd026d336e159826c99b30ab41464cd785d600fa023c0d50b160ae41e940218042017c0234cd5811a02ba1f9caf707e5334e2798ae482f300a401584a8827705e409d4ba785fe011a1f9c10f189907061f98ba6837706ec0e084a8960f034c04c4149802e2c1a09cc16702720522668c18b030610e2586c07d161922860168b448bdb01842f648559106101c440464580c221520b6c16d0c8a2282667c073004a014a59ec42508562cf244dc2b104d921ee172803e82db05cc0b6889a90c7218c07c80ef10b5218e43180eb10f53336033806f10893326175826e907f332441f80f710c5332607c8cc89987330c04c4ccb804a015a664c0fb106132ee1558cba998f21a42038866998b021c04d4cc3800200fa660c0b9014532fe2968539084e10a41d683ab061a0a2a46cc8e711b215e445b4cbd884a10a41364cbb884e10a41c6828c997323644688407112d09ae16f82af04d532de068809c85c30abc03d82e106c932d642480f710d532ce0af81c698cb01ec6324cb188d6144a657c07d06c532b62698557166132ae24684950395094e129826c874b0e741d2853e995305f40af4ca7810a032c057413b8276052a652c1e90332085a5f1c44b17c6111a0c2c43d030a2be2651c0d3012d31f62a18c7c994315ac2e64265898a0d3c13282f4993f) (ReplayFast.packedGroup 6 0x5ec0af48cd82fe057a465c8cd054a0a8c46548cd919a2352135c425085209aa6a7c427085632a26a6c8e7118210bc4514d3b81ba037c5a24305860a1dca694c01b040d21c64388d1f81ee03b442d4d1d8312192268dc7c1044a1dca68bc497091e145a438c87110b933ae29685250b213386212842708e7005c00a8472975b109c2148bac999713f44564c998b220ae459b48a1811a228264bc2b506c5323e512890d034228b2645ca5315b6101c56b4c49989224c263ac3eb1ae5312652980f701da272404b8a1e97f709d456745598a821562568cad915a20bfc4c347ad89be1eb25cfc4611a992cee0dd8b9e836f0fd409340ff844600e407f8b3a815b07f405681b68233079c08c4b3b84462fea0d9c4dd03652ce60c381e2922b03dc48a497d820a25f20fdc22f03ce2cec32e81fb03a2088468d4b31857e353a2b3c561166115762b28b3888ff159c2ae42d38d4e16c2166c2d308fe0b32324c427084a11d2245c563191507a620f84b7057a122a0d9c22f0cba055c32481b2833307a40cc821e9673136c59c4c4389a63262616c09b198a310a609c127005a04aa372c14d0dc92f8e0058be308e9197e26d865e888b107c2224377857e0dda5fcc14d0dcd1a7e2ad869e975b0ab41454b9787be2b7a5c6c49d098a00a45d28d16846b08d45d64b7982f200f22f9c45709ae074c2f94afb8aae34742a1449989320d0255bc3bb0f35260e2ab8d871892150a3a1cab7021a260a107c18f041d18fe1198742888b098425b832f0c7d0e16222838494cb113c39246a9866631d43548afa8233028408c48dd83c6093217cc56305f1235e2908b128b4f0e441e645598ab212bc2298bd4888712bc22186350b4d22ee1f885ce916b074c36745c58d4e11c42e248a788ce146244ac10d130921ce155828c9027261c08489f48f6f13cc5bd47b589ce2dea3d6c5570b811e662ea85b0828305ec0a081b902b50c1e32083068f2b15342db4793948e293c1b989a48f2307ac10f4733808234840cd821c8dbb000461646b587722e5a350c19517f1108626284208d2710946c0466781ee34ea329c1991a3d008e0118ce08c9b15846cb44338a9610ca30ac4c51ac118362a586a08bd735cc03a812a8bd322ec528455d83ce185432e40578002015a243c5cf15ca14842468ae888fb0d4417b82f318c20b0466d8c9688a322ac1fe442186a2145a1bfc22f08f90c060ab830086ef0d1419040cb897a032a1afc01b06bd08460a08162829b05341b385ea82ab13d45bd414d829a15142ae81e70b3a34a435686a70c9e1a546098b05090e05541db8377112905561bf860c829b05542bb814d04220534210860d02aa23742288805076e235c20785d30f6d11460a6860d11ba108420f81550aee11441db88d7081e2edc2e988130bd2006406a80cf02c222d443981f7114d17a666583d305722f02228c14d0c1a10841bfc155170a1ffa108c79b079a0eec46b414d8c1a05542a2855d0aee079c2ce86930bd21a7432682110f360f341dd86b506ea05343d285450d261a7435a844d0776194c34a866716f20dfc22884e70986323c2894451971a1ed20a6c25b089a15740f3859d0f322f043c8879508a210bc3c9814d14c9147e1ef8ada842317ac3d2859d03ce157430685450d26194c675851f089a2de436e8d9b0e6608bc10846dd971a1eb42768b7b07021b7228fc44d076e1514216851f08a20dfc3da8d5f0ef517ae0aa878e829b05342f54d5f89ce325a1bfc57106fe357a5c6c45308a21eba3dac7ad171a1ed23cac795171a1e425bcc551098e2de21bbc22706ed2ff65ba820e97b7005c5fe463f857a18fa1afc01306bd055630685730bfe369c3cd860d0ae615740e08b1318a21e8439886db0f0608bc0c88bdb066601140aa879e9b4f1834321c57307d2173a306cb830f4d0c16117873882ab138c1dd840902aa199c22686610d69055627684491abe055413981b7060a190c3064bdb8aba114c6c48bdb0d692be6263855107761514327866115f1359e12d844d178131462b98d668cbb079c32e4af995f21ad25c6c41f18a2150a2e5c3e90b952e0e5c68b829b4b0cdc258850298a71a7434d85d508e2314a647c32d0811308e2748c228a87150c64747e186660cdc3f04da389be327a641c34b190536860538b949b3f1c3c0508804990f0d44643466b88a619aa32bc4e90cad367626f87889b37130c2f14629831e18a26ccc5fd0499365e26f8b3085f3079c11982f89b2b26d44d280ef01f6266462c88f68c573224127462989a618aa07fc0ff0c5135762ba84f10891322600a8013040d321e2628b6497eb105c687841881eb03d4486444787d6321c20d83bf170d09fe231857509ca09fc2234be983ba092a5c6c6b715d62fd228fc41f04c2147a5b5c01316d517762a28d5c89670644111803903a6082c2ee84b28c4b13c464442f988f60be2108c19103ce15742a283670d2a1894108820b01e62e3217ccbe9090a0be22d7c4e919e10be62d7820a8197089406542af891a318417c82af06c5364e00981e285030a0412c4b79876e15145bc4bf584462fd21b8c371195918560ab86250c2a07ea5b5c0a71ae5012600a804903250dde1bb820e8caf0d145b54445888a195a6c8c22708f9363e2f18d8d838a05fc0c94d8b998a026c0f582189b13055c2214d878aae))) (q (q (ReplayFast.packedGroup 6 0x8dc106437b8ab619e43308c2708820dec2bd4af781f22432563c3090f4d2b0e4ce80fb11e119ce0ad817d02fe163a219c2610ce610ca437cb6f005a073a3b1c01b17fd083e06c820e89b31364269876284ab0acc12a826c860b0c14119872d847a1cb2051c0bd077a2e6c051433f80de15fc2bd886f067d29ee212854f0a7d117e2b6845f0a9e163a351cc9509861a8a4ebc22b0edd1a8e2b684610d46090c5b449ab84562d024c3c4e90986144a4bdc4c30a2d008657b802092eb0adc1b2496f897e181431e803916110966160825892c3010436e80428abf12bc6228b4287a3157c1e8494d8ad616424a5c8fb125a0df4493494983d60b1a469c54b18f517260508b530b91232e03c81e29183022c583455d847a157231fc5a301c915760ab855c8b8f08f431f455d8aba2d1c326448582c230140bf85948903120424285c691670ad45be48ad929a045408689de823308c408c45f38a8217ca25bc4b71aa108d62a48234914b13a445644a5894a2292350c5a30d4122c62a28c1888871504221447f845e11fa137c29504dd0dae2b588ba85030dac14044b98a9612e223ec4c508f90abe24d82ae915b0afc6ac48a5892a2f7a304c4d10c11091e0438afc8303060412348a194aa2af40868986913b27cc4c2810914a5222608289489107040c4f9488184c22b0a43fc5210a4e0eb2437c0c7018a15fa436c10d0216252a348c9870d2227d2324c68d0c2910a632b8345057e13a42148427029e336412d832518e21852190c657115606241a284e9057e230c1908cf100ea0ab458e85250a7214b432483c711a60eaa434c31f063612a2428c3911811118e55b880f076a1c12047c0cd015602c41d1808e84af1a3c18f8cec828313144208851084e05743518c9b08c6050412b8c9c86bb0c2c02c805506c60d7401784eb19e9219e265854d0b2a090c57445438ab60ee42a14865835e06b453d486192ea25bc0d5897a90bf26d407b891c90b7001400480e890af01dc62f40a3817a028a42ac54d089a113c2c6856d0fa5214e0ca81c6909b007c5c481890b1d212e26084671a15118e26284e5069e118c28948479a6e092a422c4a705e906ce0c881b29087055c2ae44b383ce12ca420c4e5173d20f65b385d718ed20ee269823f1a3120e619b8ac69067134c280482f89861e523ccc7990d11205607680eb11ed1aa60ca8b348c8b27e44b089d68c5b12bc354457d818a26aa28ac0dd03d630ca21fc0150032340a1a0cd3308410ca62ab854918a615f2090c52d0a7204841d6426b892e123c639851482f7003c44b4121855232fa007c00f029e019c030826b06823334417827702f6213441d842b1086094421f81211066191441a8083020618b440a827b0652330240ac42b10860de41be884b108e104c15a80d3079d18b61a08067024220cc0078ccd00c220bc135817b107609dc426842b108610fc32288350206053c128805d106218b41be8847056a2e240fb883c8c8b3424425462d99ba0202090c0670682018441788a100ce0d0441a826b167a0d04033826b00c220bc0bd883b1072053c6668277109a10bc2158843087e10942138841020e1c6c090884a868301841a0885688570c44213842918cd0d066af826a84ef0adc59b426f84a209da135c06d1159053e4608c55118210942148cdb04d6059440a84250856053c6a7816c84d7205446088df112e1094214826b04de33240688883108d09be13588c111be1094214886904de0bac6d68846867704045e8426b867623042128429068209bc46088df04d6225c20382eb01ee21121a0c8970676101c40a88c111be09ac2128429198e3324068888101da211219dc8c1084a10a46d488c111be09ac44b864511be230413588cb102a21546d3833b112e031c430886f109e004431680ed06822194591887e868309ac1a080d1012e222a1a0c2fd10ce216c1a082ff09fa214c436885f10f301d4683486f99962302430c8df118210942148dad1992213a19dc897018e23041358425085232f4137801b05d63334008862d0676211407680f71101191602e8645199a009466b485590aa218442648559182332c46f48159182237c212842910de215440a8cc91099205646088df10de215429685250b26225c458826b11961094214826f05920bac4238845107a15e4203806f102921be212842b02ca21bc0bb8173029e2272437c165084e10ac459816b02be229242ac85510c3225c46080f701da21bc6c0888890ab225c460885501ee03b44308d8110f1215642a88970a5a14942c988b11182237c13588cb1b5a36bc4348cbd0036220e04b80ed110536be44b8067118215e4076826b084a10a465e826f00360b244408815884a109c008862d0682206422788149103219c04b88809b5b03dc44b4855912e230446f826b10aa03dc6634da79b4e230242ac8971182237c1358cbd0036025c07688549b570d54670486b910a03ac43548b1818e0314458464580de19126d4c2c904dd2cde21284270a222cda665c4250852332246cc8d9103a239e4738ccb11a1369e21282529a3b125c212848f084e11bc68e85169b2f30541d64d81810e32f404cc01b0131358617283e48b6f123c29285b6969f01ec172804282f705ec0de8b4e9abf00945d248d5839e23540e54c998a5a109421385251932163a46ac4270856) (ReplayFast.packedGroup 6 0x28a064c0c3018e03244cd4143893e125c1924033805a00cc0e541178032364a023c1430951002e02382cd0ad62f5c2a68591162a045c0058ca10b9e12343ca840f02920f3c00c88dc859b0b3400587a0808f002c3d085e5008e090c1668b150c521cc22b4c3670ad2305a314c1d3045e2a22166c7a70bca0b34023460f932a27e407b88fc8c1b28f44dc80eb1425051e00181468c1315ac26a85ce813f027c45c81030212255a2cec407143103c607880ed1339159e03a801e89df26944cc80ed11ed13561ff804907f912ce4e585671441112638380db0f9d11165188a99080e2a5a218c4d31b390cbe4978a1d01e2271a0f6c0750499063615f84ef0649050e0a1819d028f00040f64117808e08ac11084490966051c3b3818d0eea0cbc3c08b1518a21cbc08b86d4865f002c2248047028e1df41158767059b0884314418d808e11240a3800b0efa08ac3b38221038206320a3c00b0f42002c0238449096615bc2a6814715e6135419781c104c2152c1158221066e00e4166863b0c9610c4469844d18561ee431487d2865f0984202835b107210141ad8261029e167c4eb8789007216740c7832f088a248c44084cf008216d40bc44d589661124023822b0442002c3d7876d09aa070431487b289ab063c2ce87af066e12fc202835b0f0a0b3c26a82bd0c72233c33f4147896610142248146896712cc2f2c8a7008d12ce3cd8643008e088400584b30f4111262248bbf0f3515b60bf801e8acf03ac52a4449808e08ac00587a108921b6c110876918a212ce31487a68893040407287690262359220fccb70b210c160e8824c822f04c408b418d8c521e02023c5e50966011c2a68ae9095612542468b1100161e743d0841f060a2b1c636821d16c2166c26985310e6219cc0e9818d0c121e7c224844d0c1a19b42388d7f0ace1e0c6bb878e860b1794588879d04c2152c20f800b0f4215345d487690b3a0c142b181e70c1e2bcc2b7856d0f1e1e7c1b38d3911a5183e2f28b110f3a09840238aae860b002c023854d17521e9c58a83048407054c64282030b2917962a68ba90eed054609f81508b5f317429f8beb01d1135e5d483dc8973135c26a84d10e9112ce2a6824916462ea469080470345119607e80fb13450c163b487770e6212cc3d041a38346241451980fd1339068e33c80f9158506066358ad8816b246c4d980f7146d011e2a68ba9108e011c48e89b1136a03dc51c404780161e842a68ae917522c4405a8aef044606044238495008e1db410b8c2d0a622bcc1828465034603ec5124465924a24b41b988f6860b103c182890d085f03e447b4305834629a2023c54d175202d457782230302211c21783050782103c124804715c50c162a68ba9108e060405a8ae90496088c21781d1095612e41828ac709a620cc343842d88e22cfa182c24b0a9a002c574848d095616bc2c8820503a232843b984d3085a1aec5b887d308ca2ee418245af8b02092225cca6b034624d2217c54d15de2ba424a8b1117521134217858d10aa14c410b442f84e2103c5c089250346298a0e7c15f039d10b633785010edd0a2e00b801d03c509ae5038a1909fa288a05ac54d175202d20c0cb1102a6080c0c0420b847a08fc360416782ce1f74117876082cf08cc11e8740828f0f745f040b587ba2bba024c4f31941002e0a38b0900923254110800b031e12e431381e70415002e3bb8147085a012464a822b098613ec2cf82c902ce0bf41a488ab068a195c6c28243170e321405a800b029e22bc44f888f117a003c0b8829b0679002e2748cf71a66185466d8005001606720b3c82f009210bc36985fd196e059c5208ab5080e26f455982e50c1d059e2cf854d0d463254115842f08d61b4c2c08577009217f412184c3177e16bc43a8abd07f60a2c1bc84010202059c53c8a2714ea29b414c80c700da2dfa0b3c42f0da617f464a824310ea2efc2bb86a30092051c2168c850b3e2af41fd826b0a9a08ac23585810516100465b846d02ce1792135c2051a2e36ac135416786f214f433883ad00162e74136805d02cd17962cf854d0d463254115842f08d61b4c2c085770092051c2168c850bfa2efc43a8abd07f60a2c1bc8cb70a7e09540b3805d161d059e558891f14ba26dc555816701860a642f2491f852a29844de8ab502ce34f2338c53d03da02a41d6428b87320a2c5d686708da710bc2358bbf0a9a1b4c48f8b870499247e43a83fb0ade0f1c2c846d380922af22d7c46d0da60582217cbbf028e012464a88750b5e247c5b485950ade0fec217801d00320f3a217c42d02a610ba48fc203040a090c28c8867869e0d5400f442f955a2aec2178a5e8b5f21d44178bbf0092325416f82eb0a32090c4338b69188e15bc1fd89bb147e03dc48f41479612012435184c30f3a119c2f1818f08ce2f0412d884b028e20bc64a822103ce082c313896f0e621e7c3bb81b305be16ba584cc95114f08ac3b445af83a2229a024c5af04660122369c46b03ba2d941aa8428809316bc11f8875192a08ac351830500921b4a2d7c875192a08ac3ed8875192a08ac26186a30b5e11ac18284eb03ba2d946c68b0780ee10a22d7c22f10ea130c2f1875c809313ac6cd81dd08d60124214cb0f04990c8619084290b5d24564e48c4715b519e648a89ae88830d641ab8b0f0b2a1444126420d8322)) (q (ReplayFast.packedGroup 6 0x7340a482ed0092174c27d83d30e821d2437bcba10cf113f656886f6839b01241768149039a2e843dc43d385ca223a0e6c1cd00f61062176c2ed18120bb40678149114e0f3468783d305620bec5bd42ed914e052402485d311722edc1e6874905da016402984f309fa2eea176cd69114e05241e683d9082a012445c85d307660bb422c88ac917305240248bb719a61d246b948a78092334c0a488a709f60124457cbb70e3e1d240f148ad8ba62b4408486f6914f01242e9814909f60f343a48741114e1d8c3b948a797ea355420c46f78dfa1bec2ac86f6913322642e7485f90be28e23b1c2b5082a1d8a0f6c0711ae604ac00a86d303d91dce3b987ae913f22ec44ccae50a6230ba0b8c8fb01ee26420b5c17102d62962217c0fb085d223e20a835a9103002c1f14873817e02e44c841498092307a039c1870da501260248ca300e50126039804902921d245d04839926a295c07b89cc8f630fc4072477390aa03dc41c41498292103c6b4458593ca042c5444149879a0126039804907e203940398149004e0124207841307e215ac2d085850b121ec43b98d2a8f6316142c587b08b0b01cc02483f10826103c0a48873004e15ac3b985a111021614695488180e601241f88413081e052443988810ad6300c2c74881804e15ac2d080931692038c65080951a6a29ec44d48738292348403947b180e60124209840f0292316403c88308293012420783cb189101263d884fb029201223d8c7b11102162c44180728f6315ac2e6800b0f6221ca444c0f71221220e680824c815b08ec056488180e615ac2e688810f62002c68087e28f63002c3d8488180e622040a48c589103002c439c3db1ad121c6526892b01ee270a417ca3113be07dc5144073988e01ca0c9cb85032501ce41780728c130bcc2658be105ee0b04136407389f60f340a480730093012464b4073879a01cc30443cf81d603e450641d7857e3412039c3cd0ad605240eb8b1310e201cc00585cd079e2c3c15888728fc70f7c41846798f5e09ac33c80eb0fc50f3e1e6856b0b9a048c06783cf05622f5c439c3df1a6921c61e6856b03ae002c2e687b187be318233ac117049d13be27786750f61219663881228ceb13bc07580f71201018e33a806290c307e40fb8a9483e727b44f181f313d1022e2c7808b164120b62c588308cff294c55380ef143d13f60028872899b1ebc1358103099a19fc27e89f683af311c416411183ae280c4ef811114812156488893509fa24aa0ebc1d7142e042c4e941d7820e075a416c7b9105a103c1e64839907226a2426cd370da9211e18d8b3a87ab0f54422c0d504991d8e3b183d49073273427e89c2906b04144bf482d988e20b2418cad7151e13f4570482d905a20be20787b8905b18241f8882987ba1ee23fcc21f04591fa603a884c8fc31f8452947e3935213f44e6467f8cfe281a3f0c883143d1f7652689c301d6286238dc7b31459027e38d809f111222e236ac6d514a51ee64e48a5301d6287a33cc26b0f5e03ac4e141b18cf221840d88a868f6726a40758a068f5f2c6c51647958bf231ba3c2c49510891df662a8c108ee731543b640bb8a5a05e202ac0bb00a91db6247849f05e11d8625088d4836306c4537471f803a1c7a3a4c01700260f4a3a0c2b908ee1c7e00c83d28e37027c4e846d591ca265c07688f28da7035410346a390e220dc68f883101d620d233cc86510c1199e65d81428c8b1f843fc87e106621fa222dc64508b62682322c91901f603e4479445b8cce2422036c67900d91166155828e806300c402d432399aa04aa05dc003005e32ca05bc645101d01c60678cd480d32f9c29f406780ce01a2036c0b7131602ec4cd406780da019a034c06700e201a4483428d86460aac146445788ae1c7c229871a88ab116422d84551059185e30b8a9313d607dc53b46178c2e279c0f989e08c2f07d40fc8a7080e7333c1fc8072821f185c087445788ae2992146c4f3064e0c8c162828c8ceb01b433a419389ea064a031c0630ce919e605f867880c701c4031467f945a040c4f24109915a25fc520810913d90e9e1d383ac8afb03242be406b80d601bc48645478a8e203a314cb130b9e17342468256816f030405f80b713a9185e30b8629021a042c4a040678cfe019c037890e8cff240c0358a2a86570b1c195405f8cfe017c035806511d1017e483805f12c919fe033806f00c223aa087ca0312da043c4ef4679818a02e44c64675989e257c4b9454788a620a2291c8990a8e148a266ca19149a040c4f74435886a1332339c0bf0ce507260cb8aa50391018e0318964854f0a9c00f4673818602dc4ec46718172031c4c7436580f60d922f7c48f093e0bd217fc2ff174e17bc137416994e605a4541466d82e20802325c41105c61d8a1d3c11d074d17262b085c88c8b207419b83330fc518ee2ba83ac8c732f1c3508ca5129118a64e789f90212254230bc6170226041c08889428c2f191408281031289179647782ff124d138e49f82ff137d02b60ab8275015912c60ab84428917029c06b40af815e048a244c3c11699110603c8b3886b30fb4669435788820d5c1ac8675161e077c12643078782191a165c4b10cde18f41658d6709fd0b36582847103ce08cc24541fd810e3102056c04509c607f4056861709120c1a09ec13d0295028e04182a1156e) (ReplayFast.packedGroup 6 0x33bc192401181960042010c2fb0a2500460058021027a00441e2800f016e32840e08c930bca32bc385839105ee043a010c011027a00841e3856f078a2ee40b480750fd22f6402985290336087a0b4c00f002204f401083c5078e2ee41ef81690ca608845cb83911aee205c084872b0e5213641e8416988021a3c3a1870a827b004462383df027a31c46b4413d87be1f7c6808d6880d32c5c3b14021804215bc2ff806900430084065c011078e0f145c340218016003c1108821103e00843ea40b798a2070458a800b001e088440f84bd0a9220342d4870b0d5e19043f3875706061fca034c00b001e207c0078c510e16152406587d48023068403482210766004428c832d027a1e6a008c1a1016e0f142b780690022002c1f283c70aee003c11083b308da11842c58c85089a24545478a9b14ce05d4060830f02d218742b681610c2201740d441a180161e920b4ca9b151e2a040b482010c36180c300813903420c9c498825f18e2007c03d80630bcd04f63588c28802305742a784c10022334423440b780d215f428c8355078a10a2034c00f0f4100862a482f88023212c2a7843717ce2fba007c02100d22cf4212842709f6090c64c869308aa02dc0a78425084e13ec1bc88a3116e225c34988d102e603140078547066e00442fa88e2816f13ec64c82b50a5a14e41eb80cf0ce20b842158609076101a6034866d027a008427d800b045619c45ed8c4709ee02dc56f83f501ca21342cf84cb16f209c205bc4f700162f6c2cf85b5016e0e341fa884703ae0f7205bc3dd057e06ec59840698cda127c1c78069004213ec0058b130ce101a6336849f188e01a41c8813d0042002c05b8d0118e2048c20040b797c20ecc138821b09f602dc13789830c8906e617f89ac80d313ec010866d001619c4115859f093e0e3c2d988c1165216d41c8813d07ba100403486b304da06e4680886484db0ac416c826d0376216c3ef41b985f635042774069871a0e3c1c382b9051a01a4278844b05b206e43be406983120a34689857500d210f23a2c4f11a811bde5c881ba893f2b7c24f8c710c63311c314c62914a9127e33685b3027a127c56c88a10f360ccc36b449f82561f7c1cb838b093d09be318826f06661f9222bc457030919c6145811707ad19b60108243172e0e441ef89f3153607d455c4629939603dc49945e58b4215cc62886288b1f0f7c3dc42f78936123468083df05ed138e1ef8d6885c7138c07b85e4830b27dc52b858f144504f627d8021056a32bc09e818505c6002c11583d7003219b41fa80e48cdb039403e812b00a2078a171c021027a34041ef8263988e35a20c2c2b5019e223c1c88b96827b04f40c280d30f71061609e809d0f7104f627d8021056a32bc63482bf18ca0b8c16f83df0b3e16cc0058c4707ae006408b80cf037613dc3ef810f095206e409e8b51087a0614131463789a613443934631866e09ba2f6cb73035606bc4b844a38b660f7a248c49109460bd20c6c2870319061623784c9030900866cc802082d305d40b442ff81ee244a13dc8891351094652382ff1491008612882b5004217b2131c45710710946128802117b6215437b4251988e1dca008c5e1002218c431b825104c609ea010c0210ccf002c1ef4537910e224a023c537008d17d61c688c6804317d401088451a2918be60a8d688c130c543a245f59062008415a85ed908a0f5a179c08d188109c613882f28b1f17b44c44021804215f62c5824c8043008400587e28a4714a4304437787e2227a1b2c0bf0af90c9e25a8522861f030433642e78cce0c9a170c4970ec10b0605f867084cf0b0413342c589d20dda0a5c18302950a06162828084df1ff419887ea8043237c010839115bd00861e28b070b1e22bc2b783c506f200841378589049909be04f88a7070e1d0a010c2fd09f623844f98c4713920084040807b05c20d9417385f515962de4317830f04de2b3a443c8bf020e221a457c4fb078a318c45785a10ade09342c58589011635a2457c58f115d1d0e3a18a50915f100456f484981da2122453c74101c9163e1268cb7049a0354453824d0b1e0f14587800b00ee162c3f1482d99122e822c7c8af049a03542c788af105a0932457cd691a5e1f7a456c12b011a0032453cd1507ae0ad4418488f80160f5a42ac0d31a05163e68a883088d3153c234858e8d672f0435982b1181a2f9a3efc123072204a23b2c5211ae1008649889c9130a00844f94763953627cc0fb8a8080430084040474580ee325a24fc7410b3e16ba193c49f092e0c9a1cbc38f072e04aa3a0c5a318491c7e2d182131a7614fa304c5370a762302138cbe10562182413845c78b8e1c7c11787de8e3f171c3b241c7891a12540e3469783a61d1227eca1d138e03ac52844cd895e35d21e9c5f9043d0bb6680845a8437292c4e080f7125105262fc821a80930124669814884d72db452a41cd94a624c40768a1e829301240e684fb029222ba0e6c1490092174c22c81cd01a60ecc27d83cd0e82343c176826b012e2fd41ec8b0b099a0f4c62b84fc87a72edc6b742ed82921d240e680d3198609ae0a481cd01a6343c27d80490ba61d0442a87af194603b413541858572061423741cd829213ec02482ed039a2edc03c871f03c50a3615c8696839b052417680490ba613ec0e683d318e20a34172876287a7)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc276882707de1cdc11e8abc809b31c4314404b8f3602bc11387a10f4e134c257804b0ac601443d1879f0a82114c2c582210d15012e3cd80af044e013440084af00961a242ea806b84523202026c79b015e089c3d084af00960fe4343404b89a61e6c057804b065a0d341a38503161e0c12025c79b015e0fbc17e88c90836106419183c9188e013402583e3161e1aac164824d02ca07445d28871106613bc03582a3023601b46984051815e07ec3cd80cd07de145402886a91a4e056406f88ad05060caa066c7a30a8212bc11485a90d4e11c40668d870eb903362578541045216a435384710b861e9a057c0af0f3605543cd81fb015e0fc41b5889904660fc444c80df06d603340f6841a819b0fc45ad835319f635cc1918117019a0932119c3f103da08ca165cc89049908ce1f18416815f02bc3d240419a420102057c7a70f061e3c25c8ba2808301040218c710002004c05741fb8f3607ec11982cb07de2f1400582bd00862d8c3b34331829a2072166c14d10050af63a48bce84671e6c1658233057a0fc45ad87d4857b0dac1f885d30fa61f143e4826197ba1f5a119c2cb0fb608cc16581fb0f36002c3e487c5059a167c1b387d5098609841ec8be10b6e1f5c23e87d1076e197c3e984e5068109861b387d70f8615141db8ba30d72193c33083750af6096c130844d17821f42119c2cb0fb60b2c3cd81fb066208cc3e483d90fae0edc4c18be10fa108ce3cd81fb05960cc43e287c909a62e8c35d85330f860af43eb8d4304661f42198c7db0f8a1f242698bbf17461aec31e87c3057a0cc411984b70fa10b2e0fd879b05960dac1f885d302aa121c110814d0eb20f5440c44b1829a1fd2165c1fb00162e0c304423386620b2a107c00b0f4507ee10787d903f61e6c3db8232892728e448e80ed14190b4e6ca858110bd08ce1078b83104d083e3cd81fb0f6e07ec107879b044f0d2c1f78c8307c60b1469188c308ba31c4324420f84662084119879b03f61f6c11382d309261a9c582865d0ea2083c69342d38962349c06c82270926063c5fe423385a61f54119880089db01445ae8d270256329c66a801307c6097a169c2d30f9211fe114855e859b155c2b087cc83f71e6c0fd87b503f60b341168be8859b0b343ec82cd104e20143ad82230ac211fa23dc22908f50b3616687db059a1f2416687c50e7e08f432684b98d6e175461b42cd859a201c258c2270c0508ce1198d9088ff35e435b8aeb0cb907a613081e90ca222c223dc7ad0bae30e2211c557187d0c065c1874a83f71e6c21183010fb2207c0aa83f106d6174c40284b90eb61fdc411881b0ab619ac33b867d15d6176c30c815703f50c063cd8423060211fc3e5836b0f9a150463b86af0cf611ec0aa873c88f71f343e583f10ba611ea23fc36b10020fc40aa85d309720fc42e98155095e0124113841b065a11fc61c86af0cde13fc22987fe88ff1d3c1ea880a88f736243e943018f36108c180836b0faa05541f885d30fa611ec3eb85410cd618d463b447b8f8e12c439d43018f36108c1b5822707e22dec45d84cf09da13d42aa8301102e1d5c1eac1b31ab611fa180c227009212bc20d832d060215042d486af0d4e19bc58284ff08a619743aa4301895e089c2cc87f510321d640c8822f06021972169c22707a90b362b181e7044e08cc166847b05a518260a688248c070dfc3ae44238f4a17d421187a08beb089c3b444238ed20f543d343f988e22d0a1bdc3f919a507c66a381f106f50da621183690d2908de04b81a2841b08dc10645ef8a6216422f3c22b043214a42dc45e5919a1632032c06515ce31322cec7cf170620422c5c4af0a82310a1eac2cd0d4e320216dc043007a01ec63782db098a00ac178416982d20f522c1c81510b1160607e8af68adb168c460454790d62242278c8911092221226cc863111913264da8a3901d6283224fc9db1459124e1138c808923160c126446587ba2132078c60f01e2241407588f0816b119405a420d987e2bb4106446d84f628b217dc2fb154d1196232890b01f223d2191c323025111a63ca804288c327c455a81f5153111561608673133d10f621e899c8897053c12d85ee806f066c01b43638036004c1b143b587760ed43cb443d9272044c4c9427184e21b32215c59d140510a64868407125506060c08a5485ff0bfc51d82ff13fa044c4b3430b8616143c2848cee87a3043408989fe87630c7c677437d86fa041c4be437d942a04344ac435d83ba33fa1aac07d0a2225d219bc5870b0214fa193ca0312da044c520430f993a0d6a17fc2ff142204144bc42ff820e04344aa410b957a042c4fa42d785fe1e6a112c7ab044a1daa03dc07b05ad0bfe17f867e85af34442fc82d686072b6c4f9837d159d0bfe662845b1a5e322a17dca5301f2272217cc2230edd0bde372870485c301ec62c42d9961e092215cc54118410a56639858c851b0fec56e411592d604544ee4271829a1b0a137c4930936145a09cc14f04b6228c4548d4d027109b6250853b1a76087a05bc4e9068a02dc455425f8bd22e8427e421b89220bec6a0420189d225ea0d6c1ad035606bc4a741ad92a206b450241c1927e06b44d341bb899234920d4c497091e3474289407780ee0d720d0c4eb1b1d05a615c82b50a3104f60a7829f052a2312008c00b0022032e1ef88de816f) (ReplayFast.packedGroup 6 0x3bc4cc416b80820fac1ef815b198a220c6b4415b8f720af40e6408193be02044d2413d83ea05c209cc42b088a10a407681f513bd03a60c08b4f15bd02a620d8b4f082d017e20389c51435015e1b1809c808f280c128896c806f11144178617080e27c40fb8a7e8043149c29a852f0a72351200fc037008e09240208c51003e220c12681df014e2e1c02f81390456130c58580a901d200d402b802110ce0bd4158818082732c2c271405f83be0992023c24d03ba077c02f801f006e0104124812b182617ac1158cc50272011c09e834b088d011e274800b0986167c1c983890556215c18c82870352261c02384750aa214fa09ec05f0082007c12681dd0bd6130c3b282c5176904e61d480d704f10496261859f0aea13940cd405f803e00dc020805f024a0e4c1c482ab049a077c0ee81e1170e07bc5b58249025613a41888319045a06a414b871f0982154a092c01f008209340ee81e1024a31d464182c507c5049600f8b9680db0c0439d405f803e00dc02083a9198a035c12681dd0bd609f45c34057849208ac2ce401f806e010402b801f11060fac010c3dd1ad1007e01b8249024a08ac285824d03ba077c0ad8041006e047c00f8397070e0474441824d03be07840928cc500420924115850b0d32167c02f85af0b6635a202fc06d089609dc0bd813d02da17843008138803f00dc08f811d0082220c12681df03c20494662802100da0b24124822b0a161a640ee83eb09f6035c00f829304fe0d3c58b879b088a017c438816b067a0b8c5f24021898a0e3406b82a7163a219c0104125806e01041f5888309c6015e6628037806e31c42778041049a07740f080371616026c0db8056806f09340ef8041006e0fac09282659b42111a01bc24d006e34dc1698122806f09340ef80410252048c12487df014e2c2c1cd83a310ce00dc2cf85e70f36322c65c85b30a7e051c5d284ee806f09340ef80410246029c43381e1003e04a41d08b0b01521f7c124822d033209b45a582bb04ca00da15dc5a3098a34cc28382bb05d61ee2169cb0b09dd0b0650d80ed125900fe03c8141007d0af604e809b0567004c62d42a58ade024214fc5a30a56031214dcc7103890a5e2d18d628437112c3a0821a817b0b0405e4245974a0912146c39f073216ba144c2a1052e2b32141cc0f0da508ce17283dc817b19cc22a80bd1315089e638812a819303241138ad3053e2b02064c2a1046503061b280c9018109e613e8566841b17d414140c5804e0832060ca2f018203144cf40f791da03dc4b3423385360a8c5644227853a0a94562420d8a16312c05480e883df0f1c1e2801e83db109c3a241e99466282c07589ae81ef03dc49e405180a2171a0a8c79b02a207a4199840d0cc611c43d38d870f4507a63de881d0862327a0a8c79b0f1a1e2c2188ab715e100de01b800c827f054409f81ba833f05f459640a3880e028a0b4c7bb02d220720cdc4271a81024604e809b188e02420bbc2a10779050603c8794815f130c57485290e66092c6c581e105a501063c78041041e02ba020c0af00820c24028c14d0ed1010602880af001610141e683b900820a32028c0af00821e6c0fd805116822c443c1800b158e166c26f85bb191a362c05a840f057a1ddc3d1879d06ce152c1db81e90866067c48b40af8f1e1e940a08041015e05dc202819b076a08ca0cdc8750c5a1e820bbc0410f0505063c787a5008202bc0bb81410f4e0cac5d1414185921e342b0847f0f1205043c5854107721994204840b067e1a745f6869a828305045fb878682ef0104057819b02ee07b45d186bb0d6e1af431e85d50bb208343bf8541183907b63c087bf0a821ad20bbc5990f1a1dd43c5856109762ecc2a083b905721ab435386650812102c32a866108e20ce419a81330d3e15fc5b881770bbe07bc0fa863306d209e41c1419b815e1e0c0cd8ba30d761adc35e863d0baa17645f9820d0ef207b4260843708ce0a242f188410e5e15743bd41ed815e07b43c1420d8976089a0f6c4050f420ccc106419b8f021e0c05781ed033630a2106c3fb0419089e5808c3101f62bfa106c35b07c22b520cdc6af0c7a187a0b4cc070ede1cd432e8b75187101061bd80410f1d03362b1883c8083066c06684050f4e01042cf81690442083427485bd0b722c44290852507ba33dc6c288ab0cae077c0f085f90c2a0acc66d825317c5083611380cc82d303340cd87a7008215841a084e9080a1e8c1da81691b0a1cc42a284e10d020cb20b4c4c3057a1884496891d188e08ac2c18769041a05a40ee8730868303340cd87a70082089e2b087a11686089c35c432d8cc61a6c204857b065a11344c3430597061f52020c04104521e92020c0cd03361e9c17e87a30772101402082c90f4a15041dc85611852157c33286ad0816102416cc661067d01061f0804104c62b6a113c66105b2089c3d142d98f3a150c3d14233879a147a113c36715f1066e06683050466066c262800b045a22ac1a481e105b1066e20285a3098a13a415f800b04da22ac25481e1033600f4113432b8d6e175461b87a4860b002c066840507c2010449882bd80721dda141c2230ee108ce005878f0f4e1e8423f87a4844f0f7c51a41ed84521f02028c051045607ea066c79b00a207ec005822b1356362c64682bd05a501463cd80af0f6e012e057879b0096)) (q (ReplayFast.packedGroup 6 0xaf40338249045a16d46238b0b0042167c01b8063003e039423080a916262ec427a81db0a5a0ff4423810f08c5008615e801f01ca073400f83ff08020924116803700c603942d985b5017a07641ee80211616311c036837905fa167c15f809b000e10e43cd8121076201460878050817b00dc03180a9822e0272040c93514ae03b45114063803e039403184ef006e078402184c518e200f400f8093049208b42cf81790a5a16dc2ff8b4f080216741738cb880c700dc031822d0986167c00f82bd1616077405e8b850bfe33cc58b852d07fa095c17e8c47017e02a41aa830d01ca043c0a88461010215e4062844914450206040894b0e0903162bc83b9030902a600f80a8817f185415f868d016d02a6072810f08c202a422486e90d9608bc50b40bd806e018c11684c30b3e007c15e8b0b03ba039420083ff05fa0de4623859d0242095c05e8511068a043c0a8818508c215e42e38081124102f600f8b0b07fe311c200802100da2c5c00f80e50b3a1184054c17b105d018e15e80bc806f02a401b801f00c502f600f80e5017703d424940a9996e0932049c4e709d21002040c0390ddd0146054805080cf007c07281cc80c703942774037849a3224125824d045a0af401b85a1007a010c265806301761732031cb850006007c03185a101ca125c3dc822d18e2007c0728b4f0b660bac0dd808f08de043c33c870a80c733cc2284037803e1004049822d017e00dc00f83ff08020394116859f057a31c41bc82fd003e1ee42d98b4f00ce018c3ee810f0f36020405e805e8103280c4ef896d07e6020201bc01f0802024c11680bf057a039441482bd003e0ffc20080e50f7208b415e8c710b662d3c175822d006e0e4405ec00f021e010201bc71b027a05d43ee818d00c6132c164859f05fa030401b8d6d08de02f201bc13b027e00dc1cd83a30742050c29f4037806e1e6a05fc2011156344205ec67901920cf2054c46f08ad024e00f83ff08020394127809316220af433f8b4f040202a40c58c2a815311bc33c82f90991024e127801f01ca0834264807f81a210fc103407381a2081a036c2870c75019e1d08143011d01761e8896880a31cac5c186ea80831b8400fc06d00ba098c020805d00a2007c0338c7102d604a2036c01f00a20174020806d07b218c400581b680db010402e801f00cf002c14140418082014403382a500ba0f0400882fb00ce010402e83c107bd019e02e80670126098a033c09300ba007c039806d082a01fc65b840501aa04042fe820703060f8c164813502361dcc033883910e20a8c64788730931029e65b84ee812731c403fc05d00fe098c03f80a7003e017406a804100a2081c0c1807300da0efc6448b250bfa32dc20a85190ee6092c0958397072a07141c5816901be085438f821307c6154c0a28267115901fe00f882d014d01b602e8283003d017600f805100ba01b4591862880db04d402ec051015231c40208051003e03a40538ba11a023484697805d191215dc2b78667053e031469d82270496024c03680bd073a0cdc03f40bd8082007c1bc810114a635ac05f8124814f04a4028c0bd00820144053801f16460fac271822b00ad02f6053805101be037402085a3023a007c59183eb06f204045d08d011a4234bc02e8c89168a092c2bb856f0022024c5aa80bd00da047c2c38b1f024b322c56d8a5315ae0a245bf411f991601041f5807f90621ea2036cb8b0a3209bc262833704aa0bc2028c04100a2029c00f8b2307d6002c116824b0cce0bb2028c04107d6014400f80a716462f6c5d0806d003e01041f580a71646014406a83d717b62e8415882b5071e0e1c125822d1ad216cc2da821b07b901b6121805680a306a4116859f003e090c02083eb014e047c416811d16461e6c6b481210b6616d4036828d00a101b628581c5033632a2028c1a9045a007c0538b2300820fac08f882d1ad216d42d9811d0f360484121846d0b3e142c028852f1a82067c2f6873080a3010400f83f707d60fd4053811f105a2c8c028811d0a16052c0d48243191e05c41168d690b6a1e6c090846d1912167c1bc81010c7632a427c85ed1b0633e4036875700fe067419981d5026612a4438829305a9014602080a7035208b4261801f023e20b41218b231ad216cc09281a100820fdc053801f1646014431141a9803e029c41681479646015a053c0a7026b06a427740a7814e002c09a40a780820fac00f81350506029c644822b0291029e09a81a900820fac00f8865014e0e6c1d18c89040e00f40c3814704961e6c3dc859f169e16cc65c853e836f32240214135835204d402041a9996e007a0c5c18b1a5211e209ac3eb0b1d04ce09a81330be1066e2ba81ec82d734bc5e18d2082b707e453940f582b603d4501415b81de03ec4804151946205445044121824232e20a8c0ed122504f62cb8a30827333f402b4127879e03cc5014057824e217a023c20d0991007e00f804700ae18a2093c42f121a03f44d24057849a007c0238d010965011e5858cc5024d007e0b5824904560934005804107ea0fac00f8c510f36015c023811d1106188c0a8813d0371011e2cf804106f204040ad84ef08ca16cc5d28c7104660bac0a381230fbe32e43ee83a500be011a02bc04107ea0fac00f8b0b188e015c66282bd08c205ec09c8a4082f710a4076842a82db) (ReplayFast.packedGroup 6 0xca209fc7f108ba1fba09ec755047e117415c84b50ea504ee5b886b70baa307205fc54910761e8205bc563027501b63d3804b09121b6c1838c370d4e11c460d878280970f8c05f84050096106c05b806d0f49033627085c880db100c2a480cd027e01b4385870d190e04f4364413f90062004643874d027b08a4672406d805215242b087a1098a195c643844d02760edc34288db149e314c036810d130104ee3ac85c5186d02de4138029080a012c20d8403057e15244038711104a0edc2ad813b10421314643875d186e12f411a86ad0fb619542d18b3304e602da09dc825026731dc3568655070102fe014840500960f8c20d8403026613140ae88ab09d2326c0a080be826704cc3d2413584623642099c7a10f4e04ae269806b80d610b43534127805213a424a84a7024d04a624a849d0a25034637f87090e1603443864047970a13d40ca80470c0d024e2028092824f01b419241218152087a07ec87905962ef2056c4dd04ea02b4050815701f9044e06d87d881fb147403d40e984521c3a06ecb5702110226590808904310356182882081a3150463b86ad0cc21664268845303e2110a015cc150056043a064c3f108350316202836b00950306347802900ea1bda05ec6a708e216b2055c0ab06fa2804089896a81570df451f40a98a5217ba03fc8ad025101ee2b2838480870bb433f402991be238c02180290041010e021841111c5010e03d8043015201fc66280dc80ff010c247852515d2106c05486a3045601fa054c3d90052047a021c0bd057a010c68080a9004e00a4644803c808702ac02180bd88960f8a054c029092e109424784270a2e11bc46c40438052125c212848f084e010c680851708de239c3d0409387d6012a008c3c1002101ee20788e28087128429d87f8805300a46238ceb196e00a602180c10052151a021c00b07be238c0498043081e01ec27840438a5a14942c880a901a2025c02140a98a5a1494049814f04b614e424780c901821a8c208821b1101024e049840f11bd024e04980438942010c29d821e812702a4013887b0a4a14b42c68497091e340428b8ce11741010e29288df0a5a103c2c88cb70a4a237c296840f0b2201fc055824300fe02ac296852511be103c2c684110126125c2478517045a338402140ab89b2218c43b80f310b9010e5df8042815314b424b8425084e14942c6841d0b220adc13b82e108422f2a049c07f09e2103c35185250a5a107a03fc0e5080a0fac0fd407b818214b42928ca31646164203cc0790282010a039ccab0341009627380248063139c262806d17e200c2036c31b09d20c54677851680cf2acc2038ab480a307cc0fa815a808f07640e7403f8582293a01dc001016500de0438d688053053c12d8d211a5e1db2010c0c5004201b4074803b005216fc01f8529175200da01fc5a30e66087424e85f9028218aa01dc02904560082014c02901d201b401081490076323201bc0431a6e18aa014c02901fa01b401085a3006e258421f82dd05de2d7c03d88cb00e6093201bc0210b4601b401480e9023e01ec07e8b85169e00dc1268051179219e43d040378042168c036802901d2047c03d80fd05d630ec0cc8b4f003e31c403c8ba502821a640f1811707a600042798189015614a421d810f0f4202a405e83330fb900a6049802101fa01b409082ef05ba088400f8037048601e4014843f08021a840f14029803e008407e806d0b46050426782e505d603a4638813d007e049403381f5008e06fc0f985a70051011e06a8046806f01b4126807f049a03a4010819900da03f411085a3003e31c401f871b024a322423484cf033e0a6c01b8046824b0c9c086810712b5024e07e812100da2e3407e80210b4604840368c6f003e024a090c3e101f900ee01d8c89048901ee27384c500f634cc28b411f808634dc165411d8a62148a07ec06d01d20af43dc40bd817a1c52033c067101d03d64418bd3021103a6036882d11050376427889701da222a065c2e9086900c62548869006101b603680cb0175035611e86e28197008411583df00da0732064c83f106e223407e885c806b00d407140c58a76128401082170456032a060ccb5112101b60368147049201b6662806c817b203c36587170be61c4a054c6c50dfa1be437d85f30de901b6010822b09c5019e38a8717099a1c62031c42b1435017e53e886113d9016e283850d19f10166264812702da2692028c01b003a081a023c6cf0da235ec366403f948226f40758a16806f06b40e081ab035e03ac4ae402b80b61b7402c40258a3217dc28b4021803e039401b8021048602ec01b8021048601e40128043005631e45d488d7088100ae00f80e507be19fa012c03700f20084121801f01ca100401e85f90086000c0008b210cfe0bbc012859f1752149401f8c2309ee1102012c01f01ca011a007c00f00910086010801f01ca13bc124802100c600dc5d28d37000a00ac116859f099600940288be10b6e34cc27a84f3051632bc2fd4051806e018c1248021004a007c072807900be01443cd405f981e0f345d881e280a334dc1758b4f00531f7402f8792804b007c072840107fe1ee469b822d0b3e132c5d28029164e0bf400182c9004a01e400f85b3169e0bac692805107220e840eb81e302ca11bc06480c10fba1e4c037805f1a6101461bc80508043))) (q (q (ReplayFast.packedGroup 6 0x24ea00cc7070c1a0084277810f07220bfc1d1899510fa03cc2a6801881e70f941b982eb141d03be07980ef01f22652096c177077a0a7414c83e51ac20bac55f409198a2012404841278d56001c47f409187e204b420b4041857e03da015c01f00562b1c1158baf041e01045e381e50db61e7411f837080832ebc01581390f3900ae09d89ab0f3604ec26582c904562b1c005802b103a010417e8133077615142ab875709c2049c2e04041808204c46d187f2805726ac115800b0b3e16e42908529003e00845e383210122007c0108141025e331401540918122050655489cb01f2295209dc141028a031409d822b0f4216e42948733045602d20a2c22b0b7e3314690845a82830f74005802115bd04ee623800682732b1c1058cad0d7614cc2568afb156e08ac5a08d430d2d026e5858c47013a026c1d6801b179904be1e6846315b903ce4fc80f31339049e64f86b905b2049a096cc510092001a095c3f101b503861f483ae819301b41a280c901c21e1203dc07b01c5024e1f88092808f139c02340d196860342093c3610b8103ee45a872881c3094c09340d984c6107206ac4f70c0d019e0338a408147290441a8a168143052c6cb4095829e0382014c59f09860282009c2b700260b5401483630c960c4c0234065945a028c5038065151a328c13d80951521028e0328a8d01b2311c3d9409980020262032ca910766007c0968a8f00ca244424f812f01f62a140108ce901a901965478a91012a281c3d98b4f1516007c60a89e518e225dc548812b025a101c15080a306f20ff417e80650592258204aca8f003e04b462081fd012a26a407c8a850042035625180d4825f28b413d8b23093d01de18a8076825b2a3c0968a8d081e2a42096ca8f0766001a095c585049a0cec0468a07020e2a2208fc511083900c61e0800b06ae00c2064c4c509d2032445540318062107207fc14d0e49037e02486f8813f0f6c04f40db800e105a022c40f008903560a0856b0ade0ffa068cb71102d03361df83c3170d03162078006809b001c20786db181209ac3488ca3009902de0be8d2c815f12ac2a0844d17a9029e00383c1014e02bc02487a6815f04ac053c0070782169406280a7000e103c60f83cb07920f0460480af104220041d983670eae033438540af9772092c248824d0b1202bc135870a815f0dbc0a040a7800e0f2c1e48415170e15f428d408f904605343ec4081816e1b5a03fc3310fa9016625887c48033023c2c84007803e00640038038807f002c09f40398ed200260a6820e800f00641848019000e002436d87a707b2002c3b487770472036c27d87a315ea00e425f8223031e03fc2ab8627025e04b4581863d0c0a120c27082d1034a069c12e816e8013006400383d9045602ba003c01907b201fc02c80e500161e8c00580d10b6a16cc5a784ef007e029c04e809b02a20024003857904d234fc04040d19a2202ea02cc07f01a208ac09c805881a308ac6628cb7013a2d8433a407f87b201fc3d380d117061f0a068c7a7083603545c1800b0fae361c35d86b90a6618f432786611a861f4426385510bba1f2416783e70f8901fe00583d90456047c6c58056803300c409d80450032101462881fa8033055420885d318020dac62883771176084c10a8cd316b6037c290852f19f60c8c00d801906be0a3c23b816105be09646a4807f02a60512022c04502ca00c4208813b02d22d6c2088bb71756174c321816b01ca02ac068416b8ba622645ab869101a105a60188411183e04ea0b2c0310822334c09dc01f0276011601883e308220d0c1a982e50e1e295449980ed008904ee3d38549027604f20adcbd30499055e04686bf17a21a92014c0290a09016e014805a829f00a414b414b805215b20a4c02905b5051e014830e828700a418540e1805203820a0c029114d04d60148846811700a40454133805218e2089c0290391023e014808e81fb00a412b40f780521a8203bc02900ed03260148d32814300a4611407b805233e203cc029038501b60148cf6809700a462e4047805212a2022ca2114aa18a45de8c15102500c6023804b07c6106c1f880310e1e1f640898045029a208a022c3e9100a0fb43fb87d907e21c3c58a807b0eb500c620d806d07e20fa408c813f00520fa41f683f10b42028409a80fd0fae1f142738c87084200c41db80c900f2011407b4119859a1f2207ec549026a1f5c09987d481931d3409a873e80db106c1f483f1162a17d406485f500da1b9c37f837f0d910326014841b07e203942d084e7084208b403c849280db0324400874d00da1f22064c1350ed101ee02281910231011e02580c9009603f420d83e9100a0d9c20d83e9100a0fb43fb8653170a206c6cf84db04ea01ec0ab875b162a011a07ec0fd009503de4a38b0b01ed03f636d8b850ca6106c1f483ed0282011c0b180fd0fda1fd43a387f1076e08ec0ab8a7882832e1458a84850f0603f63cf8c370d5a19542b4874d0476302a05bc6d90dbe210c360406d895e08d2023cc3b01fa011a025c7a500da1e9c05b804b0836024c386847b0de504fe5fc870c827b007c36d404b8c8e012a05bc06d0f4e012c1f180b7083504ee60e86a7017f11c433440b7817e321c1f38549016e04ec09e82410846120415c86bb0d6e12d430585d50b56088409f81b503a21464127844d03fe) (ReplayFast.packedGroup 6 0x32845c28517004a14640bf81c6800b1014321800507e2173c00a81fa800b190c1ac80070bfe001404d8b2f00fd001600388750bfe0054002804504e1001e0038b850c860d6401e4045970a2c5c5ad80c506b21a3c02d403d80e21c2a003c0910c86012406d86430092022c02286430092001c3218b851a1a031401e830300dd001e3218049010a001c20e8d2f1ad10216321804901b60fc45c28085013e194c591816300a1027e32180490f62036a022c6430092027c1ac8101008a010c5ab889c8137040404d409f86b2040402280c50b9e026e021801501c901160038044812b2f4c3c88bd0811b294c44a8ab880e320043ab87f3015a205a02dc0010361013606e8042802b025404783590ae2013427a819502aa0054329805a809b023c1ac85710ad615cc02683f1025601c46b98c8901190136047857316ae15c42b5808d164632245d0804d1ad1025604785710ad614c46198377043e226410880c5007a07342fc8c8900a1023e043856b004102361268089962e014202dc15f10dd005600a81d91a950026004805a810f00245cb40838012023a040c009019501a6004806880c70024031407980122e3a035c0090459019600487c0800b1c34032806b000a01bc03c808303a60202041c0e117f101e638180e100f1020636385d105ed01be1f486fe800b0edc032806b0102174c041806f00f21564002408380122edc07d408180120edc1bc806b018a020c0408728810701ac06283b706f201bc03c808180922b6a037c3b706f22e141ac806f018a2b6c06f837915b6012422c8bfb0e4501be0048b8506f217440378c390d5e19ec040406b80c21c345ad84e70b96031437f83b70ab62b6c2098519015e145a030c0090e1d01165d5841c806300241f3804507d60184018806b0c5e35a4123810880d7315c07a403180120fac1f483e70e1e1c4437984df01061c34018806b0e15020e004847b0e1d018600483790112011404389f3143e020c0588985080a294c0308cc1017204da044c009010e01143f0408780120fac022803c80ff184c088402b8ad601fa004c00900561da201ac143175600d466f407b9aba18940ac828480f30534375400d85020032036c6590ad1011e0858a54807f2e6406d403987be007c01f820f0f3604c455b8039081500fe015803e807300e405f866280732b1c01c403589d600d2021c125014500f660a87b8806b065c0898079039500be00a80b680532c8c044400581fe1f4a000c029188e00140008d68800b007c0f080010052215468084fd03c217e469b803d05861314017800100520014005802108260334178889b08ba0a444528402805f1684023402983be002c0148021000210745ca801f0a1e0d446888509005e010c36a82430c7e035c0468035012900be00580290042000420e83511a2233140e6402995be000601480010016026c31440298016026c68084b30003000400f8c47000e1c1c005809b0302002c04d8029169e24cc51080ed14a900a6014801f0c7d00a66518007000202cc005809b194606042878509010e007c03d4001800204040ee800b013633fc45040018016026c055809f0202002c04d81dd03c2014c3478003000200bc01483e10a6e01b204fc101000e0334026409b818a0082049c00b0499022e003841c80bb0db41d6405b845a02ea005c87503c2077c005805d0cce016a009c411002501d607781e880bf0c7c02f406f803e03a2034c0c507bd018e06283e0808b024c022405f80ea04d202dc0691ad201a403181e103be002c02e805b110634dc638805f019e048c26a825e80bf13140ef8b8700be0ac469a8cb080d3018c0f081df0016016c0ee8ca701a6338c420806880c7002c2ca8511191607840ef879b00bb1aac003811f0b29002e0ef81e100ba049c0f08b0f08d60174094824302ba002c03182170a5214c404583df0085018e12180ea80bb081412181df00162e54459886707ca0b5a02dc1df03c2002c2b781ef00b6090c587820508d60a54341852900c60aa443f805d041a08641d38bd280c715bc0f081df03de016c10282950a520774587846b0d06090c5c5820300620de40058129042e026c037806300ce2a8c68d82090e5901be2bb8167044a2a745198a9f14b62a84063806f02e6355a04dc01f17a60eb41d5827d0801016e0ef81e103de05742ca8c730136016c04f8cc50915027e66280d7014a038a04dc00b049208b40ef81e103de1654288850719ce02a4674856f171600c40ae81dd0016087c06180f301360fd4252831d01920e841ef809f19161c1a04dc09b09dd03ce15283df065d03ae00580ba80bf2c34459859480a3014402f40c38bf2052205dc20d00b902c663881cc80bb02c402e82fb018a2aa2058c05d05f62aa405883df0a9a0082059c01f0e0d0176662805c8163135c1ef405d988e02ec5538b4f154e001c551879a804706f467f40198046002c00c83df14250066383801901e23054520810301da23e200cc70718e20174055810f003202c415980b280bb3054087402380421c1c0558707004631c40784023982a09aa00cc707021e0e4417f84ef004200640058023020e043449b895707ca0dcc17589528047002c2bb810f07220bfc1d08379087a030c1b9805d025a0f946b0865b05d62e4c52289fb12c6008c521401994821c1c00c80eb020a)) (q (ReplayFast.packedGroup 5 0x22a00ac003003e013436d401189ee15bc002801101aa00cc003831d00b9003600f8195000600f40cc8b61043e008401583ff000a14a4298853d03d613dc06a82c701ee0034008885318e2013c18e85e5014201ec00a80250da9013611f80648097007c63882f3005f007c36d800301aa00ac017404982021a4460a80b4808b007c68480c51a5e35a436d8c150211010e062803d8db602ac0218c150079010e63884ee807b09ac36d403b8db60ffc34840399646093201bc6db021231c401b8afc806b0404105823b0e7100be4368114801f17f4007402d80ee026466f402b880200c4201402781261e82000c0010f41009627d8080804713ec08b401596ee1e82007c5190f41000e0078015000600842e7401d830e00ba007c01f0ad6003c0018d7c802f0924002824c801f003c0358c1f07ee003c0728003007219fa007cc1f001e0e441fb856b0b9a127443a8b8502ae0254090400f80062e1443a8c1f07ee005c00886530ad61734279849d091a2c4c0028163049a007410f85290a7a16341d682ad001d00760018613007206c444e86c8802f307c1fb856b000616846018c350096038c0138039049200a422d400f8b1a0eb45e58b2b1aa5002e648824c800f046c0034005800a021c121806b001e168c080800b092a005c088821f10a202a4010401798e2008c034862f00a1003e01c808c8017017c06040058002007c110800b0e1a0184007870b095e005c3cc80050e4e18dc03084af0e0e090c0e885011b4a113422786f10b2a1c840088c7d18122c64028401780161c34030800f0e1612bc12181d1002e1abc353866f08e220cc0688b71089a1c040088594802f01842578c7e801f002c38680610486117c00784af096a1c72007c00f00c2088437080bd0b61003e00286e28017002c0434005810e0014005c57700410016002808f1625001600f8b8503a20884007800b19e6001400b86cd0e4a06cc376401783c201341ae805300760442007c01f003a005c386881d001e009404785cc804b021c00f85a1091a127424d84f301fa010c6808039191601f41578146802f007c5c280870486005c4288088803b007c5c28243101e1c1c65084f3003a004400788090ebe20ac05687fa803b2e1400bc94d0b2a153c0c4847303c50036027800c800f00b45ac4005802a17fa001c01d000a2edc0aa8b8506b216840ee801700e6001c01a8cdf01ce071c0018ca8803b0014589801509ea32840aa813f000a2c4c00a855509ea32845c2864306b200ac04180790232152402c8367003a053440c81e700d9007613087d2802f00140aa84f5170a0d6400b801d00aa064a003c00509ea) (q (ReplayFast.packedGroup 4 0x3400280010016001c00180231a0208da001c011001a0014007800b000e000c5e381d90a5214c40ca81010b4634040d18049182a2c8c6518097113a164c00d8063002600ac01d8041031a0c5a008c00d000a002c080800719fe06546808c2d0345003e006800700422af2006c00d000e2ae2006c0c5000e2af2005c1010016010c3f08101182a001c306400b8202001c00c8131147a040401e800d0002008400380190b46002c013800f00cd0036003800d000a2d8403a80230139003600385a30016001c08080190262005c03385fd0f5d002e080803d169e03c460a802d021d001e0018007006a04f2003c007003e06540058095002a005c0068011006200f2005c007003e1b6c005800d002200f4087803100490046680803f008a0362006c0c50099002e0038005002e2d84680802900ad001e003800b0006007c200824b000e002c00f800307fe008400f86530022003200acb571879002e00f80070db6065400b8095008d001e00a801f001600f400380a70039001e005801f007a00bc0038032805f002c00f803d009600bc60a85e8801700c400f800b005e00dc012404d807e00f200ec01f032a036c126801d0da500fe36d803f008d00de062801f006d00ce00f80470db5009600f8195000600f410f8c71018a100c36a8315023a) (ReplayFast.packedGroup 0 0xf86db00120004005810102b604240058001007231c400386228003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17473 : (runProg 6 (evenMask 217) (s17473,get4 s17473 0) p17473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4281 u26 26) u45 45) u90 90) u109 109)
  have u66 := (R (R (R (R Z4282 u26 26) u45 45) u90 90) u109 109)
  have u3 := (R (R (R (R Z4283 u26 26) u45 45) u90 90) u109 109)
  have u67 := (R (R (R (R Z4284 u26 26) u45 45) u90 90) u109 109)
  have u14 := (R (R (R (R (R Z4791 u26 26) u45 45) u78 78) u90 90) u109 109)
  have u22 := (R (R (R (R (R Z5080 u26 26) u45 45) u86 86) u90 90) u109 109)
  have u27 := (R (R (R (R (R Z5319 u26 26) u45 45) u90 90) u91 91) u109 109)
  have u42 := (R (R (R (R (R Z5374 u26 26) u45 45) u90 90) u106 106) u109 109)
  have good : Claims4 f s17473 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5792 u45 45) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z7304 u47 47) u80 80),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R Z2451 u109 109),Z3489⟩,⟨⟨(R u1 Z389 1),Z6270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1802,(R (R (R Z7629 u46 46) u64 64) u128 128),Z1802,Z1802⟩,(R u53 Z2725 53),Z3806⟩,⟨⟨Z705,(R (R Z6778 u64 64) u128 128),Z705,Z705⟩,Z1990,(R Z2881 u64 64),Z5024⟩,⟨⟨(R u68 Z1008 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2212 u47 47),Z3087,(R (R Z5362 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5834 u45 45) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1500,(R (R (R Z7396 u47 47) u64 64) u128 128),Z1500,Z1500⟩,(R u57 (R u53 Z2518 53) 57),Z3589⟩,⟨⟨(R u27 Z512 27),Z6394,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u4 Z1836 4),(R Z7739 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2748 117),Z3861⟩,⟨⟨Z749,(R (R (R Z6855 u64 64) u95 95) u128 128),Z749,Z749⟩,Z2024,(R u121 Z2930 121),Z5046⟩,⟨⟨(R u22 Z1088 22),(R (R Z7078 u46 46) u80 80),(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2233,(R u121 (R u117 Z3142 117) 121),(R (R (R (R Z5393 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R Z5994 u95 95),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,⟨Z1573,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),Z1573,Z1573⟩,Z2634,Z3684⟩,⟨⟨(R u4 Z560 4),(R (R Z6626 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1903 117),Z7803,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2780 117),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z6901,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2056,(R u57 Z2947 57),Z5228⟩,⟨⟨Z1165,(R Z7159 u46 46),Z1165,Z1165⟩,Z2274,(R (R Z3232 u47 47) u64 64),(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6126,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u42 Z1729 42),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2697,Z3756⟩,⟨⟨(R Z646 u78 78),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1963,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1963,Z1963⟩,(R u53 Z2821 53),(R (R Z4948 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z6937 u80 80) u95 95),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2080,(R u57 Z3011 57),Z5297⟩,⟨⟨(R u96 Z1228 96),Z7221,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2398 u78 78) u109 109),Z3352,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5798,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1450,(R (R Z7352 u64 64) u128 128),Z1450,Z1450⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3539⟩,⟨⟨(R u65 Z421 65),Z6286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1813 u67 67),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u53 Z2735 53),Z3827⟩,⟨⟨Z710,(R (R Z6789 u46 46) u80 80),Z710,Z710⟩,Z2005,Z2895,(R (R Z5031 u45 45) u109 109)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7036 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2217,Z3094,(R (R Z5369 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5838,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u22 (R u14 Z1520 14) 22),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,(R u121 (R u117 Z2550 117) 121),Z3595⟩,⟨⟨Z532,(R (R Z6446 u64 64) u128 128),Z532,Z532⟩,⟨(R u68 Z1851 68),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2752 117),Z3874⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R Z6870 u46 46),(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,Z2028,(R u121 Z2934 121),Z5052⟩,⟨⟨Z1129,(R (R Z7117 u64 64) u128 128),Z1129,Z1129⟩,Z2237,(R Z3180 u64 64),(R (R Z5399 u26 26) u90 90)⟩⟩,⟨⟨⟨Z315,(R Z6014 u46 46),Z315,Z315⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R Z7473 u64 64) u80 80) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,Z2661,Z3692⟩,⟨⟨(R u4 Z566 4),(R (R Z6652 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1924,Z7810,Z1924,Z1924⟩,(R u117 Z2785 117),(R (R Z4929 u45 45) u109 109)⟩,⟨⟨(R (R Z888 u2 2) u26 26),(R Z6913 u46 46),(R (R Z888 u2 2) u26 26),(R (R Z888 u2 2) u26 26)⟩,Z2062,(R u57 (R u42 Z2952 42) 57),Z5263⟩,⟨⟨Z1178,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1178,Z1178⟩,Z2285,(R Z3237 u47 47),(R (R Z5551 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6150,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2707,Z3762⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6716 u80 80),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1967,(R u117 Z2835 117),Z4972⟩,⟨⟨(R u4 Z976 4),(R (R Z6942 u46 46) u80 80),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u57 Z2097 57),(R u57 (R u27 Z3015 27) 57),(R (R (R (R Z5332 u26 26) u45 45) u90 90) u109 109)⟩,⟨⟨(R u121 Z1279 121),(R (R Z7247 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2433,Z3359,Z5687⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5822 u45 45) u109 109),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1473,(R Z7365 u95 95),Z1473,Z1473⟩,Z2482,Z3548⟩,⟨⟨(R u65 Z428 65),(R (R Z6334 u46 46) u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1817 u67 67),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2739 117),Z3833⟩,⟨⟨Z717,(R (R Z6828 u64 64) u128 128),Z717,Z717⟩,Z2010,Z2904,(R (R Z5035 u45 45) u109 109)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7052 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2222,(R Z3101 u128 128),(R (R Z5384 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5958,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 Z1565 27),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2581,Z3633⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6514,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u68 Z1859 68),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2756 53),Z3878⟩,⟨⟨(R u14 Z762 14),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u14 Z762 14),(R u14 Z762 14)⟩,Z2033,(R u121 Z2938 121),(R (R (R (R Z5200 u26 26) u45 45) u90 90) u109 109)⟩,⟨⟨Z1146,(R Z7133 u46 46),Z1146,Z1146⟩,Z2241,(R (R Z3184 u46 46) u64 64),(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨Z327,(R (R Z6028 u64 64) u128 128),Z327,Z327⟩,⟨(R u1 Z1663 1),(R (R (R Z7483 u46 46) u47 47) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,Z3713⟩,⟨⟨(R u68 Z586 68),(R (R Z6670 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1949 u46 46),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2807 53),Z4936⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z6923 u95 95),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,Z2070,(R u121 Z2977 121),Z5284⟩,⟨⟨Z1182,(R Z7184 u46 46),Z1182,Z1182⟩,(R Z2291 u106 106),(R (R Z3261 u95 95) u128 128),(R (R Z5560 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z6168 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7582,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2714,Z3780⟩,⟨⟨(R u14 Z657 14),(R Z6739 u95 95),(R u14 Z657 14),(R u14 Z657 14)⟩,Z1971,(R u117 Z2845 117),Z5001⟩,⟨⟨(R u4 Z984 4),(R (R Z6970 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u42 Z2138 42),(R u121 Z3036 121),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R u27 Z1343 27),(R (R Z7286 u64 64) u128 128),(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2437,Z3422,(R (R Z5727 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),(R (R Z5829 u45 45) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1496 u95 95),(R (R Z7387 u64 64) u128 128),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R (R Z2504 u80 80) u128 128),Z3579⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z6348 u64 64) u80 80) u128 128),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,⟨(R u4 Z1827 4),(R (R Z7726 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2743 117),Z3854⟩,⟨⟨(R Z731 u47 47),(R Z6844 u46 46),(R Z731 u47 47),(R Z731 u47 47)⟩,Z2016,(R Z2910 u128 128),Z5041⟩,⟨⟨(R u117 Z1067 117),(R (R Z7067 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2226,(R u57 (R u53 Z3110 53) 57),(R (R Z5388 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u22 (R u14 Z248 14) 22),Z5974,(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,⟨Z1569,(R (R (R Z7452 u64 64) u80 80) u128 128),Z1569,Z1569⟩,Z2608,Z3671⟩,⟨⟨(R u4 Z551 4),(R (R Z6532 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1864 68),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 (R u22 Z2760 22) 53),Z3883⟩,⟨⟨(R u1 Z814 1),(R Z6886 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2045,(R u121 Z2942 121),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z1156,(R (R Z7141 u46 46) u95 95),Z1156,Z1156⟩,Z2248,(R Z3206 u128 128),(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z6100 u64 64) u128 128),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1706,(R (R Z7500 u64 64) u128 128),Z1706,Z1706⟩,Z2678,Z3722⟩,⟨⟨Z599,(R (R Z6686 u64 64) u128 128),Z599,Z599⟩,⟨Z1955,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1955,Z1955⟩,(R u53 Z2817 53),(R (R Z4943 u26 26) u90 90)⟩,⟨⟨Z956,(R Z6929 u47 47),Z956,Z956⟩,Z2076,(R u57 Z3001 57),(R (R Z5289 u45 45) u109 109)⟩,⟨⟨(R u96 Z1213 96),(R Z7197 u80 80),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2388,Z3337,(R (R Z5564 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z372 68),Z6250,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1788 u3 3),(R Z7600 u95 95),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2718,Z3787⟩,⟨⟨(R u14 Z664 14),(R Z6755 u95 95),(R u14 Z664 14),(R u14 Z664 14)⟩,Z1975,Z2857,Z5008⟩,⟨⟨(R u68 Z999 68),(R Z7004 u95 95),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2189,Z3072,(R (R Z5357 u26 26) u90 90)⟩,⟨⟨(R u27 Z1358 27),(R (R Z7298 u80 80) u95 95),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2447,Z3456,Z5732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5793 u45 45) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R Z2453 u109 109),Z3527⟩,⟨⟨(R u1 Z398 1),Z6274,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1803,(R (R Z7642 u64 64) u128 128),Z1803,Z1803⟩,(R u53 Z2728 53),Z3808⟩,⟨⟨Z706,(R Z6781 u80 80),Z706,Z706⟩,(R Z2001 u47 47),(R Z2883 u64 64),Z5025⟩,⟨⟨(R u68 Z1010 68),(R (R Z7031 u46 46) u47 47),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2214 u47 47),Z3088,(R (R (R (R Z5365 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5835 u45 45) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R (R Z7397 u64 64) u128 128),(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,(R u57 (R u53 Z2524 53) 57),Z3591⟩,⟨⟨(R Z515 u3 3),(R (R Z6398 u64 64) u128 128),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u4 Z1837 4),(R (R Z7758 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2749 117),Z3866⟩,⟨⟨(R (R Z752 u80 80) u95 95),Z6857,(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,Z2025,(R u121 Z2931 121),Z5047⟩,⟨⟨(R u22 Z1093 22),(R (R Z7079 u47 47) u80 80),(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2234,(R u121 (R u117 Z3149 117) 121),(R (R (R (R Z5394 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),Z6002,(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,⟨(R u96 Z1643 96),(R Z7461 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2635,Z3686⟩,⟨⟨(R u4 Z561 4),(R (R Z6628 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u117 Z1907 117),(R Z7804 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2781 117),Z4923⟩,⟨⟨(R u65 Z854 65),(R Z6902 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2058,(R u57 Z2948 57),Z5232⟩,⟨⟨Z1174,(R (R Z7162 u64 64) u128 128),Z1174,Z1174⟩,Z2275,(R Z3233 u64 64),(R (R Z5524 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6130,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1735 u2 2),(R (R Z7545 u64 64) u128 128),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2698,Z3758⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1964,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1964,Z1964⟩,(R u53 Z2822 53),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6938 u80 80),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2081,(R u57 (R u27 Z3012 27) 57),Z5303⟩,⟨⟨(R Z1231 u86 86),(R (R Z7226 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3353,Z5660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1469,(R Z7353 u95 95),Z1469,Z1469⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3540⟩,⟨⟨(R u65 Z422 65),(R (R Z6290 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1814 u67 67),(R (R Z7677 u64 64) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2736 53),Z3828⟩,⟨⟨Z711,(R (R Z6790 u47 47) u80 80),Z711,Z711⟩,Z2007,Z2897,(R (R Z5032 u45 45) u109 109)⟩,⟨⟨(R u68 Z1016 68),(R Z7038 u80 80),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2219,Z3098,(R (R Z5370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5843,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1530 96),(R Z7428 u80 80),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3596⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z6448 u64 64) u128 128),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u68 Z1853 68),(R Z7771 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2753,Z3875⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R (R Z6873 u64 64) u128 128),(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,Z2029,(R u121 Z2935 121),Z5053⟩,⟨⟨Z1134,Z7123,Z1134,Z1134⟩,Z2238,(R (R Z3181 u46 46) u64 64),(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨Z316,(R Z6018 u47 47),Z316,Z316⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z7475 u46 46) u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,Z2665,Z3696⟩,⟨⟨(R u68 Z574 68),Z6654,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2787 117),Z4930⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z6914 u47 47),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,Z2064,(R u57 (R u42 Z2954 42) 57),Z5267⟩,⟨⟨(R Z1179 u95 95),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2287,(R Z3258 u128 128),Z5555⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z6154 u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1761 u66 66),(R (R Z7566 u64 64) u128 128),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2709,Z3763⟩,⟨⟨(R u14 Z653 14),Z6725,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1968,(R u117 Z2836 117),Z4975⟩,⟨⟨(R u4 Z978 4),(R (R Z6943 u47 47) u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 Z2123 121),(R u121 Z3026 121),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R u121 Z1280 121),(R Z7259 u95 95),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2434,Z3382,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5823 u45 45) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1479,(R (R Z7366 u46 46) u95 95),Z1479,Z1479⟩,Z2485,Z3550⟩,⟨⟨(R u65 Z430 65),(R (R Z6340 u47 47) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1818,(R Z7699 u95 95),Z1818,Z1818⟩,(R u117 Z2740 117),Z3835⟩,⟨⟨Z719,(R (R Z6838 u64 64) u128 128),Z719,Z719⟩,Z2011,(R Z2906 u128 128),Z5036⟩,⟨⟨(R u117 Z1062 117),(R Z7053 u80 80),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2223,Z3102,(R (R Z5385 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5962,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1566 27),(R (R Z7444 u80 80) u95 95),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2585,Z3642⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6526,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u68 Z1860 68),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 (R u22 Z2757 22) 53),Z3880⟩,⟨⟨(R u14 Z771 14),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u14 Z771 14),(R u14 Z771 14)⟩,Z2038,(R u121 Z2939 121),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨Z1151,(R Z7134 u47 47),Z1151,Z1151⟩,Z2242,Z3203,(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z328 u67 67),Z6030,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2671,Z3718⟩,⟨⟨(R u68 Z587 68),(R (R Z6672 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1950 u46 46),Z7835,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2808 53),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z6924,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,Z2071,(R (R Z2998 u90 90) u106 106),(R (R Z5286 u45 45) u109 109)⟩,⟨⟨(R u22 Z1186 22),(R (R Z7187 u64 64) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R Z2292 u106 106),(R Z3263 u95 95),(R (R Z5561 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z6229 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1765,(R (R Z7587 u64 64) u128 128),Z1765,Z1765⟩,Z2715,Z3782⟩,⟨⟨(R u14 Z658 14),(R Z6744 u46 46),(R u14 Z658 14),(R u14 Z658 14)⟩,Z1972,(R u117 Z2846 117),(R (R Z5004 u45 45) u109 109)⟩,⟨⟨(R u4 Z986 4),Z6976,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u42 Z2151 42),(R u121 Z3037 121),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u27 Z1346 27),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2444,Z3425,(R (R Z5728 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),(R (R Z5830 u45 45) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1497 u95 95),(R (R Z7391 u64 64) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R (R Z2505 u80 80) u128 128),Z3582⟩,⟨⟨(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),Z6350,(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u4 Z1831 4),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2744 117),Z3858⟩,⟨⟨Z742,(R Z6845 u47 47),Z742,Z742⟩,Z2018,(R Z2911 u128 128),Z5042⟩,⟨⟨(R u117 Z1069 117),(R Z7071 u80 80),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2228,(R u57 (R u53 Z3116 53) 57),(R (R (R (R Z5390 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨Z258,Z5978,Z258,Z258⟩,⟨(R u27 Z1570 27),(R (R Z7456 u80 80) u95 95),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2610,Z3674⟩,⟨⟨(R u4 Z554 4),(R (R Z6568 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1865,(R (R Z7794 u47 47) u95 95),Z1865,Z1865⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨(R u65 Z840 65),(R Z6892 u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2052,(R u121 Z2943 121),Z5224⟩,⟨⟨Z1158,(R (R Z7142 u47 47) u95 95),Z1158,Z1158⟩,(R u42 Z2254 42),(R Z3207 u128 128),(R (R Z5413 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z333 u67 67),Z6106,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1712,(R Z7522 u95 95),Z1712,Z1712⟩,Z2683,Z3725⟩,⟨⟨(R u14 Z602 14),(R (R Z6688 u64 64) u128 128),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1957,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1957,Z1957⟩,(R u53 Z2818 53),(R (R (R (R Z4944 u26 26) u45 45) u90 90) u109 109)⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z6931 u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2077,(R u57 Z3002 57),(R (R Z5290 u45 45) u109 109)⟩,⟨⟨(R u96 Z1216 96),(R (R Z7198 u46 46) u80 80),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R (R Z2395 u106 106) u109 109),Z3339,(R (R Z5565 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z373 68),Z6254,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1789 u3 3),(R (R Z7601 u46 46) u95 95),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2721 53),Z3789⟩,⟨⟨(R u14 Z666 14),(R (R Z6763 u64 64) u128 128),(R u14 Z666 14),(R u14 Z666 14)⟩,Z1976,Z2859,Z5009⟩,⟨⟨(R u68 Z1002 68),(R (R Z7005 u46 46) u95 95),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2191,(R Z3073 u64 64),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u27 Z1363 27),(R Z7299 u80 80),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2448 u109 109),Z3462,Z5734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5794 u45 45) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1439 96),(R Z7323 u95 95),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2454,Z3531⟩,⟨⟨(R u65 Z415 65),(R Z6278 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1805,(R (R Z7651 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2729 53),Z3823⟩,⟨⟨Z707,(R (R Z6784 u80 80) u95 95),Z707,Z707⟩,(R Z2002 u47 47),Z2891,Z5026⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2215 u47 47),Z3092,(R (R Z5367 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5836 u45 45) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u22 Z1509 22),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u121 (R u117 Z2538 117) 121),Z3593⟩,⟨⟨Z523,Z6442,Z523,Z523⟩,⟨(R u4 Z1838 4),(R (R Z7762 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2750 117),Z3868⟩,⟨⟨(R Z753 u80 80),(R (R Z6862 u64 64) u128 128),(R Z753 u80 80),(R Z753 u80 80)⟩,Z2026,(R u121 Z2932 121),Z5048⟩,⟨⟨(R u22 Z1100 22),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u22 Z1100 22),(R u22 Z1100 22)⟩,Z2235,Z3158,(R (R (R (R Z5395 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨Z301,Z6006,Z301,Z301⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z7462 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,Z2639,Z3689⟩,⟨⟨(R u4 Z563 4),Z6646,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 Z1909 117),Z7806,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2782 117),Z4926⟩,⟨⟨Z859,(R Z6908 u95 95),Z859,Z859⟩,Z2059,(R u57 (R u42 Z2949 42) 57),(R (R Z5250 u45 45) u109 109)⟩,⟨⟨(R Z1176 u95 95),(R (R Z7166 u64 64) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2276,(R (R Z3234 u47 47) u64 64),(R (R Z5534 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6142,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1739,(R (R Z7560 u64 64) u128 128),Z1739,Z1739⟩,Z2700,Z3759⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z1965,(R u117 Z2833 117),Z4970⟩,⟨⟨Z970,(R Z6940 u80 80),Z970,Z970⟩,Z2082,(R u57 Z3013 57),Z5311⟩,⟨⟨Z1235,(R (R Z7237 u64 64) u128 128),Z1235,Z1235⟩,(R (R Z2400 u78 78) u106 106),Z3355,Z5662⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5819 u45 45) u109 109),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1471,(R (R Z7361 u64 64) u128 128),Z1471,Z1471⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3542⟩,⟨⟨(R u65 Z424 65),(R Z6310 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1815 u67 67),(R (R Z7681 u64 64) u128 128),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2737 117),Z3829⟩,⟨⟨Z713,(R (R (R Z6792 u64 64) u80 80) u128 128),Z713,Z713⟩,Z2008,Z2898,(R (R Z5033 u45 45) u109 109)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z7042,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,Z2220,(R Z3099 u128 128),(R (R Z5372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z7433 u64 64) u80 80) u128 128),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,Z2560,Z3613⟩,⟨⟨(R Z541 u67 67),(R (R Z6490 u64 64) u128 128),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u68 Z1854 68),(R (R Z7773 u47 47) u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2754 53),Z3876⟩,⟨⟨(R u14 Z759 14),(R (R Z6877 u64 64) u128 128),(R u14 Z759 14),(R u14 Z759 14)⟩,Z2030,(R u121 Z2936 121),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z1135,(R (R Z7127 u64 64) u128 128),Z1135,Z1135⟩,Z2239,(R (R Z3182 u46 46) u64 64),(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨Z322,Z6022,Z322,Z322⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R (R Z7478 u64 64) u80 80) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,Z2666,Z3707⟩,⟨⟨(R u68 Z580 68),Z6666,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1946 u46 46),(R Z7823 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R Z2805 u86 86),Z4934⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z6916 u64 64) u128 128),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z2065,(R u121 Z2973 121),(R (R Z5277 u45 45) u109 109)⟩,⟨⟨(R Z1180 u95 95),(R (R Z7172 u64 64) u128 128),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R Z2289 u106 106),(R (R Z3259 u95 95) u128 128),Z5556⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z6158 u47 47),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7569 u95 95),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2710,Z3775⟩,⟨⟨(R u14 Z654 14),Z6726,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1969,(R u117 Z2843 117),Z4976⟩,⟨⟨(R u4 Z980 4),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u121 Z2125 121),(R u121 Z3027 121),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2435,Z3385,(R (R Z5717 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z5825 u45 45) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1481,(R (R Z7367 u47 47) u95 95),Z1481,Z1481⟩,Z2491,Z3575⟩,⟨⟨(R u65 Z431 65),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z1822 4),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2741 117),Z3837⟩,⟨⟨Z722,(R Z6839 u95 95),Z722,Z722⟩,Z2012,(R Z2907 u128 128),Z5038⟩,⟨⟨(R u117 Z1064 117),(R Z7059 u95 95),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2224,(R Z3103 u128 128),(R (R Z5386 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5966,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1567,(R (R Z7449 u46 46) u80 80),Z1567,Z1567⟩,Z2598,Z3647⟩,⟨⟨Z546,(R (R Z6529 u64 64) u128 128),Z546,Z546⟩,⟨(R u68 Z1862 68),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨(R u14 Z773 14),(R (R Z6883 u64 64) u128 128),(R u14 Z773 14),(R u14 Z773 14)⟩,Z2041,(R u121 Z2940 121),(R (R Z5204 u26 26) u90 90)⟩,⟨⟨Z1153,(R (R Z7136 u64 64) u128 128),Z1153,Z1153⟩,(R u42 Z2243 42),Z3204,(R (R Z5408 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z329 u67 67),Z6078,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2672,Z3719⟩,⟨⟨(R u68 Z592 68),Z6682,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1952,(R (R Z7837 u46 46) u47 47),Z1952,Z1952⟩,(R u53 Z2809 53),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z917,Z6927,Z917,Z917⟩,Z2072,Z2999,(R (R Z5287 u45 45) u109 109)⟩,⟨⟨(R u22 Z1195 22),(R Z7191 u80 80),(R u22 Z1195 22),(R u22 Z1195 22)⟩,Z2293,Z3331,(R (R Z5562 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z6232 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1782,(R Z7598 u95 95),Z1782,Z1782⟩,Z2716,Z3784⟩,⟨⟨(R u14 Z660 14),(R Z6745 u47 47),(R u14 Z660 14),(R u14 Z660 14)⟩,Z1973,(R u117 Z2847 117),Z5006⟩,⟨⟨(R u4 Z987 4),(R Z6978 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R u42 Z2157 42) u46 46),(R u121 Z3039 121),(R (R Z5352 u26 26) u90 90)⟩,⟨⟨(R u27 Z1347 27),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2445,Z3427,(R (R Z5729 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),(R (R Z5832 u45 45) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1498,(R (R Z7392 u46 46) u47 47),Z1498,Z1498⟩,(R (R Z2506 u80 80) u128 128),Z3585⟩,⟨⟨(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),Z6358,(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u4 Z1833 4),(R Z7735 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2745 117),Z3859⟩,⟨⟨Z744,(R (R Z6847 u64 64) u128 128),Z744,Z744⟩,Z2021,(R u57 Z2928 57),Z5043⟩,⟨⟨(R Z1070 u86 86),(R (R Z7073 u80 80) u95 95),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2230,(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z5391 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),Z5986,(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,⟨(R u27 Z1571 27),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2611,Z3675⟩,⟨⟨(R u4 Z555 4),(R Z6578 u95 95),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1874 53),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 (R u22 Z2762 22) 53),Z3885⟩,⟨⟨(R u65 Z843 65),Z6896,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2053,(R u121 Z2944 121),Z5226⟩,⟨⟨Z1161,(R (R (R Z7144 u64 64) u95 95) u128 128),Z1161,Z1161⟩,Z2267,(R Z3208 u128 128),(R (R Z5414 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,(R Z6110 u80 80),Z334,Z334⟩,⟨(R u42 Z1723 42),(R Z7531 u95 95),(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2693,Z3727⟩,⟨⟨Z637,(R (R (R Z6697 u46 46) u64 64) u128 128),Z637,Z637⟩,⟨Z1959,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1959,Z1959⟩,(R u53 Z2819 53),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z966 u67 67),(R Z6933 u80 80),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2078,(R u57 (R u27 Z3003 27) 57),(R (R Z5291 u45 45) u109 109)⟩,⟨⟨(R u96 Z1217 96),(R (R Z7199 u47 47) u80 80),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3341,Z5571⟩⟩,⟨⟨⟨(R u68 Z379 68),(R Z6260 u95 95),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1796,(R (R (R Z7604 u64 64) u95 95) u128 128),Z1796,Z1796⟩,(R u53 Z2722 53),Z3792⟩,⟨⟨(R u14 Z669 14),(R Z6770 u95 95),(R u14 Z669 14),(R u14 Z669 14)⟩,Z1977,Z2878,Z5010⟩,⟨⟨(R u68 Z1004 68),(R (R Z7006 u47 47) u95 95),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2198,(R Z3074 u64 64),(R (R Z5359 u26 26) u90 90)⟩,⟨⟨(R u27 Z1367 27),(R Z7302 u80 80),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R Z2449 u109 109),Z3471,Z5737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5795 u45 45) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z7342 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,Z2472,Z3538⟩,⟨⟨(R u65 Z418 65),(R Z6284 u47 47),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1808,(R (R Z7656 u46 46) u95 95),Z1808,Z1808⟩,(R u53 Z2732 53),Z3826⟩,⟨⟨Z708,(R Z6787 u80 80),Z708,Z708⟩,(R Z2003 u47 47),Z2892,(R (R Z5029 u45 45) u109 109)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2216,Z3093,(R (R Z5368 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5837 u45 45) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u14 Z1510 14),(R (R Z7414 u80 80) u95 95),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u121 (R u117 Z2544 117) 121),Z3594⟩,⟨⟨Z526,(R (R Z6445 u64 64) u128 128),Z526,Z526⟩,⟨(R u68 Z1848 68),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2751 117),Z3873⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z6868 u64 64) u128 128),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,Z2027,(R u121 Z2933 121),Z5050⟩,⟨⟨(R u22 Z1101 22),(R (R Z7106 u64 64) u128 128),(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z2236,(R (R Z3179 u46 46) u64 64),(R (R (R (R Z5396 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z303 u3 3),Z6010,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z7467 u64 64) u80 80) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2660,Z3691⟩,⟨⟨(R u4 Z564 4),(R (R Z6650 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1913 117),(R (R Z7807 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2784 117),Z4928⟩,⟨⟨Z864,Z6912,Z864,Z864⟩,Z2061,(R u57 Z2951 57),(R (R Z5260 u45 45) u109 109)⟩,⟨⟨(R Z1177 u95 95),(R (R Z7167 u46 46) u47 47),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2278,(R (R Z3235 u47 47) u64 64),Z5539⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6146,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1744,(R (R (R Z7563 u46 46) u64 64) u128 128),Z1744,Z1744⟩,Z2703,Z3760⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z6710 u64 64) u128 128),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1966,(R u117 Z2834 117),(R (R Z4971 u45 45) u109 109)⟩,⟨⟨(R u4 Z973 4),(R Z6941 u80 80),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u57 (R u42 Z2086 42) 57),(R u57 (R u27 Z3014 27) 57),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z7242,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2432,Z3357,(R (R Z5683 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5820 u45 45) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1472,(R Z7362 u95 95),Z1472,Z1472⟩,Z2481,Z3543⟩,⟨⟨(R u65 Z427 65),(R (R Z6314 u80 80) u95 95),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1816 u67 67),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2738 117),Z3830⟩,⟨⟨Z716,Z6823,Z716,Z716⟩,Z2009,Z2901,(R (R Z5034 u45 45) u109 109)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z7048,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,Z2221,(R Z3100 u128 128),(R (R (R (R Z5382 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5954,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 Z1564 27),(R Z7439 u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2576,Z3620⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z6498 u95 95),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u68 Z1857 68),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2755 53),Z3877⟩,⟨⟨(R u14 Z760 14),(R (R Z6878 u46 46) u47 47),(R u14 Z760 14),(R u14 Z760 14)⟩,Z2032,(R u121 Z2937 121),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨Z1137,(R Z7128 u95 95),Z1137,Z1137⟩,Z2240,(R Z3183 u46 46),(R (R Z5404 u26 26) u90 90)⟩⟩,⟨⟨⟨Z323,(R (R Z6026 u64 64) u128 128),Z323,Z323⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2667,Z3710⟩,⟨⟨(R u68 Z581 68),(R (R Z6669 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1948 u46 46),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2806,Z4935⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z6919,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z2068,(R u121 Z2974 121),Z5282⟩,⟨⟨(R Z1181 u95 95),(R Z7179 u95 95),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2290 u106 106),(R (R Z3260 u95 95) u128 128),(R (R Z5559 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6162,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7574 u46 46),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2713,Z3778⟩,⟨⟨(R u14 Z655 14),(R (R Z6730 u64 64) u128 128),(R u14 Z655 14),(R u14 Z655 14)⟩,Z1970,(R u117 Z2844 117),Z4999⟩,⟨⟨(R u4 Z982 4),(R Z6967 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R Z2131 u106 106) u109 109),(R u121 Z3028 121),(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R u27 Z1342 27),(R (R Z7282 u64 64) u128 128),(R u27 Z1342 27),(R u27 Z1342 27)⟩,Z2436,Z3390,(R (R Z5726 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z5828 u45 45) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1495 u95 95),(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R (R Z2503 u80 80) u128 128),Z3577⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z6346 u64 64) u80 80) u128 128),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,⟨(R u4 Z1825 4),(R (R Z7722 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2742 117),Z3840⟩,⟨⟨(R Z729 u47 47),Z6843,(R Z729 u47 47),(R Z729 u47 47)⟩,Z2014,(R Z2909 u128 128),Z5040⟩,⟨⟨(R u117 Z1065 117),(R Z7064 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2225,(R Z3104 u128 128),(R (R Z5387 u26 26) u90 90)⟩⟩,⟨⟨⟨Z225,(R Z5970 u80 80),Z225,Z225⟩,⟨Z1568,(R (R Z7450 u47 47) u80 80),Z1568,Z1568⟩,Z2607,Z3651⟩,⟨⟨(R u4 Z548 4),(R (R Z6530 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2759 53),Z3882⟩,⟨⟨(R Z783 u32 32),Z6885,(R Z783 u32 32),(R Z783 u32 32)⟩,Z2044,(R u121 Z2941 121),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z1155,(R Z7137 u95 95),Z1155,Z1155⟩,(R u42 Z2245 42),(R Z3205 u128 128),(R (R Z5410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z6098 u64 64) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u65 Z1698 65),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2677,Z3721⟩,⟨⟨(R Z595 u80 80),(R (R Z6685 u64 64) u128 128),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1954,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1954,Z1954⟩,(R u53 Z2810 53),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u27 Z935 27),(R Z6928 u46 46),(R u27 Z935 27),(R u27 Z935 27)⟩,Z2073,(R u57 Z3000 57),(R (R Z5288 u45 45) u109 109)⟩,⟨⟨(R Z1207 u32 32),(R (R Z7193 u80 80) u95 95),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2294 u106 106),Z3335,(R (R Z5563 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z367 68),(R Z6234 u80 80),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1787 u3 3),(R Z7599 u95 95),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2717,Z3786⟩,⟨⟨(R u14 Z663 14),(R (R Z6747 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,Z1974,(R u117 Z2848 117),Z5007⟩,⟨⟨(R u4 Z990 4),(R (R Z6981 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R u42 Z2159 42) u46 46),Z3052,(R (R (R (R Z5355 u26 26) u45 45) u90 90) u109 109)⟩,⟨⟨(R u27 Z1349 27),(R (R Z7292 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2446,Z3430,(R (R Z5730 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5833 u45 45) u109 109),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z1499 u95 95),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u57 (R u53 Z2512 53) 57),Z3586⟩,⟨⟨Z493,(R Z6366 u95 95),Z493,Z493⟩,⟨(R u4 Z1834 4),(R Z7736 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2747 117),Z3860⟩,⟨⟨Z746,(R (R Z6853 u47 47) u95 95),Z746,Z746⟩,Z2023,(R u57 Z2929 57),Z5044⟩,⟨⟨(R u22 Z1081 22),(R Z7077 u80 80),(R u22 Z1081 22),(R u22 Z1081 22)⟩,Z2232,(R u121 (R u117 Z3136 117) 121),(R (R (R (R Z5392 u26 26) u45 45) u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z5990,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u27 Z1572 27),(R (R (R Z7458 u47 47) u80 80) u95 95),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2623,Z3677⟩,⟨⟨(R u4 Z557 4),(R (R Z6592 u47 47) u95 95),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 Z1900 117),Z7797,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 (R u22 Z2763 22) 53),Z3886⟩,⟨⟨(R u65 Z845 65),(R (R Z6900 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2055,(R u121 Z2945 121),(R (R Z5227 u45 45) u109 109)⟩,⟨⟨Z1162,(R (R Z7157 u64 64) u128 128),Z1162,Z1162⟩,Z2273,Z3209,(R (R Z5416 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6122,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u42 Z1726 42),(R (R Z7536 u47 47) u95 95),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2694,Z3729⟩,⟨⟨Z639,(R (R (R Z6698 u46 46) u64 64) u128 128),Z639,Z639⟩,⟨Z1961,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2820 53),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z6934 u80 80),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2079,(R u57 Z3010 57),Z5294⟩,⟨⟨(R u96 Z1226 96),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3351,Z5585⟩⟩,⟨⟨⟨Z387,Z6266,Z387,Z387⟩,⟨Z1799,(R (R Z7626 u64 64) u128 128),Z1799,Z1799⟩,(R u53 Z2724 53),Z3801⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z6775 u46 46),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,Z1984,(R Z2880 u64 64),(R (R Z5021 u45 45) u109 109)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2210 u47 47),(R Z3075 u64 64),(R (R Z5360 u26 26) u90 90)⟩,⟨⟨Z1394,(R (R Z7303 u46 46) u80 80),Z1394,Z1394⟩,(R Z2450 u109 109),Z3472,(R (R Z5791 u45 45) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17473 ok17473)
