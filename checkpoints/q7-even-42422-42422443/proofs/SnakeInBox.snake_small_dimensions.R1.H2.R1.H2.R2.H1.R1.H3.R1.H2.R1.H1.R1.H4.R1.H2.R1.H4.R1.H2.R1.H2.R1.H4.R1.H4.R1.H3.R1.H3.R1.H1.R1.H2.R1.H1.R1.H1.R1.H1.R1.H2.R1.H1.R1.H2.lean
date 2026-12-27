import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 101165404979226) (lf 90117)) (node (lf 783718705347707014) (lf 1135009369000722460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 9371909862027747311674) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 16845832248) (lf 8389500973) (lf 8389500973))) (node (node (lf 1384593) (lf 123151744991239) (lf 127554355527716) (lf 1384593)) (node (lf 1071952929991475342) (lf 11677319212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587159) (lf 9371981930616901648462) (lf 48934106587159) (lf 48934106587159)) (node (lf 1728691) (lf 5682272791614206427148) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1008908580172857402) (lf 107764756545596) (lf 1204243)) (node (lf 34638710399019) (lf 95665565122606) (lf 34638710399019) (lf 34638710399019)) (node (lf 123160135106764) (lf 9371981940512506298464) (lf 123160135106764) (lf 123160135106764)) (node (lf 140204511707358) (lf 87970459942926) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 33537319477275) (lf 16912539772) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 1144026463994478646) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 124809334931478) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 8560136008302017871892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3285391) (lf 747685504442744864) (lf 1597573)) (node (lf 11342766245) (lf 1026933971449659420) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412305) (lf 9298194943326812946490) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 124809335308356) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 1105964) (lf 11140579366) (lf 13624270987)) (node (lf 1080961229026295952) (lf 918836583665713196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 8855446078252865290324) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 990879888347234316) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1026932874152804428) (lf 13288128574) (lf 1220629)) (node (lf 68723570860061) (lf 7896134300734210031662) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 9372081023002843512934) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301))) (node (node (lf 14966595727) (lf 125352379449351) (lf 14966595727) (lf 14966595727)) (node (lf 8486466154191170060422) (lf 1144031961552699446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 15234973722) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1044957169273602068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3187075) (lf 7969876233336327274528) (lf 565253)) (node (lf 11745452171) (lf 1026938369496236060) (lf 11745452171) (lf 11745452171)) (node (lf 14430134467) (lf 138552156323916) (lf 14430134467) (lf 14430134467)) (node (lf 62129722499121) (lf 120960775381080) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112159649513604) (lf 11677319175) (lf 7969876242132420296752) (lf 112159649513604)) (node (lf 12685090965) (lf 14227767340) (lf 12685090965) (lf 12685090965)) (node (lf 53332287348821) (lf 8486511197877514797142) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 990895281510252556) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 1144027564110495822) (lf 990910678431367236) (lf 14429642899)) (node (lf 12617973936) (lf 125356003328046) (lf 12617973936) (lf 12617973936)) (node (lf 827491) (lf 15234859020) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 8559982885914686996500) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455625232) (lf 3624239132) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012103) (lf 1080990361923141686) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 122056528912416) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490125) (lf 91269531746326) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335879) (lf 8925708295) (lf 91270471270436) (lf 335879)) (node (lf 34637904994319) (lf 1144037459110920220) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237829) (lf 8412679181188222074958) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 5903597691702104670220) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 1089590) (lf 12348538936) (lf 2214731791)) (node (lf 34638441930775) (lf 1144037459110920236) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441764505) (lf 15301804132) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711436586065690684) (lf 1044956069225103372) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805780629) (lf 117655797940229) (lf 1802320) (lf 10805780629)) (node (lf 97926090784102505085681668) (lf 9298194936729743179822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 1022418280415428628) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 90169885884436) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 1144009971319816220) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 7896134307331279798330) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958059) (lf 1022420480646676518) (lf 1958059) (lf 1958059)) (node (lf 3424599) (lf 10066984982) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3506533) (lf 120956614328346) (lf 286727)) (node (lf 1035923583015338118) (lf 13690830876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609439662223) (lf 131953878499386) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177933) (lf 138001326407740) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646761) (lf 8926461980) (lf 8560081975002093977638) (lf 1646761)) (node (lf 62125695688745) (lf 1144009971319816236) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1144027563506466894) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 82472767504396) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570207763) (lf 102263507845178) (lf 1044938474622943292) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 102266258800686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232471756) (lf 1035953266674679908) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3260675) (lf 999890386271125518) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 17046757502) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 1135020364117164086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 16845553686) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522871) (lf 1044916484390240276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3457393) (lf 96767761055776) (lf 1597575)) (node (lf 11879653541) (lf 1135020364117164060) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 1144016568390189114) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1022435875957178438) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 9060679724) (lf 11140726822) (lf 1155085)) (node (lf 1532083) (lf 1008908577555300396) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1026937271326900308) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 90169349013516) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981044251920580612) (lf 963883579015348302) (lf 120960775290942) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 927837188803641390) (lf 16980091067) (lf 16980091067)) (node (lf 193520556703776) (lf 1022399588180606988) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211535) (lf 14899331086) (lf 3211535) (lf 3211535))) (node (node (lf 14966513807) (lf 1080990363332509798) (lf 14966513807) (lf 14966513807)) (node (lf 4899528773) (lf 16107044918) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205353373736) (lf 1022413883174158368) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227973) (lf 693636810148102166) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3416479) (lf 972865486348484640) (lf 1613957)) (node (lf 33538393350181) (lf 15033171996) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972369477) (lf 8486529206778466173004) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510795824) (lf 14496325720) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 1035923580733145134) (lf 120958090870832) (lf 9961593089371192508422)) (node (lf 12684927125) (lf 1026938369496236076) (lf 12684927125) (lf 12684927125)) (node (lf 66526426882073) (lf 1080981566367072342) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 120955674804236) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410071) (lf 1026937269984591877) (lf 14899773508) (lf 3825410071)) (node (lf 103366442483872) (lf 138550143057966) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 1130491476929937422) (lf 1876195) (lf 1876195)) (node (lf 3195163) (lf 720657308400746516) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 116553870049308) (lf 1319057) (lf 1319057)) (node (lf 1044953874296258756) (lf 1144046255204073526) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 892971) (lf 16845635616) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 990893083158052886) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598041) (lf 95666571690012) (lf 999900283352317988) (lf 598041)) (node (lf 91277957943849737030778894) (lf 1144039658134208540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 123159127523406) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056437) (lf 78074720927756) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 131950321729590) (lf 108863999754296) (lf 3288473613)) (node (lf 34638307581975) (lf 1080990361923141676) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 15436021862) (lf 123709622493337) (lf 123709622493337)) (node (lf 1139548161054703804) (lf 5903624714399380570126) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14564139161) (lf 15033475168) (lf 14899937368) (lf 14564139161)) (node (lf 112713432342723) (lf 9372080992216517935150) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 1022435872601735188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 990888684977258516) (lf 3227943) (lf 3227943))) (node (node (lf 10773348921001831055364) (lf 442396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793849485) (lf 927843785873408058) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363)) (node (lf 3211609) (lf 127553416003606) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 10335420442) (lf 548875)) (node (lf 3825541159) (lf 1080976068271767580) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998050958) (lf 8412724206189379584058) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399366860) (lf 1044959920737026108) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1812045835) (lf 95666437472300) (lf 990893084231794726) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 442412) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419007622332438) (lf 9371909876321398472788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 693631313797922828) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 1144016568860000314) (lf 122060556173372) (lf 12013707411)) (node (lf 1126003273486450858) (lf 837765196256067630) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862863) (lf 9372026978707803340900) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 999895883829346318) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962132) (lf 123153356161031) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393167559) (lf 1008922871206674486) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243913) (lf 1022425977399590938) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277113) (lf 8560181044298291658772) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3424627) (lf 846764695037116448) (lf 1335443)) (node (lf 15637815465) (lf 1008922871206674460) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298454544) (lf 927853681478058060) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 124809065988176) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 95666437537838) (lf 990893084902883376) (lf 42334217805837)) (node (lf 12550824083) (lf 1144016568389681196) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 9372026969911710318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 990883186882166796) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295441557) (lf 1008919575289135182) (lf 1818686) (lf 14295441557)) (node (lf 69823216705583) (lf 116559910174766) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 1022418279878557708) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178773) (lf 675621313334919188) (lf 3178773) (lf 3178773))) (node (node (lf 122056529363086) (lf 1135033558861054054) (lf 122056529363086) (lf 122056529363086)) (node (lf 5436416069) (lf 1026943867054456886) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 1130506871300915232) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162439) (lf 720658407912374294) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3539325) (lf 118757993938976) (lf 581639)) (node (lf 90673421238059478307651620) (lf 983068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486623764) (lf 8855473095452583051340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919587504) (lf 1802339) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11745239183) (lf 95666572296238) (lf 14765391920) (lf 11745239183)) (node (lf 1098981675520901268) (lf 15301640236) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 66526963769417) (lf 125359358771296) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 990900779068473356) (lf 1007675) (lf 1007675))) (node (node (lf 5972893717) (lf 116556286296071) (lf 990910678565584966) (lf 5972893717)) (node (lf 13356277955) (lf 9298167915131978907694) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 124804099866638) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 990879888884105236) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 125351036813340) (lf 1335331) (lf 1335331)) (node (lf 13758980291) (lf 7822338323837052616762) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1022424878559035428) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 103364159832086) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 102263641554972) (lf 103365099356196) (lf 1253511)) (node (lf 131403519221927) (lf 131949449314332) (lf 131403519221927) (lf 131403519221927)) (node (lf 9003002018649834406084) (lf 13825409102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 138547525812278) (lf 14765457464) (lf 5436219409)) (node (lf 66524279136297) (lf 918829986595913774) (lf 66524279136297) (lf 66524279136297)) (node (lf 977398781112287384) (lf 138554572243056) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089087) (lf 6051207674188580175886) (lf 2089087) (lf 2089087))) (node (node (lf 32437539397643) (lf 15436144742) (lf 15571075176) (lf 32437539397643)) (node (lf 117111747322053) (lf 1080966172666970166) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777095) (lf 16845537300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 990893083023835156) (lf 3440941) (lf 3440941))) (node (node (lf 1026913085091496068) (lf 131948911968284) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 116560715481146) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 1044959919931719728) (lf 7584194661) (lf 7584194661)) (node (lf 3318163) (lf 87971265249306) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 127553684439066) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 954876376337989660) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434573) (lf 8855464078357723643962) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 16845865020) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 102263507337260) (lf 990895283255083046) (lf 11476770955)) (node (lf 16174686383) (lf 131948911968300) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 131955623329876) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547861) (lf 6493974566855176880140) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 963882479369502796) (lf 127555966140476) (lf 14161207443)) (node (lf 1126002723126591642) (lf 112161863598126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967038159) (lf 9298240003512342544486) (lf 14967038159) (lf 14967038159)) (node (lf 3260681) (lf 103363622961166) (lf 3260681) (lf 3260681))) (node (node (lf 10805797007) (lf 1080989262411497479) (lf 10805797007) (lf 10805797007)) (node (lf 127008023044291) (lf 1008923970718318646) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1130522264061280282) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 999917874464882708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3408249) (lf 122056528609312) (lf 1089541)) (node (lf 3959791659) (lf 116556286296092) (lf 3959791659) (lf 3959791659)) (node (lf 5839151171) (lf 117661435084876) (lf 5839151171) (lf 5839151171)) (node (lf 17114718383) (lf 811088) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017453136196747268) (lf 918829990421299246) (lf 999902483180912688) (lf 81000834017453136196747268)) (node (lf 12685041829) (lf 112158239719468) (lf 12685041829) (lf 12685041829)) (node (lf 9076770979996205891734) (lf 131955757547606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 990893082486964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 1080977169192976462) (lf 108864805060676) (lf 10256777027746147745798)) (node (lf 12685090977) (lf 8265105211006091182126) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714764448) (lf 124803965648908) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326229) (lf 6493947549655459119124) (lf 3326229) (lf 3326229))) (node (node (lf 53328528777233) (lf 138547391594616) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047094345) (lf 1144037459110920246) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461608) (lf 137999447359520) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342663) (lf 6936723451720333836310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1044957170078908448) (lf 1630343)) (node (lf 1433647) (lf 1035951066443415580) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 9372081008709192351820) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506990739632) (lf 1859806) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 13892968591) (lf 102263641554998) (lf 990895284463042616) (lf 13892968591)) (node (lf 34638441930803) (lf 16912449580) (lf 34638441930803) (lf 34638441930803)) (node (lf 103972048137830297584074776) (lf 138553498501216) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 9395896332) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 1026938369496236039) (lf 14899789894) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 1026916380605972526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022399588717477908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 6493992585651732906004) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 95661135872028) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 8855355991966666555450) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941675) (lf 1044959919126413348) (lf 1941675) (lf 1941675)) (node (lf 3473749) (lf 990899680227917846) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253509) (lf 116557158711324) (lf 999917875538624548) (lf 1253509)) (node (lf 1071953480082866342) (lf 139646433427484) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002017000365523092) (lf 9371954909019137376334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056403) (lf 666609716033650700) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 954865384510095418) (lf 103359462228028) (lf 10805715085)) (node (lf 1405189058262794264) (lf 1008901980485500974) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218709) (lf 139654889193596) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204310388959) (lf 990876589946519566) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12550627467) (lf 1089656) (lf 12550627467) (lf 12550627467)) (node (lf 7822338331541218279556) (lf 13690830902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 1022418280549646358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 846758097967349780) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952419553286) (lf 927843783054671900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464460) (lf 117660227125306) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501029) (lf 124806918438968) (lf 8389501029) (lf 8389501029)) (node (lf 3473761) (lf 7969786158045244817434) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 990895282449776666) (lf 548869)) (node (lf 8486285992611741450374) (lf 1144016568389681180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551622) (lf 123157785346106) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315497005) (lf 1022424880169648188) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646737) (lf 125351036682245) (lf 6789194543922755797030) (lf 1646737)) (node (lf 1450033) (lf 1080959575597105196) (lf 1450033) (lf 1450033)) (node (lf 65426915254343) (lf 9298239990318203011150) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056518695862450) (lf 6124994649384040972300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 990900782289698876) (lf 1543675923)) (node (lf 34638710399003) (lf 1135002771930923054) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553499295956) (lf 9298240000213807661152) (lf 138553499295956) (lf 138553499295956)) (node (lf 1148555360443678942) (lf 90169483231246) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944730714125) (lf 17046683653) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 954876376337989686) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 124809469149206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 103364025614356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3375473) (lf 999890387479085088) (lf 1138823)) (node (lf 11879653543) (lf 1035941170838618140) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434513) (lf 9298239979323086733370) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 15235317828) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 125353251864620) (lf 990899681301659686) (lf 11476885643)) (node (lf 1466419) (lf 927843783054671916) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 9371954912317672259668) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 8560009903114404757516) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 1080976069681348684) (lf 14764605502) (lf 46731190509587)) (node (lf 68723570745373) (lf 113261375242286) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 1135039055815180400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 9530114062) (lf 3260685) (lf 3260685))) (node (node (lf 10403111055) (lf 1144039658604183652) (lf 10403111055) (lf 10403111055)) (node (lf 8486466157489772093574) (lf 15033172022) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807456308923179341512744) (lf 16845586458) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 14899380244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3219847) (lf 107762877497376) (lf 1155205)) (node (lf 12550758563) (lf 1080981565829988380) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 139651667968076) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 124809335472216) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112159850864772) (lf 11678048302) (lf 990899681972748336) (lf 112159850864772)) (node (lf 16443220153) (lf 1144030862041055276) (lf 16443220153) (lf 16443220153)) (node (lf 66526426882133) (lf 8855446079352376918102) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 999902480764993548) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963853893275631750) (lf 963886874261880839) (lf 8560262135479863541828) (lf 963853893275631750)) (node (lf 12617973920) (lf 126455514972206) (lf 12617973920) (lf 12617973920)) (node (lf 843875) (lf 16845471756) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 84672327663636) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164750401552) (lf 102258474057756) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 1135033558256894006) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 1044959918857977888) (lf 909421) (lf 909421)) (node (lf 3359055) (lf 96767089967126) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598023) (lf 1089543) (lf 990888686051000356) (lf 598023)) (node (lf 34637770711055) (lf 1035953265466703900) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007239381) (lf 8486466157483194499150) (lf 134705007239381) (lf 134705007239381)) (node (lf 974899) (lf 6493893502061884063756) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 1105974) (lf 990899682509619256) (lf 3288473615)) (node (lf 31339772698647) (lf 1035953265466703916) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 138553766936676) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347516) (lf 14765096972) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393365) (lf 117655797940231) (lf 1818704) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 9298239972726016966702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1022420479438716948) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 747678907372978196) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 102258474139676) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386380) (lf 113262180548666) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859787) (lf 1022424878693253158) (lf 1859787) (lf 1859787)) (node (lf 3473751) (lf 118757322850326) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3359079) (lf 10335272986) (lf 548871)) (node (lf 1384489) (lf 1008918473160097820) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 12483231802) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484325) (lf 1022435875286089788) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793767374980) (lf 8053293063) (lf 96768163708966) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 102258474139692) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419557713788950) (lf 9372081009808703979598) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131093) (lf 5903651734897633214476) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812127763) (lf 102263642062906) (lf 12617121852) (lf 1812127763)) (node (lf 94905178115550791936065562) (lf 8264979110216524578862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025162959) (lf 9298194966416557129828) (lf 123710025162959) (lf 123710025162959)) (node (lf 3416479) (lf 91268994875406) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477269) (lf 1026943867054456837) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768226848774) (lf 1144027563506122806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 1022405086678351898) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178809) (lf 9932619796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3482023) (lf 7969822190140798730272) (lf 1204363)) (node (lf 12416524453) (lf 1144027563506122780) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192721) (lf 9372080998813587701818) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 124809469542470) (lf 17114734831) (lf 17114734831))) (node (node (lf 24740957888523) (lf 138547391594540) (lf 14765309990) (lf 24740957888523)) (node (lf 1466531) (lf 1080966172666970156) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 8855473099850629562452) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 6936723446222775697420) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981046450943836164) (lf 13825515598) (lf 1044953867785797694) (lf 10182981046450943836164)) (node (lf 2072765) (lf 9298086850338686091310) (lf 2072765) (lf 2072765)) (node (lf 1585320401054597152) (lf 1022401787203895308) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 127552879132686) (lf 3244303) (lf 3244303))) (node (node (lf 87971266216078) (lf 1080990363466727526) (lf 87971266216078) (lf 87971266216078)) (node (lf 5436416071) (lf 983094) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 1130500274231050272) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260741) (lf 84672461881366) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3441021) (lf 120957017128992) (lf 122887)) (node (lf 26941055082509) (lf 15301640220) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 8855464088253328293964) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 15235481688) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593105863934074886) (lf 1080959575597105157) (lf 11811815472) (lf 9961593105863934074886)) (node (lf 16443023509) (lf 1080981565829988396) (lf 16443023509) (lf 16443023509)) (node (lf 66526963769429) (lf 9298239994716249522262) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496542763149099064) (lf 122055186432012) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972893719) (lf 1026937272199315540) (lf 127556503011396) (lf 5972893719)) (node (lf 1597507) (lf 139649654702126) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1022408384407977998) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 7305631310497920057364) (lf 3277083) (lf 3277083))) (node (node (lf 15100813457) (lf 117653515894812) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 139646433427510) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022408385884373028) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 101165136543766) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014184452) (lf 8925921308) (lf 101166076067876) (lf 79791760605869320014184452)) (node (lf 97318524510375) (lf 1080990361923141660) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704738771093) (lf 125358150811726) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 131950455947318) (lf 12348686392) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1135039055815114796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905638600) (lf 138553901154406) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1139548161054572732) (lf 6051198666989325418510) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7969822190145161576596) (lf 15033171975) (lf 127557845188696) (lf 7969822190145161576596)) (node (lf 117111747289283) (lf 927843783054671926) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 124809469132820) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 8560081965106489327636) (lf 3260711) (lf 3260711))) (node (node (lf 11342749859) (lf 123151745204252) (lf 11342749859) (lf 11342749859)) (node (lf 130306960629957) (lf 9298086856935755857978) (lf 130306960629957) (lf 130306960629957)) (node (lf 1663147) (lf 15235072038) (lf 1663147) (lf 1663147)) (node (lf 3227993) (lf 6936696432321592819738) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3539303) (lf 118757591285786) (lf 286739)) (node (lf 7046766631) (lf 112158239719452) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998018190) (lf 8855446063959214129210) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 12617277500) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 95666571690028) (lf 8560118003799113007142) (lf 1812062219)) (node (lf 11879702697) (lf 123151745204268) (lf 11879702697) (lf 11879702697)) (node (lf 122610110882003) (lf 123159530176596) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549861) (lf 990876589812301836) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 1044956072446328892) (lf 14161191059)) (node (lf 1126003273486450842) (lf 9297996778346138517550) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321423) (lf 1135032458745413732) (lf 15101321423) (lf 15101321423)) (node (lf 3178761) (lf 96766553096206) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962124) (lf 1035953267547095140) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023060679) (lf 1035944469373550646) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 124804905173018) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309881) (lf 108861583835156) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3506547) (lf 990895282852429856) (lf 1597587)) (node (lf 15637881001) (lf 1026937269984591900) (lf 15637881001) (lf 15637881001)) (node (lf 101553901350691461164236816) (lf 9371873843126332932172) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 15235514448) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 95666571755566) (lf 8560118009296671146032) (lf 80999653353768227677749252)) (node (lf 12685090995) (lf 963882476215304236) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 8560036924712169029644) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 1026933971449659397) (lf 15570108478) (lf 954846693886673028)) (node (lf 69823216672815) (lf 8486457132691753697326) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 1022420478901846028) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 8559964871516177481748) (lf 3195157) (lf 3195157))) (node (node (lf 122056529330318) (lf 1135033558995271782) (lf 122056529330318) (lf 122056529330318)) (node (lf 5973286981) (lf 1035951066443415606) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 137999447212064) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 7969714098252183502870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 3359103) (lf 122060555943968) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 16912449564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544308434414017740820) (lf 1035940072535146572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587504) (lf 1859804) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13892722831) (lf 1144009971790233646) (lf 14899609648) (lf 13892722831)) (node (lf 1098979476094877844) (lf 15435874348) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 66526963769369) (lf 126458870415456) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072827) (lf 108861046964236) (lf 2072827) (lf 2072827))) (node (node (lf 3825475609) (lf 14362386518) (lf 8560262136579375169606) (lf 3825475609)) (node (lf 13624713411) (lf 9371954891426951331886) (lf 13624713411) (lf 13624713411)) (node (lf 64328477483077) (lf 1022435872199081998) (lf 64328477483077) (lf 64328477483077)) (node (lf 3522845) (lf 999887088138846228) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 131948911886364) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 112162668904506) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 124805576261668) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 82468741300246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 112159112134684) (lf 11006361636) (lf 1384583)) (node (lf 131403519221903) (lf 1135039055815114780) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117540287063797563540) (lf 138552290541646) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023635) (lf 6936642381429482881036) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 139646903238710) (lf 1044957171689521208) (lf 9731956877)) (node (lf 66524279136281) (lf 927837185984872494) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008925627905540248) (lf 139654083887216) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 6124994650483552600078) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404224881745549475850) (lf 16107217008) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 125907840344261) (lf 102262634922038) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 1022401787874983958) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457325) (lf 999900282278576148) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 8053506076) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 8265096210403906191418) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389533805) (lf 15235153968) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 90170288537626) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 90170691190816) (lf 1138821)) (node (lf 3825606697) (lf 963883575726948380) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412361) (lf 1026922977675739194) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 811070) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 102263641554988) (lf 103365233573926) (lf 13624254603)) (node (lf 132503030849681) (lf 8053506092) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804653084887) (lf 14228062292) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007269) (lf 6936696424625011425292) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 13691297868) (lf 122058944577598) (lf 12013756563)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 9372026979807314968678) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 120955809021966) (lf 3293449) (lf 3293449))) (node (node (lf 14966595739) (lf 1080989263955099748) (lf 14966595739) (lf 14966595739)) (node (lf 127008023109831) (lf 1035945568885194806) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 138003474497562) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473723) (lf 118757188632596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3424633) (lf 10737926176) (lf 106501)) (node (lf 3959808043) (lf 1144030862041055260) (lf 3959808043) (lf 3959808043)) (node (lf 14430150867) (lf 123158993305676) (lf 14430150867) (lf 14430150867)) (node (lf 16040714415) (lf 1859664) (lf 16040714415) (lf 16040714415))) (node (node (lf 112709673787531) (lf 927837189676056622) (lf 103365904662576) (lf 112709673787531)) (node (lf 12685041813) (lf 1144026463994478636) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061472918) (lf 14362280022) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139654554501334) (lf 101164465455116) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 84023517546404981246148614) (lf 1080977169327194190) (lf 972885277557784644) (lf 84023517546404981246148614)) (node (lf 12685025441) (lf 8855401021365870575662) (lf 12685025441) (lf 12685025441)) (node (lf 123709958095008) (lf 1022435872064864268) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162391) (lf 6936669407425293664276) (lf 3162391) (lf 3162391))) (node (node (lf 1297054836503805968) (lf 138547525812344) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047159881) (lf 1035953265466703926) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 1022435873407041568) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375437) (lf 7305658333195195957270) (lf 3375437) (lf 3375437)))) (node (node (node (lf 57349) (lf 3473791) (lf 14899478560) (lf 57349)) (node (lf 34637904994347) (lf 1080987063388209180) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311307530389) (lf 116562057658446) (lf 119311307530389) (lf 119311307530389)) (node (lf 974965) (lf 2056414) (lf 974965) (lf 974965))) (node (node (lf 7600842263877932630150) (lf 113254932594695) (lf 103366441533496) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 17046683692) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297449857048) (lf 139653010145376) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756268) (lf 999917873928011788) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 127556637229126) (lf 10805780631)) (node (lf 1613893) (lf 9298185929530488422446) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1022401787740766228) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 6789140490831622602772) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 927837185984806940) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 918836586618650682) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 15235055652) (lf 1958115) (lf 1958115)) (node (lf 3490133) (lf 107762206408726) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384581) (lf 116557292929052) (lf 1044956070835716132) (lf 1384581)) (node (lf 8781442908838841073806) (lf 1144052852273938460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834291348) (lf 1026933972792016974) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056371) (lf 990873291277369356) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 963872583764852794) (lf 120958896029756) (lf 11879456909)) (node (lf 1515689) (lf 1026916379263418414) (lf 1515689) (lf 1515689)) (node (lf 139103322218701) (lf 8486529217773582450784) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148555360443678942) (lf 84671925010446) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102264984453258) (lf 16912449541) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412634141899923931268) (lf 1008918473160097846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1022425977131155478) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 846758099175309332) (lf 3440943) (lf 3440943))) (node (node (lf 127004935774371) (lf 12482723868) (lf 127004935774371) (lf 127004935774371)) (node (lf 8707854107422429315212) (lf 8855401027962940342330) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 1022435875017654328) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 990888685379911706) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3424613) (lf 999902481704517658) (lf 90119)) (node (lf 1035920284480454790) (lf 927853678659469340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609439695047) (lf 125356808634426) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177957) (lf 1022425979681292348) (lf 16175177957) (lf 16175177957))) (node (node (lf 1384601) (lf 125351036682247) (lf 990888686185218086) (lf 1384601)) (node (lf 26941189365801) (lf 95665565057068) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 9372026966613175435342) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6936651388628737638412) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1080966174076698682) (lf 108864268189756) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 1144009971319881774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553499295948) (lf 9372026976508780085344) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 7305658328797149446158) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 17046741118) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 963883575726948406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1044959918186889238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 120956211675156) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3408241) (lf 91270202834976) (lf 1204359)) (node (lf 12416524455) (lf 1080977167783411740) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418185) (lf 9372026955618059157562) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 16845930564) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 131950455947308) (lf 999906880556400678) (lf 13624369291)) (node (lf 3959873587) (lf 963872580610506796) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 8486529211176512684116) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 87970325725196) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 112159112495180) (lf 127550328799294) (lf 10182728842672787832836)) (node (lf 1548475) (lf 8265069182209072152622) (lf 1548475) (lf 1548475)) (node (lf 193520556769360) (lf 9372081028500401651824) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293453) (lf 118756785979406) (lf 3293453) (lf 3293453))) (node (node (lf 14966546583) (lf 1144039658134208519) (lf 14966546583) (lf 14966546583)) (node (lf 8486466157489704943750) (lf 15301640246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 1130493677161185312) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178821) (lf 127553281785876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3375485) (lf 891800692518862880) (lf 1220741)) (node (lf 12550758539) (lf 117655797940252) (lf 12550758539) (lf 12550758539)) (node (lf 963886882651390098) (lf 8412724216084984234060) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13577312605488510992464) (lf 124809469689944) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 1008901982968873006) (lf 107763951239216) (lf 1171471)) (node (lf 12416491669) (lf 14362001452) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769431) (lf 9298167937122211463254) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 8560136003903971360780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910037) (lf 14228168788) (lf 14765555780) (lf 1677910037)) (node (lf 12617908384) (lf 131953073193006) (lf 12617908384) (lf 12617908384)) (node (lf 811075) (lf 1022398488803180558) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 6789122476433113088020) (lf 3326231) (lf 3326231))) (node (node (lf 1319065) (lf 112155286667292) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 1144040757645852726) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 10738229280) (lf 893027) (lf 893027)) (node (lf 3408207) (lf 6936804516513626652694) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204805) (lf 8926461959) (lf 96768029491236) (lf 204805)) (node (lf 91277957943850287122169894) (lf 1080989262411497500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237781) (lf 9298122896727891165262) (lf 121510599237781) (lf 121510599237781)) (node (lf 111830139851395718072385586) (lf 639588118269378572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 125353251864630) (lf 999906881764360248) (lf 5435957263)) (node (lf 34638307680279) (lf 1080989262411497516) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509721) (lf 139653278580836) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436585663037500) (lf 14899314700) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563877013) (lf 117656804851798) (lf 15570108496) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 1135002771931463726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1022425976996937748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326245) (lf 8560036929110215540756) (lf 3326245) (lf 3326245))) (node (node (lf 10773096719422698307588) (lf 113254932594716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121509793849541) (lf 8265069188806141919290) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 1022425978204897318) (lf 1859755) (lf 1859755)) (node (lf 3490135) (lf 14765178902) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 120956614475802) (lf 155659)) (node (lf 2751782949) (lf 1026932871938015260) (lf 2751782949) (lf 2751782949)) (node (lf 999912930287337614) (lf 138550948364346) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906676941) (lf 1130522266342981692) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 9060679708) (lf 6936804525309719674918) (lf 1138699)) (node (lf 62125695672361) (lf 112155286749228) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 117661971955796) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 6493947545257412608012) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 990910677894496316) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 8412553062806469427246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862871) (lf 9371981942711529554020) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 792711605111881742) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477261) (lf 1026943869403299936) (lf 33537319477261) (lf 33537319477261)) (node (lf 118210990497987) (lf 963886874261880886) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273498665) (lf 1022418280818081818) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211577) (lf 8560172037099036901396) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335435) (lf 3359091) (lf 990893083829141536) (lf 1335435)) (node (lf 15637749925) (lf 963886874261880860) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 113263388508236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194319) (lf 1044959921408114758) (lf 16175194319) (lf 16175194319))) (node (node (lf 42333143932939) (lf 138547525812268) (lf 14899527718) (lf 42333143932939)) (node (lf 1466515) (lf 102262634922028) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 1035944470581657684) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 747674508118507532) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981046451145187332) (lf 13825064967) (lf 14496235582) (lf 10182981046451145187332)) (node (lf 34638576148527) (lf 9371873826633658515502) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 1022405085738827788) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687))) (node (node (lf 999887088542466190) (lf 126451891093509) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5973286983) (lf 16912449590) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 1022418281220735008) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293509) (lf 6125039690877872898070) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3473789) (lf 1044923081460154400) (lf 188423)) (node (lf 33538393350157) (lf 15435874332) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972254741) (lf 1026932873280389196) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 16846094424) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961593105863866925062) (lf 1080959577006932014) (lf 118759067680816) (lf 9961593105863866925062)) (node (lf 846777896962130068) (lf 1144031961552699436) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 66526426865737) (lf 9372026971011221946454) (lf 66526426865737) (lf 66526426865737)) (node (lf 1024123) (lf 9395748876) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 1026937269984591879) (lf 1044943972181082182) (lf 2214797333)) (node (lf 4765294659) (lf 8486511175887282241582) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1022413881966198798) (lf 1859779) (lf 1859779)) (node (lf 3375389) (lf 720657309608706068) (lf 3375389) (lf 3375389))) (node (node (lf 1843361) (lf 360476) (lf 1843361) (lf 1843361)) (node (lf 5302231115) (lf 1144052852273938486) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1022418281489170468) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 846759197478977558) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1106053) (lf 9060139036) (lf 990895283120865316) (lf 1106053)) (node (lf 97318524510351) (lf 126451891093532) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510330671253) (lf 126457662455886) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 5903624713299868942348) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 8926462006) (lf 118759604551736) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 138546787581996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8265118743802991411352) (lf 139653412798566) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1139548160517701820) (lf 990873291411587086) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269787) (lf 15301910628) (lf 1818844) (lf 1269787)) (node (lf 125907840311491) (lf 12482723894) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1044959918052671508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 96766955749396) (lf 3309863) (lf 3309863))) (node (node (lf 15369281699) (lf 125351036895260) (lf 15369281699) (lf 15369281699)) (node (lf 121509793800333) (lf 9371873833230728282170) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023323630321834) (lf 1022425978875985968) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277145) (lf 720660608143589402) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3178857) (lf 14765211674) (lf 548883)) (node (lf 3288670245) (lf 1135019264605519900) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092016033906830) (lf 9298167921729048674362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 15235252284) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 8925921324) (lf 101166210285606) (lf 9597722763)) (node (lf 132503030849705) (lf 125351036895276) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 125358553464916) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549845) (lf 8559982881516640485388) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403111059) (lf 927853682484691020) (lf 14765490236) (lf 10403111059)) (node (lf 1126003273486385306) (lf 9371783754641110941742) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114603743) (lf 1144039658134372452) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 101164599672846) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799912972) (lf 1035953267681312868) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118211393151171) (lf 1144030862041055286) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 137999044706330) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 1044916484390387732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3252619) (lf 8560136014899087638560) (lf 1597603)) (node (lf 1400875) (lf 1035944469373550620) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 116561923440716) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 15235530832) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 837765197128482862) (lf 101166881374256) (lf 81000833945388945089052676)) (node (lf 12416606373) (lf 13690830892) (lf 12416606373) (lf 12416606373)) (node (lf 8191327264458147414166) (lf 125358687682646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 990888684440387596) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 1026933973798649934) (lf 7969885260326791331908) (lf 1237015)) (node (lf 1432179320012849198) (lf 9371900848231422787630) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709958095064) (lf 76972458229772) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227925) (lf 82473304375316) (lf 3227925) (lf 3227925))) (node (node (lf 122056126677134) (lf 1135039056419192944) (lf 122056126677134) (lf 122056126677134)) (node (lf 7047028805) (lf 1080987063388209206) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1022425977802244128) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227975) (lf 87970996813846) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1044956070567280672) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 17046683676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308436063486509076) (lf 9372026965513663807564) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507124990128) (lf 2056412) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11745222795) (lf 1144009971924451374) (lf 127555160834096) (lf 11745222795)) (node (lf 1098981675118133396) (lf 16107044908) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103971162662587912732344344) (lf 131956428636256) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 120955674951692) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 1008923970718318599) (lf 118760544075846) (lf 5972959257)) (node (lf 13624729795) (lf 8486529190285791756334) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 15234875406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 8560009907512451268628) (lf 3178785) (lf 3178785))) (node (node (lf 87650737709102135901454371) (lf 8053424156) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13893198019) (lf 8265060181606887161914) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 124809335046180) (lf 2056429) (lf 2056429)) (node (lf 3375445) (lf 120956345892886) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646727) (lf 112159246352412) (lf 990899681167441956) (lf 1646727)) (node (lf 131403384938639) (lf 1144046255204073500) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 139651802185806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 666609714825691148) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 139646432886791) (lf 14899675192) (lf 10805715087)) (node (lf 1405154423445192728) (lf 954858784151748654) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1008925627771322520) (lf 16912449656) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 14093884496544902529086) (lf 7305586271203111387150) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1270030489893355530) (lf 16107044871) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 125908377215173) (lf 1135009369000722486) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805324288199) (lf 1022405086409916438) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506477) (lf 8560117993903508357140) (lf 3506477) (lf 3506477))) (node (node (lf 56628540203047) (lf 138546787041308) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 8486457139288823463994) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194637) (lf 16845766704) (lf 7584194637) (lf 7584194637)) (node (lf 3408225) (lf 747682204699901978) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 747685503234785312) (lf 1204357)) (node (lf 7046832169) (lf 13825064988) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434569) (lf 9298185936127558189114) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 1859646) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 112159112134700) (lf 91264834322470) (lf 10403045515)) (node (lf 16174686377) (lf 138546787041324) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 138552693194836) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 720652910354235404) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 13690830855) (lf 13153894462) (lf 14161240211)) (node (lf 33539064438813) (lf 9298077843139431333934) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114587343) (lf 1135033558257041510) (lf 17114587343) (lf 17114587343)) (node (lf 3326217) (lf 9529966606) (lf 3326217) (lf 3326217))) (node (node (lf 10805764239) (lf 125352379449349) (lf 10805764239) (lf 10805764239)) (node (lf 7896134315035445444742) (lf 1080981565829988406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 124809469181978) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522875) (lf 122060555845652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3449251) (lf 7305793446681575456800) (lf 172037)) (node (lf 11745452195) (lf 14362001436) (lf 11745452195) (lf 11745452195)) (node (lf 14295916739) (lf 131955086458956) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762097385646) (lf 1007696) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 79174300680324) (lf 954858787440328750) (lf 120958090723376) (lf 79174300680324)) (node (lf 12013838485) (lf 13825065004) (lf 12013838485) (lf 12013838485)) (node (lf 9076798001593970114710) (lf 138552827412566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 846753699920838668) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10256777044238889312262) (lf 113258758340686) (lf 1044942872669454404) (lf 10256777044238889312262)) (node (lf 12416589985) (lf 9371909855430677545006) (lf 12416589985) (lf 12416589985)) (node (lf 123709958062240) (lf 124809469067276) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211543) (lf 693635711844433940) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164750401552) (lf 1144052852743716988) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490512069) (lf 1080989262411497526) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 124809335013408) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391821) (lf 747680006884605974) (lf 3391821) (lf 3391821)))) (node (node (node (lf 139271) (lf 3506559) (lf 127554087092256) (lf 139271)) (node (lf 34637904994343) (lf 123153356161052) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330785941) (lf 954876378753957966) (lf 121510330785941) (lf 121510330785941)) (node (lf 958547) (lf 15571116136) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 117656670355510) (lf 101160438972472) (lf 1187857)) (node (lf 31339772796951) (lf 1080987063388209196) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509781) (lf 126459138850916) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347516) (lf 118756651761676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393367) (lf 1035945571099918422) (lf 1044953867785797712) (lf 12416393367)) (node (lf 55531042054213) (lf 9371972905825460846638) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 1022405086275698708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359011) (lf 738671706910261268) (lf 3359011) (lf 3359011))) (node (node (lf 12013854883) (lf 11677319196) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 16845668388) (lf 2056431) (lf 2056431)) (node (lf 3359063) (lf 108861718052886) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646725) (lf 1089564) (lf 14765293604) (lf 1646725)) (node (lf 1071953480082866318) (lf 95661135872044) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1761367) (lf 1035941172046774350) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8559955859918876213260) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 12483338298) (lf 122058407657532) (lf 11879587985)) (node (lf 1515673) (lf 1035923578652377134) (lf 1515673) (lf 1515673)) (node (lf 139103053717709) (lf 9371972933313251541088) (lf 139103053717709) (lf 139103053717709)) (node (lf 140204511772910) (lf 6493974567954688507918) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18143888236565) (lf 16912523388) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1026932871938015286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 124804636737558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 990895282047123476) (lf 3457327) (lf 3457327))) (node (node (lf 127005338443943) (lf 1008908577555300380) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970472097415308) (lf 963872582892437562) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315693613) (lf 1044959920468590648) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 96767358402586) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 103364428267546) (lf 155655)) (node (lf 1035923583082487942) (lf 963882476215304220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131406606491847) (lf 126456320278586) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980517101) (lf 124807186874428) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646745) (lf 125353386082332) (lf 999895885439959078) (lf 1646745)) (node (lf 62125695688749) (lf 1135002771930857516) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 1135020364117508174) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389599349) (lf 675616914080448524) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422724115) (lf 1080966174210916410) (lf 120958896177212) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297895628) (lf 9372081019704308629600) (lf 138553297895628) (lf 138553297895628)) (node (lf 3195139) (lf 990883187016384526) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 17046683655) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 13825065014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 15234940950) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 122055723302932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3441009) (lf 792721500716531744) (lf 1335431)) (node (lf 15637749927) (lf 113257751363612) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192781) (lf 1135009369001230394) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 124807857963078) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 8926461996) (lf 108862791794726) (lf 7453250302387237781643)) (node (lf 3691405347) (lf 12482723884) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 8855464092651374805076) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 7231862344203410636812) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 1135019265209892940) (lf 655422) (lf 83418980732527781374738436)) (node (lf 16980091067) (lf 8486430111093989425198) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 1022398488668962828) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 14765113358) (lf 3162383) (lf 3162383))) (node (node (lf 14966546575) (lf 1144039658738401380) (lf 14966546575) (lf 14966546575)) (node (lf 1646665) (lf 15435874358) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 1022408385615937568) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195205) (lf 6125012669280108625942) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 3391869) (lf 108862389141536) (lf 1351813)) (node (lf 837765199679471754) (lf 1144031961552699420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 9371954907919625748556) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992432) (lf 1044959922616074328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448974183116652550) (lf 1026916381478387758) (lf 108863462883376) (lf 9961448974183116652550)) (node (lf 16443187365) (lf 1008923970718318636) (lf 16443187365) (lf 16443187365)) (node (lf 66526426882121) (lf 1035945570093285462) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466033208) (lf 103363488743436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797335) (lf 1008922871206674439) (lf 1044957172494827588) (lf 2214797335)) (node (lf 12349472928) (lf 11677925422) (lf 12349472928) (lf 12349472928)) (node (lf 811043) (lf 1022401787338113038) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 6936696429023057936404) (lf 3162395) (lf 3162395))) (node (node (lf 15100813465) (lf 113254932512796) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 1135039055815114806) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 15235022880) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 828744800177422358) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335877) (lf 8925839388) (lf 990893084097576996) (lf 335877)) (node (lf 91277957943850287122169870) (lf 125352379449372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 9371909873022863589454) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023669) (lf 990869992742436876) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 126452763508790) (lf 107764488110136) (lf 2214731789)) (node (lf 30239992635415) (lf 1144039658134208556) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 131956831289446) (lf 123709622493385) (lf 123709622493385)) (node (lf 1139548161054703836) (lf 127552744914956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563942553) (lf 15033171973) (lf 14765719640) (lf 14563942553)) (node (lf 97926681115943860034904068) (lf 1144009971320422446) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 124804502519828) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 91269397528596) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 117653515976732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 8855364999165921312826) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 124805710479398) (lf 2056395) (lf 2056395)) (node (lf 3178841) (lf 14899396630) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 1044919782925271066) (lf 286731)) (node (lf 3288670247) (lf 1035940071326973980) (lf 3288670247) (lf 3288670247)) (node (lf 1071970524325265550) (lf 139650460008506) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980484301) (lf 138003474776124) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 139647037456412) (lf 828753596270444582) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 117653515976748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713690646) (lf 8855401042256591503444) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389566549) (lf 6936669403027247153164) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403094675) (lf 1135009369739460666) (lf 118759872987196) (lf 10403094675)) (node (lf 103916399648923) (lf 8855274920576303972398) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321431) (lf 9298240002412830916708) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 990888684574605326) (lf 3547567) (lf 3547567))) (node (node (lf 33537050976269) (lf 1035951068658057312) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007083520195) (lf 14227767350) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642343) (lf 1022420479841370138) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227961) (lf 107762072190996) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597579) (lf 3391859) (lf 101165807632416) (lf 1597579)) (node (lf 12416589993) (lf 14227767324) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 8412643151291691417676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194287) (lf 15235334214) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 139647037456428) (lf 127554489745446) (lf 24740957921293)) (node (lf 12550824099) (lf 1135009369000722476) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 1080980466855444564) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 747674509326467084) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 13825531982) (lf 1802302) (lf 14295408787)) (node (lf 69823216705591) (lf 7896161322331974303790) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 1022407284762116108) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326223) (lf 6789077440436839301140) (lf 3326223) (lf 3326223))) (node (node (lf 122056529363094) (lf 126451891093511) (lf 122056529363094) (lf 122056529363094)) (node (lf 7047028807) (lf 17046683702) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 1022420480244023328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 6789122477532624715798) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3506557) (lf 10738073632) (lf 319495)) (node (lf 33538124849165) (lf 16107044892) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308436063486623812) (lf 9371972922318135263308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507124990184) (lf 127558584336488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96216999387275) (lf 95666438078510) (lf 1044956071641022512) (lf 96216999387275)) (node (lf 1098981675520901284) (lf 15033172012) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526426865689) (lf 9372081014206750490710) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040507) (lf 107761535320076) (lf 1040507) (lf 1040507))) (node (node (lf 3825410069) (lf 1080980467727859796) (lf 13288210502) (lf 3825410069)) (node (lf 5570601027) (lf 8855446057362144362542) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 1022420479036063758) (lf 1859747) (lf 1859747)) (node (lf 3391773) (lf 7969714097152671875092) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 123151745122332) (lf 15100813457) (lf 15100813457)) (node (lf 13893214411) (lf 7600977394952135344186) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 1022420480512458788) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 990895282181341206) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 102263507337244) (lf 999902482375606308) (lf 1187975)) (node (lf 97318524477583) (lf 1144040757645852700) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470204565) (lf 131955220676686) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 138547391594550) (lf 1044956072177893432) (lf 5436088337)) (node (lf 1515577) (lf 1144052852273938476) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 16107110512) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9335178535360133824700) (lf 81373390077966) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 32437539397651) (lf 15435874311) (lf 15571058792) (lf 32437539397651)) (node (lf 125908377182403) (lf 1008908577555300406) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563297027211302) (lf 15234924564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 7969822183543728963604) (lf 3375405) (lf 3375405))) (node (node (lf 15369314469) (lf 126450682740764) (lf 15369314469) (lf 15369314469)) (node (lf 130305886822541) (lf 7896161328929044070458) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 124806381568048) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 990879889286758426) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548899) (lf 3228009) (lf 14899429402) (lf 548899)) (node (lf 3825541157) (lf 1144026463994478620) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 12617474108) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 9060139052) (lf 846767993571999782) (lf 10403029131)) (node (lf 11879702673) (lf 126450682740780) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 126458065109076) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 84671790792716) (lf 2072821) (lf 2072821))) (node (node (lf 12013723795) (lf 954875280114745420) (lf 14899707964) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 7600977388355065577518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 9372081021903331885156) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227913) (lf 990895281644470286) (lf 3227913) (lf 3227913))) (node (node (lf 10805797015) (lf 1080989263820882020) (lf 10805797015) (lf 10805797015)) (node (lf 127007486173379) (lf 14362001462) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 1022435873004388378) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 9932767252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 103364830920736) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1080980466318344220) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 9371900864724097204300) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 127558583386192) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 837765197262700590) (lf 990895283926171696) (lf 81000834017446539126980612)) (node (lf 12416606357) (lf 1008918473160097836) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061571222) (lf 126458199326806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 96766418878476) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632912558071889926) (lf 1035941173053407310) (lf 8560181070686570725444) (lf 10256632912558071889926)) (node (lf 12685090993) (lf 117659421818926) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764448) (lf 1022425976460066828) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277077) (lf 5903651739295679725588) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1135039056553410672) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1135030259721961526) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110461640) (lf 124805307826208) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260743) (lf 90170020102166) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3408255) (lf 14765260832) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1026943867054456860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510599237843) (lf 1135019264605880396) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507124957360) (lf 127558584352872) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 13892706443) (lf 102263507337270) (lf 846777889176649784) (lf 13892706443)) (node (lf 1098981675520786580) (lf 983084) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103972048106303450790821912) (lf 15033368672) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 1044912086343876620) (lf 2056379) (lf 2056379))) (node (node (lf 5973155865) (lf 1008923973335646294) (lf 14765572166) (lf 5973155865)) (node (lf 14161600707) (lf 8855464071760653877294) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 16845488142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 87970862596116) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 139646432804892) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 8412634134196832010298) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 124809469263908) (lf 1941707) (lf 1941707)) (node (lf 3424597) (lf 10066837526) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 113258757996572) (lf 11006509092) (lf 1187973)) (node (lf 792729753094504590) (lf 138546787581980) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9002984002601856041108) (lf 8412724217184495861838) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 927843786880041018) (lf 127555697705016) (lf 11879456911)) (node (lf 11511308765289750265880) (lf 11677384750) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709890928845) (lf 17046683768) (lf 123709890928845) (lf 123709890928845)) (node (lf 1720444884832141374) (lf 82472901722126) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12550627475) (lf 16107233392) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 1144016568389681206) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288167) (lf 1022408384944848918) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522861) (lf 101165002326036) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 139646432886812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 9298113878533520130106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194605) (lf 1022425979412856888) (lf 7584194605) (lf 7584194605)) (node (lf 3440993) (lf 91269800181786) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 7231871362397781671968) (lf 1335429)) (node (lf 7046897705) (lf 1008919572671741980) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 9371972912422530613306) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 2056254) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 1089580) (lf 120957419634726) (lf 11476787339)) (node (lf 16174686353) (lf 139646432886828) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 139652204838996) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 720652911562194956) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1026932871938015237) (lf 120959567183934) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 7822347324439237607470) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446862) (lf 1144040757646000230) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195149) (lf 107761669537806) (lf 3195149) (lf 3195149))) (node (node (lf 14966595735) (lf 125353252028516) (lf 14966595735) (lf 14966595735)) (node (lf 8486430125394151096454) (lf 1135024762163740726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 1044959918455324698) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162431) (lf 14765162516) (lf 3162431) (lf 3162431)))) (node (node (node (lf 303109) (lf 3473785) (lf 882793493264105504) (lf 303109)) (node (lf 12550791339) (lf 1008923970718318620) (lf 12550791339) (lf 12550791339)) (node (lf 14295916691) (lf 13691191372) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 2056272) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 11678031918) (lf 11811668016) (lf 918813498284261508)) (node (lf 12685090981) (lf 1135020364117164076) (lf 12685090981) (lf 12685090981)) (node (lf 1777753) (lf 139652339056726) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 846753701128798220) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429659287) (lf 1135020364855738446) (lf 13153992772) (lf 14429659287)) (node (lf 103366442483872) (lf 123156980039726) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709823844512) (lf 1044959917515800588) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227927) (lf 990876590349172756) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455658008) (lf 1144052852877934716) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14564270279) (lf 1144039658134208566) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 138003474546720) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457357) (lf 990883187553255446) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204807) (lf 3539327) (lf 8560036937906308562980) (lf 204807)) (node (lf 26941189316623) (lf 1135030259721961500) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 9371900865823608832078) (lf 117112149942421) (lf 117112149942421)) (node (lf 958515) (lf 5534662810227242549260) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 117653515976711) (lf 120958627594296) (lf 1140973581)) (node (lf 34638441930791) (lf 1135030259721961516) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441764553) (lf 131956697071716) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756220) (lf 122060555780108) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14563877015) (lf 1080981567373705302) (lf 14496235600) (lf 14563877015)) (node (lf 55531042086981) (lf 8855473078959908634670) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 1022407285298987028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 8560027921910960783380) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 1008901980485435420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 7822347331036307374138) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091)) (node (lf 3408215) (lf 1044917583902015510) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253521) (lf 1105948) (lf 14899511332) (lf 1253521)) (node (lf 1071953480082833550) (lf 837765192095219756) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106587207) (lf 9298194954321929224270) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 81373255860236) (lf 1859763) (lf 1859763))) (node (node (lf 792721505079378060) (lf 12483354682) (lf 12616974396) (lf 792721505079378060)) (node (lf 34638710399027) (lf 1080959575597170734) (lf 34638710399027) (lf 34638710399027)) (node (lf 1135030266232471756) (lf 9298194964217533874272) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204511772894) (lf 720654011073822734) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 18143888236557) (lf 16912449543) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 1135019264605519926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 1022435872735952918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522863) (lf 999902481301864468) (lf 3522863) (lf 3522863))) (node (node (lf 127005338427555) (lf 1080966172666970140) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 9298122885732774887482) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 15235219512) (lf 8389501005) (lf 8389501005)) (node (lf 3539297) (lf 990893083426488346) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p32137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5a94ac6cd2529482e02b920aa55309341248ea88e0b1c1400c40a1814217b2953c46121a14a96857864321514a8e86a90cd0d8242d2950c683023e4a72221c5e5048a090c34184418882110c01b529fa06e442c291910ea53b17942f180a724014a6e881856921314a6630e856ca52f1b4460652958d9e33e2949c05909694a4678e825f21414a3e7fe817f1d6d4a367bb817d20014a2e281843b08ed0f5e1eb80d7014d4a261df83c306b14a1e0be81891d253d2e31683cf08213ba67a68ee908023d2a371c6cd0dc54a16198832d11e54a0e44a8891065a226293fc5430c421ac493f479586621e5291ac52b108f48d44235281839a0d1a93fc1f50ad91e5631286638d9a198a388c7110f291dee3bd8264a4fb1a342fc86dd8d9a1b723b9c82b0ee549ee0c18d8a8dbf1b3436f52799eae49de75281831fe1477631686549fd718a432846638dba477433147c990561f2274dce8f1d36060c7f54e8f82fa062474746e38dc61e5224ac4950d0549d6368823b065a0c12939c5e10ca91e6e3be879aa4e308346f4526f8c561bf2936c6290afd203e31782990ca11f1e407883d0f8d201e4158806a4d71d6c0e04717906a1c5c03552698862269e4d3806aa4cf201441e884aa4cb05740455263893212840d952618fce1cee420873a905f2124417866492531214494525f837a495692a873e8e67210c399525d8eb2070a8ebc10302711c7e8eb871ea4b70ccc589524796ea491c5e64787907a1e1a418c83d106219923f5c8350fd549663aa872790821c9a92bc1bd0fd6495641a8758a4a720443cd5251865a2f32927c6af091247942b5524d90861c7a925c16701fa022a924c32f248f0cc458152458faa1142921c4db0e3301ac38c87ec934f269c38b52418fd6269e41a87ce8ec320d43b049a39346269c045523f82d2022a91ec29f053a022a23dc62f04f911ce239866d08f548ee1ab835108e148e615882af240946be36a91aea4471b5435a86310df91fee368832f0ff51f8691186fc8f8b20f43f045cf8c3210642e787c50805478e3d1879c902320ac40848538a2a45ea37ac6d1065e478a331c8530f2a1b3c37a8663060948de8d488448dd70c9c375523590921fd28f3c54323cd48ce354861d0de548c61c1856a8dd3181c37451a18c0602c48d0522f864643ea916c3cf07e548ae1e2808aa337161c32746eb8dae1bac376866f23351d1e4208746a4531d6c913c71900d51e3e41a878e903b08b42df47c5903a21243e247938fe21e4a3b7c5790b791c46388876ea44b182432752238cea0c42910c6170de5487e3178654903f207c2e746fb8d6e1bea385c70b108d487636b823f0629486e11f85eca433036420851a386ee0fca380c62b0e011f0e8d187c28ff71ab437b470d8e1a1fea8fdc61723f5485e282916ca3e30bbc141833e89df18048f844eb89d6021c2775215887a10fc01b52138dae1c0a18cc6d7063112ee36b86b70dfd12d625d86730969484631286cf0d5a0ccc37a43d587ae0f5401b456f8a8615ba907c54b0c660e6c35c85848dcb1a3c372520d844e08842b0520b8a96153c10152098a1e14f2903c7c10ffa1dd2902c3d307a200da901d1ed10b148062a6854f006d47fe35586f28f7f20ac3df51fd89f6183c37643e38bee10641e680b107c547ee35686f2a3f3191c8fbc847109220928f4d17710451de62fb91e90c8e1de442a8822a3eb185c8f9c6cf0de947c637088450e22214c37951efa0763e2c0c48ecc8eff4774429470f8e1e1dfa3bdc77b23db20f440751eb847609928f4c237050e09928bfd17f0b9d479e1c1856ea3cb204441587e2a3c70a9418251e184760a9418651df886e1222379c6cf0de51eee42988550f75477642a88448efb20ac3be51db840218d4102471990421c622b9c351073d0b5e02b857304e2080a166c2cd0cde0b5a0dfc14d020a04940df91d98e66475e4218756a3ab039c0dd41118226044434151d385520c428e8c49309361a0a822c3ad076e41128e7c04502c6022a8e6c579078246f28e5c1d703e10d5602c8355079e0e7281ed03d07560ea481f503da08a0ec481e51c98c1a18242dd5173880a45cc1d0835107e545ce1de83f2880b10148b951c782d20f1c8e051c58c66470e1e785eca37b015c8de51c180ae089404551bf84360bd23c1c215001e000412481e50f060a3a8dec205006a0e828ddc4ab094a1a0a8dcc0590782022a8dbd05d0c86413a8dac54b0daa1ad434140bd808602f23c1c7830ebf210c3af51b38442015c0eb8204a3630044002800100d60e1438987b190821ec2371c711108a1b8a8d7c6390df946b6369860b0d261ba28d5d1ab0dc621143888795105a0c142e68664a35717142e48665060a20c441e8798a35321543ca51a78d9e0a94356830d23121bd28d2d1910a49468e42a87f2a343105c1e683e2a33f105c29451878c06461a8cec6d7064e1ba48cdc5d9062146663078500a32f0aa416a5195898214922afc5490abd464e39f88350e5546468bb87f2a31f1b4c375518d86da00da8c5c54906ee15928c4c8570f2f21243cb51878162095a8c2c6d30dd1460e20b8524a3030f142df47cb8e4e21043e5517f909220728bec6870bfe1b728bdc6d50e0145e6152830aa2ef215442951758d2a1bba8b9c355074916e61e68383080516de2db80890b71) (ReplayFast.packedGroup 6 0x4de631986b9073615f29bbc3c70b814dd634786dea6e71a5c8c247e1864e4cd43f09184a6e31a8c418536f8d2e4db61959184a6d7172436e53698bf2180457244438552110c8e95367861e1a0a9b2c6db0efe1bda98bc3cf0c664c5a9b1c60d26c31a6c2af535f812a00da9aec6390e054d6e30086daa6b313143635357864a4d568bd85e123a52d7e3128b5ea6a70c8c56a53518986122a9a7c6db0c022b529a6d20324fd4d2e35c857ea693150c358883090870aa418946278c4e210a9a3c58b19cd4d161228314a68708fc98953418e362112914d22903754cfe044808509e94cf60fa90a0a6771a1c95b4307854a0c1a99cc0f907ed4cde11282068fc317442ec87e0a66b199c33786fd0bc20c42999c08306f54cc621d8474a65f0dac238532d85520b42976c43725d94cae3998712a65301fc27a532784720c22992d1910a4d4c8e1548682a643211c29349a7934e10ba98fc8570e161b6a98ec5f90d1a1b6a98dc243048a485298cc09901794c5e1cd840aa62b4c2c2935313864a474a988c6b5261f18c4381530d898a149a985c7f50fe61c2c8bb86db0b861bca984c38109111f663488437089e1f643ea88070fba155c24493078b0e0e042be5305a1d212147e552ff8afa160c2e88635241a4bfc10053038efe1b72980c6350af94bfe0eb8560a5fb0d441ce51e1a56e105c8f0884ea58713ec96152fb8c621ad41df83c70af94be621d8470819f0904067827ca5ef413c82384011e014bd61138200a5e71a3c95b52f186c24bbe3d0806aa5db130c24452eb8c161a4c37352e98d12155a973c82d0d864b963fe883686e718341b9855ea5c70bbc16752c98c164b22970c70b10714b7e344858b0d894b7611985bea5b709f413f823d04091e163c28714a5b308fc18852d7a0ba4144360902ea5ab1c543c28290a5a7162c8b9c5fb22e54b4627d853aa59f21048b852cd8c021b72965c60b0abd1c1e3838728827704ec39d8708a5931a4c2af52c789ee0ddc21d84dd0d3211c28d1c3cf0c1a13dc8d152c58c1a468a961c60f0dcd4b061e7840aa57f0a5c149808aa57b18e48bd52bb889e1f6c40452b98a021b9a95bc5ff0db54ad6306869906ee157a959c6b7235d16e620b85b8a533183c8c246fb8c6e1bea927c60f09fa1b9a918c49909e547863868524a3af18dc2888702a35713f41be51a7836e0d1a8bcc68b09961b0a8b9c35f0aad3a3e26286c290ab08c42df48498c6e1c0a421c237103110362ef840c908343d43609168907b0d441d0483b89861b0a2e7c3cd0b9d20d636691aa9067150c92744ef8d9a13ba3bcc2870ef106fe0be81be905b1abc91847e18daa1f82415c05922e520a619791a68b73187c2dc48218a864a6240fc18b1d1d206e02691d6902f0cb48f043098da20c222abc5410aad049601e81248ad7150c2b541e7807e079a0f4c03f03d1079601f81e486c701041b1436180820d821b2c04106c902de01d80b6817300ec05c40b3807602ca05ac03b016904ee026813a8273013409c413d809a04f209bc04d026d04a601e8128818f012c06340c980960322066c04b0199032e02580ca83ef013c0fb412d807a04b21b3c04106cd07e602781f8825700f40954127807a049a405c6d122f10e1e0288386871301441c4438580a20e121c5c05107151bde36786f68adb150c2b6474f90921d3a3dec8490f79200e42488028e37215438d41d590aa07523fec85510151f7642a87dc8033208400c47ab90421eaa3b5c8210ed51c8e41087228e5b208439647d190421f423dbc8210f6d1ed641a88168f5320d43d44769906a1da239fc8350e7d1cd641a87348f4720d43da47898f461e223bbc7a30eed1d4e3d187528fcb1ff43f247db8ffa1f6a3e0c7fd0f811d463fe8750903320ac40f4805905620a23f8c83d10751f5e41e87d68f5f20f440247a18f421eba3f7c7a110351f4e3d087ee8f731e843e947a78f421ee23cfc7f110311e163f887848edb1fc43b647638fe21d8a383c8430e0d1d9e42187a68e93210c3a4470590821c123aec8410f3d1c7642087668ccb20cc332471b905a19920eac75d03a901ae38e806a8e2b1c6c03547138e2a01aa384c71300d5006638480188e0f1c1c00c479d8f3a1e8c42f91f2860b1b44182430d8da20c32183c6d1060d0c2e368830a8db71b3436d46e18d9a1b828bec6cd22f915662a08558a5131534944526f8daa49ba936c54b24d94ac630491dc8e031b5438046e98da61ba237dc6d50df50b5e11182d6a3b7015c8ed52af81f602f28bac6d322e948362a4920c8ae701642b951fd8da647f2956c62323fd474e36b91d2880b016420251cb8442472a8e6c22723994aae04b80bc8403015c100420380ae080a102c0570409082602b8208874301641d043a580b20e921cfc059073d0e7602c839c874701641d146ff8daa1bfa37ec6d50df91c0e36a8702840f015c10341f1808e07c2060c0430181077e2a781de86b315341ac4133808a04ca06dc05301b516162a58584828701540a140bf808602fa061c043018515862a485608ac715242b145838a96160a2c0c54b0b0115fe2a5857e8afb152c2be437b80920dea1bcc04906f10dfe024837e86fb01241be43118dae0c42189c6d706250c5636b8314862f1b5c18b45658a921592377c6d30ddd1bb636986ec8dcf1b4c37352978d9a)) (q (ReplayFast.packedGroup 6 0x15e43608f2a80b7016c223800700be046409880631dde1fa4258c73302510466258805b0d3a013c78580511e42355c6aa811880c7016c223805f00c6056c0af8f011e4a493c26d44b18962014479083bf077a021c02d869d08ee10ec21f81428963021c02d869d00a23c846ab8d55021a12c478a82b710c912c602d80511e420efc044808701061a74258494382be1284254476f844e1dba430c35106f9016e0288f21290e016a02ec7ab0fd9016e0288f2100b62184792805d010e0ef40a18f1f022a043477d8eef089a25444a184c5128e07340df8f0080bb218479280511e42013c78591cd1e5601740a1815b02b205747778f150d8225444b1844d09823c7c4c892fd0a2614f202ec05d00660434777869b06fa3c7c2268951129a1b042aa8f15058e3c0a430c0511e42057c254c3bf09e101760278f0b00a23c846ab8d5500ba057c25083bf0233050c01981190af60e8202ec0511e42521c0278f0b095208941138f151e4a3cac360895100ba3c044b181cd09822552254cd551aae0144790804f1e160174780815b29163c542548143006204642bd82048953013c785815b00a23c846ab8d5509520774102819707263bec0e48339056e470478c8eef030a2182a45c05d1e02072402e8f0102b612c60278f0b00a23c846ab8d550962081401881dd10cb12a40a144b19e4a013c78580511e4201546ab8d550af215ec79581190d82050c4328393011512a625484b10d05017602e80511e42521e2568f288f6b1d5c399812480bb3c940278f0b00a23c84a4385670af215ec02e8f2a80c31d640e0405d9aaa355c08c924f00a23c8402e805f00c60184a448f150d8225440a1808702b23bbc0e0844d0eb23c7c3da83510b4a15441be548982ba5052a43cf25009e3c2c0288f21107a3c7c8d991cd1e06158c7958555129a256426189a0a37b021c04291bca90b089410249559e4a25544a384c31321520e08681590285493e2918f229d571a549274e859d560ba47425481855e090c188547f8b0a4bd42be542b8aca08b42af4b17884e107c58b50b98d1250aa837cec320de092c85c547d81f60fdaa3dc60906d20fdaa3cc4cb28431a84a108526a8ef015402981b4a8eb1ab48f954738d72110aa38c54b0d724df2a37c47707da11d29b9c60706524dca9bec43b26f951b698186f28cb348f432bc6590ba2195a416c543105951ae35284c528d31b6c97086c2a8cf1adc37f546580620802973c6190a86163c9735463a5c21b1aa30c7fd1089517e1cd86b90965497638b925ca8bb1654361545b89fa45d2a2cc097062947162a591c4a3171a648c55457a8521b0aa2ac6c325ca15aaa29c2ad02220b52a28d1f30b960c12a27c6c5289b1fc4413544b8d7215f2404c5ab0c52193a0e3c1c709ca14f20e5c1cb0a791f062ab83e10f822022a24c32b231d511e30b85f5084e1912a22c2390609510e307936ea8830a0c323541b8c2e1a842ca941aa87f1a548c7541ba83647caa1ec5130a7550ee1b58358a5c7216c42c88070fe2156436281e125c550e633a82cea86f17cc3705425a84a216aa1ac2c908e550ce1549197059e058c0995431900620929d9d3b310b150be2ca8559285b50a4362542b8b2a155aa14c8031071509e19086e0a84b201432354238be61b6aa10d1910de547a68f486f2a83f109c292541d86ee11e2221c6d70885506e8f48644a8331a3c36d42eda4fe07d4409878905d9505e0889402a72b0e841ce8355272950560a181198232045c3415413812a03cc05e54118f4e1cbaa07c63504f150362329402a8171134a04c10302510ff62e885df07ed0fd61fe85d707e9501e1f883e90bd950161d4834d024e1ce41b0540382c204ca8e1c37d06f218348e15401807603ac38453ff81ce00ec02681030e261ccc9fc53fd8bb217ac1fc53fb806200b40bd53f98312049a9fbc10502fa049a9fac3c70b7a15942df86050b794fce34d8564a3930f042bc91c923860e7a209c44d069a0d82206c40d08254fc62919168a7df16fc9f6c08509e54fae03f84f2a7d304dc00981f6a7cf0f041d153e58cce19cc23a53e38ba2177c1fc47398f421ce29f0c16709e54f7e3219170a7bb16241b153b98be64ee29edc3af0e2d4f6610b803f009a052491353d784664dda22cc45908ce1a0a9eac28105414f4e08d8097061e05ea39ac7350e554f4608d8682a79f040c09353cd844208029e5c55d0b814f262348132a78f12840a153c588fa13b23b1c10f02651c963b18724a787025c05f53c1811e032405a924d0e514efe092939702714ef62328132a77747cc8c4d18906094ee68fc86daa76f0f549ca53b5845607c2915c04924554ece3f886c4a763189459f53af8d3a485423b53ad8e3620da9d5c2a51069499e9338556a04f038c0709026a753024c06453a781de039477e50c1876e0ec486053a5876e38da133c23b04cd20f61de883ca7471fc442c53a183a607929cfc55f06e620f29cec6010dc14e6e3bf86e0a73303e406153978e661cf29cac6330bd94e4e07980c2a72318948f9538f8432489a9c6c23f235e19d418c538b8d0e1b7a9c4c323270f1a3c966538586260c5433a93838bc21bf29c0c7230e6d4dfe11f831899931a8437b4c8fa6fe323c2658cc8a6ff13142608cae97cf17fc3704bd997ce105c5ec537d8d3a1a0a9bdc07f0265) (ReplayFast.packedGroup 6 0x55c2ac8c14f025955060729540a9e70394a79472582961c92a1fc0e5287d536e07b94daa7f305349fc53c181be4f02209c3ad0825502e0a5940a838f143c0e341cb8a26072a96fc6a325bd07562a381d4a61f1ad4987558782be561a9d7c12f275d4f260b293c8a79708b49e5547b87a251ea85cc5f1217120b630f882c90131814404549b845207c2813c0e5204d4e9e07893a6a6d317cc9b448218d52208240dc1451035205e36888168523038c1488781a9361e02ac7c1610ec5027e07b809e80b7012c02d4861877a2182a53c0f3294d46f61e191bca8b7183ca2d52fd877a4bf22b9c3bd0ae5472e02391caab1b18ec06c82808f3b0cbc3ce86f4aacf08e41978304a63f4c7ca3a53bb855a559a2e4c5b306e5170e2e185c927754c3e28d930eab170f1c27a4b63978e308c1968b62a47f08bc91f558984621702ac3c4a30285561634c8562ab0748f42df446f88be11bc3415581809a052c38b557fa6c207c20f3c2130aaa074c0f3557d81ee036c04f80a084eb090413a80a0aaf718ec2075579843e55de0ab8716aaeb472c34d8372aae754cc099557182ae1b0426d556f80821ea438b800b06c155b607d92aa8f971f2c216556b805a0b5ca7c471f8e3e4752ab4c0a5014617b2ab3c2ab006d4f360eb93ccaacb18b41e786090bd9017602e8360aac71adc93753238dae4c8aab0c3cd07c154e69d4810b2a71557e393873b01924fae006813684ff020c9f5427784fe178413b46ef8c161bbaaaec31f13f90df62a6854906f9556e07c92aaaab31abc26192e6aaaf1a1ca365555817a0fd2aa9c6290af955461c1858b1065531e08194c6a79f05149e7554fa44e1fb426c554d81de49729e8c6050ac1047608e93d0aa97023caa5518b8c1a462aaa5c0df016954661a69518aa93074c0fb554780820ec49135499a93202d2aa2c5230381550e1df808aaa83024ca79553f82fe00ec0779501828e5402a9ec05124b954ee97086c8aa6f0f1ca9b53af8056009400e8031275d54e68c98136aa6f059c3ee55358ace0812a99c02b0179017602e84d48f6b1ed40de5531878a0df2a97c3c1074154b61f680beaa5705a41e384f0a92f525c0dd552981f202faa93c1252a4b47640dd552381f202f2a90c351077a0de2a8fc3c309d9547607583df0169546e04880b4aa330eac1c2525f828e497c09c55178292087c09b951585ee538e3c98742a98f0514a7194c6aa27023c06f80c8aa231d5c0e1550f822a050aa86c22d2371542e31b917aaa13043c9de53db80a24f6aa83c01d004a022aa82c01b0046022a088c11102650b1e16382b50d05540e03f808309e610ec27a5501809a48a22b7c82f101a15baa7fc00d016953f6028834d25e14fde0a693f6a9f704740bd54f98132026c2f654f7807a070c3ab87590e661c5c0038126a9eb098c06354f388020322a78c25f018d52fe01e94bea9df00f40a883b7297d4f2608793c8a87f023c1ef80b6a74313e4a1f47dd808603e404547b387520d341c283610ece1eca37dc6a5086e1a2c36388370fba123228bc6870db909ce28b86fa84db09b413985ec8e4b121409c40b981721c949d054ed810a021c2bc85bea98b0844a6253cb878a4f2aa75c71529d31e4c17a54e7807e052c02683bb271d539610b82e105e94ef60b293bca9c74e5c09354e18f6e489c001838492a303b44a8409f813e09b406d54df837a476409354dd877a102497e54db84de080c01680daa9b301041d992269cd7024c063481f903e39ac0c08e72a97b52f40c681811a5536162428d849007200c40654d7813a4802a6acd970a46364aa69c5231bf553460708d5092ab19f4335835b089a11dc4aa54cf88ca52caa66cd5d02a236ea652c58f1949532e0a78124a9930514a63c103026d531616f82f4a96316246295271a96249c46ec54c380260792a60c155029a35a2a5fd2270e6e049aa5ecd8f02fe34caa5dd2270d821e4417c54b9812202caa5bc16508ca13d2a5ac0f101c635428d5d1ab06f552ce0ac810d026552c610c82131b953746020803f1ba152bea57818b0302356aa57cd6302fa363aa56d4ad0e25525607380ef1a712976a4a8a5ca95b1ccc09654ab88da0fb41bf4df19be234cc0c48d629be3062c6f854a99c6e148c7234d4b809e012c6a554a7812a036a6f8c18d1a4d377e6ef8df1041e37a26efc21d0426377aa52ce350a463912a51cd690a46359aa50cdb702fa364a6accd65090a3562a0dca6d1cb932b62f8941a94db15242a58a6c995332a42c48caca91b04e493084d494db29b4a46949f8b1e1654531549d81be489aa4dc727018d526638f81bca92f1d5439d8136a92b15242a58a590b16295aa49c02b017d52463d587409af701440268d7aa91f397472586c11bfd52362a4854b291729ac2c58a64a90f034c20853c78a96153c102524f9c46113472551bd8a921534230837c9b070f1c538ce4b1c76148c6e34947808a251a536c5490a9626465338a710b1229b24aac5490a96255451b496380d61e841b34955946a162451949518e2e01823c2c785051d25367158e45090a360a4a3c10f012e4802377c6930ddd219630b86a123e51dbe1e0876e80b7013402d8ef68e331c6426a47e98e2a1e4c8df41198ba2176413e406382be4f1a02dc0511e42521c0278f0b00a23c8402d811902ba057c8de8f151e4a))) (q (q (ReplayFast.packedGroup 6 0x3902b40c68b2d015a16345930f0c621ad466a85f30db6212cb248cb289130a94aff86d10c7e1222b41c6a709865714170848aabff2e8c1978cdaa4a7150c9294cc1abfe202a52cc84b0fe221344088cc1198657ec16f9646947f1b44345964b147e150c52c44918c3e124212bc1e104ad5a061968b4f169a17cc36d95f7909a212c40887f12bed59fe1cd840cabef57dc16f95faa6d704fcac5527f8f2e1c2c9b58304947f28fc52d8a5924a7163cb0d48178b1e205c929927eacfb203c13b822725b558b60ae8142ac471814b1147e58c2e4c7a332c4472c59122691186a70d16335466995630e02150c6598437098619943f2851d09120e0c63456018d161654b00538784720c7c9c392370609515e2ca9457217159ee36882392b730f34adc52d38d164b4ab3cc227040d59de0fa95faaceb1a8491056738c2e47fab38d56902f5586e34584372c3559be2a585b71cb9584621b9610acdb025ca94566b85060bbc1a3560f8e361f5441b960eac1718b4b05886107e55696403877322e6180c2c395a4a2830d7c8a056698532487ab33c17d1f354916345843709861c6c9225665850e5092b31c7d10f212ade2fb85f5156d59862ca85410d421b3c345885b10b2201c3f896011061597e30386ecacbb0a6413b565b81b206cab2cd255027945fe1e6917eacaf1894aab56558c0a157ab29c6012aad5946a5381b08f2b0c7c11c86010f29593e1989390ac9b59244254cfb8b2a33ea3f4c21b0fd1592e19086deac931a9426184370f8a1fc4244930710754e1e18f9386ac8f1a2cae295f71981536e11194daac8b088c1505643a6d21b6ab20ccd52bf6334a3edd10f22321b0486d47758fb61dd2b1fd5d10ca958f630386e686f3572c1bc563b85721a0ab1cc72d018d58de023804505a958d61cd947eac671894981560bac165882b18c6170be64c0a134c0c504d120862c592df25ca2082b17c1b3035e027406d562d8a0644bab15d10f220211347c15629878613d290dc6d50c72486ab13d0571f3e062477156258a361bfab11c5ab0ca5484e35b851b2425588630495dcac3f0f3c1fb48498a3a2122745d5692bcd2ba60c78e8a95cb2b942c58ae8abcb562c1e395e4ac3b18c42be561b8d4a4eb441d47f9900a1fe2b0cc60b0ac9585e28e9310a577132c34595eb0b2a4aec4038661107e1b0ab0ad1d109d5572e02480470ac90de6ae58378ac270d6cb0952bb8d160d7c95d95eaabbf10dcaef55f982fa57e29a8c43726a1584e3eb844ea6e3150c9b856118986583e41d9603ac06113ab06c6790cfa5592b05d413081d5826a7c80c0906b0a943478834a433144c90c4835886e20d23e6c7670f99581e30683f6ac0b15541b156038b0e0d6c2af48358d6620d2b00c6c3089242e2affc17d08a157f602b80590b091dae0fb876b0e814eae35393aaabf718542c786a30ad9526604880e702fe5262afcc105029a1ed2229c03d0082114aafbc58f0d461b12afac6190c8d57ce20c9560abe3034407f55ef8bfa155aaf6c44f0fb6199241dc68b1075571634595c4abd70d7c85c55e9812e05ea41dc6a51075579e08e817aabcb02142e055e38be2165432254318c3216542f8835f083242e4a188644abc318c435a857eabbf130c2284379a7e60de42b053518d4a4d421bcc3c506f157761e783f8abb7504c0d846038162180c12a55d99efa3b040c49032ab73180c40c518d831e40ca7fdc1630ec53da60fa95b89a471a6c8c64d199a46343e687858b1a3134762ca8d1c87df3da47fd81831d690f9e1f383ef0bd9575e4028648a05b3ffc816817f1d7150be2f8942eabab062c0c68e7caba71c6c4005219879e4862ae8c0fb0185573e2e885df07e5573630d8646a31b18342af918d0ac1572e0f68036ab9353e495755c780d61ee421655c58d4a130c36355c39ee23ffc0c18eb8873301641cc80368ffb1ff441155c18b1e3432adfc05500a606caaded5210abe0f04addd42b0b7e157a906d20d040556e635186150b1e15b497286c4aab317dc12a5181a41a15848c085648adf1a2caac44918d66150c1c1856f0cca0ba43f28490ab6f144c06c81b0a31b07b48c655b58c1218b41e78f4b0816504c43083f6a43318ec90c55b3879e18247a5941307f1467634b82a9233956c604b80c0a76b0aa4ad8810f232e4ed416855b1855250cc0f88085045604cc16855afa0e6093c76654398cce50e2ad6c807100a15641248646ab57161c32355a9847e474aad3c0d3081956961418656ab4717e43468558ab430c8418f89c8ab2f16549d988648ef707d43bd9596ab3f181c93786672309509630b85f110ca1654a12559d8b1649faacdc6ed231e174433386fcab330d141a1828305de513ea278646a8b3030404c94588eef1ddc4285303a60647caacbc58924fd56560e68344ab270bbc1a04ca58b2a3292ac1c2312b0515be2a1856ea9ef0534a7b4955897e25528e4c22723914ede2a593b6a63f17cc98f405d87660172a6fc14d29bd53f61d494fc8173083405c54e180a25382973c6af25cd173e2fa85ce8f3b1ab43ce5579877655e292fc10b24bd53960a394e4aaaf1a84aab54f1812653c237dc4c30df54ffe0a393fea7eb08cc9fa53ef878e4fba176c6b105d94e7e306939e8ef3186c3bc41bf807a06faab3c2a52acd51d630b9474aaeb011caba55718776) (ReplayFast.packedGroup 6 0x46a493a8b4b0aee111428184cb22f2459c89786c70b0e163c1708ced1fca250ca254577837e29542858cf90d16592c425884d0f7e33cc3538447039a143c2bb8c430a0e37042c3858f19da2b6c9bc83e318e937063f8868b2d3115de0df8cf30d4e0a942858cf925fe3394306852114aa0c84345964b108a46a493a8b4b10961fc442688050be6260c4c386d1039a143c90c8c750c325b5c9dc86c30d8a191407884bf099a133c17889510e2a2b6c3c99387298a4c1c6e0902320b233b438d85770af210d425956d78d3606fc93a8b4b130a161c2c7856119da2b6c0f6944b0472202c0b681b1035e03540a083988a17142cb6ac44723315b4e30c841f0c8950c630a86448a1706fc6798a550d4e0a94368944318864dbc3058ce515b6574ca2b859528620c7421a84bf18ea0cac285911928be16dab68d2e122f15b3e353858f2cee5b269729178ad770d6c2c392c8a4eb0a9493a56b78db64adc2f98c54ac071c6c41c87d52c0645e2b59c68b0b2a57b462a53ad8a824eb4a2e53bf82064efaaf1c619083e578ab53ca072ba62902b4ec6b92d6d5a2664984c519195a1e1a8837a837f1fec48e81bf2d3956be316840eaac3109c2fa8648a91b185c3224a0d8bfe17e45065425865e1f928fec14b291911c634e847108ea0dc4b644cad85de5a9a48ed6bb0642273418f96ba90bf1b44312823b10310d3e34b918e861b1464a2f41bf865e0d3c432885d0e1a216c40287bf0c2e5acc0df93a10d2a516c1868a49141217d42138645195a161c2c78a4b149a182c2af835b2ac228749bc96c314790c36197834f10ca216c40396b3037e516c223885f284a47f465690b9084e010448e830ca84b5acc8d651fd865e0d3c43288570f2e5a24568485f865e0d3c43288570f2e5a24b5981bf27422b3a1a7d6b3037e1a543748a4f15aa217cb44430d865e219442d880710b21a9c15286d10a821a24a129597195a42e441880f105e60bc4214834f25e106fe8cc81bf061a2b04197886510ae1e5cb448a2e861b0cbcb5991ad054a5a1c568832f054a5a1c43288570f2e5a2452541bfabfe2b54b598239061a47f4290832f039a5b3caca95d121fe56bc1a1903b058a06fc7c556cf865e402a186c32f054a05b442f830cad9b42e4a2e835b097e11c2a2ec68928b930be20f8427185d48be344922ea8f3188ca3c56cb878611e2b64c13101155b1e1ad8478ad8b13742858534ad670c6cb5d832b2d661feab61c4c50a495b060e695b6ad67215c3cb96b2ad7f0a6494056b386365acab5ec4b70d7215cab5dc6a72d754cae9958128ad771a1cb2356b98b1e20b2ab3d56710bf478c42f87faad6f0e6c25e56b58c5a4892b59d56715b15a4631191f2ac8f0a9419785c30dba591cb4856b19f063d5c0c0818d1e864f0c73f56af8c1259a2b56c6b9072612cab55c1871d495a9eb5386c4ad5318a42c056a78b0e195ab52c50f038e14f4271923cad4716bc35c8629072615f2b50c31d15b15a7e14c9594ad3b215c3cb8ad92d12294aaf6c54106be57b2b4dc50b262d47c62f986db10961fc436291f127710a9e2a382a70e355a6636184bf0a6d5a562f4827cad271a6cb08c68b2c21574e34585412ba556e6adc885a86f3181434d8378ad23170c9815647908a172c8d486f48ef3163c0fa8778ac170f3cb0553ab86424eaa8ccc32b0d2e4dbc8cc918ea89718d4a2556358efe4c72401d59d10064b4ab11c6b92c6958063718304abbf18a4b1155ad9c924d02a2bc68b06be515a97fc5f30d9a1a2c36d9681109a212c40387f12c0148be2ca95ac9ed31a6c8954cff8c5259225a8c3990b0911162228ba289131a2caef444589120c942449481245e1f84353868b088e4d0c15491d306261764b4a84452d2650cc9da921303de5a4499682ef16a220e4b4c8cd896a31a2c22386c52c8e161c35a92fe888b5a5424482a90626474c2f585e50bb24d0ca40922f0fc21a2c22385032d2650cc9da81ef2d224cb41779213088a1ad4b2388392d3233fc5a88f691a055a66385935b159d591eae296471985111636b9323023a1112909c5e124255a5624482a906264d0ca40922f0fc21c049118209034a111c2819694888b11141b683f2ad2f08bc8e75695a25e3f9417490aaad2712249a1922f0fc2199c34d926f167e335430d868b19b22b3c66882870b2a4ee2b48c10f2b1e0b14099833f2d1f01fc150543385520b540879432a45f12248ce922e86d30da41f9568d85fa48f432a56818a824d0498e522f8912111c66c8cdb0a0629249a18325167e2b3c199922eacff015402981aaac1f13d425c448989122e8a895c4c30d16583a244c48922565906305936ea5ff157ca9092fea257300c15286a72d1e59fc368868b088e5a34b4884eb19b63344b408cb3244615042ca882f098616dc40688392256590416f86c8ad235a3c66d96258d6e5892ae9d5d32bd55a3e5d18489065612248d68c03054a5a3419788652cc23342b46d67f19a95a2ea5984b4ad130c74ab35687acc22192b42c66724dd1e6611c879c8f0f07d43cc878705d55a0621b8cb2acff1224affc60726dd4c1e2c786a723da1fc4afd82df0d89296628c80d92cfd28fe1e68645260e100a332c08101a24b6a244cba319b2199460184892bfe5a14b4092b3088e13ac15286a70da21a2c51f884b14b210dc26188310a06)) (q (ReplayFast.packedGroup 6 0x2b268c5837728692ace8ec812c94df182432a436987a20da2532c5492cdd291e347964a94830ed4b024a1783124632506c0e329e1281e355969093a31824b0f49cb8d2245ca4d2d1b90116014c20649598d124b8a12bc2fb04ad20d604085c08fef182432847d58b564ad23d6c58b1a211e96b1780f703651e1e152878724e91dc60a1802b01b5182e0a1802b022a036c0d845c58dfe45ec33385a38ba246122bbc6b52c39142e1fc83f527c60f44a98922488a70cb441a4363878613c212bc22d0599048e1b186d9024610dc12b850b0d16111c51e964b064221148d49275166e18e4429844509d6140c265916686c70d8c22284cb0a16111c2758123086e1a9c2298cbc8a8f076c1044453886e1a5c195936f235a1ba4887860f08a60c745208a4328ae281a229cacb1592515c559442b8c72214a1b1c50b04ae048c21b8cbd054f285c9b741238d161a9c36882a50aee5a0436c82570a16111c305844509d6132c3b885cd0a8617142a285471c821b6c284884b108a213c1ed87d70f8a1fc48d4870d08a6114422791790d8e0d6c1da858705e60bc41b187ad0f4a1d9c3cf85a326c6048c24682a70e26298c0dc842b0a55048e520895902451dc634586d12d0220c4425964b26b61b6c2f787f713a1182e2bb82570a161a2c35382a50a42182c2e685430b8a1b6c42588450fae1f143f891a908a639443b884c3091a571441d8e49089e0bcc1788533076a371471c8cc12a991dc63b882568c171a2c3689681106220bc38d884b10721f54b25935b0db617bc4e5961b0b0e5a4c2f98a0d0c1629923b8c50b244632da2bbc5770a16111c3b8844509d6132c72447718aee150c12b850b0d4e0a9472887710986392429692bd262226945b0832d1c3526962a18541065646b47098a63063a2b8a3b8ccbd0a821b4434b832b09f646b470986e90ee20c7456445778a1615dc22284cb088e13acb6a850322cd15de12b85770eeb18ac42945778da20a9435382570d1620bc3ba961b0e361f54261844f0b0e491409088392b8a0bbc1ad89a50aee1a6c8958a178ba2214a2bbc4c30d4e0a9436885770c62214a4d2c69706564dbc8c792cb059a0b442e8867505561c0c0f8852f102b08a41a447758a1632f435382a50da21a5c19592c3235a1ba461c8cb92ba632d23b8d6a714851bb614186028c1718ac91245778d16343c92993ad1a150a9e35a93092c39095e28581bf2d32095c31f868b037e1a9c15286d10aee182c37696810ee2212c42287d70fe220c49a491a9054e114c228844f0d8e1b0c2e6854506b60ed417885870b4620543ba860526c11dd653489a502470c84091830b02e21c123b8d2b72c96285a376c60b0aee095c34581bf0d4e0a943688771148e29ec62c86ed2bda17342a18d171a421a6c30285ab0ac2157c57781e106b60c748c38775089d291eaff82568ee3142c0df95ff199d1bb612b81bf0d161a9c36884c3054a15dc62c95ed1a2e18147b4457784ae142c3458447037e1a9c15286d10c12182c3768a470aee13ac3b8868b2d0229a434d912b0a86171453794190b56212cb09855e8aef291c12b81bf2d5e15dc15289e1065a4e1c4eb4a47948e313a9d5c54b0c5257243294c4f837e33e2523c2570c124dba376c2570a161a2c0df86ed148d1dc6ad6964a8ddb18240df96af26de2cf4667832d2755182e28581bf098632fa12bc50b037e5a6434581bf0d4e0a94368860b1062095c42596b68c171bb422284cb0a16111c2758e4884af5b3c376844509961a2c0df86a7054a1b44418871b2c361dc43ea8587089e0d6c3058d25275a345c12b860d0fef1a6cb01460b8dda1114265868b0d4e1b4415288310fee5b3cb0d81bf2c225acc62786930c16580a627cc4f283e3442b08c2a50d161b44353871b0faa20bc41c96cf0dda111430796d70d265842b6bc4cb0d161a9c0df82a50da25b5c9d68ce4adaf06fc67956cf8a1606fc65f560389961a2c417960299830c8466042579a4a29ec62c8d170bea1a6c5778563047202c418e8256a8931a5ca2456b78db6592c2f98a74a3e3186c8f8448d80a2013424646ed8a161a2c22381bf0d4e0a9436896990dda1b64b6796b70a0e212c7288830ad9f1a2c35381bf0a165a6436882a52d0232fc52a8ce52c961834425869b0fae1fc4b0846ed837e1bb467c850b037e1a9c65f8cf31886130ca2b964119c91bb60df8cf909f6183c3765699886e32fa93fd27f2639512e30595caa8531654b695329a46e202a97fc58b25a650a48bc527f8b165b4282cc08326511bb619586eca04717c44a1c59528ba5134b69450b8a161adc93792ff20b21114811850b0d164acc987944b12860cb45a48b432bee592a4a1c68b0d4e0a9493f823b2d9e250c675527f8d162d245a183210b1e49fc41c9178a89733c45a283212c964c1e91b9274a5ff5b5482ccdc10a15408e527850b1b821114959930f13ba5b3c5264dc18d6e32b628686fe92870c842f996008a1706fc52a868b0d4e142c31f8577088a132caff8cf92c9621344258845109e1dcc3eb87f123521c348bc86c705e60bc4293832124ea260c4c381b915b608e4300880b02fa05fc22a8255076a4b522bbc1bf0d161a9caff8cf90642592c42588450fe246a493a8b4b053232b4940450b837e295434584470d4e33cc2858cf90642592c42588450fe2) (q (ReplayFast.packedGroup 6 0x23bc47893e9173d249e34b891d15ce2e0c42f8cbd0d2e24745738b830d4218948f9885b13661f64ad28927136126ce40888072b3a4b4c5bf49b1839a30844d889b327d1249e3ec850f170656940e686970cce18a4afe8bbd124e4fa45ee4bbd8c522b9c350862523e6216c403891d0d361a74333835f1396161c2be88612235217e31286a10a8206fc1988b7f173e47cc2fd885b100e217c96989cb079a2f0c2c3937917112e0ead287d9286a1a74598862515ce1a8448e86970d3a2cbc64e4b338c4a2cbeb1a86f28fb32b9c350891d0d2e1a7433687d9165e327498e884522ee48cc37986230c4a2ccc9a18a63061a2fd40df8b9296672c7c1868b32965f1f6464187d92b4a2b9c350891d0d3a1a1498e884b108a1fc48bb86f30c26188c3128c9317062cbc9a18bef037e2e325c1c6a1098a2cc462d86c3053203642c392e294c72b9c350869d0de6188c5ef87fb837e2e0a3eccae70d42247434d86970d3a1a1433395ad0fb217e49b5952710964d9498587d70fe2115436387fb09d61a84222936b108a45dc379861310961fc48bc85870f8a56b427f8a632c9215f461c88612281298e3509179196e25bc21b968314c51fee57386a1088a24743ec936b108a45dc37986250c46184c92286852b5a212c3f886c702a64c2c29280ef2a4e56945de8ba716861fec9b04bbd95ce247422287f122f216742cd85870d0a56b43eb84550d361a5c34e866d0cce15f418688610c7e13fc4968c2d16464b541af829921851f6657384452b5a569431f86a1123a1a5c34e866d0cce57b4b0185fb06be4bfc6398ceb177a1f641868cbcac071a5c62055ed95ce1a8434b86230de6217438691831881574e5f581bf171156b62658444ab4b2b9c48e86970d3a5694b3a859510b6201cad68c9d13963102ad6cae727122472ad2c69d2b4a3264573891d0bf21a8434286672a4e339c61e931d06be21344258845100e45dc2ab86f30b0e184c311964918de4de465c55a58d2e33c2accc1bf16fd55362fe8626aa4f58d491952258c524892a0fcb0917a65abc60453b390964c7254ec31d15394e8e0df89f4a71358d4b3a4ce38e164c72641c69d0d2e327257ad34315e931fe3509675274651725decbbd0c5218cc6414bbd99ce18b463f4ae7977a24745738ce3263a21148bb87fb1755338e6059343177a2b9c48e931d108a45dc671430d8a320c329b5c5f928314d2611c880a9a1b4e24686884c95cf2b9c67b5195863e591a588c69b0d3a144cada4b0196020cbc5884d0d86465692671cbab24222d1a573d68515ce338c5a38d0d06662eaa686cbbd175633bc57386850fc9338e6778bbd15ce1a1467187e51755338e67193431815338e1978baa996b0b0c1a24c6b86661f925dfc41f2832211c8ca4bbd8d2e33d25ddc4c121992b9e34b8cf5123a1a743338cf710924b2c5734b57829a549a573c5f91936335c6778c712832107c30c884d109e201438686450b1233a498791951975247634d891d19c12a563569646923b1a7434d891d1929298e10f84cb0a4a0ee4a78491d923a1a6c5a08a95108a45dc53186a10c4a1bca54ac69b19c62b449c48a4a923b2474531ca63152a4c4454a8ae7088a14343338a630c62338c34d8685196a5924425935b15a10c369bc830d26d65a72573c4cb19c6298c54a86310d361a14333926f2c86212c42793b32c921c34292841f196a09cc6354ae38c9a17b222ac03d0082115254ac69b19c9298e9a48325177a2d5c12c8ce30d3652045318209152a2efc57381f521360c8c5344a9596ae09649a4832529020824531933d26922d5c53186210d362a54671832513da2b8c19190fe95c70ccc671869b13da2a54191965294c74d241928bbd16ae338c34d8d0d14c60ccc5dd4a6395c643fc1918a62a67b0ccc99e53498d363014091869b17492ef633386fd177a507c28a8444977b1a6c31585b726ae2ef49a4858f22e153c6293852502a603bca755469a9660b32a0fc4cb19c61a6c3428cdd26564ece34d866724de337a9d6d3130bc21c0a9c3c32506252d5e34d8b57270e2d7434d8afb02462c3499ac32526694e1e5ab869b275a199c8d74b57a7661a6c9c393b316ae11149a18ce30d360734a0f8bbd286b5a7c16196bea83f187435086850be6163c9dc959905060b0c1a353e9864a5a941a24b5796ae4ece34d8b4096af2d5c34d891d275b4d0c657491d99c61a6c9a18c05123a2e925abc69b16ae2d549c3cbbb02464d869a18c06a6932eec0918c0696af1a1467184cb26561a6c3338b56a6571a8c2f9858f28d12d5e8d78b56977b30640918bbc96af49bc5ab53098be657eca3086daa5c704643294ce38d2e1a6c67152cb8a2a1bfa961c6a1276659d2657cbbf0246307a655c6190c362cb2254cabd15a64de431984a90af9329e6538caf0b1632aa654cca51951494e4fd812313d1344e2c785891a254696b3a84272349491634784cb0d424c528c7c4011fc1463631b8852a30f107c2f98525108e1b6a8b9c6a10de5158634c8560a257059c04583bf08190e461c8840c9ed311841fe4e4981b21032720c0d9081d386e11181db04d60802709d3a323fd371639f876927d1348604780c69a2f0f0c024805301ee48fa688d04320a211347ab4d0f82a204149954cc18e6e04a2627c58b03ea3aca5b0c4c523c1006600c874b02e5) (ReplayFast.packedGroup 6 0x51743538bc5061a2e2a3ecc91d089a17e449684cf00be2b9c5d086a70fb21114b6894188fb32b9c02f892d089a12a45d086a7099e1a149a18325039a47c459e466990721c2c3ec444d80be2b9c34b844d123a1a5c02f8d250be224b466784cf0cd2209c4a84669923a17c4267805f15ce1a5c34e86850cde1ebc3f8855903c22f34353945d0d8a56b417783250cd20b343b18312925b133c02f8ae7123a1a5c41d883f1072201438587d90be224b45e68123185625464a8934316d1254630d8647050e2bba496c91d15ce133c165883a91834c7462c485fa63a24723ecd31d1a49133e573891d0b2a017c679891d15ce162c02f8ced15ce017c3ec84cf066a303a267c4cf0cce161c936832526860734a40876e8fc7048c5c547d980be1a7464f44cf899e1a7434d86670c52161c2be886124da247434b8509228a15548e5907c8fa317ac1f9475d80be2eba267c587099e48943ae476f84020bec1a1475d80be2b9c48e859519e51bde862855520c919a6287866d0cce139409f84b6899f2474573858b00be33b2254cc0102462e82226cc2b02462f32225c69700be33e219ac123175d0b662ca861b050e4ee2129cb87037e2f8a0a0c58b28a901a68bb921080cb2fcc0df8b9080bf1f6402f825315ce0504350891d0d3a4c7442291772cea1bcc311862519321a7458896af163d017e57381410d42247402f8623165d017e57386a10282247434e825300be1a142fc9365066606fc5f893431661017e5738141123a4e240a0891d263a2b9c3508141108a45dc37986250b961bdc427870d10961fc44268773100e094c3ec83db123a1a7434280651926017c9ac406595ce1a84379862504a61a7457a923304a61a743368a6317260c345c6405f85e60b64034805f00ca134ca7842f38b3a085cad142d98bf20bd43c5878d0f221e4c3ae875f0ece1f4419a82d90d86568c2ab84d1007e0d8400580170e2a079418f82f30a5203b4073825485e703c4075825485b3166c36085250a4e03bc217425395ce050448e85f90fb20f6c350868504a60b64b3a86f30c460bcc22295ad28324914425930b0a4a1fc407786c70d86054c2cd859d05ea598c21742f395ce1a8416c86f30c4a188c12987d9170e486457b42d9923a58d40a042c3839a0d0a129cae70282247434282532cea185c2ca9661263e0b64961425382822b9c350891d165e1f641298ae7037e050448e952707b6184c3128ae7123a199ca0f9343263a2cdcb268b4284a72b9c0a086a10d0a2474a9385f90fb20f6c12984452b5a50649228c7f109621149b2930b0a4a1f5c3f89177066603bc22a91790d8e1bcc2cd859d05e6188c4d3896f11822964496425395ce2474342825305de0b0c2ca92c28587094c16187d915ce06fc0a086a10d0a2474a9385f907b64c749b28845066645dc379941f0c26188c9a194811646588c5a142538282247412982cb99c620e2129c50f15ce05043508685123a549c34d869d089a1b0c363858704a621842fc86850cce4c749b28845066645dc37986130c4615f45a18e4918d9094e573891d0b3a166c2c38c7f0a1e05042fc86a10d9e1a148a4855504a641e41658f990896133a129c0410fb2247457381412a4e19a4179850f07b613943b7916301e203ac57381410d422474a9385f90d3a199c98e884d108a1dcc8bb86f30b96188c12984a88edf148438b87cf0866458a334c975244a25ba226cae7028224742fc86a10d361a74342866d0cce12fc2598861089a1b043348557228e20043b79177214a0b7c37b46698bf21b3c22484cfad020b649b2444d95ce247434286c521ca11342aa8f73059641a2266c1cd0c1219bc192938726260914121885f068605dcab685e1006e51ecb4641418d3a1a5c64e87d90d361a5c34e8141099a31cc58884ce8c4f249c60644cf8c12140cb0544cd8282247457384cd088a1a8431186f310b21fc48bc858b0b0e1a5c337866712fa33ac3148cff0afa32f45d681bf181a4e1c9898245048605dc1cc44cd8d2e07344be8981099a32f4b52885e899b1f6434b96af1692188c3048ae70d421b3c48e8685098610dcaa88ceb0c524894537858715b20a7c26687e3107e216c9a886c923e60b845d644cd8bfa1504342866b0cd2201c31395ef07960d6c2f6931907ed0506573891d0d2e1a74342866d0cce26c431189b30a4207344bf897b19e259d42f8859518fe4b0c42d84bf099a133c2618807100a32f485c85590c8e143c25b844d042e254409f814102663d4a4d9cae7123a1a5c4d949b195ce247434b89b1136756b463f8cf093631f64573891d0d361a5c34e866d0cce33c463996750b2a31fc289885b097e130c4038cbd21725a6c25b844d0b6e52cc7d0485f839a32d494047d995ce1a8448e885f16662e0c573885f2b4a1f64a1a89b1037e2bda4d8d435123a1a145848b192626277454082351a19217ead287d9286a2b9c34b869d10be2c7458181bf16260c94a2c89dd0a0e2a1c0588ee290bf2b9c34b885f124f06fc5d6485f9706217c21b8ae709861894ad287d9286a073435086cf123a150434b86850cce2eb419991f310b621644d987c50fe220c424592ed05ba0b9c1c086c90b0e249caa98c06924f1a5c34e8667064a4c4ca4083430a0e1784a3f9337213d217e5c195a50fb20734573891d0d2e217c493833316ea))))) (q (q (q (ReplayFast.packedGroup 6 0x153c2a6809d021e00da3d6c5d30b0e203c3d64de7854a08e4b004de38a96153c6f0c227040937563aa81ba9ba315242a7866b29360b3a6e5c2091bd5347e66789d697eb2fd468f8bf51b4f174c2ed864e9a3f1eb472e4d1b9a66389a5c1cd1f1b691eb65c185490a9633bc3d68d1a9b07360c1dd83b91c61360e9d28e469a6738dc2b48de69a3f369c2b48dc299c7338c72e4d158a96153ca424ce39bd615a47174c399cba388c2aa8dda97eb152c2a485b7046616f461c95ff078e0f041d3863f17ea153c10285db0bca19fc2e98655099e0cf4538831119c634366678aef13ae33fe1908ab0999f333c61583231405338e6e88daf1c16381c6e78de11c0a0554077804f041a01ac93487b9080210cc6a794131841333e18f831d14f532de07d8cb5aa0a02f2656cd831901328e1e38c80979b2f34641c18902fe356a640c2310cc531b622394c697df2fbc36e4c398bb6174c19b865497eb15242a5823317e930866998e0307be381a5fac3c50b792fce9278d6e97df4b8496f4bdf844e080a5e6d27b1ab92f0e2a5854f17852f161ad847697870a7414c82029783372c2aa8de2977b11a45c54b9d89ee0dea5c9c6150c3232025c8cddb1be6092c6a04b8d844e482a228c54b0a9a11425c1c54b17052e2e1e1837c97072e0c2ca85891a3d2e0e2a4854b2b8234525a1c6431be52cce2a4854f29352cbe6ea85551c412c7e00693f8963b0454a6b45bb878e16ea573cae719ad2c462ec85e10ca1110e02f963708852bd6073814d031206ea573c44519452a5e28784b4951f406c752824b20512a1e2228cd694c7066c8b64a59a0ae459c29191609397432c83b824b1db126f6ad686c693670724af849b1a2c645642008f2892ff18b402c8053079e103a4bdced92022060c7cb49758c4645ca4b7c6310d6a57f24a8c62d0bae193a49cc3bf0815144628892bc925b011ca864063877e018c2508033073912f602a80590979247649d8939006d23d62428fe691bf0164aa148db81f64ff2460c2a9270d217e18e93268c430cac9d042658c42099241dc31f04720cc43ecc6250cbd1e6e11782a08f23180419186dc8ddb08e4376478783123af2175c32d054a47ac93a82eb05060c6cac944cd8d5e1332358c6b10f0d1b8e42286e086171b8c18546638a9615242de406980d2211232fc6630f22197c8c44791a3e6196c33146a3865e51d234bc5f30db919a6356945084cb0cb493a81f50f3609922cec05f279a080411282ce899f08b40f842af855e090c18c44cd8c3e479a246c61728d9122e04b803688ab06bc04e81b28897017c023804505a50bce02f82a92c6e51ca16ec61f2aa1017e02f866724de2b9c26792cb088a0bcc42486a50986247434b868505ba33c42f8894318e50b7621b86a509861b342fc936b2d022134425884f100e1f5c3e287f10e1a0d7422a848d091620ecae2859d05ba53c2179c4cf00be2b9c48e8667099a19a422286a308960bcc091875d261e301a179c91d15ce133c33486a3099a0bcc02f86850cce49bc222844b261e2f0416c8a968d472b9c26786970d3a133402f86970cce1a8c5ba875d8a364eb2351c4cd00be199c28d93ad099a017c48e8ae7099e0bcc33484450d461a5c9878c208d471a9c2c596c92b3919a6266805f0cce32b2266c66700be49bc2678ae7099a19a43518b9c8cd319a417984cf15ce247434282d9154a048c54746698d2e2b9c26784cd0cd11b2e0918b968d3b048c5d642f380be199c93782f30d391a8e0918bfa8d3b017c33391af168919a63348b9e85e70bcc267805f15ce1a5c33391af1606048c99a8b128cd3048c5ff42f3923a2b9c26785950be20bcc33484450d364daa334c4cf00be2b9c33391af166e2bdc2868123275a2c22179c05f05e6199c8eb91af16450bce573891d0b2a17c4267805f0d0a1114ad6936b109a212c42788070fae1fc4386835d08aa45e436586a705e653c446f827311b50d761ae859b0aad19862c5882c899f133c34e8c992d0a017a267c6690cc2133c02f8ae7123a1a74333884926ba146c62d9689191a1a94811469ba3ee5b4a334c4cf0d3a324a330c6850d3a24745738c8316620b64560452ba46e49f2267c6672596017a0a0c6a50706187c0a044cda66a017a161c6a51d1d017e34e805f0586327a254c62928fd11461e0839e889b1504aa6444b8d4649fa210c5f924ce4c72186c50322d902662f0860901324abc32a42c3923a133c22585f915ce0c342229419109a201cad181e10d0a56b442587f10d960bbc3eb86c30cc2114409082cd029e1a9c2ab835d042e20ec22a89cb109e1c34161805f0d361a7419282f50f2210845c58b8109521464ada442191ea27dc9138421037214aa186c75d15ce048c16184cf00be247434b830d107e20e4403870b13962304226885f137e26f4266444da63a30aa186cae702461a9c267805f0d0a20ec36186c5097e0bbc0e682cb24123002165c32506850b0e267805f15ce247434b8685059619a45e486a7024645e43628c25088a0bbc19282c28597113448e82cb123a11349d98685123a133c22685f90f5e15640f08ae70fb20c34287805f0d3a19b4333892d0d861b1425f82ef096e1d740918c0f064a51a2496c6a7175d0c363ec891d089a17e4267805f15ce1a74342866d088a56b4a0c884d10964cac40287f12da6) (ReplayFast.packedGroup 6 0x222e7118e530b1a26b41e280e7007635cc6c18a1b2a7a37da2c6c9ad078a039c01d8d731c46394c6c185490a9a29742c68d6908da0df41bf8861010e0f6c714876327b6365c390817f1bad16361e280e70076388c2a4854d0d82335c445817f0b1a35ec223846d248601446b24d7b8a9215341be837f010e0f6c6638d1b00a235eca598d649a3715242a5806b0f7210cc674858919c1331e6b387631b25222e360888b078929764d683c501ce00ec6b98e231ca6360c0c48a1b14ba1b04445c88b24b929766638e28943715242a683bd10c20dec27b8a5c935b0f146b98e231b0615242a594a5295226b4a518a1b1bf6087c6638e29107a2184256844727fe35fa663c21f078a0624073803b1c4601449ed87130e421ccc66384470259331e01d87130e6615242a6837f07b602d4006812494370f1471194a9135a528c0c494a501ce00ec3388d731b06012433e854b0a4637e4360821f12522e2c713805127b61c4c39087331ba6111c2608a1b06fa354403a8089163a4f1c25c8d1b198d374e9e781a51af92e2e1e28e230a92152c41e8861095a111c9ff8d7c92530f140c48e231ca6529407380a90a9653545c58e270ae610244944b8b820a024401d85490a9a01449ed94bf0e42111c5c580b4935b0f14073803b1ae6388c72985490a9a11b41be837f10c2021c1ed876329aa02440bf80b50e4226b49ed8e290a46389a4d6cdd3043e534a4cec9ad1b9626726f2c2332455375e05a954b0122354c17c8d969a5f34bc1628d309ba7087c10c8df9058a374a6dec4851afa06a471a478f80aa1e3a6d3c3b7085a490426a4d8582aa051c6bf4d8180a2013c6f24d7382aa357e0a98dfa98fb03bca684c53807a00fc6af4c519c8e36147164bbd8a92152c6288c530b2a31225cec10b23f92e2e1ed837e94530fb49c943c5878a28a46e34b838466473a514cd5503423962446c52f1cb116361de8b9d10c10f162c683c51c46152c1ff85730a9222342e985db20f2193a4edcda714d922362db8a6d1c6e1004716487190e222340df886c884305149df43c58b1a10840628e230bb6178c2a583c50ae620f428c8410878b178c2ed80c5081e15247118a21078a152c2de80c50bb6179411882271bda379413d825f13b528862ed85d30c9e506a210c4211c75286e2a4854d088e0dfc71983db07da552c69c4a1998fa372c63d4677875a55da210c3810b1a03142ed85e3081e19dc7118dbd070215242a68a211432161c1e291ab084228a250cc54b1446152451085db0ba6370c5c18589144a388432946779c464394711858d0bc60e042ed80c5081e19dc50c91bd033619c433e84b3032e253450d4a198a96288c2a48a210bb6178c2e9854d07f20dec1e28d731c9d19de2f183810bb603142078e2310ee01242e9929d177a19dc1fc8fa08cef388c1c085e30bb60314207887700924a745de8a190ce219f4335867f0cee4a8408080e5009646f45c5819f1c892e2e223819f138e1524510854f1ad653bc10581e303e2375a50cc671018a19f433588770cfe012433b92a1171628640cf84b3143639142618a26977b0e04338867d0a9215345de810d0972286c4a68d8108da14bc1bf8a19143e0f6c26093c11a75360672184851b01406e18f86dc9f4319f42a4854d0cd60dfc6dac37b078611d26b9c5890c9e28922c6ce23203616346b98dbd0a9215341f6837b0106030a6b9cd8b009603142ed85e30a921534696803b179a037c0c38bbd1b7a36bc6dd892908da0b048228db7081e36d41bf95311b5a10041ed8dc302ae1b047d0458da036031471185490a9a451c72991bd125216346b9846d2a62369c8a08e15030e35028a0c2c106763676a478cef168739745a18e3a9ae7388c0628e53125216346b985e30bb6103c3388d9d0a5e45026cecd6b030634f26b9c929237a19c433e84b3033e12e2631c67118c3176c37e49298092176c2f1867d0cfe15242a580590ae620f4430929d082211b4256811e8b1b34ac06f803b1c46394c6c991bd1b2e012c06280490ce2176c2f1867d0cfe19dc335840f1b2210042c68c6109724a844948d7298c3067c6ce458d9b22364c8de8d97076e19c433e85490a961534236837f2a6252cc1ed8d9f097235cc0a5848518c2163463151479c46439607c90e51ca5450637e851ea0f3176c2a485d30a960f1483c511b8caa16da872c3ed018542962ed85490ba6152c83cc5b71902195280dd01b1cb138ae71a84011c5510863468420a0d315242a6809707da4ccca96502380aa0454084501b8336371a7d0c5490a9631f463d858d8b1216344d34f9986fa021c0994f738ce219f47a9c05500b212e2701c05326bd200613082908f1f0434900435d8ba60d7238dc0bd07ed122e232850286bb19ac37342f980a6380a0f2c4d52b5a1362084c54f0a9a010c2454107844609bc90540b3812203a405940078eb21e3c3ab875f0e66053c01e82172b22049417c82f5000e004c08481070d4e1a2c38b81e503d21c6c2fe880106b91f062fd87c09d1f02549574e4984220b8c0fb4bc38502388413e4b8d8bb6174c5e18e49171a1942724c5d32cd1372e2c5858919dd2fd6029805705011eb65fa8dff175e387416f854b0a9e1eb46e54de38c8e47dc34b47ad8f5a39742ed85e50a92152c6f18279053216da710c54b0a9e088c1024e03808a)) (q (ReplayFast.packedGroup 6 0x1f3e02f81108f47051ca4b478fa4aa06ea3b5c45b08d61a0a397ca8714611af69d18a768b1b572453744db8b1a136c06e872f2a6619fc2a4854f0cd61af43b5949b06760b3a397c58d09b61cbc35e833d0ed752d46a680e51bdd1cbe26d80dd2a651af6021854f0a9a380a26dc4db1a8116361e28dc689b703ac71d43c5a92a03846aa8e8f0789120e1a68384885b1dac09b43c581da37ca001ce23000646f4729438ba49a1ccc58f80b486ff039c9fb93810fcd0dee1d59226825b04b439995108007388c83c8002838715242a78ddf293649c2083d1932991000e001820b0b1a15242a781f11a2a49c2001c58d1c46394c6c183c50a9215340018e31020e11b4a5581631a761d8c6cb953f296635fa083c00306f638a41c583c51c46394c71880ef1c8e15242a694c11ad200f49ed8759020e111c1bf83ed123e34ea083c0031ad20f14a60858d06f6041c7118e531c6203bc6c1899d1b2e070c8348d3a8387000c1e294c11ad238c4077837b007a391c71493db0eb20e2c0e1437b87160f147118e53000638c4077858d05de360c2a4854b0a9a15cc1de886107fe0dec23684f707b60fb4a608d69085a34ec3d181890f9e220438b438b878a06dc53840039c46394c1e2838b078a000c291858d1c46360c4b08107111605542a4854d090600f4389924d0e66136c1bf837b088e020c4ce94d50d7a4f0c69c46bd831204b226dce231ca60f1429194a502aa0f6c1f68d39031224a4aa581a71aa1120e1e280030a4616347118e531b062584083815505de15242a694a308da52ac0b1837f198e1e8c69c83db08631c4c92687e6800716347118e531b062584083888b078a055417785490a9a000c1ed837f088e11b44a484310f461c5c38c87590906349c6ac8d6b034a320c0de4483820e055422382ef0f461c644ce8da113b6062469b84851a52069469e44319ca6388c6c1858d12c215342a4800307b60dfc223846d12921e3c1bd8083020e222c1e2815505de176c2f19069272602fc207808d086200f44ce87171b22351c39594f2886305542a48d651ab6351420095410e561cbc3f587170f72135426d803f126610c424186bd285d1e3e08383c502aa1e3c6b3803d0e3125261e28c7d27265252001ce231ca60f141c58e531c46360c2c6888b12c2000c08383c502aa0bbc4a4898b0f463504389924d0fce26846b28d9108da3fea4d0c9a108da058c3b18da09343359c6ad84011a8a069c6b5498b9c4615242a694ab07da359c6b28401272635124a4ce531c46360c2c6888b12c2041c1e281550a92153401e806b0e2e1ee43ac891f1a820fb41bf84470e32490c3c784330c7e163c5de491f878a070e0c481c28007041c1e2815505de388c02485490a9a000c223837d06fe01d404383ed292a1e8c389806b249a1ee42168e271a721f9c6638d93031202d4aa591b11aa2121458e8d7c8fcf05fca8d47a3807a00fc01d8d2f1a4d041e68a8d8080070f140aa8549020e1f9c3c7842d0f9e1fac26d8e2f0f464f6c00183870b16262c4a484f7123d1e3e1e281551c4601242f185e50a9215347138051090a38d46be81a51b2626746b394ab0f1e36f4053499d82fa28a23f3ce23078a0e2e06e8c7d292a0254a96410782aa13543f387b1133a03bc0768c7d1c4e37bc1c581071a65267626a87ed1b4e538471349619c46394c1e285490a9615342b983bd107a21841ff837b08fa111c23683db07da13dc4ce949512c126767298e230a9215341de837b07da218423683c5294a148ca518b8b1a7125860aa84d51b4e1f4c69c8d6700760624440806a91170f140aa8e230a92152c2a68e37295203bc4458573077a20f443083ff06f611f422383db1b4d222e1e28e531c6e03bca5481551b0638b402889611a7e00ec445925c92c338b402883c51c46394c71b80ef295205546c185490a9a52ac1f68d6d06fe00f4223899c8b1b388c7298d83078a15242a68d73135a16344b08e471c6e34fca5480ef29560fb46b6837f06f600f422383bd1c5a01444cec7190e263144399902327ee367a4b0ce231ca626b42c683c51ae6360c2a4854d12c2111c236899d1bf637e46988d610a4603bc1f6803d06f60ef46fb80510e321c4c24287331af24fdc8118d8c933b388c729896108da26744d6858d078a35cc6c189a11ca6388c2368447078a26bc7188d691a7603bc8348a1b0e26535439993f6935f394c711846d088e0f140db86c1135e148ca518d3907da41a49c994a129aa31f4514c105297d26be7298e2308da111c1e28a1b19ae03bc63e84f7272634e24cec5db0a92174c2a5803d18a635a459986c10ca626724d0ce231ca626b42c685db0a92174c2a5804b14521b044d089af0c9e372a514cd3b1452354a50dce53078a388c389806b0e661f4cab88d691a764fdc8348d9692c3388c72989ad0b1a0f146b98d830a9215341bf886107b60fb469b8d3b1a7234c402886c10a4603bc4b094b31a4e00f468d49619a6e014469d86710cfa12e4694848512c2553a4d6c5490a9e082c4d6821f043207c46e649ad8416152c2a78dfd042208146f4458d935a0f140738d731c46394c6c1858d1116286c223846d29ee35b250dc3c501ce00ec711854910c254f4716488b878a388c0c4817f1ada286c6cf458d9ca60f14711858d111606240bf8d611b1a286e236810f1f31) (q (ReplayFast.packedGroup 6 0x1de3888021063e1c6434d801f00f608043b0882500ee01e493a91e310a21b7434386a3133d01e6472860511d101de02f801b00f201dc03d807d0c7e186c14386470516161c4d1899f2bc210923b0c0210f2e1c2c93a86dd0d0e23b238cc05f0d36011c02488c727e6158c2e885ef0c0a224434d88cd0b0e006c469807b00fa1c64426880510a623142df96d32c2e22ea38cc021063e1b82388c021008e01242f793f312911a8e023804927e6181401086938d0e33ba32dc2a511e5096e11b831d0c061c4493a40b78bd60fda010c02112f900e600d869b11a6161c2c595e11191008635180b704b600e434986d9008a01ec03e95ff0b82229c629865b00423e92351c0b700721a4c03d807d2bfe510c2e0865b12f21a8c0108425132d1a8e0218ee71452063c43940b78656012488080431d8e011c83886930d3601dc00f807b00fa57fc2e082010542446484d90bb22160f7c05b4685a1763adc12790648cbf06240be8e8c8cb71a6c00f807b04025782132c23b04c91096010894487bb1a6c11d8239112100e600d8984804316542c589a8803b181c31586508037007401c80210c4a006c0228047065634bc16682ef07ba1a8421288e912c2225434485f10b2a0a1ca2744258072008400d8333037e241444c966513150f7669780210c4a229c476890911121e6200ec3dd003a00e434d8077008e01ec150906487bb006c01c89b507ba008200ec01b007226d4010801d07bb0a1c455437983063ff200ec01b0042010c1bc8eb7115608dc127801d00410de603b80390d3601ec150428b808e0124ae585630bde56aa144c05f232d096e0228043008e3d841278e7e807357fc01c831b00360114023805f232e23bc48681bf137100e6aff8021113e08dc00ec625003634bc477879d1219006e697801d00720a2400d869b04b622d4a1288b084b734bc12d42898d0a1a3c3468bbd129500e6697801d00361a6c12d88b9117a22d4979884522ee00e212dc01d0036096c47c88d70d1e31aa12dc01b0be60cc40368321003a21e400d86170d1e4c7c435406d86621f6201cc6a31161007601c801d108a45dc00d8923244100e600e884522ee484400e884522ee006cb3a88ec803b007400d9423263a1a1c02389252316267a00ec01b0be6010c023801d084e41dc76c8039109a4cec370824f114d00e600d8043003a109c76c8049227e0f7402390771c72185c01c85f30d9e1a6c40288190c8a19242c385552b0a267c463825b10c900e621385f30d36011c024885b10ae201438586450c9229742c39585118e0a1c451401d92d2010c024803907ea0114024803908e612fc00e801b0c2e011c49286870ec231fc2c39585124100e600e84f71235007600e801b0be621f444f83230dc1007600d884522ee0074342865b123247d40108331007234bc47d4039ace6006a010c69b117d0076290801d0d32212c3f8884d100a111c00d85f30c2e18fc34d8039117e25e4431802112561a8423e86470c8a1b0c3628289051610940ab8718803b21148bb801b0c2e246400e4021908a45dc46e801a803b47fc4a9401b92e623f41ed869b003634bc00e8bbf1121007647e83db003634bc2ff8625003a228c4818237063e197a00ecd2f122e1a343ca801d064621ba00ec68d0f2a49f442291772422235a00dc06d003a006c010884906f1248e34d86a1119d23f647e889e8fb308ec3ec49179a52225247ecb1d0d36011c47e894f119a248c8c589970d1a1e5469789048cbf0cc432f48fd922e212434d8d2f11fa2efe46388b511621a345df48fd8c021bc4312823711fa4a14698c31f0cbd245e02f869b117a245c5de894b0d1a34bc3ca88f8963b2c744704d2f808a011c02f8325232d2c763478d290c022c74356868f0d3634bc18d8325116a0cccb194d2f80be0114023919711f934a602f8045008e229c0df8d1b232e226268dc3251131331e3bf942291bb47ec46e4c7d8a060fd246ed67311b9314e455869311452efe3569194977b011c024860d0ac92c7e30b8646963b0cbc18f8de6950f05fc0be8e7e94bb1a3495b423f847e5632518d17712e9222618e888892330114024843b09ba11da3b0c6a1008a01242398761097e246470986c28277013409d4a2980860124773914b07be459234dc9790d3623840df934311f9264e8c1919112e925b642291772ce925162c78992925725cc2ca896c9093011c02486990c0a159234dc945130a1a6c514884900f20114024807d0cce28c234dca2912f224ac4b48a5d12fa2c7458f80490d0e19cc0238a872b0a15942c385ef0c0a1b6c34d89729717131435286c6963f2c7403c8045009201f423b92b309e52c7652e897d0cce1a644b48979150f25b4495931d109a20142fc942924de25ca514c045009246bc95e86670ce628a4296847694bb01e4022804900fa1a548d78a318ce61adc2798476945301140248a1b8cce19cc23c49db8be62efa4d7ce731e8e05fc79d49ad82a63dba4a2d343128a25e447e812311c126861c191de9317240c349890c92c3239434988ee929317e430088a292671a1ca354761808a012426e84728d271a4ca2541e780ae014c2f585df050102de074824b03ce1d943b087a10e42290400880b692530d3403594fd0f4e111c9e28384923f03dcb22488b877a5a1a440c03b00965272430c0e52a8d) (ReplayFast.packedGroup 6 0x93c2aa8ad094fb08141404a5d810602241504a3fa0de4aa48694a29808e2f646094047808e2f5420f8bce938f3ff48088643203126f60bd9476937317642e88bf4934729fc1998a8a933f267c4d149b5808200fc01d8ea6936726cc60b8bb9065a2d4a4d9c9b316160ccc5b749b386620cbc57c49a9aa0a541c0bd47dd8fba008ca9149a58112021427649719186238c358897093472a7c1968a88933f0cc41978a7c932f2174386919e8f0f1e1c7bc4847855607c229cc50f0a7120ce9b486e08cbb1974419456b8a52211c370447f8d4a47b43f893710ad611fc361498b83e20bec40a498583163a924bec2b102ee0c4a3d7c68b1379156634487af0fe2156436281e105de0b3a4bccf49031a39d24b9d5d710b516ae8e585ab236525a6116823305a525860b693488c3b17d4213943089df187427745ab8b5659523d0d6cb08e91e0e26e8cd68f03187430b8b5e851f0924071821504c20a3c3c187808b9f039c0bf87a289b30b3c15582008887052c1d6848503c910b60a584d924c201221b2c5430706173a00bc4c318fd0026004801700d61e841b2400f864a110a006c20f1b8a1cac063800d001e10b24acc16508d2547a4aac2e10279254e1a08229059d253e8c995128ff314943fc8644929707240e2808a92930a1cae64945806600d41ac88ed0265250e17187a292570304061802b26f5249694d9112924717cc9cd967292433b4475885691dc1247e07d82a0919f0ccc46748df82920b8446694e3237d05ce0858172873f081c1048089006a0e7a00dc01b11bd196600d86589237006c8954471803611c248cc01b1349245e00d8b508733006c1cc49118036348a486c01b2775242600d923e920b006cac1490380364c6a47ec01b276d110600d844091f7006c95f48f9803648e2479c01b24790f5600d83d491df006c90248ed80364852474c01b2381239e00d91c691cb006c8dc4037803600da045c01b0115233e0fa88ce91c32a8c55f8321138d2376763824b20e1235e580833306622dca469c67d2d8e000a467c4cd2406281a466c149026d1d7635b875c919317f4917437b80a20dea1c5c0e707151e8e08587a28f9f05943e7467780a219da221c2a908850506344814080cb1114032489d913a000a430c04b10c1231e300901a918b0a5c4d948bf8d0e4c22358c32d0d6122463448890802305140084849820a2122241c3a9090522f6137891e91770834aa448b98c2e32aa45ac0df1a410da630483689163017c99648ab80be4c8a167c05f059d0b5602f82d485a3017c16848a7809a3f9a451c05f12b1227e02f93b48a171824285477b8c2a1dea44ec12112a90df61be91c2913356b4b44489580be50ca448c6a12b2d222602094fc90fb017ca2948798bea57ca092c01b078e08c4925401182060492002c3df2ade1c8405a80050022007a1bdc0ef06f521ce1ef865a80d301a495b486f80de008c05e486b80e2016402a80750cce19b434a960e90cf17442eb840e90c7199c33684b8907b20f44e84849830a532a169c05f05a5209692b81e4903316c47f540b3849a061c05947e7812a54a23b5c1650ed61f3a218c03b0861001e0a780e70312001c8ea47d99d763b9c3608edc870b1cb43db80c900220e123e3c34d07520d923dac03b01d61c523ccc3b1008203bc0a987128f2b11a40b296288ec3039c0778ed88e331b5c15494708e23020c04085be8d4715ac3e384028d371a1c3478c9a8cb7039c3f3455787620ee489b45418be21a9426289428a571a94262945c8a2f186440287c9083228fa225d4e302791126130825f213d10d67878f0704ba3c6a212cf8303123b1a1eec02f006605ea16cc3b306c10a2e04e817a80fb00fc9c7402182fe008203dc15101de148c0c587b480ef017c15682d48093052c09c4047884e10645f2404580360154932404381ca1004065403985c25322010c03b01ce540200fc04107be0ec4978401b803634bc01c801f0cb6244200fc0390546112c02f9637066e01ec34d801f040201dc2a88d2f0086011c03e92230b7a008415288b51212346c603858b03ea313c82f824b2111008603b88ed00720a8c225805f2c6e488c47382ef0636008434685f917dd00e647080450042012418f8038809300e4022828b004100e60228077004249f442291a90092212c3f882d905de01ec34d801f04021a3493a86a700721b12024c69b119e49d44764045808a008498e8076808b34bc46b89090d4e1a6c45a801b12220b64177807b003e080401080770d1a17e42a086cd00be0114024884d1096201c40887f11062567421a8c072bc2161c2ab86c9089212fc23b88f885b3008403b868d1a5e006c34d8045008e0b34225867507ba244445a89091a360b64937890487bb011c02282cd0636008403b83dd084a112c33a8047008a0b3418d807b0d36007c100802100ee1a342a8801b00fa145c46988b1119e49bc46685c12bc249f4afb88c88a2f34bc34d9283089619d401080770d1a4a14196926f11da0b6447444258a560c1203bcd2f00ee2424697869b00ee22d402489031132011c9f98605120a0a1c30d805f0ac6161c01080798d0e4ee203bc7190042011c024871100ee4fcc451831f11ca49d48f18851133e145c01040778e32008402f807711462ef444a889d114e01e4145c32110cd01e693a923722f9)))) (q (q (ReplayFast.packedGroup 6 0x16667878598a0371b547454a1f8c7e287c58e841f14092646a4f89909fd70efc1d14fd388b20fd27e3c09729f53f16a8781b29727185c5c94fbd84ee09f402b85eb047a090479643d587aa103a5c4cbb7083e2e227a2cfc521ae0ba48464c319862335a796c03711da0d6266ec5950b1e337268ece7323b24fda689c15f2a1d342e6898d1d1a153c16028804f00963c1240ec3c7103939de01e8041007639da722c0511c8916662cc8f2d02923d127b5c20b040e084a737c04f009a3eb2736c03d007e00ec737438b87161d5a684ce6d1ed5165e1df92308aaf0eac2ab45918b2e167c2c88d089edf3dbc10b821f20f5234e33588d29f773eec86e8fd305c642727ddcfbb1f8e0b7c7de4fbb85c20ba48474faf85c20ba48484fa18a3a529a3e8c5d90fa137560498dd49f1318fc2db8ed1008e3e047a083031f113e6652e8d3d09e53bce0268ef29f2316fc2db822d2c313dd60268f749deb03b477a4f8d8c724b6a391c7231de93c3e0a68f0e9ef3051cb2c81ba8e4703c43914f4d9e9a11948254963807e15541da89629117222c1a893949eeb01440278fba9de7013c0258ef29edf419c10c90ee9ebf015c111808a9eb73d7c7ba82191eb53d7e10b821f1ebd2456213841f12293bf69e68efd0edd3d967738fa5156641726e2cdc509713d8673a82809e93176411e957e9e8f00f4a564e2d843e38b24d6cd5313593c1e07580ef1d490b1e02f85d10bba0b1c2b24ed18c7e3b4467dccfb19ad318636a8c61058d3bf615582d49d3303bc7834599829e05340a28fae8b2716842cc85931a1131ae0298c6a90e73ff475b8873218939260e98e48875f3a648b283af229d3a661dc83ab22b5398e7318efd01be3a6277fce651cc33bfc07580e51cc13bfe74f80df1dfd399607380ef01c2399279dc1eb05a53cce11082d2989f36046274f0f82a6051c7974f0d80a603cc0454f0781c23c8a77ad027274e3c3267dc58f19f53b466188595185d04b60a6812c9d6308a411782d29cc7039c0708e629d4f08e41b24e9d878e13ca6f1c5f30d0e378a5afc5d50bce0fe258dd27d0d1a499a050c241014209ea58bc63f162e2d7c58d472381c63bfa095c5bf12de022a059cee71f4a03a4082812b0e6e1c8ca5c80b30496420415f91189d370eac8a94e8d80b20ef40454e759a7646cc16a4e73829a06ea05ccf411cfa3d7c7b28091049602e2736c0ed1e663d7c7c68f91028e08544444e4580963bd2721c0e301d239826eac0c90e4e3752720cfa51c4e3fa2559c14d15662bd271ac98d0b12263a716c3bb2975031e13080c691bf042c46f4013802639224cec60924591eae40782990231002e0a693f7133a1cdc00587ab06c138a60a6817d2a4a4fda713c4f309ea11f42238e2390364e5c9e74e13877e1284701c15f09e537f602092f09bf712144ae4df984a631c26fbc33d059e526c016952292a70bec4a94df3947e267a6f7c5d30bc60fda3b5c2bb0ed51c8620095412822120a05ac0eb0e121c5c39387212a26105c05a42bd80be0af43414ded9bda42c410a90669bdb085c10d9062842737b4109821d041e424a109cded2106084c8594ded8422087c10d90889bcf425410790b4818f06ec92c80c69baf043cb384dd3aba202f430694f88d7b1af45004dcd80360f1c9804dc5834a12ca6dec22304011d7e10b82e129ca1e2c3c6873b0ebe530c09b4039828a0b8401c8da7a9c60bd26cfd345006d207e4d7818d103d30c66778427083e30c26cbc6b90971364e0c281871cd926be74d89ae801b097c0064d91a2c23b8c1ef91449b1b3c4c20090c69b0739a42008ed29b033bbc2008f9291bb085c10d9064800b0ec400246858d0a4aa446e4c4f9eee3bbc7a18f351ece0524627437986f23ada6bfc1bf14e935f61b58036917f0adc1a1466f83ea22fa2d1c6750cde0cac2d186fc9ad735ac6bcc2a913f535ae33a8d6b235e35e26bdc8272da515ce2db83c10ae656ea6bcc9e9065a27726b9c505222935ae1548af89ad303ec3cd4997932e25d21f0c5f5100a1efc1f096bb0c89359e15286150b1e11fa698c2391a6119a68d49177054a0cbc3344d6580be58ea41dc60110751e7611c831f0f3935869a692109ab710ec26f84769ab3042c1db8b9d2b5a10b26a9c15102aa055c7a24d518bc6176c2074d4d88ba140a1c3c4012a8250441c34d47813a028c13e4b8380b20f045c14d458aba472a69ec0852d1d2ee631d8e40934718ec5dc47df8a861abc2608437070620bc3ef91de933f267c4d14d3b83ba081269cc32d13ed34de0be8fa29a673f9c17090f48d531ab435486ab173534be29190109a530cbc1988af69a472b1456a967315b5348619683311701268e4d18ab09a37569c48c4cab838a05aa635c0f70115314e07480ed01c63a7c0d08e64989f0b8ca9c49439eee3d5c7a18e7f1ece3cd40bf894297eb11540bd4befa05e43b429190ea97cb12e428c845097b303d407b8346979f0f3c319840e977f015c113808a977b3e8c0be905a9773036496d4b73a5321402593c61b0c321854593497983320d1212dc28704b51e1e3c38e9d2062063c7a447878f0e062c4bc4b6fa7e2458a5afcb4f08322c925a8c51f0342219a58ec427082e2892585d017222e296e0c38ee4943f296c5058419143d2c0619989dc95f329544fd832f13d12afe29791169547) (ReplayFast.packedGroup 6 0x2e431f801924464fbc95a811f08d21194ae783f529061bf433a8df708b7504c0d5411f803218fc91193ef256a14747f580b90166423413f8eab088e0f6c25f811f068624241e1845b1f4a406482e915b22960534082817d2809116e66e89911432342c67d90230d1a107c63d411f803218fc91193ef256a02e40598d2b188902ce00c8eab0166059427992fb1d3a11ac1b980b90a3a12fc1a2834103420b1408f40b3817234ac91180b30c724b6c0d08344816718fc91193ef138e006495a80b91a5616ec13f851d1d56111c36a84bf08b6199c33986f9068a0d0483d87a11e7a424474a911921aa061c059445b803218fc91193ef256a02e428e8eab097e1bf47a68fa1068a0d0483d83c32b9e115c9118c61023f3a5488c90d522663cac1479080817318fc6958019017211a4235846508b61f44ae783f51d42047c957802d012a29f47cc411f8172119484940b98c7e34ac00c84471dea19d435a93ef256a02e419d833705a6320c0f8802d00624abcac3811f24f239e4077865f928605f41bfc1891d2d047e4c88f6481ab3b9c7d2905d06fe406205cc0190c7e3bd435a93ef256a14747f586f90ce619d48468d2b04fe111c1ed89c701724b6c0d081a901aa3d4408f8d7d047a09e48d9834702d223a41e194132122197c1bf89911a1102e631f8ef50d6a4fbc00c92b50df219c433986671a5609fc75583db0daa081c693834702d20afc27987a11e7a3d444e384472122197c1bf899101723db2693cd2b040e14747f5863f27de0c6c22384bf036e41ec0cf83390786084c7918cdd1eaa349a791d0f721aa45948ad914b1fd2052407888889deb006477a91af0dfa3d347d081ab02be3c8a7a6cf6927c53c8e02f85db0daa13cc1e183fd1f423d3277ad1af1a56147475584bf02ce41ec0cf83391d3a4bec19d92b5040e084c74a90f71f4a44cc01c8fe89dc33fa47e186431fc115a68458569218d3b5e32191328e473bd43914b2fa19642a48758fe1165e3c8a76acf672142425401c8fc0801b038c0064b2f81c60524006426d85d20b8c87040479fae3f0416f8fca803f13fc83440198a2a13ac1368019008e14b413f863f08ca111c00f851d143e141491191ad27de2644061904d201e3b5c7ca80e71a3909b600c80470a5a09fc232801f04d90066023852d211a34ac230845708c6119400f816720f6067c74e859725f614740d08e450a0a4e148d691850ba2175c2ec93990dfa029c73b8675023e3cb40e88b2f143e26447ef900f2212449476b913d229a042c0488303069a0062597cb2f188b0cf44234b2f938e424459781831f112cbe4e39091030e060c7bd40478a2a007c28e9385225e445480a91610606011a1ecd057222a060480a426d8186207a00fd083211e41bc28e85150676059427992fb08ca1b5484e944929b606a419b863f188a05942cb8f752ba20cec27983a71d3a11942358469088e40b416485631ede3e643088b2f04b2035413683d90696412c0a98ed501ce05fc00f900c9dab3b847688ed4a097412c7689054a13b520c0d5508f8c7e423c298852d20d20f1c83c509382ca3a7483450919d6e3b9c3218ed8a11f41bc0b28e9d09d61194834508d80ea01c42795089a4464fba32fc65f1ea141be195906ea10b287c4c89164a0eb41d47b6506fa0de14b4282506f8a2a41bc19d851d2ba226bc822506fa0de420e28a84eaa0f714c49f05079a4464b741a350759f4a190c7cb506fa0de14c4273863f24460d1c96e9068a0df18fc91193ef20d34584868864322dd419e729876a8def1bdc86a45bb8c7e152c2a485bb1685411650f9160a04f3db43218fa4a047413c7cb817d20213fb67e99028935f26bc82b4fd99f3e415c0be90148893271c7a8817d1f2d10d62248435204642f27e9cf6d02fa3ff27a8d1b720513d36a0a81aa9e833d04231845708c237bc3414f4191a63f4a79ed319280d0df61e792c486a30fd49fe83cf07860df41a8840a9e7305247c040b78bb202da751c27d023202da74fc3d3014d3a5666e8d0b14321a346704e33829e222263bcc771c663b040bf90029c6706047194c83a36634ec169465f8cbe39e43218c82803f500400f871d1fb2428c83a8e4921c539f67a88ed1204d39c673e8ea29907320c74a8f408cbf3ce432f817f1ce13a560c48e949d230b84a754e799d3e3a4473c817f1e793a460be81891d213a7e7f68e9f03063d3281ac5d30bc60fca818c5d30bc60fea423c84705a135f64778d7d1e59367ea40897d1b3d211e42382cca04f412c883818d1da92f0e2f28bc2a047098c8424fef921a0b427c0c2e300193cfe0c48a1e9e6f05943b14e45809a3912574c08915d139ee041807f09e1364e1e385bf15d3021427849afa50e3cfc0bf8e7a903f207c4d78d9315d23cda79cc65f1e713d5666b841f18e139f6aea8ec503123e02695c08927d9349e6858cfb0be648d43704c8382fa05fc73e4bcd979a34b46418d2702fa34aa750c2bb2369393e1188c6a9c6706347494c77a0663a840c38fee8893112421a4c2f844634ea597c3f51c9e38cc5978c2e943318fc6858cdd19f6461c50c4c45943e3eec4f44c2f985e31dc617841918893d4682a8ee1031a444a787d555017d285e7878a171ea13c3eaec818d031639ea50bca171d413a8e81a8f55031e3a8a624c5950b1e31224c8c63f1321)) (q (ReplayFast.packedGroup 6 0x2f2720d12f21560b7c868825d22c203c47ef8f2704ee3e047f2819f094226c45794b5b98fe555c5ad4d1d9d56030a308c60f088e3efc82b8e411a39183e30781650041183e3079413003d183e3078fa11f7e3f6439190571ee21d54393805b22c23e7c87890d10c223a7c01e821b083a48a274fd01527523c9a307c35d0da6007c82c834702ce13d41e19319017a4e64ae783d30c1e17b2720c0ed01de432200fc01f1caa394c3b589c3893645b2233ce5520cd0fee2ea85e707f5007e7df801f09c2137c1a38467201a3e7c1b18fdf1c4e06747f24467868e119c0d0916c88cf007c7df83f506d62d7c9fe8e9f08ce0154251890d1e81119e31f8fbf003e4ff474f83f506d6119c5af843b1796234c26f81b523a241a42e08073121926be4c88e40885327544e181bf13810086ac59068803f2b9c7df8fe90042007cac5816718c100861fa83c309ea059c0af89af0e5e415c8b090f121a23b8c80a8fe50852086c0104fe98c7e4bac7f4500da2c20d8c50f4fe9abca41a27efc519081a12840da435986b224327e5c1ab093a06c27e0c6870d2d3efe8b6819b068d2b9e28c916c80cb335c0328ae69f43059cac5865e929f3b8c7cf8f271fca253c40d4f99977e41a27cad0bf1f860b8485a4f8d8af20e7a7c4c51908193dee24d84a303653dd636b93669ee339cc0dd81531ee13dbe40d873b0eaa39ca063c08f018d28668a58a1921893da617082df1f7d0d46aee93e30baa0d427b2cf0127823a9268ecf9f20ae3f6468e90149ec343d486990172262237c7f34c49a2c64f7c869400d9fce3e8c87a8f292262434c856814505c20032614cf2927823b925e5c6992839235e0878469206205ec3b580a50baa0fea447c8d7111e30a41968bca911f235c5b3487190e2223a096cc4902593d6e0df8ba484f317442ec82789eab05340934f3fa90606b2795d58703593c3e4f481bf13f5383e81a876b0baa179c1f94d9b9c1e06046cd4ef9a79a082415582ce9ddb0f3c43383f29d6b55b450b4e679aca3d6a324d1e90c9131367768e6703063be2574c02d01790c5698c83148b27415c771817f202904b6a588c4c803300642c9863f025a39ec57492bd054104b609684651e1d364ea4994028b2704b475a84eb0032164c29d9509290606ba2c9ceb50c7e00649888d930b2613aa791c097021e05ea74ace951e453ad6096846508d611a400c93110c7e45ec2e890691b6b0f1cadd85b689e3433c6da8eb4825b0064a858019025a13c479584f1025a057c07c953302853cae95e8d132ca13c3e00c916c89e304b400c84f1257a542ca5381b29deb118caf344f1803204b4278955b03693a8607280f11e252cbe7dd8b2e89e34af4a8594a6825b3a840af812d1dea13ac27883c307fa214a77ac019025a3d348bd4ea1825a006495e8ea12a1658bc73d827f1da313dc29d4ea1825a00640e6917b1e9a13aa305c0e901d6432a096c019257a04b42758e7b231a0734b17815f0c1504b600c92bd0c7e111c096950b1da20d141a18ea10f4a05a4a878ef49da3006437f86730cce04b42e28167039a13cc28287a0884b109481b412d8032542c2238019257a18fc7688ea11dea344cb1787a501ba09fc83a8a871ea214840964ef580324af40d781b102be050c015810101b6037413f80f70a4241d454394df1ea13b4600c86ff0ce6199c0b381cd09e61e8473ec32b0a092a1e77a8f5086ff49e4543837f1e85398e10b821120c138d671a90a68b7716ec7314e79831a062c73f4e43829a051c79a4611829a054c7bb45938a6641a21b1d0151f3e060c77140198032164c1b185152792025ca84827f1e1d0d8e30880190b2654240b283629b6b42dc8318aa32185184600c86112786145413f46118032164c0b287630a3a318c31f8db50d6a18441e3885520f641e2308cdb50df2184400c85932a121ad423584690336145472185631cfa4112721c2c5068518462c9846b08d20b242b185150032164ca8494490b260064087863f2a121b5430890692ce24d0c7cc4db58b261b543b585150c7e006413f8d2b033646bc15083448b2718fc2c985152111164e00c85931b6a14b46fbc27f255536d600c8593012e4abc83445938032069c2c94ab387860fd2373cee720ba06247d245938dce18fc28a84eb0032069428e819b24464fbc95a8f4d0b26118405b84471a5636d455983371ec23e62559cf51212241d477a8ab29b6b34ac64182811f320d1a2c9c4eb088e3fac31f93ef22de164c73c46e78a2a18fc00c819b1d42488c6fb84eb1c8614741ee86e708c24b248428db518f63b441958e709bef00640cd85051bed3bd6848818920e936d682e8ed1209d1b9e34a92eb0dce174437e86731b6a286a721c5151c853a8691183c710aa41e274ac8dd21ed39e677190571fca3e7c1d793fe9c8700640cd851d0fc214146304e3585c63f726fbc51d18c1349e0c48eb6926f55b41a349359c6a107c49a8589126d34269f183fd08c2140a66ed04f18f73b640c48f9698c3415c77191611e7e3e7a00cc51500310d8e1fa846906c531169118f8c9433190c89f4019803213aa0edc1db0401250e0be818b200d24260a2814f1f951a361e7957a8ad315a486a465f8a0641a2224cf51138e11240be90268b7703b4721411f86ee1834a3e40b99286197c93b40b38306061476340198166) (q (ReplayFast.packedGroup 6 0x1d861e386568e2f06fc5db457f8c1215fa1d4c3a908021c5a32fc05300b2103214dc3fd0c9d0a5614a829b011516466048b4524ea2ea22c1ce9f0bae47722bfc3fd0ca912c654a8ba88713308c1978bc68173338c4ca401f803e02e459985490a9618fc19b833b14ca164400180410a92152c31f847d1bb637fc6e38a651c7608640a983c519f6109c1c48fbf1cb112866938f76892755b422d44638be2513a1fdc6351d15001e76c8e391c7a413c7cb90eb000e41da1cac3fb20b502e619580b886c314142c94351872a00da06ac3d301b5034e7b888d3083e30ca063c2e11eed02e605c8519242e02e400f80d309be138419d80c71c9e4de406b92af0a3210ec1e78d090816128424f81af06c2118478f8ef481a702e4069850915cd034e05c801f0676146406380d7255e140c1a840c78a32403205cc01f06760cdc05c95d1018e2f6406a805309be138447d80db013a141406940c7803e02e4ae8833b08fa498c7bd8463093a14147d080c688c702e490b43278a1245b2187c4df09c25412063cf2722ae4584200894e8173007c19d8337018e02e426f80d5861a069c24d849d064d02e600f83370676031c5ec805308fa035424e849b0932069c19384e111f63d7c72794a701b64ad42c1802b01724ef42348e0e817326bc1878f0701710c9e2818fe520ae43c48b0912f202a395407782e10f9e3f643d140d5803e0cdc19d80c717b2014c1ed830d088e138447d8f5f1c9e529c06d87a5256a3d34015809d094615fc06a93bd064d035606a89911a6e49e21fdcfa303123b92187d04f1fc23eec3b08c7b1ef1031e06384df0786007c19d8fcb2ada31f2063c30f0936127400f833b035655b406393c9021e4ef41fd876a818f007c19d956d1dfe126424d849d09260f6c19b863f08fa16643c1865f2c4e140c2318461088e3dd473b83fd1e3e031c8258e8b1da618341d587170f6656242588e668cbf197c7b247839dfe4bdc32f8c7b0b0b36040c48d82861f007c19d830f03650e2e2f991f9286d0c3e00f84a109460f6c19d81b12ada26c4614830d07161b5c187876b1e810e2e00f956d09460cec1c588d72c4d0e2e22384a102be0f6c00f833b08fa533c3d380c71f261ecc8a44361a56a111c1ed81b30716043c192828a864f128c7d0401f864e2d0c31f801f064e46f433585d30a9636d2193ca2b06720c9c00f904508ca059c1b083c70332066c0cb81c9177e0032193c01f208a11842318361078e18fc19386b91df23e42193c01f1cfa0c9c28c962506c20f1c515816703922efc0d08277117218fc24c819f0672007c822846508c210ec2318447063612fc1ed84fd1df2161459785dd0d060ae48c585c1041638cc8268641162e2d6c3c1841f16512c5e596841f16a50c9e51583391ec20d841e38a2b02ce0724822843b097a022c116820b177e589419c801f08ca384c0ce8b251fbe26c428282771a3a0c9c4f2897b06f2413458b4f71884e234a592c3c702ce2efc0ce82771c2611942308447036e18fc25f83db23163dc44d888b91c6641345948b2d28422c92826d29104ba0984785504ba27e1ecc8a74e33a16a432c7b690c7218a3a847195047a16a3f0c7b68039217d41161b08a2b02ce562a1c3c3ab070d403e7c58ecd0306402a1bcc3791ed93e467c885049e3f17542f383f69457007c73e801f1e3e1184231863f06c228ac77c4f1f86563c7a77cc5b71d9f18346da4a2b8d723b3a4f2ca2b144e27e40df89e49d9f0d1c9eb82bf05664fcc2ea937c9a6f34dc80b4e27875648a232fc65f0375349e0c48eba95eb349c7b6465f8eaa1d5c39d924d0cbe552c8078ef68cbf39fc40d8e888963062476743619df20d847708447003e119483a8145020611f440d84b10e790d861b08501003d0d8677c83db003e11f47708c4909322bd41f6865f088e119483a881b075e286439e876706c20d348a7915b0c86431a57acc491dc2007c848865f09be1384232907515ea389c0cd90358306271a32fc32b0cbd2bd623e8ee120ea206c39d875521222bd47a85031a8264aac0da502d9d42489a78fc503003d3bd62318f751de91e9e2309628870b206c1c2874087130144389806b0ece1e9c1c4471780b61c5c8d887090e561ec406484831e3d3b4e7698f9327823c82813cecf03123e3a1c4c34d27ba0e227c9cf9303123b4a807c7550eae1cec92694ff02714036931840c9fd30a1c5584fbf893238ba7d0ce550ed53e0634393029ee34ddc2db8227241d3be624e8c48800b03ac0024ed7a66e3be24d6c14d13592c6e2fc8b1a98a703c462940a5814a05ea74fc62d290d25560a38954929317dc4a44e418be65b4a6c9c1452811343e07c8d929787176c5e14c618c5a4b024e1c03d1a1d1a8e30f86a28863039c21849178d72245a469cc790832311a308ce9704963fca010ced7224d007e00f82c10041034e2c990448043007c19c8020818f411c3d99042804318fc00f802109be10ec063805302d241a49eb823317963c3404580d318c10e2eb1389911dce41747d2838b15e9031e00f83390042031c7e58f7b11a610ec00f863f27a641a49eb86991caa1a0a063d627018d008600f81690041183e0d995bf022a00da063c5bb225e3b8c7cf905721a23c9c0a680c6803f270c233860f09be138400f8fbf0c2203e47cf90f120d2053c5df8e41012a) (ReplayFast.packedGroup 6 0x4bc419f8b1b159233923fec5870b2a4ad467247858d661b8c6058c090d0e094c3acccc725591b8e1528321065e170e33485c30dc51c160df8cf48c8f0f8c56d4545975a2ebc5b68ba9064217cc30b95571755114e64f845316951076524816f916a05bc3f0816f2bfe22d420e85178a3a542a20ec41d02de300c66a8cd318d2150c30a8cd7088a40d4649880d0da23aac5678ab7187608e48bf441da44622d20b7ccd90eb222d40b7851719ae1a1c20e816f0dbe21344088cb319a62e8c63484cd206607d459f45178a3a1c0220ec8b502de1ad4937416f99aa335c2228c9302de33620ead6770ffa25220b7c1d519ae05bc9a18b3919a62b3c59f858f06460a1c6f141d5916a05bc2a586b512de05c69898903115505be6628cd9116a32c412c863915be33545638c030be6335c34386dd109605bcb0b8cb319a6359c5d1416f8be6335c34386dd108a212c4268cc30d6a46a43f88805100e111c659896712d62e8c63486a5054a186428b8c3b1732191c32286c30d8a03c410d841d09921e14384823910160c140b8816f05be10e438292f103aa42e40f08b4c8873151421c8830998717cc34386dd109a204481a4cb19962300c66a8cd70d0e17cc66186dc998b335c2228c929987211460ad1a91ef22cfa5ccc5870b2a4ad46684b4da316334259cc61b0c2a2d32563c6cd0da2305245aca4919b62b1caff8c47268622d459c8ace887b10f49974b3999664ec435586f310ae3364385939c8f9703943e593a8958f311c8ce8c471c66330c6628ac7064650dc422917717324d0c59c4b99a4222e62719ccd5116a38ca822c33321fd145e2fa85168d470e0c35150359966334cb5c8c68a0670a64266882d03e6161c13c880ea01b163c6f1448d8be61a1c2464fdf8d0e331cb3a4fc5864250da523c6cd0d1e10dc9a08a4687cf030c05e940707ce182404d83f2988f335c6238cda9f7f177c1f94fa182ca165a7cbcbd519b53e4e5598f9182ca13ca7c2c6330d7526160c789849ef349d45d14f75a95e36ba7b8cf83206e05f48034f65a3b609f27b0d28f20513d4633a94149e9b07f4a0746e5864217cc3724e338d5638ca5decbbd202d3d0657a9028929f253c88a4f3ba06e250c7c18f3988ca4452797d3cd20e13be64e38f5102fe424277acfc503612ed61998bb481d33b3485f80e91cc93b960718f389da709841319086819f476c0674e9f8c5a197c2ef89390cb1177e2eb85df0c9d39d661289b321f9399e4a982a09ccb42fc7eb8f1d21c23ce48504e4f8232487a4a8c9512b5d38f67648187201138e68d982d29c6733649108e2d8be64e6a010c021217d383e79e80c29bdf41d481a90909bab11942754db5a25e3f9487890d111be40526c1c63b263209f26c0c76127c135fe1128e749a6f037ca9c45cf9fc64144809912d21da0b842e74d2f8422086c8454d279cca037c7804bc58cd619f45e280029a3b0f04a768bbe9a0f000c1ad8dee99fb2ab42628aa499f734bc7f84c859d4a148c76c4b6f96de416a2dac5b50b66022a63ec1d929352f7604880931cd1228e04988008ddf175c2ef865282a3052c0a881571e5d173e7f185cf1db91bae17088cc8197032c8b6444386424452065c0cb0dd629640658cd72cbe1bbc03291750d2a17bc66d86a119aa59d466888590fe2216c403859511461a04b6641c18d12165430b96752586216c177880528820cfa065ca59019623040e0941318ee29844fe851f0352036463e8c8483833094819910d02aa400c78b80e103821d5439393a907fe147a065c1a714b2069422194810a3e0ffc67d910d20663f3c78b90fb17ba055407082e905c2070484c90d90eaa0894393820104b2032a67dca49116b33643acc323159d110e0d28c25221a40cc7e78f1721f6055407081c10eaa1d6439387eb0886440c4d98259019622d41ff95b12ada4bf43e895cf04f930966128adf95be32c6191832115512b7e56f831d18292f76886903302aa40cc7e78f1701c22f740e04c858812448c80491291faa447c2428d5898fb0cc44ef4c4798062f560df8ba296f72f5462381bf16f5309652f955d139d20a630b8828948b13045224a2d947213145164b639ad60b42587c23111ca1a341504a1f8292258a4ffcb6306422dc458783331849274e4ff8a73063e274a4f5ca1f13d531eeabe81aa98af445482b818d1dc5253e82b818b1f3d20d604188348d531aa437940d381a6253a5eed55f0ea92d761438b3496b3055c716427b83fe09ea0edc22503b52c362628bfe94ef0c7c21448b59d8222d478b4a0197ba566462b49f7940227dc53b4afb96ba2bec58681bf16b1132e265899298ab034c6824c3381c2375238bc71718292ec617d8bb091a7234c53c4c29837e048c6584c138bae177c32a4c1196d249446154bd9a826030404d841096a72d4c6774bb7a64a25d25d8c2ab1e752d6e281850508c227425a9c9ff1afe27c2592d0171dca060c7d14b1d97a606fc5bc4b17837e27a253dcf852012060c7644a2b99fa30440df8bb093ef4e8c53d47178e2e341a4f5cb1d142112a635c84a8935f341460981bf176926564f581bf13f9253e62a84171909235e10e8215041e417a12fceef04be3d9a469ca3b1406048c4fb48b98bb6174c852864e8f6718bcb3e47a3878e194a185c23906151e0e10e821b21e5189e67a862719f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c153c51526ad099e00b841d04ce4d0c67c8cbd18e64a545a481cd26260c9446082cb046a09141a28ad9175a0bf495783330f0e1d8c1538c4109ee4ff2153c0b10c46281c69a95b884cf005c20e82671312073498983252686230416585d90bd60914121897d068a2b6c5d782fd03b600dc957832302860a9c0588c4327fa0fdc27b836d113d0a9e7428ebc84cf107400b81cd26260c949a188c1048a090c1a292af04ce122442b870b054e4ff427b8437113e0c8c1788809158a113c5404489a55a25d465d42a7854e10da133cb23170e099c822444f9522233c5694437a73a4e2c56b435da73a50dc56a4335a73a4e2c5f38ab885e30c8c56b8adb15aa2b143438758854f0c8c56b933b1569099e63983231579072e31a827c802f0a9c28b8267181e099c5fc841d00da0a9c13395ff0a26073496886210396302406181cd154e0cacb20801701623a942a28ec706ba060474b401797a22f6c00b8bd684cf0a9c28b826685bb2e5c64681231975099e153806d083a0b7413395ff088e33bc6148ba884cf099c16e86cb1975099e28981cd25a20b741959641066a111c0e580c3039a144c2a2812106ba5b0479f80c50c2e1aac69482f123e6216c42c877d0fae099c244828715ad0d767fd834285e32d1c58c86611681072e73d81ca85bb18843348c9e854f01b420e82a705ba0bc428a870118110bc600c82f10a2a4c446038be317f2302c2b78bf085e3145427c853485bb0a9c60782f10b9a0a9c036841d17f22f8c24686d317e210dc6048607089e13ec975835d1816142c60284c305ba301c314858c889f10dc6058bd30d16130c95688590fae1fc422786c306b60d7c2c392c918090bc61538c0f054e107403685cd05e22fe427d8bf11816130c63f92eb18090bc603682a70b9a2f8c5fc8617255a216c4038bd3079a2fc460595eb0b063012153c06d083a0a9c17843e382462e1a178c06d083a173433282f12bfe189c67742f1839a4dbca24832b288659042f7959505060f8c6fc8691063a08e41788c3f037e07045be469195a21a4434983cd08320d7c3e0859515ad0f8e1f187e28d272ae40df8a8c85e30bc43014669993606fc5c74665993e0cd619a8cf687c713ec64d8ac1186a59d43dd83e28cc3130ca2b4627837e2ea2302c1bf1521173620e862100d9160e20c83e0861757fc67942f1a40e0f8a036c06d181a0bc420e918d061509ee81b8ec702fe401a11ec23d04f51516b5889850849150e7719115031e3e7a185c06d0615114e6858d18887349246084423a90650543398476861733d44938cf880db1074178918d05e201b420e8513039a50f4185850718c256d47a58809282620f2185c41d039a50f4289853d0c5a197c76884e709d211945ec88f31d3e160c6098919081616c41d083dd06fd01b60368cf300da10741788c0f06420c2c2118ba119221b9442291a924ea2cf4b6089611599108e18581cd0a26108c90c96c12cb605b4a87815d0872114c35982a506422f9c42291a91016173411c8a471585114e1908c3715761b9411c932888730c845ca8b81153e1b9494082390162213414187732ab1108e185832108a62eba185c4232d8205b45d782a5064217cc67b8adb0d0e0c2a211cbaf039a144c2118ed11885108e190842317cd01b60368439181112c6198854488731a4c19084b080db1074178806d17f220c4491406d8642150c21c863b00d9150e1908fc5108a19a45cb443986421aac2a1868717560cbc21c45438d56073419085130d2e58c454a884d1a521dccb2d95b7243204540bd8b7915221bb46a3448d8d421aac5fe406d8be601b4355848d168d0bc620e82f10eea0bc420e86f50c4e150c6078be32d3e0c6c3bf8c0a8a87181465f8c75175e0a64b5f82fd15b633dc34381232cd2195c72788c7193e09e4068884d177e150c2d78cec8a87187c2a18811105a19842c38ce5256a2b6cb3d8c428c0b18146fc46479eb63382302d69f05325afc02f82fd057e18143fe86468c0b18bc30295df27a219943d980530b691ff631183210ffa0cbc5d58ba50bf2555a3feca0710ae1c2c3bf927d19c11bd63fe8c0d0ffa33e465e8b492d421aacb2788570f2e08ec37a8bac8ffb1ff46078be318161dfc418c323154d1ff63fe8cf706424e2c2118bae8ffb37e432383210ffa1dfc5a347fd8d560c84b2788570f2e49d43bf8baa8ff72c0c0df8b648fc71fec62e477f92ea1dfc9c547858d424e42382c12316091b8e64487e318bd1b1604588f3103119be5968b29037e2bca178c41d05e219bc6068cf1085614549888cbd164e2d246398cf519d61a94b5c880d10261e5c3878789175a07d4175466f883a0bc43378cb90d63145400c81cd0a7919be20e82f10d62302421585152622301c3378c0b0d0e5ae4a3094228cdf2fa4583866f16d51ac620e82f1064214540e688530c6218e43628ba919ce2d14132966b0d611b1600c853c8a8b0cbc57f42f185e232fc65e854517f1191e65d81bf172d15165cb84c98d5a1b8a178c2f10839131eae98c86887338b48fa4423864221148d4927516950bc62a282f119f21c1460642f18f0a303c3c28cf719e6048c64f86b3054a1a1c19086970d9a212c21c87f1109a20143df85f3024607344c1898718ea18643238c4309ee1ff46f186c30c8a1b1414184bf0992131c21182ef05e2) (ReplayFast.packedGroup 6 0x4df260bc5932c4e17842f485d9064a375a237c46f02210d6698c807f00de020c2f085d90bd253e42f5805f09e6540c2cb835923a1202e8118b07159a3d5c688880b1386414260ac2c1068d2f2623296148cbf054c5e4444b889646fa2abc5570cbd303e13f8a5897fb3b34896903b21c241cc899911d01ce05545b089628ebf1d7c8784bfb9ae2350c0c48dc897eb19ec08d96708ebf41f47f29057225e051c3af4bed9a5e379a5f4d10f1f3606148094bdf8c561824ae4865497b71264ad74bd78caa1824ad84bd19a82371c0bf8da083073a247d581831e692f1e5e382e105be3a0c7d3817f1f592f1e5e382e31d5a40740bf8ff4979305240ab8fb2978f3ec4743817f1f512ebe3d18e02975b4ac42824bab9be234b46d7818f1ab92e9607e82a0960f33ec8094943a14209b47eb40679ee2250c5838f568003019c000445986b6000c13f845920b11ff66778c8f0ff92e8e6f78cef0d823b9c80c81831f4928065008c58973319542dec6570c5216f222cc49b08b12e5e1dc83b71d352e56405904f1cde3a947da81490f692de600f80189693140c5bc850484f72d2413d4b8991da2c0a5c0c46d2c3d0ea65978ea107512df682690469197232c96a4b7993a211b4b1041799b3e05e401b4b719f0e062481c43fba7f609dc1fd948496d703fc4d480750cae37942bf4b65823a57a25a5cf4123de4134447850b0cde1dfc5a542958c5e0a5432a43fb8d720fea5b0c217043e42025aed02720852d5601e80411f1d2d36174909496932d24b558ff0969306040c68e96968f40bc800817f1d752d060779546966f2cdcab684a0967f085483544a1894240ba59cc6eb232639aa59bd28d205d281e5038f451f9a0b8c84b4943928606147f84b2d884a2c9e73c8ea5031e3d5a591d10b1db2061c80845c1846220d42e088e515952c665fa81ae962732140bf8cfa960f06047a14b0386ee1a6423b4aff88da043c05283f695e7404c76e81831f352b7e9cc836292c33e7c80a818522290ea602d922707521d0440d43a198920e8209dc1490275249e55e90ca8e9b0734b1281b70a320d0418d81950e9a1d4c8bb885112c2249c35594371712107c8fd8c8a8d5733bc9c586ab184606fc6924ad395ae0a1c5a34acf9fd22c52566c5232cce404a0becd711b4605f46e44a7b94f63722565c43b09be371433393e51ab60dc42824ac98392071447286568cdf19bc5834ac7a09a42fc84582631e252b0e4c284df13510bde5f78e6305ee40ec96b888e8537182424c8cab1d1a239414d437ba25e3f944aa90f085ef2fbc77983a915861d0c3a08793244e2b1c17b837b1f750ea67ee8fdb1dee0ea47f04ac7a44e13441bd915e9587255409e826d21412af68638f13218a1c847fe4abba5ea195a1f7c3ef2b85206640c82009573176493948b58c5222d49a54a8da01e3b5482386cb04ba0b7c57b40ab951a02ac12588011de12a3672f88a31d0120f684d8ee521751fce3f980e88fff26cc54645298ea61ffc428874d22ee14a441e8ea11cc9206640c8208956f3f9485590f121a23b947934a959f5605fc7444a8d99ae249c4229177182a332460b4a7b9b4605fc6a143ad875a0ecc89c4a47a02605fc76e4a079e8a0b8416f8fb8935b15e45ef49a1887611e24c4cfaf1ed23f224c3cf9d031e3b7a4c2c4e11955142e2858b6887df29ec1f78c4d0436228c400808f1d25260e86c8fff030e3ae24b5c5b52569259e17086c12a2d258642887ff0a52249e66b938b0e2d1fce4d987f30a5122d635c96a32bfa16c44a5483d907a4e2c44747f38fe622d444791770d0e20f2491c5230302366248ccdab0a4606047fc4001807a00fc0008f591eba2004775465f8096197a463cf6303123aba45ac7f50fe61c2c8bb86df107b491c21c8c1124222c4a32fc26125a90d4632f8351081912de333866d096d1bb676086ed200520ee85e8f1b21be3f54772909e8ffb1114650449f876e0eac8a8413b85c204ea24ac49f09290eee3fe83bb22ba0ed489d437baa8e0dec1db9134906334742bc87109017202c82483b3207d202e1db83b120811ff61db87fc829f26b46a9814e8fd70824103802d0102036a030c7eb00c112c65b884b117911b8e3718bec90130ff475140d5ac3e03541fb414fa056053c0a98f4e8ffb0ec41dc914287770ecc1dd913c87f7152c1fd47fba90a09da3f1d4bd1b5d1f5e20083848f9708948ed47c18a463562069c0d318a9104678b84111f9d1eee2c7859516a91e1e84c90fb04c63c5a3bed48127f51d668028f7f03063b0a37ac0fb1e791bb60c18f7c88eb11d41f284768d973ddc80081831d751b265a38b23168a2cdc2a08b408d6730f420b8c6e8d572e245e346978d5e26822e3d1ed0b8e35ea348cc3f1d4e2b5a330c01922bd191e20f96c28c4f163ca1191f71c811886352882d25ca1b22303c68716c117363238c048b1b189c6044583acce41422a2cb5d1585142e3fd8b12898711b4281448da15a43d47948ee51fcd12265658b3b199620ec5fd4357833e0d5a227cdb11c1a148c7044411a16e3b9484c439788021f2a0f5c1eb03bd0d5e0ce841083ab163c0ea4267883a005c1338513039a56fc192897d2626091412180370bd617942f083970d7622ac1ab840a872f0e5c20544378c5a504c7a58bd887434b3c67742f1806a0e82133c41d002e)) (q (ReplayFast.packedGroup 6 0x43c0bd80230a3605bc9fd83dd034a091c28e86d500be0d1c91183a51c8a02bc2818bc902fa111c098846d231626d42db8eff17de0f241dd865f11f636f461d94eb03722ff2057cf9314b1027e003832500ca146c9fd83dd034a01b4123851d034e0b24160832b0a0a05bc91183a51dfe2964722879502ca34ac27989b51d3a08141d3809f013326248974065800e0c940d382c905760b04036832b015e24dc03285d51caa2bfc2814065868e24dc1ed81a5021e017c0328d4d0a062f243418447026211b49fd817b136a008c0be805b1dfe2bfc1fe829b08fa46ec6cb809917fa0f2447d89b31b7a2fbc32f82f685373bfc02d89b502de147c5f788670cbe1aec2bd857518762ff41dd829a852f011c1708b4c82fb140c08fc60915fd01961a38937021e44bc0bd802307ea1e5452c89b300ca0a4c14b845f08e102be0d28007034e0b24160832b2b6214148978ee321e23f9482b8f2720fa1d7c057814705c253943c5873b2abe0dec1ff847d0a3d027e8788b6129d605240a98fb4813308c43888de127a9001e03683250656001ca09817d0daa146c12381ab01322f7c04f8337255e00b404d8fd90a06501c31c8d3d08b2047a04fc17d0daa001c195851b064a01b4123809917be027c1f883ed07f5026628280990185091e28d86d500be56c49558b650df2501c04c417d800e504c036832b00be027c12383372ada574495781ab07e20fb41f5816f06b2016c59b817d20462d541f28acd20a23c04072880b16b2084482e956b20490f966958e13123e1a3428f435980be504c1f683eb07d2504c0d5805f07ca384cad7851e848f001c04f94130656017c1ac824702fa14141f883ed07d60fee1a39413035605740a1802b017a09fc2b24247800e504c39183250656025c2828503034a4aac49b817b07e20fb415f93af048e2d546ee93f304fe126400f8d891c3e37246fa8e3f1aae08549eb81470aad0fae7e5928a87cb140c28f960d28dd0ebe5d7862d0a3d0d6604f800706b239f41f683f128260cac02f86570caa177431481ab068e0afc9fa928b0d7652221acc007013e0cac28292ab07da091c2ee8bd6813f001ca09805f1fb239540d292ab126e0374159809908fa46ec8e8916122ae3c9c7cf8fe5093e1f5a04ccc0f02dd001e192832b2c4e026400382bf066e0bec17e809f06fd05ae3158a6e813f488c28285032316146c0b7851d034e4fec04f8c45040a3d0482686c8800f0cacb13809900da0c941a3837f2446146c0b7851d034e06949fd80070c720a4c53e4007a4460f741d28e450b324fec28185051b7a05ac69e8a5d09e6215477f8bef256a526c7368c3b23de001c5cb829ba9d606e6170804682d74fec6de8503088e14141ed86d50c7e49bc31586090cea17b4b3882d307ca0404a4d8551166e47bc73b8eff0b3205ac0dc90270b0a0ec41b387cd085d06e6722903d0372084480f8fad06ce524437541b9934e489c6608ee882d716647dd816b298a231c810416b8f161e3439d8733026e04a47984099ac4e01b4192832b063602641bf85050a06069c0d293fb02d60afc19b82fb05fa462c0dc827d0f9609da0dcc5bb1e820dfc9fd805b23de223c4cf8201151e41345a58e4315f606e437388d70b2a166c46541b98b6e20d44728bce82d70cac1bf81a52c4e140c282832500be0d1c0b58985087606e41498297158626a41b8847683730cac04c837f034a589c281816b130a14141a3859909420c949fd8bfb034e016c8f789b3111e36f40dc829b057239b48c58e631daa170416f86e70962167ca75429b8876017c08f91d108e905ae04c962706560dfc2828503034a0d1c2cc84a1088e0f6c19293fb07ba2fec0d3805b23de01b40b7851f079e05ac31d82810bda0fac306886719ba3bfc73b8b5d293647241d886e716c253ac4b182e11f6d05ae2cc84a117f6016c8f7805f1a7a29742798dbd0372047c34082b908ee2c0c7368e631daa0fac445958905be0ebca75411f85a63ac4a4d811f05410266b1383250656026419b82fb05fa0dfc04fc505034e2daa04cc37f2c4e0c9419585050a06069c0d28347053a0a7c04c851f0c5a0f3c5ad96b5081e05ac4724099834a261414d8acb135101b6192832b00be17a404f941300da0aec04c8d4d07f61a0c5c081aa813301b415d82c1013e4c6403f85e10bd21764b0494130bd6017c1f9846f126e06ac08684af028501b604f93190bc217a42ec960928265724195805f00da0fb4123809903560d64945856580fe017c1a382bf0aca160c41a84488b0705bc2118b070ffa160a04cc5e10bd2176404c960888b3017c7a84247864a0cac02f85032bd24f4c9d791d104fd01b67ec85d90bc217a404f85eb2c120fcc98c95c9064a0cac02f87fb126e0acc22c8a5900da4cc4032409f8bd20c94195805f182e091c19b8bf506fe0aec6a68683013e2e062579482813f17640d5809f0a0a2e0428141b98372398261dc21f0422085c82f4c37853e17842ec85b50c9d2fd62f085d90a0a140c5fa83fb05a631f41bb80b687130e246924247982a091a1fdc5e10bd217646eb424786560c9460b837f0bc217a42ec805f0a0a55a40d38e8b17ea4fec3fd824704ee30dc28f86b907f638e261bc347290a15ec5e74a47948e41423fdc5e10bd2176402f9569034e406c9fd86b5048e1fec1a34c29895e) (ReplayFast.packedGroup 6 0x67c00480070006176c2f285490a96153c26d80e90b6e00e416082c902c2065407c81a1067609f49cc95731ed608241ed84471a96361c5328dff143e376a0cac007001200e416480e90a92152c2db800306b60cec0a8cc3917222b4201cc0070a92152c07485b7001219fc19c82d31666472c6ef8d871bfe35bc01c8e1c81d3001c2e980090676176c32a40ab80ea01cc3314009800e000c020835b0ce2176c33f85490a960c6c19580ab0b6e0544074833716661bf416987ad2966371c5328dff1bb630e422383c508a60ed45b0815300124da437081e91ca621143b294cf22ee1fbca4792330b49054600385490a9602ac2db80030082136c0748337166638849388d871b8e29946ff8e1d009a051c1da8e9081d302ac19580070ce2176c18d86fd0a92152c2db87ad168629946778ce708a62b9435084ee81570c9419580070ce20c6c93780e9015606a424e8bc314e21ffa055c0e90a32001c33885db0cfa174c055864f1946114425c40e982de001c2ed85d3015632b432740ab800e176c2e98654800f001c000833b0672066c6d18e1f1bea380446f819f1b11000600381a102a2146c00080070672054423e833b064a0cac0db831b00be066c0cf8519038a07246da85030a0a111c1ed81fb0372065409082bb059211b43a691bb28e2462c05485b7042609dc07487f3133e223c55e80ab050e1eec74a42139b6a14148c584471012141431e828d0ffd06560dc85030876141402f928b28de2c0c1b886cb06f22e8c10d85b7177e065454641fb863612fc00f8cef135e149c3fa870b0d564e2c1c49126832b09dc02b805f0d72072c0ff82410882365c34182ad073100060a8956302a2001c19c833b064a0cac0db831b00be066c0cf800103f6091c1098db50ffe140c2828529049604842368195015215fa125c503087614145f6946f1519084e12396790cad07ee0e481c5116a5a8c35c86292bfa1b14045811903f62aea000c32b02a20c9400381c50a32067c0cd863f08fa0ce419d831b00be474424c849b0ed61d8415582b909ea00040be8247041236d45f68b2f1d421ffc5be8461189e19bc484841b075105f60e481c5116a18a45df857c82a3001c0d0800702fa488c19c833b065606dc18d819b033e05bc28e821302a20aec164824b05ea18e46228089074636d4281846d025e3ef217ad22300be016c0dc8db51a9a140c282846d0d06111c8c586f90b6e3dac1468b2f1d42399417a8ee11432271c0a5810b2a8e1d0409b86eb16990bd667784c52546413459d428d8b6e0f6c02d8547073e501c74a89b508a64da42b58ea116b2400478a90e7260a1c84874424b8c56195430485051b69091e08c87b282a305bc9118247049606e40a882091762081a0a8c15100b62fb459790471d420edc82688cb083e19043218b2b164224cc594424ba35e311413b86751e65091e0e4863f0c562ae432a83e70c1214141f74213836e0c6c25f8b791b0233bc67893212715080e17492a482fb001c0d0851f0636001c195833b04060b2419c817d0576084c02f8d4d0d060bd46ea819f0a0a0f6c09081c9036e140c223846d2316091c05483f12632383c0ca91c5080e1d4c2db88511d2a20cc2294247a316111c1ed800706760ce40cf832b0372016c0b78325136a0bdc123961f1012272c5a88ea1076e092c1ac835d1dc228644e3814b021604e439e87410ece489c1b3828d0ded0d762448ccc86b315d42db424b849606e217bc2f710ae348a17bc31b0e160d7456c40ab8156237459f40ab8c2202ac45188df1e29092e262888e848f3b34839824b217d084e0cf8db48407001c0e481c502de067c0be833906760c9419581b70636017c12382f700b6147c2818505088e080c0dc821301520fb46c18e0f28de101c34083ad05a64f345978bed0a523a840c989c30329084e0cf81b902a21414281851f00b607240e286cb201e0de44bd8ba318a60edc1098e6d23161fa42db82e1179e15e402342138a3e4f2c4968b512c3d080e28f83cf088e016c0b7819f036e12fc9f08d2b1d3a165c2308527074e2ee45a88bcf2c3e2d543fa80a92a461d3c0c98195005a0414484812904061cdc109902d165d0bde0be8247000e0cec19582f5975a147a123c007033e0ce40efc33b1b6906e68098fe3225a43b446f90cc82fb066c003409f8e6a364a036d40b0e72104a032d00b207605fc7664007800e019403682c906563954281846d08ca0b0404f81a91c9a37247008ddd1c4a38fc02d81571d32085ca6c852324d5027e0d5941314f501b604f8065000e0b2415d82c100da0cac02f8347037235345e4868303be589428e86f90a0605bc17b8b81280e11b40d588bd17de398c32f8bc702f9077e02f8d4d0d062f241a3824703be504c1f681ab29660564257842283bf59fc1a38b47170206ac32f88bd03be2f1c73182f50f161cec1ac851f08fa04f454a8fb486b30f5c2048503025e35f2123d565053e0a645c081ab294e182426180d48373001c03282472c4a06e42c942f78c120a64315948318f5091e04f8065000e0aec2c994130356091ca598c2914b205ba14dc6870c4d091e02f879523a23e84776851e8373504c84e409f80ca0cac04f95d106c105f617a85cf0f262c4c5ca40af8c962b8a04fcc15000d019600382c905760b0403683250656069c032809f07b6))) (q (q (ReplayFast.packedGroup 6 0x3554715826710ed01ae00180ab0a5a01d445c806b1686016402b8b33017101ae7b980ab00b201542a4854b12be266c4d58dcb18a1001637485b6800739640358003067a00141d640038006288400285d30cd64614080800500f60762080c06b000a013e33f85490a9e0ea2002c04f000e2884001c06b009e328c0018c630555000e03585d30cd6000c8c28c810782328c17a804f0bca19fc538836700f60c5c6128e071c0a363c002815d06e10016ae8941307b60e5c6a74003865601ac027833b1946001c2a48a710e5e2f1419b815719ae111452b831b0b0e0a0c001807b14be17e493e884d100e1dccad189cf03c6040412a80051c7504062a48a570bf2335c2e582370472555c4ef89fd271a1eb2035c06b009e174c3358101025a4612084c16101f24e64a2d957280d704040e1806b009e179433f807b062e122c2e985db0ca22d0c677948f058a054408485d30bb6194433885e528261bf413e8e1513fe387203dc04f128e0ed2035c07b0bb6174c03587a30456194a035c1fb0a92152c2db806b03d107ee03d804f0bb6174c00381fb0f460424115c67f12d2198a0fdc5490a9616dc084406b8cfe01aa0e1c101009e04b600381098bb6174c328941a80f72f142ed85d30202194403d41018bb615242e9854b2235013e1bc804e80f7000c1ad8bf314ca15242a58ca9057101ae11582d0809f013c2e9866b26d9013e446804f00f614f41ac806a809f01ec683804f0a42000c2ed85d30a0e111c5e28101166604240e1864f14da04b471b8d3f1bb2093c1ef89c4838704240808b3303f615242a585b7171a0cfa084c101166604241cf412d9a0e000c1ad85490a9630841d78e11025a312a084c6710bb619f485283c109721bf413341018bb615242e9854b0caa070c2db837a80f701ec4a3804f0cfe15242a7810129360b3c027807b128e176c2e981090c9e506c0eccdc71c2a06046d04109809e01ec4a3810101f6058c2a4854b0b6e176c2e9963f09ee55ca080c53d0bca19fc18b85db0a92174c2a586550b6e2d0c0228a6d13a6384203dc04f03b20424080956d178a000c1ad85db0a92174c2a586550b6e2d0c03d8bf3057315242a58ca680f7152c2a485db0ba619542db8e111c8e370c71b807b1ad907a633f82d483b3013c2f2867f03b20c5c33f85490a9e0ea42ed85490ba6152c32a85b705ee2d0c4e9404f8a4214f40278d0700d60ae419b815706c20be477f8507088e069433885db0dfa2ccc33e85d31c4207a41dd864f11720f0425c8267067d0eee17a8003008215242a585b7291e49c49218e4a86c3013c03582b9066e341c28384471c422ccc0ab8bd1067f000c71d8d41067e001215cc2c1038501ae68383ba809f176c2f2804f00d613dc16081c31d1e03ecab98e21010e021445c8281123d070e2ed85490ba6152c32a85b71b3901ae2ed85490ba6152cae886550b6e2d0c67782c1291d013e1dd867f009e2ccc19b82d2809f0f6c15c82f50a42000c1ad85db0a92174c2a586550b6e2d0c677948f057e34540e1806b009e26645e08de880d7152c2a485db0ba619542db8b4306c2000c020806b0f7210cc71d43bb978a141a155c54b0a9a067c0d082ab2a5e354428f43b59a0e14121d7c0031b9e155470843ad8cfe374205cc00306b615242a58c3901710ea6a4d82d4873f000c2a48e151cba35045518dda87331194284435d800615241ae4389803228421bdc2c502a3000c1ad854902a10de62968e5886e3000c1ad85e30ba60fdc5058c2518410d9e5e285028457000c1ad85d30a9e08acabf4361878a36dc0788da886bb221c43d835f10e90d662879482867f376c1068dea85ef382c708889d1ac507ee6c281fa82af055c6af8dba85eb000c1d883b31c610ae6a6094cc855719c433e8be4851b12143904247a48e10e492d415782ae05546d641fb9b76052c6ba41e9809e01346bb41d99eea52bc6c581851ab90576a5e87e31a5a061c6c540458a42143c00b400980be001c00486e90c561b540ca81a5008a146ca41805500be0f6410985030a0a1824a0394f9175e51bc34088ed03b20b52022c81f0a36520a004c195000e06944218195034a0154003800902ba1b4c2ea85dd0cf607ec1238505051a03ec14c829d0556011432783c703d2113c58381811b910a3600381a50da607ec28282470cf217a42ea81a908f60cfc14694cf058a07a422782b91232248c6a48db3051e369215ccd95030236e2146c3ed0352069402f946f07d60eba0aec009032a06a40d28007051a0574a5982b9095e22fc9be42b9832a001c0d281a92906057602f83d9042617448c283432ba24abc0ae83ed00560fac0a1428d832a0a34a59800705ea12bc15c937c85eb0654a41828d801206540d481a5000e0f6414683ed0c12017c374833f07d60574a44845902861aec16a80312bbe133c9d5428d800e06540d2828d07b10ae615b833e855703ec16782d102624abc4b5802d293506560ca845b00110a3602f86e90a09092e01280710265091e369850303f5084e07d86f501850826017952e83f7366c6df4195832a00220f4cc250ffd0656ab68194823f1d8427940cb89d6032a01cc05f00ae16ac48682ce8013001c13d8009000e017c37480390a0a140c23680b723a6047a0cac007068903a666b898d0b16263a01cc00718ad002659680078012) (ReplayFast.packedGroup 6 0x42fa22dc19b21a5074e0968eb707b611bc10581532196431c02883ab086250047fe872703a6544c0fcc45b1e25074e22d8d8c825b0f6c863805108de0bbc10583ed219643141d8804108ea40a40a980ef03a604b4384906507fe363438e822d0442529c869908b0ad209640d48f9503f111d6863846f08b23f0c0a48471025a07dc75044719b1a07de0d090d283a7431c1a6804107620144237820b010a0204044815301de1e6438487670e3a290486a8bbf2116074c09683ff1b1a529c12c81f6825b01441d8804104161c243d88889010a022422795192b8e04b45dd41f788de082c0fb82df217d11be17d90b488bf06a4869445b834e434a22cc19f21a5114e00881bc889f434422790cd0a5a434a227c44f21a212fc0ec4451823a57a2227d0d30a5e4342088c05f0221112621489d688130edc1d583b1219a431c862840909324bf221cd4131e2510d608193d91981104611988e487df01840f240118eae1ccc00840b5860605ca047c10b05d204da025c08f0096039c01d80b524b9041e174810729e9095e1e3825701150e6678582e31ded0dbe27484e711e50d96111844884a31804966877704a10c3e02a92928573146c20e428fac4a1072132c50f0a36336a129c50f0a363e5a11ed1ad15a107ee30a900c83d7076429b417d800e00da092d223149a27a44e681252bfe05f44ee832d03d61de452741eb865a08e4677828704ca1dec18d91ad14cd05f6092836f02fa28bc7558a0882fb4acc0928239147a57fc0928a4f0da24acc0be8a490032109c1b28517144e13148af417da56657fc2888a3d149e0d9450e41258fc227ea009c2e102925314131878b0e761c7400988cc80d31acc213841f185900e6340845d05a100de01b95ff00d2113c01c4069887200dcaff819b1086243c44d8323007100de21c93990342066c219863f006e0cf403495ff0a0a43ec85b90031e2e1bb445182c5042a41b2034c439006e0cf49cc81a1033601a40c3818f1ffa402c77d8f43051e0b147f9406983363a5c19e81a1030a39a47668eb71cfe0a3c1628ea8806f00dc21c93990336210c0cf95ff00720d0414c80691d76061c8004069817201a480981871db901a62198c25098a1afc09282b906420c8c53f8a8b154a01a428d823c824b049474b8ecd1d120c0c1708b74824b061c2829014817307ec1294039abfe10cc6b940378872059c9cc819b1086067c0d084332bfe072401c8037078e3a745df81250a3609dc2828983086a20ec208850b0646267a01cc2fb067a1d844a54037887257fc21981670b2e4e640d0819b0c7e00e4044829d267e34ac24d850502fa0fbc3778b110f2a04bc05c847b014e00dc76b890d03d500e621995ff00be10e44a583c32caa211c0cf81c902ce165c0d0819b0f56177c4a880b9007207c416794390cf62434937837b061e147a01cd3990732177c0b383c30172210c01680392d52114471e90150606061c4908c0688a3281c492878715f9113e190831d115911269e684d888730024219c515008a4dcc17b442f89c613944794423878e177c49c44158a5a0762209d1e50d2d0fc61f889e11a72280a1f8cb0113c60cc44ec43e787ce2d9a0ecc1d904ab09541f88a5513d246744fd83fd837e29421fdc66917e10fc61f880450a790fc68ce825487d70c7456b43e7966a1c1458a43e58d5e1a8a1ebc3370621084e19283448007000c10940af800602ba000c00300010f2600184588013000c00443c5800612520b8c00302e10af600182bc858f000c16343bb800635921dac0031ba5028600180a0875f000c3e743ad8006486a13ac00304e90ea6001957c873f000cab2411d80060472088c00302210e5e001937c8717000c43e437b8006505a1bcc00323750dc600185ec86cf000c34142ab827e04c417e8caa84ab0aac12a8a5303b20d9a1b7c12314a10d9e52a84f7145e1a3c29e8513143a29444ba88570e164d6c4e64361981a1a7467a425583b2095211bc23719dd0d762d6837286b3185c1c5433f962e2942194c5d90bc2193a17cc36f03e10bde290850f04cd0bd619288b085730c8c1908aa08557076429e825514a609542898a5514a21a1c50e897510ae1c2c95b8a0884ab1484904826682f352040bc4253984e0c74576424b86460c84553423d864633fa11bc58d19e508ae1298c7483f70c8c1908aac83d320d406141e3800622aa0ecc5150a79030606195d1010203020e1c4492ba20dfa067d4230d1e1a1c51c40c1a72603040618277005a033a0bfcb711d9505766de8818817300bc05c415782fe4f02054c0a91a4d01ee043807a82a318d411e412d808224a205ac04b016904060aa882481d3183c0d840b980522512055ceb507b101ee0448dcc80d71804698404f932a335a001ce530ce219f42f2867f0a92153c001807500e6009402780ab0a6650349f084bd033607c428d831910e2001c16a404f800601ac027807a8157000c7b980ab00b2015c02a854b1c96361c6718dfb1c5d01ee055805900aa19c433e85490a9612f4846894d12ca256c4ae858b1cad013e0358003015601d4510800700f652dc027834480f702ac02c80550a92152c7b98a7112ae03a4628406b800601c4037802300e601d403584f909f6092c05e835d17562f3419489a880d7176c00180530bc6016403584150cfa19c425e85210e06)) (q (ReplayFast.packedGroup 6 0x2143a1813c810b015c02a83991e16084477b814929d1014602a8ef700b23c8479484851e4a11f4038807509e614b47934011802239ca025c571080e4f9a000d0cb018a012c9268001219a02147e180511e26002c814844f011e3ff443987c108fa121486994dd218d023e02881f880971d5c00090cd001640a40428fc3028e432c07795448003002c81480851f86051c0288f1321a6069c080875700023adc7b091d480030144789800b2052432c86980851f86069c7fe810b028e040439e81371f2a05a485f808f21161d5c20480ef009a00040798f0d11ce0f0c86a90c500821c4c10c9065009606ea080d0d321a2113c6fa810108ca0ebc24d8dd482031d240428fc300a23c4c00590d3034e3ff40858fed018a3adc0488174818b014421c408580a2117c789405180a23ff4062800b20524344a848f6d010a0384080847d21a606947b78fc2820303140288ffd0202344c7e14101818a113c27580511ffa0314005902921a254247b68103010a038422380df1ea9039e3c7881a818b432c0059029219a0214070844f0a460edc080847d083902160288ffd010a3f0c0d290d2810b002c81490d100a23ff42278085219a54247b6818b2176001c8694085801640a4865814701c2113c29183b702de11f41f74051810a05b4062800b1bea06c40d5805101cd041615d836680a32e04086805081cf002c1a340df8e661d5c7394085801640a47b6816d1fda03847398f6d001605b47f6810501261d543a3817480a30adcb1684a700be0d9a025c16d001640a47e98181059242ea005c4591f86434c0cd81a11ffa3c4c85f810b0016422c13182e900961cac39f87690dd6532445d90b51eda0b14832404ba1a606840cd8ffd217e002c8458f1304c639ac75090ca8017012c23e84591f86434c0cd8ffd02160684789804d0002015c0058085006a07440a881d7134641941d2803f218e121486680511295021602b80011296002c12c804b08b23f0c869819b1ffa0684789804d00020e9c04290cd090a431c1e083bd219643548628ea1008239ac39595792b0242d410c87cb20ca3d2413e4085a1a60684000819b1ffa3c4c1e183bf21964314863834d2a6a0e1a028c0930786432c8629541069a1c1a005c00b219a059c02b90d303423c4c0cd8ffd0002081c2b381c91296006c1e190c7219643141a683868017434c0cd8ffd03423c4c04984591f86042c85f800100a21d043a586eb216a080401681c9067242ec05e800b01690146025847d08b23f0c24290c7010a435486981a121963a840284085878226b42bc82f08097434c0cd8ffd03423c4c04984591f86042c85f804b219a01243a0872d21963a84aa094f51cd60324863908b04b20ffc7c690d303363ff422c8fc30216012c86680490e821cb40d08f1321963a8485f809329ea422c735825921aa0146a7393cd20c9012e869819b0342012c000805100b2252a028d0d30342432c75084591f86066c789844f218e249c23883ab070a1e547b6404b87860efc493400b830e3ada000c46f05de0d1c000845b1ff90006005902908b23f0c085844f0002107402580df02da0142000c00b205211647e1810b0002012c8694051a82606d2025c4591f8611bc0a4847d02721d0c3b6805105de082c04280810112068424c8f13217e012c951822d177e419484582631c910006005902908b23f0c085844f08de0bbc1058df501ce433486983411f2a012c262800113cd039e0059029089e02249f0404b9f86052417790bf1f2a5454375400b825a3c4c070805b08de054c06f804b02da01441058081089e432c005841d08fa055c05e90d11fa600ac1f680e7277a074a005d0cb07b6082c227852321a6434486683ed093243144d283b1088e11940058f6c83a71fb486690c103c9055e23e80e124be11ea096d41301bd039e1f690cb1682431206fc04b07b605b42378eb701be40a47b081530e3e196a06fc1f71d6e0144237820b1e26039c81484591f86052408580df11021d0423a40df88b23f0c0a480df010a020404490cb07720ec41db90d5218a43345df908b05c654e41ff92fd0932434a073cf1300b63adc02583db08de082c0a98157293210c420d90ca8097014423780e71e26074c814815302da082c04090cb025a030c8148eb71ec2012a23dcfc3095a434a0e9c0e71e26016c22c8fc30216074c9cc8eb683a7432c06f803b08de11647e1814900a2082c09687090e7611d2096c3b1076e431486692a72a41039e237820b010a113c9c98eb7219600ec30580e7205211647e190bf009a052408586eb0e82551c91390c5076e43443d390cc81cf432c9c98eb70416434c0d48fc3081254fa028d0c7025a074c7fe80e7205211bc22c8fc3021611ec3a0872d00a23adc3f38f132a82432a028c1d31ffa00ec23790c701ce40a422c8fc3021611ec3a081490c16014410592270756432a23dc45908ea3f0a073c1d3218e0144237820b02a611ec75b928f0076039c71390ca88f704b404080c283a743440e9812d218e02049e1847b08b640a223dcfc308de0bbc2278f9508f611f424290cd2a1226947b68af518d911ee2378fc302920bbc10590bf1f2a369c4aa41d388b211bc17791a7205104b686890c700a211bc105812d1d6e00ec0e9902908b23f0c0a490cb0c160eac913845b0e823ff408584758dd6) (q (ReplayFast.packedGroup 6 0x9b464981390a3a146c62d8c8d0a82325412791ac82734c445c78c97233a04e45f8426d8c3614545c793110d4e325c0fa9677101a204c3cb870f0f1246741758bf084d31dd4315959f22f6093e0038a2e819f324c64d869b0be61b6c427870d0a2e4acc62d86471919022e134808b14aa143425d408b94a209b406784e509c6009c350824f0d1612fc04585870d8620fc41c883710221c2c8bb92f31412000435096af14de2774309862924221e1412e856d13dd09b61368a52819f09b452886a1049e1a2c13486d709ba12fc52780cf0d8e1b0c177858f149a1ae41d782f4819f294c52788390e16033a136d19d04d32944929824e84af049452a424f89ba28ba0c4c39b031105d615283048017002c0ba423f8016095a11dc00b06dd003e005800e844f002c14a4203801610ba0bcc00b02f107e60058c3683ef002c1ea41e780162e220e9c00b129505c6005817083a3002c2da41c180165a5a0cac00b1fdd062e0058f2c8257002c6be40bf80160bca045c00b0cb101d6005891a80e7002c488407180162432037c00b12090166005953680af002c4814055801648aa029c00b11f901460058440808f002c47d4029801623e2013c00b11e5009600588ee8047002c0454013800e1c02005c05300b2002c20681f8801707040cd887f00de0744012816f00160164011802700a601cc0099443065659049b780bf011e07c443389b9122a0a8434288a4802707040fb800b00ae015403a802912de14740098339067a4b7413488e300023b841018020802700a428e896f00e201bc0e8800b00ae015403980750026140c28280510256238c95a80471f7624d413690ae80a314744b780250016016402b805511d6065471a90e88053002c4bb81c103ee015c02982f100520cf413b8001209a23547ef88d0805307040db887f004a07440b785f300a2062c0148321083e15aa0c5c1f710fe00940e8816f00ae015446c81d311ed014600981f703a2016402981e70a0a0f3c5e7840f0c2623fc0e0887f004a015c0298321284e062c422833b22ee0004354904d11a9004e029805100ae015489790ab1fca004c87841c1838207de005806f00e6089c15081f70425089e0e8802500ae093c11f851e83ef066c46041d3883e3eea0e8c87f037706ec8ce8044804b00940e680250a1e56fa012c00b10fe01640128023004e014c0e8800706a20c3c00f89b112750746029805903ee089c11d8f8910fe01c4037807300ea074413481d31352019a134c05310fe01440058059136e241c49d832122160956200910483a3014c02c823b1f12335c49881d11361074e0298059044e08ec7c481d3127e26c428d82f083a701c4012887f026608ec0e988ff277a110a0e9c43b00a601640fb822704763e2443f805503a6365c94f83210052301c14d890a8477089c11d82a900e2009443f813303ee21bc62b850508da02dc188423b83ee21fc038806f00e601d465a8b2c844f4674011887f00de21ac94c80bf03ee09ec038806f00e601d44d441f7801601bc011802700e6017c17b819b0a3623040fb832b04aa4a64b2089b9017e09a40f882a10d0907de17b851b00a601647c4805300a2016401481f70476089c17488e28053002c0128023004e00a449f891d12823f7c49e42f780a601647c481f9936224ba0e0c07100de014c02a807300ea26a40d541bb8a2a0bda0cac00b12be06ec49d41818a6214cc8b6400b801607340ca400b804a008c0c0800b064a26f2005c19500ae014c0e0833d04ee002c82688c283830e1c43f81c103160c8c450418b80aa015c0298a071166014487f82632135060643f81950316066c1d2803712fe147c0e0802700b212a4460818b070e07e40c088e283f3015c489832703f242821d2c00710fd06560ca887f001256fa0cac87f086656fa0c5c7750e0225bc1c3887f000e062c0ca88e311fe060643f8055064206041778970873318ac1b84387abfe26020cac70110fe0154460851503360652178c2f1137d09a64578269112d0e1630b8648864f22dc19988d885e323c448781bf13750bb68b488f522b10b8e4b9886484d3226c0df88a883a71adc0e9425590d646120f3c05900a6079cabd425385d24faca7a424f83ce26e41d6423b80a6014402c8055231e3f72113d127080244820fccc0711b207d445b41f780a6014402c8057214e100485441d388763d4a0e8c2531201070602b80532cb906ee1c189aa834f17c40e0418b8c5625bc029807305324b6a0c4c18926f20f1c90782270d7218ccafe818b2d3a057cad3808a831710ec336863308164c5c2eb92b9064d06269bc83c7241e089c2728d1a83033b5c503417580be24341b3415786424c1ca1341539af20e5a09ec60d2b7504e6152832d0476186c40b858f2cee07d40b682ed102604d43878269036904b6ad68a4482031cb473540f38a5e14b412a40c5896a12dc21d96bd25f102a623683ed1a1d023e808910b164606049cc904e810b1a54b1e404f824a29848ce804e80a321bc734808501523c040288f1500aa3bdc04782c11dde040c0c48b56811f015477b80851e0239a402b8f0b1e32063443682e91e39021673480511e2a015c0428eef058a0b047818f19049e0cf40008277209a224a042c0511e2a015c19c833d1e32000413b818f209a21a2028c05100ae01541cc8ef70292) (ReplayFast.packedGroup 6 0x445200ac1a9002a3ce4887401583520054880846d2229005625f9037041a00540d4844701c23f440a383b301da42ec07d81bd042e436c0b183270822441494f8485069a2e7402e900707b64f0a193d11905af08641a84217802a03ec70c821f042e084488c90712136075c16b83b5239503b681b80ed037a086c10a90da837b12fc19381a9088e4a7c0708fd1206e051c02694d90fda1d6c1d981bc842b08541a8c2c520e100560d4911508ca4a7c0d4911508da4404763801507be442a00ad11503521194887846d22020ecc193844701c23f4481b8147149205bc23e801500b90c9e88b84152229005600a91fc835306a488b830f082a14fa187c05f056b445412fcb730a0506a688b8e19075e445424d852d09d5069688b8e1909360eba070c0e1222d0536299911481c3067c193929f03520694803903701c23c6412f9105061e3e0c0a682b484bf057c193852104be0efc2768447034a401c81b820d222a38a42328f82864f0694803830f1f0640dc10695f8861f097ca4142b5986610048854177a1b6085c0bb907084bf127494f80e1093a079688a81d91491038681b8e1904be52cc0d281a91e76017c02d8f19221e03840aa911508da082422e910100820ad40f284af0fda0af41b3922720e20adc10b90da856b520c12fc1a500cd0836077910a83cb445423e910f03b2082494f81e484130edc88541e7804a581a0bbd0db0422087c84d8d452231053e15682ce8263156c26740bba0e2083484d408782ee05e2036c2fb102a0b3a02cc16909e500e61e7869906ee4ad48d18131007219e423b83c700b2274421b9413061e56bc05e84990411016695a81310d320ddc01c86791d9e11da01cc039010e01fc95a860d0d320ddca1585bf13a24c641cf4053958e277201cc3770c1a4ad434c942b2c3e504c098837d09fa462c1e783db03da00e415f82b500b2020c1e383c10b664c649558b0f081a55ec2078053062e18dc00080bb033e413458489dd0a160c845f48f83220244140368fd08177000403381e680b30ddc30686992856587c09880ba8073462c0f6813106fa183434c83772856468c95a83cf2c3e504c0a787dd267201641e085b326322c3c581840d2af6014c01c8001000e079e82689dc829f0ddc306961f2826462c0f6813106fa1a64a1591a3256a0f3c22381e701060e9c1e383c10b664c64587814f16061034abd80530e4600e4782800713ba00045f68f4704bd079e1bb860d2c3e462c0f681310d3250ac05dd1a3004602ec0f3830f8c1a587ca0983cf027a09fc5ed84368263183434c837728560c3c2e489d1026232dc8ee430f86ee462c306961f02624ad416482c5061e03ec07c82c505920d22187d413161e0d0217cc03505f10c1623083ed0a6614020dec4d5037a11f40b7406180c21352029d20d28ca014a17bc5871322283c95a8a3481e75894358404f809e294c07982f394a227a40df89fb0d0e1f949a18b0083c335ac0358d7881e729545288a1d03c203cc1e686190bea4cec42687c9100a100c32283810b0e163c2bb8a4c81e7294c027c12514a20784027944901e6458a027ca1d079a18640f0804f07c20bda027c6d9009e287417983051466132c5344305a576578c51d8a3110450bce0f08a1d0db2013c2238305143a1b6402795e3104645dc1794305879a18642fa8a691106221435089751326265c42d838509a2134c07687bf0f92201443c8403288e1f1c2d092ee85ef216c179c97514a90b8e198828705c5078620c8a1c809f013c52f40cf947a294434386df083a21148d4884b0fe21a1c161858705e6277493a89c10cae161c3438283019e49bc91181e10cce27bc9e8858b13d90bce14c865685e325f40bc42eb8b7a29ba174c5192b650ac621f82b106cd0a56213838484f7227c460426d930e4442128c4c51589093e297841483ab0f6c0ea8c0b08564af48d782512446199c1278c070572131413d86e9000e09b213dc47d14521984604426d93f2105c2dc87c30a49094628e92bc849f07546058c0d049e2f8c303842b1805093e605824f0a22300a127c51703aa1314606868723c22f8a0ead2b317f1055e42d9674825b33140968a2c8273186c3fc40cf863e08e41284013849e075409c8bf10cd2327c51780cf00263262067cb8f04d232745608601049e28bc09c8bf10cd2327c0ab80cf1661093e5c78ac1049e327c1348c9d0d3609b2127c24f1932185c1348c9d02722fc4560879d171d093e3ba824e84d30cac0eac13904d232745f895a103aa4452136c13917e20c7c9668845235210ac93a8b3084d309a4127c24f193d09a6acd81d5827209b413d959f15822e3c13d8c9b235a32543448269192632642ca9223192e0754a218c3483ab04e45f882a50da2075430a861d1662209c959847f191909ee2818269827209a4136c3fb193d09a61348775193109a60e69625003207620f4c31d016244640f48ec6849f0fec09cca2f233a04e464f934316622e3c1998c9b193a1a6c3c2885715821c2c3c8413999364c4c2f0921310a6488c27588991926323464b8139193a09ec343851d04da316c0a0838323c2325461a926f22aa199c9f3939e827309a464c824f027109ee44c870104db32743438c8d1932145c9738c5a849f4acc64692bd2446147464b8c5b0b1e187c1c1865d25cd04e664d8c991662))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8a063d35503364e12054c9dd160202a2062c33d0676017404f8b6301fa07147af8223067600d419e818f06ca0b4416688b1190609c433d8675239601ec8d685ad076a1f6405c405d80ba066c898405d818a027c19d8035067a43840e6805d20162124398872701663f5c210847d019244c40d08f1d0126031a064c223067a488c64140c78a3e0ffc066825906c9031619e80bb928602ce0cf9130813f027c7c5833d05be3dda04fcf67013e0cec19e80fd02b63d7c111819f06ca0b44641867b0cea1a041e4839300f612ca054c32d1405027e7c58f35067a031a048c33b0dd22e92002d1ad00090206870912d0d8244ca03ed55b0629017680581851f1501364fb8a771a3d012e6678ab106422bba024c847026600c4a4d814e80872b4418e8323183901060208321063a2baa020caab0646308a00ad413002900f626e80c4802b40541b185931dc6061c00a82c1033a077a01dc3c7177d00d601a803b1e3203948854035807a436c01a8011221e01042609117253e00ec78c80e11fa200547c18103067a00040cd8049200e43fc3a0809304c258e201ec01500220104b158035221e130488583b701c23f447c18103007a0bbc0bb813b21fd01060708fd1002a3e0c08181450252004488780e11fa20104242910508fa442c88b83b7002a3e0c0a2803d009a386439b92270086436c21a82110436087c838909b217644640eb8579135a012c098840504d60dc2021c0e11fa2013400a8f83007a0514008910f22160edc39b922700821214882847d006a4a7c19e8001043a083c05440418022443c0708fd1002a3e0c081804300821cc2021c0e11fa200546c98f8280831cec024403ba22e00d400881a1253d00d600a803b006a11f488b804102de093c4b0955b0a85010600a894f082a05ba01dc011221e03847e880151f06040c02091fd0082004488780e11fa200547c18103222a10b401d95ac80830044104910e806b445401a8abf149100d60f2801181c23f4400a8f83028a00442908035206e08342298011006a00544a7803b849e445a01ac14d0023445c020819b221640dc0778041006a017400a8011084a253c01d941308c23c6488080e11fa200547c18145009a43fc3be8d930e621cdc393873b2a8e094c10580ec8083017488580151f06401c020903701de38a2020d007006a017488580e11fa200547c18145009a059c0218961016603e41828041220206841d88f1921fe08fc04981071b26446484d873700fa3cba021d00701c23f4400a8f830206051409394c70e621c9c3a381a11e3243fc0498043065a05ca021c0e51cd500d601a825900ba442c00a8f8301c23f4402190070082068478c809f1cd5010e0cd803584b2017488580e11fa200547c18103028a40dc0778e29200e020478c8035084a025cad48d9307ba1cc40ca872702d2010c2cb9104810303847e880151f0640dc0778103028a00d400a941308490176223830e808303ac0728ec728263c6201dc05f04bd0046885903701de03847e8801500223e0a01ac0df024d0056885805d002a03847e880fb200e010406e80fd01ea03e40008f191d8e00ec048910f02960edc05d83ff0802441497e9101006a1cf43a0924d0e5a2204a1f82851cd500d602e80fb200e010406e801501fa000407a8f1901f23b1c01d8091221e0edc05d83ff01061004882839d006a03847e88081021601240648e6b141a0964076c2012135032600a804101f23b1c02e80fb200e037407e800101ea3c6401d8091221e0edc05d83ff0802441497e910107be020c1ce834b222e2f7439587290f52493416c80ed2a3a13040b740bb81c23f4408593a90e561cfcac08725043a083c88280a9a232473484d4091802a0104041911508ca02ea020c04100ba005488a85331ba9010600a81a9221e0edc0708fd1009a044c0a580411d8e500439d87270f6a1e7c07580fb200e024488a810b00ba385c0649541009204dc1ff9105222e120497e81a5022206f488040418226005488a910f076e03847e8814b01f6401c085805d009a385c05491010082504c78c809301ca0a3443087090e2a44143a087270f3e012409b80c9222e12040d28111037b446420f84c521fe16a42d382e50aa612420d2c01502c203847e883c111ca2e0c5df8231107a436a089d115221e03ec803801502c203847e8820b02263b1c0549101034a44644729105051a06a688b81a11e31069610f82d721b5044e105801501c23f44887814b01f6401c0858161222e068487f8f190226436c4b382e1223234dc47282548227005419e821500010446127841c81f703ec00a405d802a017407dc19b222d017688b801501da401c08991050956044425280e11fa2042c02e910101f6443c1d9814b08fa00540b08e1900be0af4024837920e21d043a282b70fa6436c26b93d90fb6037447282310681044600a81611c32111c088411381c2401c07d838110c6044c22382b482270174880834d01c23f4408580fb221e0ecc23e804923fa1cf43a087670f6e0b642418417221503ee79c81a480bb005402e84690786445405dc1610a6613d202ec05d1d8e443c8859115076e11b40708fd1002a563c803810b0076443c0a5847d009a386488580eb280600cc018802b0226002c35c80490e82489c1058177040a0b1405d40ed8a5e445202ec0150152) (ReplayFast.packedGroup 6 0xc057853f001102be8b68099815e026400181310729035627084df004d02be00181312ada2ef404cc09900062304057852103b2080c00b40afabfe0264001813105320a7c05781b1035e52cc23685050c120352057c0032bb50266001956d2a12076404c86d30a0614142368f1e8133000ca8481d92ada04c414c809903461e94052d5ff16910266001950903b204c414c81370e0257fc04c8337027639d204cc0032a12076409b816f0532335c2228c93026203d4013829f013257fc2368701021e55b40b6828301220c6c19280a51366020432680af07ee08d4093413b800654240ec956d0366056401382f128f6141209bc0032a122dbc098c24f0011049e66b8a2b13661c5c5bd927d109a21143b991a90c060c245544055853a0a7c17e80550c9d044e02f8479087e2684239800302ce044c1fa955b12c20ce40a18db482274e6453183628223076429f4085810a294c0888256810b044452a86d514a227343438085147a10ec35b8113108a46a4093843b03c60e5c4fd82a31ad65112093c31f03c627ea089d2cd063e054a042c085149e2944343811114aa27342fb851701e628745248127289a044a088c085149e273452886171d56294c08886870c2e1a842fb86f328da216c464880514964ad49a1858712922772088ca530de227344fd8af900d502160428a5502222942042c51701090446042810d133a0dac4e681110636597c529831f05e227ea088c085021a0f3c9628a4b139a17f44ce835b0c1257fc5298b1b2aae161c312880f13b902160868111010a294a094d55714a104465288a1d0252295431189cd03c218043678609021a1a840888a3d255a555c42d885906360c7c4fd86d7268652044ee89e90b3a233c52686290faa292c2ac844d0b0e0f2c2c0837125fa1f42088ca55022227ec3ce89e882234d0c38c89dd13d229346b0858b022104a6086862b0252214c5244129aac628f45288a1d0c121484262926f0e02488c3398a4d105605041c18a4b22aa4ad45e585b31f21043627e84f7149204345298a55139a2944343935b10961fc409486090c5604c4ab18a3c8263466c1614129939a13f452984f714922944343935b10961fc442688050c02043452a8a4f022628f409382731439049eaf181112da5044e161852b0223161c95a8a4a821b27a44e68111021a277490888570e164d6c3438a50821b04349a189fa822313f4529410d89fa294c4f48109063e2732084c32f054a1ab42e14107942a013c539410380a212e2053c2471821017602e80a681fb000c56440fb8082274a04cc699013103d627082aa81db093c28140eb849e141206fc3d12875034e36b82b0819b145415c40c58cf60f2203dc08300f502a60c4945e81230d04001834280f318241f94003867a01e4054805f0676031c01a800300ba168c2e29185059e06842e885d9012101e60e280a9018a0cec01a8003039a0a0c03c95ff26de510c2f780cd16da0c743498a9315362a643508294819b2ddc18e8a9e818b0cec19e948126864c4c1548953059e2e940fc949a80f301e4054c00313d1029e4f189f5063e270204cc37503a25952048c33b235a08a48e58281012101e619d80350006017602e832115390176545832316e9012e52d901680932c24190850a8007034c02e833b067a000c9119625235e520c066943880070cec01a805d02c2034c02382990526026406281cd01520cf40db800301be07cc03c80490082309402580b901d647ec0df851910ba1c347ef8b0d0a4d012670d80d305320a4c06280fd00ba058419d833d0da646b41a7936f0212472c024846d08ba175ca1c838b014d03ae0cf803500be010402580b923f606fc42d88112bf6301c07580ed06ba0122076c0e50a3d03ae9cc8a291645039621d84df0726365a03cc0d3067a0cec02e80a901fa058404c80c50532011c00180df04de00d41498283036a52cca4184df01ca010402580b90c2e4b3c42088e500f20e444d884c681cb0174a5994830876043470d80d30532031407e816106760cf436991ad069e4dbc084846d0bae029a06fc09f033e02ee87a82df2159000e01a8e1f2016061c8978ecd000609c405d40d3813202a402e805f06760cf41b280d303a602445d28035013e02e4a4196252d46012c0df8b09267a301a069c33b0152073402e833d06ca02640628953053a037c2d1936f288604242e885d7013e2c8c1ab80d3145206fc61840df867a02a40e6805d067608c40448365013200d404f80b92906589402581bf16120ccc04094b7225d026607e833b233a4d0c04c80dd8552399a062c19b032e0cf4699913081530cec19e80c5006a02a406e8197013e386c98980c881bb02a419d8035018a230406440cda366027a064c04d13f502a619e833b039a017406280fd02c203248ce95ff235a1b4c01a805f069e4dbca21919908da11742e885d70bb24e6409780a7013e06741408091015208a411890731d9a44745519132814f088c7af91cb117a0b3ca1c80a703ba34ec005838f031503268d681970336027c8e582cf1ad644c204cc05d02c2009c14c80fd039a0cec19e88c1290225f40bc807d032e36f4a3d850501310316911805d06760cf4b129483013e30bc8d982ce813f0a5c4a1405d813e0cec19e803500ba031414b8197019206147fb82df2001032619e805d0676)) (q (ReplayFast.packedGroup 6 0x2ec31f832b2c824dbc2e88017038e138c06295d12b12011c0368efd1ce24d2c2ca8caf194901b6a84813329660ab40d6806d18d5031631f834927ae031449595091df103160e195b1026d02ee002830a816700748ce8265002d023e010801680fb0734034c01d000a336a00ed5ff003a001456d401d816a02c4034832b003901a60028cf2803b0f6c213808f2b623b62002c125233a00145b6807d15210016a2480c509f20a3c05d80052622007405a85512bfe16dc034842722c901a600292bd01c202d45a2832d065601a200ec08d0b0e16542c5801d19cd001607080c50d2a02d4a2484f9017615441ed808d000e146caff841d0166038c0609223000a03942ca934681cb02340728ad501620c7476240e587b600640f4825122d5038e2a883db168a2a042ca81e8816717ec046832d00d21654071406987b62b5428b80690165038e213861b04b609443fc40e1816a512406284f9017617ec8ce808d03aa300c58480e10a3657fc5fc8c09098a1654213813881c302d406286950176467455380b103aa2c24a2484f918060f6c0469311180e162c0fa959d101a1ef48d08be30c6e0cac76b8bd9000a3aca062c0bb016a51241ed919d011a1404134824f02464c4495e8b091006301a05dd19d024a0cac11e964102c6301200ec045003902e60918012816b467405a944317a502d605a9443024a0cac01a831d156902d66218eab0cc902ce18e90f881430fac605408da33a302c56b8a5100fb0c74195803480f727ac52440519412013c527404980922b82018cb1d187d008601080310121012666b8a93037e2aa2018c0bb05de008401a9625007e000c0e281c900a2017c17d814f00fa02340188e4f02ee09dc08c936f00ba343405c81bf009252148ed86b9072601ec0508102809307cc0ff81d7180e1a148c0882115a100c601a8049158e080410393cd00620774072813305a90236010803f1182003c17891d3033619cc1c685eb251212d2024d62500922c248d695ff063a2bec5418a851512267c448407d80a20bec05d8021006a589400181c900fa548c9cc802d2886023413b8ac7009102360a8820080a302ec010803500060004b12847d007e07140e48053016623a4124805103360314a919399011a03848398fb71e063fcc05a826101c604043a540e1a3960b14aba85ad1afd031612692a91d120b142108e7e80a300041268053206239a49548ecd04c2075c4ee8051290902ee010803500060004b12803f039225e40d088c120622c2c059824d1d9a3a5c18180c9140502ce06489d6812714140868502804302cc0d0819b039a024c19c803f000600840e9832b0002031412c80bb01c2043428240e1a25e40548788fe51e4e042c0718b38818b000c029800113ba081c0728503225e0984793402181660684049802103920714001808900a62efc32b40bb8006140c6da4021811202cc0d0819b0a3207340498a492c4a0ce401f8003038a072419580bb00a62efc52780530442111c000962508fa013c0108ee11c4641d4062811903fa0aec2b080af26fe459420f89e4818b27741438261138a043479340bb9492000c0db850301763e6455b40bb99de289453a9479146d02ce0018339007e000423e8fe72262016c87a4093807e07340038fe7000600040e68007067243d423e913100b70b840a4844a807f016c0ce8003007e09dc0598197033e07240a689dd00be230458480930122589405d9299133e030c18e8a3f058a1d6205dc0490069024e0cb819d000600fc13b819f01660534460805b06720cacb12850b111e00045f68f29202e02ec4518fdf1609016e0ce8003007e09dc0598197033e07140e4814d13ba050c0159483017a2c9201fc19d033e000c0e280e10672017c01f94830286031401882d304424f348d981f103a60464aef85ad0abe0f0c1d0403f81c2065c0cf8339016606740e680030002016c0bc8f29202e43d483f826101c6024c735821b007e0a44395863f003e45a45ac867722e220c48ac4179833a067c0018221279a46cc02881d282ef1774b4a40e1833e03840bb80e10166065c0cf8003039205e41008225012105e69e68ae9055e37ca0bbd3111dad0386070809080a3072c2f4805082a32ba498c8f6480a3046431a81510d720e4c050807b00a212ca070c19d0006067c0cb81c901c205dc0e580352632012a0bbd48515d22c2a070c091033a065c0cf8003257a487408c936f01c203246864173a0123b240c390fa82c70c7401a415b898a46920acc0551572474a02ac0550121054e52c8a4880ab0a7c0a982a90382058c1eb85d90bc20ca442180550782043c0a5876282a70aa416882d507ae0bf40fc8c7c829f0bf417d8022829b3b4c784825d1e21052e2f582450486062a0a2c59508c5032637880c900060ce48d6800126de57fca21919d08924e645a98685050e472c13c89dc81930ce401a80030de203244609343262606644ee81db158d014e13b8052828350b4974413b80060002050c241014209d413e4137a0ea42440c78034824f0ce401a40af9322522c67740998c120f0c1e38fbe80f318241fb40458006026403c8337059645b4022800881571b541cc4079815e026400180ab02ca009c1e183c70bbe049c03c95d0824f02bc0018099015605940138c771e6e139c004911120a6063476f40af8132) (q (ReplayFast.packedGroup 6 0x14c02781a30091013eab68003036603dc22a8cd7198a292419280f5135e2c6400f812f275e12d40278e8c80a7011452440498006014c19b831b14921074022813f0596335c4d7801f19ae070c5248045271621344028283135e07ec024860100de01d42c383592bea31e203ad2cf19ad01be662843b19ae02a41c8806f1a02301c5d9832f0101014ea33841c805b58943808d3d1de90076010801180360134008802d05e9006e00d818109d64f841df8011005a0f0c089845701be111c1d381671d3a34ac1ed81c9007e000c0298001003a0f3c03a8007068101d603a8e5b1272035c319808c803b147c7d1890922c645248ac88a70f0603c400e40538122001c8bd90310381006e0c093e1078613ac01680c680230734010801100a6033419c93e10786059c695827f003613ac0088087017a4f8402f80030ec200d420e84bf036e033c1b980e1020e049618e8136820f06340ab814d18fe0492070c3210a4e1fd4385931d1832307c7ef8c1a819f2f4c19081da819b00449f083c309d600b41ed8053018f0414089401180324f8400183390ec2031c07d8010810f08cc1e381d280fb021c548407b89ba4822036c0070099016600b804d809a28f2027ceb106fe046c0bd404d80b2275402789fb009a27ec02c804f14f2559c4f94059809e27ec58b8a54809f01645278a51030e17cc02c80af1492488c03683db0a2e1a1c35284c5009e1b7442587f10d86163c51189db05ed01b628b847d01c201f40578a4900f61314303838922bd0166036862b030e11f44fd926f0e02214c0668105019e0c6c04882ef05fa294434f847d0da21a1c26286c700b244bc728916710723f9417f8597105e121c8ab406d8c56061c23e89fb10a6033c18f806d13a9022e0459208809f041c042804e80db2a44091806c820f494c009404f825a013c0838bd3063e2712096c517020e047e343942312da0782083c63f020e145c0ef40f3807649ba076c1dd002502be21580ae8193011c1a340af8a42370428a86ff0076005c3809223231a03cc0e681eb1fd627740578a6b03ea28944d887eb215902be290801713e100ee15386b700761072043c0b10271020e1a28199158d00ee9ab83250075016633986672906016427587a11c0501669f2812d22cd00ee33a86b70ce64b6418883130122021c06383450bb217ac01d822f00b2024c52c4059aada00d40048c57164e0a8407680eb08da51f201dd28900b100b6016808302c2073c279402d839a00ec001802d02c2032400c851709e64bec275846b1d3a256425f8091023e0bbc1628185148633bc5128a6b0ac61a1c0578620819300b401d8053012102f64be80958296474a029c0c914a900ee0168339008207540d0819b0006014c01d80011e4e44bc8b7901521e241a410f88a2808307548b6402d83f202440b081f903fa00fc4ac800302e60bec0a7801b0ec237542758f932b9e04bcaad8315017a00b404a81f72062147c00c804083fb05840fc800302e614cc04881fd029d0106020801083fb139cab98ab282e74e640fc81fd0a4213ac2328173033200520b9c46508d207e40fe852101220b140a780bb0ec2561483484f122da066c460817300823c5c801906d2226086445141fd82de072c00b853126a907e60e681d514c60b0401f80031b6907ce003916c83e32b7c7ec415589ee14840e581cd01dd01867f2916703e211f4010853920ae335c0aa95ad00c245820f8c03f14b107a60bc946f02090016002830c83cb001468f41e1800a3432026c00500990176002805c820f00140834043800a010a020c0050081077e00289f683bb00141b041db800a28020ebc0050d790756002848a83a3001428541cb800a099a053c005014d070e002871681f7001407d41c1800a3422076c00501d903ae00280ea837b001447041a9800a4a5a0d2c005173d067e0028bea833b0014632418f800a2bb20c6c005184d062e0028d02831300145ff4187800a294a0c2c00514e505e6002850282c7001467a415b800a30320acc00516d1055e0028c2a82a30014577414d800a308a0a4c00519e1050600284fe827300145bf4137800a2b62099c005155d04960028c1c823300145fb410b800a141a082c0050a0903be00285050a0e13740ec403b82ce00ea030c0ef076e0182081c32502b101f6502804f14490016002807c8203147c1ca40e181c233ba071c4130999023635d800a8063053c048401d869a37f2002c01d0de2001200ed19d003a0234a218030811b590400e85cd011a04042fe944909f2004c1af80e28203181455340e3811a1a2400e86a12bfe0cac11b80e30121039673d811081c71654177814081c3013c50940b981723022062d53b0db903061e3853c80d34d0c034805c817705a474e40b580be0412049c07d012502ce1b681e680fb467400e832b2332516c03e80b3006202d4046801d037e57fc5d440b5811a0074034832b28b606fc2fa84270c2e2a4418e80b105c62bdc0608ebe816701f400e8bd5011901f660195ff06564664a2d807d011a0074378823717a6109c0ab85f5003a185c378808d100a52342c385950b1e173460383e126f20f34115407d8656516c00e95ff0de202345fc823702b62f4a036c085139101a6046801d233a3c3a00ec00514aa001405a83db233a023400e807d016601a4a2484f903b2) (ReplayFast.packedGroup 6 0x92054c7610049028e31f8572813318fc6b4409396220092047c7f70049023653780248117588401240879e960092040d2b1004901fe31f85be80df16c4012406b8b5e0092034c62f0049015e315802480ab1824012404f8caa0092015c6570049004608189dd0552017c192931311825204178897d0bb217842f580a30b3a004448b8021008a06ec027827b0056014ea2c810b2b7a285c79b968a809f27740088021008a06ec26e81ea808b230498980a3064a25f41789481042601149578c57009e0412008c03b13ba072c29088c12626028c19282f100be014c0cd80112a46015402b817906d602da02bc26d087a563a02ac521020a45b2029c03b03961484460931301460c944be82f12902084c69e8045255e03dc77a804f01d6315a027c5eb0bb20c9446d805528fa05e42368288807700ec9c19312808b0c940224039837605f2019c08f009d00a601083250052084a012c033029200e42ff85f9004900e601c8cef029233cc11b80532686595c5a24039806601ac66a8069197233bc5d481490d0e015c01c884b0fe201bc60482c30b0e2e2c42291a90f8a213440884c50d4e2b5411c81750a2e0b8416f8c6f091e13341c0857719cd015e0198057181201be01d817080d702bc290806900d500ce019801280d7072c527406980d200cc0098ba9029201ac67986ad15aa180438c9343149e1e045a2832319de0ccc7c0406b8eba01a6604806900af015c0a44069807221148d48a4f1812052419082372566164201cc0330026052493e8be7004b337c0128c3c806700cc5d4402b80e60db40154033806600e4677844719721d7405c4033807233bc0a480330a2e1a3c22386cd175231bc03480b919ce00ec318964910964d3a034c4c10fbe038c1c182db05ce1bea01cc0530071015e1908a4e80a705249a98a4e807333cc0a49375108a45dc01c8ba924222d1201cccf326862ea402981488067293c66a8033064a05249a98034806702bc11b402b8c1a1c4438d40258056009407d84f700724ad42c38cd5029233bc343938b10961fc41618cb8804b462c0f68033179610fc0124033a31607b40978025804a4b12015c6d700724ad430680690b5a00ac2ba83550ae2078c02b8370805700e495a83770d320c9403580330056034c09793af032a286c27b80ba80d7462c1bb81ed064a0aa40a5806b025501a6154918b03da4ad411683770b7e20741e093af03ce052c0958097063100e68c592b5045a0ddc306869900d20aa40f68719007216fc40e85731ab64ebc0a5812b059201ae0f38097062d01a6034918b256a08b41bb86990b7e356c164806a80d301a48c5843b0d720eec035c0fb006901a696385e7258a024c07d8035000e396a02ac0b32935011601395a901b900a6048806b045e01a41788055008a00a4013891f00de11a417c828880df36441fa8a0880d70154001808702222922034c055008a0fc48974055808a0244014800300aa01fc07b810d012603bc20a8ef480ab009c3cd4045804e56a44fd803501f6079402a8617085201ac0eb4029804e000c014808b008a05e489795a900ab00d44fd80fb03ca0c0c180882900d101160018029011605e44ee8029225e0fc4897800329020bc43b7802f2156098c79380f715ce036a014c091009a00a400180cb009a024401380452b521e6a022c00301c900a6001817903b254ac0b48415021625f4a4081431dea06bc68b9363113d009e02a80a9004e05048b68045011a015400180a9005a009c0a080cb2ba2331423e8a5922c2415c72a849d09363c1c7f283af028e039c7cf4027808a0234054802d0532277402a80bd018e00a409f802706d20bc44fd806f11a500a60638609015200b404c83f927fa020401483108103015405480bd00060a6406382e90c1233140168b5f27c60fd41fc83a907a60d4c0d5817b021e0202063c0a9008a024a05ec0a9005a011404680550006024c06540a9808a000c0458103009902660018492811b03ccab1804c810f000c52c4081853e000c0ca814f0132296202ac055010200b202ac055008a021c06a804c810f020400180450126054a040c0030476044203ac0bb00db0244016834680cb107c1f285c71059013e010804c8093195c1d0402d80da0194027802d0532011402489dd00df0cc4312842900d6077a036c065005a01144fd4065820600b2027c02d008a013a016c02d00ca001c027406580ca00b40038a4e80cb00b4003831b0c2e061c2f9812880a70424604404f94aa0126192962500da00b6001804928ce1c0495e950b0f4a00b469e80f70ee101260018049035e55b40d9916d01260c941ca810f051501260248003009e45b4049956d29060e52027c04f0006014c0af8b6e80a7000c0d8804900a6050ca41802b022e000c0d8804900de29749bf92af00c901be7588c6a80cb0dfc026405381ee013c02480030532009c3b8862d08462dba027c41d0093000c027804900a604fc0d74053809e33140278a49008a013c19b8cd700a60c944d781c30876000c02481b105060c6c524941300ca291c5a389b30d82011c06c8de32d5a2e4a029c003009e0cdc18d801f198a335c06a84df09c2062c68280c90d0e1a845a78add0c4a18045da9302809f45b4001804f012606c4a09837f03aa2dba027d56d0006013ca8483950125013e0018b6f0093)))) (q (q (ReplayFast.packedGroup 6 0x6ec012802700420f6440f809103d603bc0d782fb09c601541f6808d0946125c16380e08033002c0138003015e034c00c402d80060dfa014c00b004e033a00bc00b0012000c5de400580ce000e0028003002e07340ec40239bf21b8a00bc0050006093c29994cf035d000e002800b0006075400b82c1058a008c19e88c105f602f401f81c90042032c000803505da40c495480a103c201740df8aa48047000c46080410099005e011801700062c2a011c005000607540368161002e007c460800b006600840e4803f017a009c18d91310372131401180a7005e1dfc0528028804700140b0800300be002c0348e5b005a008c35d837b08ba02d2016c00b011e041200fc8c1001600840e4803f017a009c65d81b522620bb444780cb01b202241d1802301263d3200bc00300da00560e4803f206100460ed807d0162039c0a84003800a002c06f800b002e01540018005004200e400580a50a3d000e07c80210006002c002810500aa00e400a851e800b00b40028011000600848b6803b003e147a01dc0f90029007e00180f90016015c04680c2802b002c04080c280230734002c005037607ac00281bb0a4202bc0e584dd29660042002c0052906002c0048010800b002c0048015035a04d4002812f00c23cac00f400580160024002402d8b260734016916d0016022c01d80210a3d00ee00580550073002c02b8003009d00b62c98021002e0054a4181b4802f00e4005c00b0376005a012c5210049005e0058521002e009605781ca802f002c057802d0016071c00b80250ec607340d7402d802e002ca599483015e13740aa8534804b002c29081cb02aa5b1401e40178016073400580250a42005c0e3802d03b201ec25f84e3015e00c401d8043072a24dcaed4043866e0264596403b868a00041a3831b15a6039417780f11f821a1c35094628063017c02380c9029e034446281b11ef605dc228402d801614ec0c08534803f3f6423383d8802300540d6400b803e001c005833900222de401d804d22f6174495e813b15a6519ca8593110006017c01f8049014659e4176809f034a2e1414d8b9a803f00d4008803b003e04940ad401f802200ec1254011801606dc0088007033600d4421804d0042007c05081e100ba01d40df885d03121c34986401f86420c8c08f8aac8023002c0088003007e0724000903122623f9c80b804b11be00d419c90f4803304140f84011803200440054019801606640cb804d003e0064001802122c6107c01683c11891007e00e800a8033002c0cc8197003e00644d884b5005b0bb403f401f80160724018401980160ce40058199032e000c000804901761232005c00b008a001c016851b0a2e00d4041810502f200b402c801900a2186402e86a7003e002c02f800701220d1403282ef05060b148c580430d120512016c01f0016001c01a8091068a02840f0805d00ea0bbc14186170d42069c7ef81bf10b621640218133100a1fc42fb9561163e1ebc5e98587256a046200fc0450099002e022800b009a01045de400b809a2dbc00f8085013a020ca84817907ba0414a7d806d1cb60bec17e800b005a589400c402d810600b4a5383e91e1a137c7c28938803f021404e805f01064af406c80952a12396c0bc83dd27f6041423094fb00e2002c04b84df003e1ae406b898b05a9025ea098100810b020c9fd83dd012a5424042802d965a007c016409596de0132042c09701d1020e8b6808314b202fa041c083000e02144a7810f0f2a05943b18fa1012a3c8a05fc08501060134ab68212810b07cc62b40838b260f6400395da80ff1034014407580ba47ec0f04073863a0c8409b406594b2019c5968fc703d101361478c46808301045b7402d80262cb401680750099014e15f93f480a3004c0de8323063a067a026ca87005500be6008ba1065a2cf2014cbe1033a2e142648c66804b004c007c011001e0112008c00326860aa44609313064a090c2ce80830021003e0e6832501e6073401480250a4200eca4082f112fa00bc00981cb00be2304989800f0bb20134028889f112a014c0f7806500e5014602f8521039613740aa923b152d01360e6958703d500a6290803b064a004c05f81ca804b06ec009c9e9004a27ec00980e2804b0ff40098a55005200940264013830e0bcc009804d005300ec52a4013802600ec014401393f6004c19f8a54802727ec0c38273002609cc042805080df009c1a3406b9d6225a40154065818201fa009c06500d60164009812300760b742b78ba70d6a18c4b24884b0dca0132035c05907c6004a032c03b01da01640098123170e0164009868b1b8256b48c38cc480b3058c01d81a90a2e488c6058ce918e2589465d805900ca276c2c385890026338495a8690804701bc035802281cb03ac07240f58a3e06d2079c027068903c61f38ad3159e15141438123152103ae56981d1050e2a44073c1bf026503960a8828702b1014e31f8052804b558c012403980720092071c103004903865cc8024815702ac012407980f2009206fc13100490376727802480a318fc02840db85d6009206bc63f027903561138024806f00dc0124027804e0092052c0a50049034e0b580248013002401240cf95720092066c15d0049032e07e8024818f10dc01240bd8e02009205dc63f106102e66098024816f15fc01240b38952) (ReplayFast.packedGroup 4 0x1cc5db84c517f10006001966d039a002c010801b02de066c05e81b7000201740f080a1037e1ab400383230d0e33f498a4007800e06242628eda8003000c0cd800b017a0734b368001066a001c0828ee2800f076c00880b1031d00060db800302da066c00580bd039a213c3a881910242064c42291a9024e06640cb8027000203740068007279a04140568ded225e2004793400797a6000c0b68007133e34849a48af0800f000c0b6885f060e2a42002c023004a002c127800503b2138c0018f7b0366045424b81e32bd2009c03780ff029d0016011800b004a03bc02a81c703b2138c06a805f0006542425f809d001e05ec08d806b1e1a31ac027802b01b602dc2ee85870aba047403b82d30d3e0c6c1778005133e223c05386870c020312002c00300460764a84809d001600940e384e3001e05ec08d806b1e1a093c0bf4003802e00140148003067200749898015039a001c026813b0d962bcc80781c5007e007c262805b0305005600b8005002a07340034017802e0064011c1bb0a75006600b800b022202bc0169413000a037c06381ad064a0094031807b1362008a002c00300722c94002802f001606840138037004200fc00c803280730014010803f0016009c017802928264e64a918055013602ac019c00b010203d2017c0030016)) (q (ReplayFast.packedGroup 2 0x9c001800b017245b4082817908c237dc03c401580020014036400d800200445b7800c802300140058008801b0004002804c800f002c07980018006065c0058027033606640008055000e0ce409d80dd0006002c9fd80cd0919001e00181990016066c0008087039a00840b780bd036e00d40f080a100a2) (q (ReplayFast.packedGroup 1 0x2f2001c00d0002004400280070016009c02f800327f6396c00b801505fa0acc01580a922da0f14ac5803108c202cc0294017801a000400880050016) (ReplayFast.packedGroup 0 0x9800f0016000400180af0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32137 : (runProg 6 (evenMask 217) (s32137,get4 s32137 0) p32137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h104 h109 h124 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R (R Z7352 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z964 u91 91),(R Z4824 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,Z5558,Z1984,Z1984⟩,⟨(R u53 Z2762 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4023 u78 78),(R (R Z7566 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1181 u95 95),(R (R (R Z5065 u45 45) u86 86) u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2193,Z5746,Z2193,Z2193⟩,⟨(R u121 Z2944 121),Z6748,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,Z4396,(R (R Z7747 u64 64) u128 128),Z387⟩,⟨Z1449,(R (R Z5219 u91 91) u124 124),Z1449,Z1449⟩,⟨(R (R Z2396 u78 78) u109 109),Z5846,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z655,(R (R Z4644 u45 45) u109 109),Z655,Z655⟩,⟨Z1765,(R Z5453 u91 91),Z1765,Z1765⟩,⟨Z2662,(R Z6218 u46 46),Z2662,Z2662⟩,⟨Z3545,Z7135,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7417 u104 104),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4853 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2039,Z5579,Z2039,Z2039⟩,⟨(R u53 Z2819 53),(R Z6614 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4160 u45 45) u86 86) u109 109),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u65 Z214 65)⟩,⟨(R Z1231 u86 86),(R Z5103 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2224,Z5770,Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R Z6789 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z440,Z4490,(R (R (R Z7781 u64 64) u95 95) u128 128),Z440⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨Z3375,(R (R Z7021 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z740 79),(R Z4683 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1815,(R Z5480 u91 91),Z1815,Z1815⟩,⟨Z2684,(R (R Z6290 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3613,(R Z7170 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,Z7463,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4870 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2123 121),(R (R Z5685 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2875,(R Z6673 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4223 u45 45) u109 109),Z7662,(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1326 90),(R (R (R Z5149 u45 45) u86 86) u109 109),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2243,Z5797,Z2243,Z2243⟩,⟨Z3072,(R Z6844 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z532 79),Z4552,(R Z7808 u46 46),(R u79 Z532 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5286 u45 45) u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6026 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7066,Z3427,Z3427⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1854 68),(R Z5499 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u124 124),(R Z6337 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3677,(R (R Z7226 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3895 u78 78),(R (R Z7500 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1137,(R Z4888 u78 78),Z1137,Z1137⟩,⟨Z2173,Z5719,Z2173,Z2173⟩,⟨(R u57 Z2921 57),Z6716,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u4 Z339 4)⟩,⟨Z1347,(R Z5177 u86 86),Z1347,Z1347⟩,⟨Z2272,(R (R (R Z5825 u45 45) u109 109) u124 124),Z2272,Z2272⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6879 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4609 u124 124),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u68 Z583 68)⟩,⟨Z1734,Z5305,Z1734,Z1734⟩,⟨Z2608,Z6126,Z2608,Z2608⟩,⟨Z3491,(R (R Z7094 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z864,(R Z4783 u78 78),Z864,Z864⟩,⟨(R Z1945 u46 46),Z5533,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2745 117),Z6410,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3719,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3782,(R (R Z7366 u46 46) u95 95),(R u1 Z10 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2021,(R (R Z5562 u45 45) u109 109),Z2021,Z2021⟩,⟨(R u117 Z2782 117),(R Z6548 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4038 u78 78) u124 124),Z7576,(R u68 Z173 68)⟩,⟨Z1189,(R Z5072 u86 86),Z1189,Z1189⟩,⟨(R Z2210 u47 47),(R Z5751 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4410 u124 124),(R Z7757 u104 104),(R u1 Z396 1)⟩,⟨Z1471,(R (R Z5227 u45 45) u109 109),Z1471,Z1471⟩,⟨(R Z2400 u78 78),(R Z5854 u124 124),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3323,(R Z6968 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z663,(R (R Z4648 u45 45) u109 109),Z663,Z663⟩,⟨Z1789,(R Z5462 u91 91),Z1789,Z1789⟩,⟨Z2667,(R (R Z6232 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3579,(R Z7143 u95 95),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7433 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z4857 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2047,(R Z5585 u124 124),Z2047,Z2047⟩,⟨(R u117 Z2833 117),Z6634,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z228,(R (R Z4180 u86 86) u124 124),(R (R (R Z7622 u64 64) u104 104) u128 128),Z228⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5108 u86 86),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2230,(R Z5776 u124 124),Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R (R Z6805 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4520,(R (R Z7787 u46 46) u95 95),(R Z464 u26 26)⟩,⟨(R u90 Z1533 90),(R Z5265 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5962,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3384,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1822 4),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2692,Z6302,Z2692,Z2692⟩,⟨Z3635,(R Z7179 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R Z7474 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1087,Z1087⟩,⟨Z2138,Z5693,Z2138,Z2138⟩,⟨(R Z2883 u64 64),(R (R Z6685 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4234,(R (R Z7674 u46 46) u104 104),(R Z303 u15 15)⟩,⟨(R u90 Z1331 90),(R Z5159 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2252,(R Z5811 u124 124),Z2252,Z2252⟩,⟨Z3076,(R (R Z6852 u46 46) u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z554 4),Z4565,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5290 u45 45) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6044,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3443,(R Z7073 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4758 u78 78) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1865 u104 104),(R Z5505 u91 91),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2725 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,(R Z7244 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3984 u78 78),(R Z7519 u47 47),(R u4 Z156 4)⟩,⟨Z1155,(R Z4893 u78 78),Z1155,Z1155⟩,⟨Z2177,(R (R Z5725 u45 45) u109 109),Z2177,Z2177⟩,⟨(R u121 Z2931 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4354 u91 91),(R (R Z7717 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1358,(R Z5183 u86 86),Z1358,Z1358⟩,⟨Z2281,(R (R (R Z5829 u45 45) u109 109) u124 124),Z2281,Z2281⟩,⟨(R Z3206 u128 128),Z6886,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4622 u45 45) u109 109),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1739,Z5312,Z1739,Z1739⟩,⟨Z2623,Z6150,Z2623,Z2623⟩,⟨Z3501,(R Z7114 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1959,(R Z5539 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3726,(R (R Z7292 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R (R (R Z7387 u64 64) u104 104) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z4845 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2027 u104 104),Z5566,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2805 u86 86),Z6562,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4122 u86 86),(R Z7584 u46 46),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2215 u47 47),Z5760,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2954 57),(R Z6773 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4418,(R (R Z7763 u46 46) u47 47),(R u65 Z421 65)⟩,⟨(R Z1495 u95 95),(R Z5232 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨Z3341,(R Z6979 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z675 u46 46),(R Z4663 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1796,(R Z5466 u91 91),Z1796,Z1796⟩,⟨Z2672,Z6266,Z2672,Z2672⟩,⟨Z3585,Z7156,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7444 u95 95),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4861 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2055,(R Z5660 u124 124),Z2055,Z2055⟩,⟨(R u117 Z2843 117),(R Z6654 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z248,(R Z4194 u91 91),(R Z7639 u46 46),Z248⟩,⟨(R u121 Z1280 121),(R Z5114 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z5785,Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R Z6814 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u90 Z482 90),Z4528,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u90 Z482 90)⟩,⟨Z1568,(R (R Z5269 u45 45) u109 109),Z1568,Z1568⟩,⟨Z2487,Z5986,Z2487,Z2487⟩,⟨Z3412,(R Z7047 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4702,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1831 4),(R Z5488 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,Z6312,Z2699,Z2699⟩,⟨Z3642,(R Z7193 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R (R Z4880 u45 45) u78 78) u109 109) u124 124),Z1098,Z1098⟩,⟨(R Z2159 u46 46),Z5698,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2907 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4244 u124 124),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u90 Z1337 90),(R (R (R Z5166 u45 45) u86 86) u109 109),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2259,(R (R Z5817 u45 45) u109 109),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4579 u124 124),(R Z7823 u46 46),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),Z5296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6078 u104 104),Z2560,Z2560⟩,⟨Z3456,(R Z7078 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z811,(R (R Z4762 u78 78) u86 86),Z811,Z811⟩,⟨(R u117 Z1903 117),Z5522,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6370,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,(R (R Z7256 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3996 u78 78),(R (R Z7530 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1162,(R (R Z4898 u78 78) u124 124),Z1162,Z1162⟩,⟨Z2183,(R (R (R Z5729 u45 45) u109 109) u124 124),Z2183,Z2183⟩,⟨(R u121 Z2936 121),Z6736,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4364 u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1403,(R Z5210 u91 91),Z1403,Z1403⟩,⟨(R Z2292 u124 124),(R (R Z5833 u45 45) u109 109),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3211,Z6903,Z3211,Z3211⟩⟩,⟨⟨Z607,(R (R Z4632 u45 45) u109 109),(R (R (R Z7852 u47 47) u64 64) u128 128),Z607⟩,⟨Z1749,(R Z5427 u91 91),Z1749,Z1749⟩,⟨Z2645,(R (R Z6168 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3530,(R Z7124 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4809 u78 78) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1970,(R (R Z5543 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2754 53),Z6486,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3756,(R (R Z7306 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R (R Z7397 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z4849 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2033,Z5573,Z2033,Z2033⟩,⟨(R u53 Z2809 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4134 u86 86),(R Z7593 u46 46),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),(R (R Z5098 u86 86) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,(R (R Z5764 u45 45) u109 109),Z2220,Z2220⟩,⟨(R u121 Z2980 121),Z6781,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R (R Z7768 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1499 u95 95),(R (R Z5250 u45 45) u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2445 79),Z5864,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3355,(R (R Z7000 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z733 79),Z4679,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1805,(R Z5474 u91 91),Z1805,Z1805⟩,⟨Z2679,Z6276,Z2679,Z2679⟩,⟨Z3593,(R Z7164 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R (R Z7458 u47 47) u95 95),Z35⟩,⟨(R u53 Z1032 53),(R (R Z4865 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2097 57),(R (R Z5672 u45 45) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2847 117),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z253,Z4206,(R Z7649 u47 47),Z253⟩,⟨(R u90 Z1319 90),(R (R Z5135 u86 86) u124 124),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2239,(R (R Z5792 u45 45) u109 109),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z6835 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4538,(R (R Z7802 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R u96 Z1644 96),Z5278,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2503 u128 128),(R Z6006 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3420,Z7056,Z3420,Z3420⟩⟩,⟨⟨Z773,(R Z4722 u124 124),Z773,Z773⟩,⟨(R u4 Z1837 4),(R Z5493 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2714 u124 124),(R Z6328 u104 104),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3651,Z7217,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R Z7486 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z4884 u78 78),Z1129,Z1129⟩,⟨Z2164,Z5707,Z2164,Z2164⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4316 u91 91),(R Z7693 u46 46),(R u79 Z327 79)⟩,⟨Z1342,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1342,Z1342⟩,⟨Z2267,(R (R Z5821 u45 45) u109 109),Z2267,Z2267⟩,⟨Z3158,(R (R (R Z6873 u64 64) u104 104) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z574 68),Z4599,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1706,(R Z5300 u124 124),Z1706,Z1706⟩,⟨Z2582,Z6102,Z2582,Z2582⟩,⟨Z3471,Z7083,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4769 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),Z5528,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2741 117),Z6394,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3712,(R Z7268 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4010 u78 78),(R Z7558 u47 47),(R u68 Z165 68)⟩,⟨(R Z1177 u95 95),(R (R Z4902 u78 78) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2187,Z5737,Z2187,Z2187⟩,⟨(R u121 Z2940 121),(R Z6742 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4382,(R (R Z7735 u95 95) u104 104),(R u68 Z371 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5215 u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2386,(R (R Z5837 u45 45) u109 109),Z2386,Z2386⟩,⟨Z3254,(R Z6928 u46 46),Z3254,Z3254⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4638 u45 45) u109 109) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1760,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1760,Z1760⟩,⟨Z2649,Z6190,Z2649,Z2649⟩,⟨Z3536,(R Z7128 u95 95),Z3536,Z3536⟩⟩,⟨⟨Z942,(R Z4815 u78 78),Z942,Z942⟩,⟨(R Z1974 u104 104),(R (R Z5551 u45 45) u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2758 53),(R Z6510 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3761,Z7338,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7358 u46 46),(R u1 Z7 1)⟩,⟨Z966,(R Z4825 u78 78),Z966,Z966⟩,⟨(R Z1998 u47 47),(R (R Z5559 u45 45) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2763 53),Z6538,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4025 u78 78),Z7567,(R u68 Z170 68)⟩,⟨Z1182,(R Z5069 u86 86),Z1182,Z1182⟩,⟨Z2197,Z5748,Z2197,Z2197⟩,⟨(R u121 Z2945 121),Z6751,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R Z7750 u46 46),(R u1 Z389 1)⟩,⟨Z1450,(R Z5220 u91 91),Z1450,Z1450⟩,⟨(R (R Z2397 u78 78) u109 109),Z5848,(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨(R Z3263 u95 95),(R (R Z6958 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z657,(R (R Z4645 u45 45) u109 109),Z657,Z657⟩,⟨Z1782,(R Z5454 u91 91),Z1782,Z1782⟩,⟨Z2663,(R Z6222 u47 47),Z2663,Z2663⟩,⟨Z3546,(R (R Z7136 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7420 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4854 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2040,Z5582,Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4166 u86 86),(R Z7608 u46 46),(R u65 Z218 65)⟩,⟨Z1235,(R Z5104 u86 86),Z1235,Z1235⟩,⟨Z2225,Z5773,Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z6791,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z447,Z4498,(R (R (R Z7783 u46 46) u95 95) u104 104),Z447⟩,⟨Z1520,(R (R Z5260 u45 45) u109 109),Z1520,Z1520⟩,⟨Z2472,(R Z5869 u124 124),Z2472,Z2472⟩,⟨Z3376,(R (R (R Z7026 u64 64) u104 104) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z742 79),Z4690,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1816,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1816,Z1816⟩,⟨Z2689,(R (R Z6292 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3620,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4872 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),(R (R Z5686 u45 45) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z6674 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4224 u45 45) u109 109),(R Z7663 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 Z1327 90),(R Z5156 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2245,Z5798,Z2245,Z2245⟩,⟨(R Z3073 u64 64),(R Z6845 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4555,Z7810,(R Z543 u91 91)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5287 u45 45) u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6028 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R (R Z7067 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4754 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1859 68),(R Z5501 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z6342,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3680,(R (R Z7237 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3943 u45 45) u109 109),(R Z7508 u46 46),(R u4 Z147 4)⟩,⟨Z1146,(R Z4889 u78 78),Z1146,Z1146⟩,⟨Z2174,Z5720,Z2174,Z2174⟩,⟨(R u57 Z2922 57),Z6719,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4340 u45 45) u91 91) u109 109),(R Z7708 u46 46),(R u4 Z340 4)⟩,⟨Z1349,(R Z5178 u86 86),Z1349,Z1349⟩,⟨Z2273,(R (R Z5826 u45 45) u109 109),Z2273,Z2273⟩,⟨(R Z3183 u46 46),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4611 u124 124),(R (R (R (R Z7841 u47 47) u64 64) u104 104) u128 128),(R u68 Z586 68)⟩,⟨Z1735,Z5308,Z1735,Z1735⟩,⟨Z2610,Z6130,Z2610,Z2610⟩,⟨Z3495,(R Z7101 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z877,(R (R Z4799 u78 78) u91 91),Z877,Z877⟩,⟨(R Z1948 u46 46),(R (R Z5534 u45 45) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2747 117),Z6418,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3721,(R (R Z7286 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u1 Z11 1)⟩,⟨Z970,(R Z4842 u78 78),Z970,Z970⟩,⟨(R Z2024 u104 104),(R (R (R Z5563 u45 45) u109 109) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2784 117),Z6550,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4039 u78 78) u124 124),(R (R Z7577 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1192,(R (R Z5088 u86 86) u91 91),Z1192,Z1192⟩,⟨(R Z2212 u47 47),Z5752,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2949 57),Z6764,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4412 u124 124),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u1 Z398 1)⟩,⟨Z1472,Z5228,Z1472,Z1472⟩,⟨Z2432,Z5855,Z2432,Z2432⟩,⟨Z3331,(R (R Z6970 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z664,Z4649,Z664,Z664⟩,⟨Z1790,(R Z5463 u91 91),Z1790,Z1790⟩,⟨Z2668,Z6234,Z2668,Z2668⟩,⟨Z3581,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7439,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4858 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2050,Z5586,Z2050,Z2050⟩,⟨(R u117 Z2834 117),(R Z6642 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z236,(R Z4182 u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),Z236⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5111 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2232,Z5779,Z2232,Z2232⟩,⟨(R u57 Z3011 57),Z6808,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4522 u45 45) u109 109),(R Z7789 u95 95),(R Z465 u26 26)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5266,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5966,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3385,(R (R Z7036 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4696,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,Z6304,Z2693,Z2693⟩,⟨Z3637,(R (R Z7187 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R (R Z7475 u46 46) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1088,Z1088⟩,⟨Z2145,Z5694,Z2145,Z2145⟩,⟨Z2892,(R (R Z6686 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z306 u15 15),Z4237,(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z306 u15 15)⟩,⟨(R u90 Z1334 90),(R Z5161 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2254,Z5812,Z2254,Z2254⟩,⟨(R Z3078 u64 64),(R (R Z6853 u47 47) u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4566,(R (R Z7817 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1659,(R (R Z5291 u45 45) u109 109),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6050,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,Z7075,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4759 u78 78) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R (R Z5507 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6350,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,(R (R Z7247 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3990 u78 78) u91 91),(R (R Z7521 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1156,(R Z4894 u78 78),Z1156,Z1156⟩,⟨Z2178,(R (R Z5726 u45 45) u109 109),Z2178,Z2178⟩,⟨(R u121 Z2932 121),Z6732,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4356 u91 91),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u4 Z347 4)⟩,⟨Z1363,(R Z5188 u86 86),Z1363,Z1363⟩,⟨(R Z2289 u124 124),(R (R Z5830 u45 45) u109 109),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3207 u128 128),Z6887,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z595,(R (R Z4623 u45 45) u109 109),(R (R Z7848 u64 64) u128 128),Z595⟩,⟨Z1743,(R Z5420 u91 91),Z1743,Z1743⟩,⟨Z2634,(R Z6158 u47 47),Z2634,Z2634⟩,⟨Z3503,Z7116,Z3503,Z3503⟩⟩,⟨⟨(R u90 Z892 90),(R (R Z4806 u78 78) u91 91),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1967,Z5540,Z1967,Z1967⟩,⟨(R u117 Z2751 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3727,Z7297,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R (R Z7391 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z4846 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2028 u104 104),Z5568,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,(R (R Z6565 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4124 u86 86),Z7586,(R u1 Z186 1)⟩,⟨(R u96 Z1213 96),(R (R Z5095 u86 86) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2216,(R (R Z5761 u45 45) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2977 121),(R Z6775 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R Z7764 u46 46),(R u65 Z422 65)⟩,⟨(R Z1496 u95 95),Z5233,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2436 79),(R Z5860 u124 124),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3351,(R (R Z6981 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z676 u46 46),Z4674,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1799,(R Z5468 u91 91),Z1799,Z1799⟩,⟨Z2673,(R Z6270 u104 104),Z2673,Z2673⟩,⟨Z3586,(R (R Z7157 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R Z7449 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4862 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2056,Z5662,Z2056,Z2056⟩,⟨(R u117 Z2844 117),(R (R Z6658 u46 46) u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z249,(R Z4196 u91 91),Z7641,Z249⟩,⟨(R u90 Z1315 90),(R Z5129 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2236,(R (R Z5789 u45 45) u109 109),Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z6816,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4529,(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z488 u78 78)⟩,⟨Z1571,Z5272,Z1571,Z1571⟩,⟨Z2493,Z5990,Z2493,Z2493⟩,⟨Z3413,Z7051,Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4704,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1833 4),(R Z5489 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,(R Z6316 u95 95),Z2704,Z2704⟩,⟨Z3644,Z7197,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R (R Z7483 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1099,Z1099⟩,⟨(R Z2161 u46 46),(R Z5699 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2908 u104 104),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u79 Z316 79),Z4250,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u79 Z316 79)⟩,⟨(R u90 Z1338 90),(R (R (R Z5167 u45 45) u86 86) u109 109),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2261,(R (R Z5818 u45 45) u109 109),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4590 u45 45) u109 109),Z7825,(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),Z5297,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2574,Z6082,Z2574,Z2574⟩,⟨Z3458,(R Z7079 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4764 u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R (R Z5524 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z6378 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,(R (R Z7259 u95 95) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4002 u78 78),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 Z162 68)⟩,⟨Z1165,(R Z4899 u78 78),Z1165,Z1165⟩,⟨Z2184,(R (R Z5730 u45 45) u109 109),Z2184,Z2184⟩,⟨(R u121 Z2937 121),Z6738,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4366 u91 91),(R Z7730 u47 47),(R u68 Z361 68)⟩,⟨Z1404,(R Z5211 u91 91),Z1404,Z1404⟩,⟨(R Z2293 u124 124),(R (R Z5834 u45 45) u109 109),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6904,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4634 u45 45) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1750,(R (R Z5428 u91 91) u124 124),Z1750,Z1750⟩,⟨Z2646,Z6170,Z2646,Z2646⟩,⟨Z3531,(R Z7125 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z917,(R (R (R Z4810 u78 78) u91 91) u124 124),Z917,Z917⟩,⟨(R Z1971 u104 104),Z5544,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2755 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3758,(R (R Z7319 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R (R Z7410 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z4850 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2035,(R Z5574 u124 124),Z2035,Z2035⟩,⟨(R u53 Z2810 53),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4136 u86 86),(R (R Z7596 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1218,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1218,Z1218⟩,⟨Z2221,(R (R (R Z5765 u45 45) u109 109) u124 124),Z2221,Z2221⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6783,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4482 u45 45) u109 109),(R (R Z7773 u47 47) u95 95),(R u65 Z430 65)⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R u79 Z2446 79),Z5865,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3357,(R (R Z7005 u46 46) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z735 79),Z4680,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1808,(R Z5476 u91 91),Z1808,Z1808⟩,⟨Z2680,(R Z6280 u46 46),Z2680,Z2680⟩,⟨Z3594,(R (R Z7166 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4867 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2112 121),(R (R Z5680 u45 45) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2848 117),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z258,Z4210,(R (R Z7651 u64 64) u128 128),Z258⟩,⟨(R u90 Z1320 90),(R Z5137 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2240,(R (R (R Z5793 u45 45) u109 109) u124 124),Z2240,Z2240⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6838 u64 64) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z517,Z4540,(R Z7803 u104 104),Z517⟩,⟨(R u96 Z1646 96),Z5281,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6010,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3422,Z7058,Z3422,Z3422⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4724 u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R Z5494 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z6330,Z2715,Z2715⟩,⟨Z3671,Z7220,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3884,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z143 4)⟩,⟨Z1131,(R Z4885 u78 78),Z1131,Z1131⟩,⟨Z2166,(R (R Z5709 u45 45) u109 109),Z2166,Z2166⟩,⟨(R u57 Z2914 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z330,(R Z4327 u91 91),(R (R Z7696 u64 64) u128 128),Z330⟩,⟨Z1343,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1343,Z1343⟩,⟨Z2268,(R (R Z5822 u45 45) u109 109),Z2268,Z2268⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6875 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4600,(R (R Z7832 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨Z2599,Z6106,Z2599,Z2599⟩,⟨Z3472,Z7084,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R Z4773 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5529 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3713,(R (R Z7271 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4012 u78 78),(R Z7562 u46 46),(R u68 Z166 68)⟩,⟨Z1178,(R Z4903 u78 78),Z1178,Z1178⟩,⟨Z2188,(R Z5740 u124 124),Z2188,Z2188⟩,⟨(R u121 Z2941 121),(R Z6744 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4386,(R (R Z7737 u46 46) u95 95),(R u68 Z372 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5216 u91 91),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2388,Z5838,Z2388,Z2388⟩,⟨(R Z3258 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4641 u45 45) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1761,(R Z5447 u91 91),Z1761,Z1761⟩,⟨Z2659,Z6206,Z2659,Z2659⟩,⟨Z3539,(R Z7131 u104 104),Z3539,Z3539⟩⟩,⟨⟨Z947,(R (R (R Z4818 u45 45) u78 78) u109 109),Z947,Z947⟩,⟨Z1975,Z5555,Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6514,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3762,(R Z7339 u46 46),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,(R Z7359 u47 47),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R Z4838 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2014,(R (R Z5560 u45 45) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2780 117),Z6542,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4027 u78 78),(R Z7574 u46 46),(R u68 Z171 68)⟩,⟨Z1183,(R (R Z5070 u86 86) u124 124),Z1183,Z1183⟩,⟨Z2198,Z5749,Z2198,Z2198⟩,⟨Z2946,Z6754,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),Z4406,(R (R Z7753 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1469,(R Z5221 u91 91),Z1469,Z1469⟩,⟨(R (R Z2398 u78 78) u109 109),Z5849,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩,⟨⟨Z658,(R (R Z4646 u45 45) u109 109),Z658,Z658⟩,⟨Z1787,(R Z5455 u91 91),Z1787,Z1787⟩,⟨Z2665,Z6226,Z2665,Z2665⟩,⟨Z3550,(R (R Z7141 u46 46) u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R (R Z7422 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4855 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2042,Z5583,Z2042,Z2042⟩,⟨(R u53 Z2821 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4176 u86 86),(R Z7609 u47 47),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R Z5106 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z5774,Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4502 u124 124),(R (R Z7785 u95 95) u104 104),(R Z461 u26 26)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5261,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5871,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3378,(R (R Z7030 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),Z4691,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1817,Z1817⟩,⟨Z2690,Z6296,Z2690,Z2690⟩,⟨Z3632,(R (R Z7172 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R Z7468 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4873 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2131 u109 109),Z5687,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2880 u64 64),(R Z6678 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,Z4226,(R (R Z7666 u64 64) u128 128),Z281⟩,⟨(R u90 Z1328 90),(R (R (R Z5157 u45 45) u86 86) u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2248,Z5800,Z2248,Z2248⟩,⟨(R Z3074 u64 64),Z6846,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4558 u45 45) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5288 u45 45) u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6030,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,Z7071,Z3430,Z3430⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4756 u78 78) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1860 68),(R Z5502 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3682,Z7238,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3963 u124 124),(R (R Z7511 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1151,(R Z4890 u78 78),Z1151,Z1151⟩,⟨Z2175,Z5723,Z2175,Z2175⟩,⟨(R u57 Z2929 57),(R Z6725 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4346 u91 91),(R Z7709 u47 47),(R u4 Z341 4)⟩,⟨Z1353,(R Z5179 u86 86),Z1353,Z1353⟩,⟨Z2275,(R (R Z5827 u45 45) u109 109),Z2275,Z2275⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4612 u124 124),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z587 68)⟩,⟨Z1736,(R Z5310 u124 124),Z1736,Z1736⟩,⟨Z2611,Z6142,Z2611,Z2611⟩,⟨Z3496,Z7105,Z3496,Z3496⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4802 u78 78) u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1955,Z5535,Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z6422,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3722,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R (R Z7384 u46 46) u104 104),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z4843 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2025 u104 104),(R (R Z5564 u45 45) u109 109),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2785 117),Z6552,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z175,(R (R Z4040 u78 78) u124 124),Z7578,Z175⟩,⟨Z1195,(R (R Z5090 u86 86) u91 91),Z1195,Z1195⟩,⟨Z2213,(R (R Z5753 u45 45) u109 109),Z2213,Z2213⟩,⟨(R u57 Z2951 57),Z6767,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R Z7759 u46 46),(R u65 Z415 65)⟩,⟨Z1473,Z5229,Z1473,Z1473⟩,⟨Z2433,Z5856,Z2433,Z2433⟩,⟨Z3337,(R Z6976 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z666,Z4652,Z666,Z666⟩,⟨Z1793,(R Z5464 u91 91),Z1793,Z1793⟩,⟨Z2670,Z6250,Z2670,Z2670⟩,⟨Z3582,Z7150,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R Z7440 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4859 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,(R (R Z5655 u45 45) u109 109),Z2052,Z2052⟩,⟨(R u117 Z2835 117),Z6646,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z237,(R Z4184 u86 86),(R (R (R Z7631 u47 47) u64 64) u128 128),Z237⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5112 u86 86) u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2233,(R Z5780 u124 124),Z2233,Z2233⟩,⟨(R u57 Z3012 57),(R Z6809 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4523 u45 45) u109 109),(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z466 u26 26)⟩,⟨Z1564,Z5267,Z1564,Z1564⟩,⟨Z2481,Z5970,Z2481,Z2481⟩,⟨Z3386,Z7038,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z753 79),(R Z4697 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1827 4),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2695,Z6306,Z2695,Z2695⟩,⟨Z3639,Z7189,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R Z7477 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1090,Z1090⟩,⟨Z2151,(R Z5695 u124 124),Z2151,Z2151⟩,⟨Z2898,(R (R Z6688 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z307 u15 15),Z4238,(R (R Z7681 u64 64) u128 128),(R Z307 u15 15)⟩,⟨(R u90 Z1335 90),(R Z5164 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2256,Z5813,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4567,(R Z7821 u104 104),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),Z5293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6054,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3451,(R Z7076 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 Z1874 53),(R Z5508 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z6358,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,(R Z7248 u95 95),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3992 u78 78) u91 91),(R Z7527 u46 46),(R u68 Z159 68)⟩,⟨Z1158,(R (R Z4895 u78 78) u124 124),Z1158,Z1158⟩,⟨Z2180,(R (R Z5727 u45 45) u109 109),Z2180,Z2180⟩,⟨(R u121 Z2933 121),Z6733,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4358 u91 91) u124 124),(R (R Z7726 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1367,(R (R Z5190 u86 86) u124 124),Z1367,Z1367⟩,⟨Z2290,(R (R Z5831 u45 45) u109 109),Z2290,Z2290⟩,⟨(R Z3208 u128 128),(R Z6897 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4626 u45 45) u109 109),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z599⟩,⟨Z1744,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1744,Z1744⟩,⟨Z2635,Z6162,Z2635,Z2635⟩,⟨Z3505,(R (R Z7117 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4807 u78 78) u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R u117 Z2752 117),Z6466,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3729,(R Z7301 u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z4847 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2029,Z5570,Z2029,Z2029⟩,⟨(R u53 Z2807 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4130 u86 86) u91 91),(R (R Z7587 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1215,(R (R Z5096 u86 86) u91 91),Z1215,Z1215⟩,⟨Z2217,(R (R Z5762 u45 45) u109 109),Z2217,Z2217⟩,⟨(R u121 Z2978 121),Z6777,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4472,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1497 u95 95),Z5234,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2437 79),(R Z5861 u124 124),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3352,(R (R Z6991 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z678 u46 46),Z4676,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1802,(R Z5472 u91 91),Z1802,Z1802⟩,⟨Z2677,(R Z6272 u104 104),Z2677,Z2677⟩,⟨Z3589,(R Z7161 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7451,(R u65 Z33 65)⟩,⟨Z1023,(R Z4863 u78 78),Z1023,Z1023⟩,⟨Z2083,(R (R Z5664 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u117 Z2845 117),(R (R Z6662 u47 47) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z250,Z4198,(R (R Z7642 u64 64) u128 128),Z250⟩,⟨(R u90 Z1316 90),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2237,(R (R Z5790 u45 45) u109 109),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z6825 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z493,Z4532,Z7798,Z493⟩,⟨(R (R Z1574 u15 15) u32 32),Z5276,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5993 u95 95),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3415,(R (R Z7052 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4714,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1834 4),(R Z5490 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z6322,Z2705,Z2705⟩,⟨Z3645,(R (R Z7201 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R Z7484 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1100,Z1100⟩,⟨(R Z2162 u46 46),Z5704,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u79 Z321 79),Z4252,(R (R Z7687 u64 64) u128 128),(R u79 Z321 79)⟩,⟨(R u90 Z1339 90),(R (R (R Z5168 u45 45) u86 86) u109 109),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2264,(R (R Z5819 u45 45) u109 109),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6870 u46 46) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4595,(R (R Z7826 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),Z5298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R (R Z6098 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3469,Z7080,Z3469,Z3469⟩⟩,⟨⟨Z833,(R (R (R Z4765 u78 78) u86 86) u124 124),Z833,Z833⟩,⟨(R u117 Z1909 117),Z5525,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),(R Z6386 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3707,(R (R Z7261 u46 46) u95 95),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4004 u78 78),(R Z7542 u46 46),(R u68 Z163 68)⟩,⟨Z1174,(R Z4900 u78 78),Z1174,Z1174⟩,⟨Z2185,(R (R Z5731 u45 45) u109 109),Z2185,Z2185⟩,⟨(R u121 Z2938 121),(R Z6739 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4367 u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5212 u91 91),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2294 u124 124),(R (R (R Z5835 u45 45) u109 109) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3233 u64 64),Z6910,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z4635 u45 45) u109 109),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1752,(R Z5429 u91 91),Z1752,Z1752⟩,⟨Z2647,Z6174,Z2647,Z2647⟩,⟨Z3533,Z7126,Z3533,Z3533⟩⟩,⟨⟨Z935,(R (R Z4811 u78 78) u91 91),Z935,Z935⟩,⟨(R Z1972 u104 104),Z5546,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2756 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3759,(R Z7323 u95 95),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R Z7414 u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2036,Z5575,Z2036,Z2036⟩,⟨(R u53 Z2817 53),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4142 u86 86),(R (R Z7599 u95 95) u104 104),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R (R Z5100 u86 86) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,(R (R Z5766 u45 45) u109 109),Z2222,Z2222⟩,⟨(R u121 (R u90 Z2982 90) 121),(R Z6784 u95 95),(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4483 u45 45) u109 109),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u65 Z431 65)⟩,⟨Z1508,Z5256,Z1508,Z1508⟩,⟨(R u79 Z2447 79),(R Z5866 u124 124),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3359,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z736 79),(R Z4681 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1813,(R Z5477 u91 91),Z1813,Z1813⟩,⟨Z2681,(R Z6282 u47 47),Z2681,Z2681⟩,⟨Z3596,(R (R Z7167 u46 46) u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,Z7461,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2117 121),(R (R Z5683 u45 45) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2857,(R (R (R Z6671 u64 64) u104 104) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4214,(R (R Z7656 u46 46) u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1322 90),(R (R (R Z5140 u45 45) u86 86) u109 109),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2241,(R (R Z5794 u45 45) u109 109),Z2241,Z2241⟩,⟨Z3066,(R Z6839 u95 95),Z3066,Z3066⟩⟩,⟨⟨(R Z518 u15 15),(R Z4544 u124 124),(R Z7806 u104 104),(R Z518 u15 15)⟩,⟨(R u96 Z1649 96),Z5284,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6018 u47 47),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3424,(R Z7062 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z780 u15 15),Z4730,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1848 68),(R Z5495 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u124 124),(R Z6334 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3672,(R Z7221 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R (R Z7488 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1134,(R (R Z4886 u78 78) u124 124),Z1134,Z1134⟩,⟨Z2169,(R Z5714 u124 124),Z2169,Z2169⟩,⟨(R u57 Z2917 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4334 u91 91),(R (R Z7699 u95 95) u104 104),Z334⟩,⟨Z1344,(R Z5174 u86 86),Z1344,Z1344⟩,⟨Z2269,(R (R Z5823 u45 45) u109 109),Z2269,Z2269⟩,⟨(R Z3180 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4604,(R Z7835 u104 104),(R u68 Z580 68)⟩,⟨Z1726,Z5302,Z1726,Z1726⟩,⟨Z2602,Z6110,Z2602,Z2602⟩,⟨Z3477,(R Z7086 u95 95),Z3477,Z3477⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u117 Z2743 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3716,(R (R Z7277 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1179 u95 95),(R (R Z5058 u86 86) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2189,(R Z5744 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z6746,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4390 u45 45) u109 109),(R (R Z7738 u47 47) u95 95),(R u68 Z377 68)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5217 u91 91),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2391,Z5842,Z2391,Z2391⟩,⟨(R (R Z3259 u95 95) u128 128),Z6934,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4642 u45 45) u109 109),Z653,Z653⟩,⟨Z1762,(R Z5448 u91 91),Z1762,Z1762⟩,⟨Z2660,(R Z6210 u104 104),Z2660,Z2660⟩,⟨Z3540,(R Z7133 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z950,(R Z4819 u78 78),Z950,Z950⟩,⟨(R Z1976 u104 104),(R Z5556 u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2760 53),Z6526,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3763,(R (R Z7342 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R (R Z7361 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),(R Z4840 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2020,(R (R Z5561 u45 45) u109 109),Z2020,Z2020⟩,⟨(R u117 Z2781 117),(R Z6546 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4028 u78 78),(R Z7575 u47 47),(R u68 Z172 68)⟩,⟨Z1186,(R Z5071 u86 86),Z1186,Z1186⟩,⟨Z2204,(R Z5750 u124 124),Z2204,Z2204⟩,⟨(R u57 Z2947 57),(R Z6755 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4408,(R (R Z7755 u46 46) u104 104),(R u1 Z395 1)⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨(R (R Z2399 u78 78) u109 109),Z5852,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3319,(R Z6967 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z660,(R (R Z4647 u45 45) u109 109),Z660,Z660⟩,⟨Z1788,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1788,Z1788⟩,⟨Z2666,(R (R Z6230 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3575,(R (R Z7142 u47 47) u95 95),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R Z7428 u104 104),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R Z4856 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2044,(R Z5584 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2822 53),(R Z6630 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,(R (R Z4178 u86 86) u124 124),(R (R Z7617 u64 64) u128 128),Z225⟩,⟨(R u57 Z1250 57),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,Z5775,Z2228,Z2228⟩,⟨(R u57 Z3003 57),Z6798,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z462,Z4506,(R (R (R (R Z7786 u64 64) u95 95) u104 104) u128 128),Z462⟩,⟨(R u96 Z1530 96),Z5263,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5958,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z746 79),Z4692,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1818,Z1818⟩,⟨Z2691,Z6298,Z2691,Z2691⟩,⟨Z3633,Z7175,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4875 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,Z5692,Z2136,Z2136⟩,⟨(R Z2881 u64 64),Z6682,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4230,(R (R Z7672 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R u90 Z1329 90),(R Z5158 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2250,(R Z5808 u124 124),Z2250,Z2250⟩,⟨(R Z3075 u64 64),(R (R Z6847 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4563,(R Z7815 u47 47),(R u4 Z551 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R (R Z5289 u45 45) u109 109) u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6038,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,Z7072,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4757 u78 78) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1864 68),(R Z5504 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R Z7242 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z3978 u78 78) u86 86),(R Z7518 u46 46),(R u4 Z150 4)⟩,⟨Z1153,(R (R Z4891 u78 78) u124 124),Z1153,Z1153⟩,⟨Z2176,Z5724,Z2176,Z2176⟩,⟨(R u121 Z2930 121),(R Z6727 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4350 u91 91),(R (R Z7711 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1355,(R Z5182 u86 86),Z1355,Z1355⟩,⟨Z2279,(R (R Z5828 u45 45) u109 109),Z2279,Z2279⟩,⟨(R Z3205 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4621 u45 45) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1738,(R Z5311 u124 124),Z1738,Z1738⟩,⟨Z2613,(R Z6146 u104 104),Z2613,Z2613⟩,⟨Z3498,(R (R Z7106 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z887,(R (R Z4804 u78 78) u91 91),Z887,Z887⟩,⟨Z1957,Z5538,Z1957,Z1957⟩,⟨(R u117 Z2749 117),(R Z6426 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3725,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R Z7386 u104 104),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z4844 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2026 u104 104),(R (R Z5565 u45 45) u109 109),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2787 117),(R Z6556 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4048 u78 78),(R Z7582 u104 104),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),(R (R Z5093 u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2214 u47 47),Z5757,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2952 57),Z6769,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R (R Z7762 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1479,Z5231,Z1479,Z1479⟩,⟨(R u79 Z2434 79),Z5858,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3339,(R Z6978 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z669,Z4656,Z669,Z669⟩,⟨Z1794,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1794,Z1794⟩,⟨Z2671,Z6254,Z2671,Z2671⟩,⟨Z3583,(R (R Z7151 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R (R Z7443 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4860 u45 45) u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,Z5657,Z2053,Z2053⟩,⟨(R u117 Z2836 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z242,(R Z4188 u86 86),(R (R Z7632 u64 64) u128 128),Z242⟩,⟨(R u121 Z1279 121),(R Z5113 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z5783 u124 124),Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R Z6812 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4524 u45 45) u109 109),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u90 Z476 90)⟩,⟨Z1566,Z5268,Z1566,Z1566⟩,⟨Z2484,Z5974,Z2484,Z2484⟩,⟨Z3390,Z7042,Z3390,Z3390⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4699 u124 124),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1828 4),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z6310,Z2698,Z2698⟩,⟨Z3641,Z7191,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1093,Z1093⟩,⟨(R Z2157 u46 46),Z5697,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6694 u46 46),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z310,(R Z4242 u124 124),(R Z7683 u46 46),Z310⟩,⟨(R u90 Z1336 90),(R (R (R Z5165 u45 45) u86 86) u109 109),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2258,Z5816,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4574,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z560 4)⟩,⟨(R u1 Z1668 1),Z5294,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6062,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3452,Z7077,Z3452,Z3452⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4761 u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1900 117),Z5521,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6362,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,(R Z7253 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3994 u78 78),(R Z7528 u47 47),(R u68 Z160 68)⟩,⟨Z1161,(R Z4897 u78 78),Z1161,Z1161⟩,⟨Z2182,(R (R Z5728 u45 45) u109 109),Z2182,Z2182⟩,⟨(R u121 Z2934 121),Z6734,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4362 u91 91),(R Z7728 u46 46),(R u4 Z352 4)⟩,⟨Z1394,(R Z5192 u86 86),Z1394,Z1394⟩,⟨(R Z2291 u124 124),(R (R (R Z5832 u45 45) u109 109) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3209,(R (R Z6900 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z605,(R (R Z4631 u45 45) u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),Z605⟩,⟨Z1746,(R Z5424 u91 91),Z1746,Z1746⟩,⟨Z2639,(R (R Z6166 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3527,Z7123,Z3527,Z3527⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4808 u78 78) u91 91),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1969,Z5542,Z1969,Z1969⟩,⟨Z2753,(R Z6470 u104 104),Z2753,Z2753⟩,⟨Z3732,(R Z7303 u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z4848 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R u53 Z2808 53),(R (R Z6567 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4132 u86 86) u91 91),(R Z7588 u95 95),(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),(R (R Z5097 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,(R (R Z5763 u45 45) u109 109),Z2219,Z2219⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4474,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1498,Z5247,Z1498,Z1498⟩,⟨Z2444,Z5862,Z2444,Z2444⟩,⟨Z3353,(R Z6997 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z732 79),Z4678,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1803,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1803,Z1803⟩,⟨Z2678,Z6274,Z2678,Z2678⟩,⟨Z3591,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R (R Z7452 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4864 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2086 57),Z5671,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2846 117),(R Z6666 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z251,Z4200,(R Z7648 u46 46),Z251⟩,⟨(R u90 Z1317 90),(R Z5131 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2238,(R (R Z5791 u45 45) u109 109),Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R (R Z6828 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4536,Z7801,(R Z514 u15 15)⟩,⟨(R u96 Z1643 96),(R (R Z5277 u45 45) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2502 u104 104),Z6002,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3417,Z7053,Z3417,Z3417⟩⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5492 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2713 u124 124),(R Z6326 u104 104),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3647,(R (R Z7214 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z4883 u78 78),Z1101,Z1101⟩,⟨Z2163,(R Z5705 u124 124),Z2163,Z2163⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z6702 u47 47),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4314 u91 91),(R Z7688 u95 95),(R u79 Z322 79)⟩,⟨(R u90 Z1340 90),(R (R (R (R Z5169 u45 45) u86 86) u109 109) u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2266,(R (R (R Z5820 u45 45) u109 109) u124 124),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6872 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4596,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z5299,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R (R Z6100 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3470,(R (R Z7081 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4767 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),Z5526,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),(R Z6390 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3710,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4008 u78 78),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u68 Z164 68)⟩,⟨(R Z1176 u95 95),(R (R Z4901 u78 78) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2186,Z5732,Z2186,Z2186⟩,⟨(R u121 Z2939 121),Z6740,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4380,(R (R Z7732 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z5214 u45 45) u91 91) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2385,(R (R (R Z5836 u45 45) u109 109) u124 124),Z2385,Z2385⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4636 u45 45) u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1755,(R Z5430 u91 91),Z1755,Z1755⟩,⟨Z2648,Z6182,Z2648,Z2648⟩,⟨Z3534,(R (R Z7127 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z938,(R (R Z4812 u78 78) u91 91),Z938,Z938⟩,⟨(R Z1973 u104 104),Z5549,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2757 53),Z6506,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3760,(R (R Z7331 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7415,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z4852 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2038,Z5576,Z2038,Z2038⟩,⟨(R u53 Z2818 53),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4158 u45 45) u86 86) u109 109),(R (R Z7601 u46 46) u95 95),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R (R Z5101 u86 86) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,(R (R Z5767 u45 45) u109 109),Z2223,Z2223⟩,⟨Z2999,(R Z6787 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z436,Z4489,(R (R Z7778 u46 46) u95 95),Z436⟩,⟨Z1509,Z5258,Z1509,Z1509⟩,⟨(R Z2448 u109 109),(R Z5867 u124 124),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3373,(R (R Z7015 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z738 79),(R Z4682 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1814,(R Z5479 u91 91),Z1814,Z1814⟩,⟨Z2683,Z6286,Z2683,Z2683⟩,⟨Z3606,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R Z7462 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4869 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2119 121),(R (R (R Z5684 u45 45) u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4222 u45 45) u109 109),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z277 u86 86)⟩,⟨(R u90 Z1325 90),(R Z5146 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2242,(R (R Z5795 u45 45) u109 109),Z2242,Z2242⟩,⟨Z3068,(R Z6842 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z526 79),Z4548,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u79 Z526 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5285 u45 45) u109 109),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6022,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3425,(R Z7064 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4732,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),(R Z5498 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),(R Z6336 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3675,(R Z7223 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3886,Z7499,(R u4 Z145 4)⟩,⟨Z1135,(R Z4887 u78 78),Z1135,Z1135⟩,⟨Z2171,Z5716,Z2171,Z2171⟩,⟨(R u57 Z2918 57),Z6714,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4335 u91 91),(R (R Z7701 u46 46) u95 95),(R u4 Z335 4)⟩,⟨Z1346,(R Z5176 u86 86),Z1346,Z1346⟩,⟨Z2270,(R (R Z5824 u45 45) u109 109),Z2270,Z2270⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6878 u46 46) u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4608,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z581 68)⟩,⟨Z1729,Z5303,Z1729,Z1729⟩,⟨Z2607,Z6114,Z2607,Z2607⟩,⟨Z3489,Z7093,Z3489,Z3489⟩⟩,⟨⟨Z859,(R Z4777 u78 78),Z859,Z859⟩,⟨Z1937,Z5532,Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3718,(R Z7281 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1180 u95 95),(R Z5059 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R u121 Z2943 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4392 u45 45) u109 109),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z384 u104 104)⟩,⟨Z1448,(R Z5218 u91 91),Z1448,Z1448⟩,⟨(R Z2395 u109 109),Z5845,(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6940 u104 104),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4643 u45 45) u109 109),Z654,Z654⟩,⟨Z1763,(R Z5452 u91 91),Z1763,Z1763⟩,⟨Z2661,Z6214,Z2661,Z2661⟩,⟨Z3543,(R Z7134 u47 47),Z3543,Z3543⟩⟩,⟨⟨Z956,(R Z4822 u78 78),Z956,Z956⟩,⟨Z1977,Z5557,Z1977,Z1977⟩,⟨(R u53 Z2761 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3764,(R Z7349 u46 46),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32137 ok32137)
