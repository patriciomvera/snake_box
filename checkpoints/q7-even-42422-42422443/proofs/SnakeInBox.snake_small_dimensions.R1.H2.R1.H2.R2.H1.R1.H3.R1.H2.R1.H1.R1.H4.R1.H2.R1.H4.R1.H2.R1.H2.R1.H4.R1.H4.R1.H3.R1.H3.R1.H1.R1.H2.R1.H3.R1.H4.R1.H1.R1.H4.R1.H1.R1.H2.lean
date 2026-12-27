import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301050375) (lf 972880884745830438) (lf 90117)) (node (lf 8412526037914533249156) (lf 1144008871808253996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 126458870366292) (lf 14698520779) (lf 14698520779)) (node (lf 2007219) (lf 846764700271378444) (lf 2007219) (lf 2007219))) (node (node (lf 10403029131) (lf 8926167094) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 1035930180554014766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933443) (lf 1022398488803180558) (lf 5704933443) (lf 5704933443)) (node (lf 2089213) (lf 7969786151448175050766) (lf 2089213) (lf 2089213))) (node (node (lf 14161191059) (lf 125358956388442) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 9371909858729212428340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439131) (lf 103364831240224) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457327) (lf 7674737328758622568468) (lf 3457327) (lf 3457327))) (node (node (lf 14698373275) (lf 981886979388424220) (lf 14698373275) (lf 14698373275)) (node (lf 1564861) (lf 8265060181606887161914) (lf 1564861) (lf 1564861)) (node (lf 893003) (lf 124809066807384) (lf 893003) (lf 893003)) (node (lf 3211615) (lf 990900780007997466) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204359) (lf 94566926155820) (lf 120958896963632) (lf 1204359)) (node (lf 11879653543) (lf 1135001672419541036) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301387) (lf 9371954913417183887446) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389566517) (lf 990893082486964236) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017453136398098436) (lf 138547525812278) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 1026938374462292014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974708232082422267924) (lf 124807187431444) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449))) (node (node (lf 83572884127876) (lf 139653278654590) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825639449) (lf 918836583665713206) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034775) (lf 1022421580024102948) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 7674584207470803320854) (lf 3440955) (lf 3440955))) (node (node (lf 12819062935) (lf 15435726876) (lf 12819062935) (lf 12819062935)) (node (lf 4765294659) (lf 9298122885732774887482) (lf 4765294659) (lf 4765294659)) (node (lf 2056431) (lf 124809335308356) (lf 2056431) (lf 2056431)) (node (lf 3457393) (lf 7010555469509138186272) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1613957) (lf 918829990421299246) (lf 882809993186279486) (lf 1613957)) (node (lf 11745452171) (lf 126459139424300) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 9372081016405773746266) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654554501334) (lf 846758103335731214) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 11745222795) (lf 1135009369739460666) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 1144040760867274798) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 124807187447830) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293461) (lf 6789122476433113088020) (lf 3293461) (lf 3293461))) (node (node (lf 2214797335) (lf 918829986595848220) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 1144026463994478646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401054597152) (lf 103365904982064) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260743) (lf 120958896750614) (lf 3260743) (lf 3260743))) (node (node (lf 1297089471455625232) (lf 1135030259721961500) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 9372080998813587701818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 5903597691702104670220) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 936852087324147744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187973) (lf 918833288956182580) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 837765192095285294) (lf 103915460059277) (lf 103915460059277)) (node (lf 130855441318030) (lf 1022405085738827788) (lf 130855441318030) (lf 130855441318030)) (node (lf 208915598884972) (lf 7305631307199385174030) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14026940559) (lf 123154362794068) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530148) (lf 7896125296833490157620) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691792317210438565912) (lf 1022421579353014298) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293473) (lf 7674638249566820237332) (lf 3293473) (lf 3293473))) (node (node (lf 12416458905) (lf 126455917215772) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 126458467663926) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 1022425979412856888) (lf 1859779) (lf 1859779)) (node (lf 3359063) (lf 846766900234190874) (lf 3359063) (lf 3359063))) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 1144039663368912972) (lf 15503909063) (lf 15503909063)) (node (lf 663601) (lf 7674512144379207122956) (lf 663601) (lf 663601)) (node (lf 94567060045852) (lf 120957017243680) (lf 94567060045852) (lf 94567060045852))))) (node (node (node (node (lf 155655) (lf 138546786828293) (lf 990896382766727206) (lf 155655)) (node (lf 30239724199971) (lf 1026922981165056044) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663115) (lf 138553766936660) (lf 1663115) (lf 1663115)) (node (lf 2023603) (lf 990879888347234316) (lf 2023603) (lf 2023603))) (node (node (lf 13624270987) (lf 119852807667717) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 7896125293534955274286) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 124807187382286) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 7674674275065304383502) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 125359359058016) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 9298140896832749518900) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867820175514) (lf 1022425977802244128) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375413) (lf 120956211937300) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236557) (lf 1135009369000722460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564833) (lf 9371864826031473524794) (lf 1564833) (lf 1564833)) (node (lf 909387) (lf 16846127292) (lf 909387) (lf 909387)) (node (lf 3375457) (lf 6493992592248802672672) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 126455380279301) (lf 990906279042613296) (lf 1597579)) (node (lf 12416589993) (lf 1026938374328074284) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 1135033564296872022) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443547829) (lf 120958896668684) (lf 16443547829) (lf 16443547829))) (node (node (lf 7527046280383705464964) (lf 139647037456438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 8265123225404600696878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 1022431474555158548) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260685) (lf 7969669061156398088212) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 139653412872318) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1008908577555300406) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576312652513886294) (lf 1022435873675477028) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3162431) (lf 7674593214670058078230) (lf 3162431) (lf 3162431))) (node (node (lf 87971266216078) (lf 1008923970718318620) (lf 87971266216078) (lf 87971266216078)) (node (lf 13624729795) (lf 1035947773545627706) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 124809335324742) (lf 1859755) (lf 1859755)) (node (lf 3391859) (lf 990888685782564896) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 1008901983103090734) (lf 104466221875262) (lf 581639)) (node (lf 1417261) (lf 1144040760733057068) (lf 1417261) (lf 1417261)) (node (lf 14027415751) (lf 1144040764222718048) (lf 14027415751) (lf 14027415751)) (node (lf 1693418338862694456) (lf 990873291411587086) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2214731791) (lf 126457528025093) (lf 2214731791) (lf 2214731791)) (node (lf 3691405347) (lf 1008905279020384308) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068102) (lf 1022435872735952918) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227927) (lf 7674566191972782178324) (lf 3227927) (lf 3227927))) (node (node (lf 3825410069) (lf 1008901980485435420) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 15301509174) (lf 12685107381) (lf 12685107381)) (node (lf 15101305041) (lf 882802290632196144) (lf 15101305041) (lf 15101305041)) (node (lf 3457357) (lf 891795195900248086) (lf 3457357) (lf 3457357))) (node (node (lf 1843361) (lf 139653278580764) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 1135019264605585484) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 7010402336126691033100) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 7674701306558673305632) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253521) (lf 125356406251572) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 981880382318624814) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223377) (lf 1022418279878557708) (lf 6510223377) (lf 6510223377)) (node (lf 16980484317) (lf 720654012013346830) (lf 16980484317) (lf 16980484317))) (node (node (lf 11879587985) (lf 138547391594580) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 963869282075836468) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 1130517866014703642) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227941) (lf 7674674278363839266836) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 112155286749212) (lf 1269787) (lf 1269787)) (node (lf 1432179320012849198) (lf 126458870366262) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1099008066820260004) (lf 120958627897400) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178841) (lf 990888685379911706) (lf 3178841) (lf 3178841))) (node (node (lf 1315079681447600132) (lf 8264952087519248678956) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14564270279) (lf 981902372551442516) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 7674521151578461880332) (lf 958515) (lf 958515)) (node (lf 98965106622492) (lf 936852087592583204) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 286739) (lf 139646432673797) (lf 7010591507102250238000) (lf 286739)) (node (lf 96218610196643) (lf 918828887621337132) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535388921869) (lf 1144052852273938516) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 990883186882166796) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 123154228576310) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 981880382318870574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1022435872199081998) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 120958896685070) (lf 3326211) (lf 3326211))) (node (node (lf 29139004465171) (lf 15436906501) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680295) (lf 9298167918430513791028) (lf 34638307680295) (lf 34638307680295)) (node (lf 139103322218715) (lf 1130522264463933472) (lf 139103322218715) (lf 139103322218715)) (node (lf 3506485) (lf 6493974572352735019030) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 125358016397340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685025441) (lf 125356808503354) (lf 12685025441) (lf 12685025441)) (node (lf 614443) (lf 972881979761164350) (lf 614443) (lf 614443)) (node (lf 3514795) (lf 738678306127511584) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 1144008871808172039) (lf 936852088934760504) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 8265123224305089069100) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 1035951074228043866) (lf 121510062301325) (lf 121510062301325)) (node (lf 974935) (lf 7969876222341210996748) (lf 974935) (lf 974935))) (node (node (lf 1215980696489771014) (lf 1008908580038639674) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1369121227842879504) (lf 9371927869829187059758) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 120956211978260) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 6789095454835348815892) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044238889312262) (lf 837764092583575580) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11585104751532957843482) (lf 1144016568389681206) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 124807187578918) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 846773497035620374) (lf 3178821) (lf 3178821))) (node (node (lf 104463940632718) (lf 1144031961552699420) (lf 104463940632718) (lf 104463940632718)) (node (lf 11953868503918561476612) (lf 1035951072080560186) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1941613) (lf 120960238510160) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 7305739403486046912544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 126455515226158) (lf 120960776110168) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 810743596075876398) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040730767) (lf 1144052859119059068) (lf 16040730767) (lf 16040730767)) (node (lf 1007675) (lf 675618015739559950) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 1144026464598868044) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 7527109350565335220276) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 137998776385558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162395) (lf 846766899831537684) (lf 3162395) (lf 3162395))) (node (node (lf 5973155865) (lf 1144009971319816220) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 981902372551442486) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 972874283179769904) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 990910675344359446) (lf 3244369) (lf 3244369))) (node (node (lf 3422855203) (lf 6641611587432091074604) (lf 3422855203) (lf 3422855203)) (node (lf 1468220762288046086) (lf 1035945575730298956) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 8523735087) (lf 5903624713299868942348) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 990899680899006496) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646745) (lf 1144013269854748677) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 1135002771930923054) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432081) (lf 1022424876948422668) (lf 14027432081) (lf 14027432081)) (node (lf 2089087) (lf 846767998940528654) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 125358687567879) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 126455917477940) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866572952) (lf 138003474497562) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227943) (lf 882808890990297108) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 123151745204252) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 138553766936630) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 104466221916222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 828747000140202010) (lf 3342681) (lf 3342681))) (node (node (lf 125905692565667) (lf 918828887084285996) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211819716) (lf 1135024762163740756) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811091) (lf 6789095450437302304780) (lf 811091) (lf 811091)) (node (lf 5637373957) (lf 990906278237306916) (lf 5637373957) (lf 5637373957))))) (node (node (node (node (lf 1138821) (lf 783720902088310828) (lf 882808892869345328) (lf 1138821)) (node (lf 1035920284480454790) (lf 963864884029325356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12248998395249496195084) (lf 9298140915524447191126) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1024117) (lf 990888684440387596) (lf 1024117) (lf 1024117))) (node (node (lf 42334217805837) (lf 15301926966) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 1135002771931168814) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 1022408384810631188) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 7969885230639977381902) (lf 3178761) (lf 3178761))) (node (node (lf 83417800140907063963435012) (lf 138553766936583) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104703966975552176150) (lf 1144039661758300212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 138553499295962) (lf 124805307940896) (lf 138553499295962) (lf 138553499295962)) (node (lf 3277113) (lf 7674566193072293806102) (lf 3277113) (lf 3277113))) (node (node (lf 10805764239) (lf 117653516222492) (lf 10805764239) (lf 10805764239)) (node (lf 1515697) (lf 8043744288718243676218) (lf 1515697) (lf 1515697)) (node (lf 2056429) (lf 1022425980218163268) (lf 2056429) (lf 2056429)) (node (lf 3285391) (lf 990883188224344096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 565253) (lf 95666437537838) (lf 990896383974686776) (lf 565253)) (node (lf 12550774955) (lf 9371927868729675431980) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 1135032465053679706) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 120955675066380) (lf 7986667575) (lf 7986667575))) (node (node (lf 96216999387275) (lf 126456320532538) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 126459139440686) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215052822) (lf 1022408384944848918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178773) (lf 990876590349172756) (lf 3178773) (lf 3178773))) (node (node (lf 14429642899) (lf 1135001672419213340) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 1008918473160097846) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 124809335062566) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 990893083158052886) (lf 3342661) (lf 3342661))) (node (node (lf 1297054836503805968) (lf 1135026961187029020) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 112713432342723) (lf 1135032462906196026) (lf 112713432342723) (lf 112713432342723)) (node (lf 8389501005) (lf 124809335472216) (lf 8389501005) (lf 8389501005)) (node (lf 3449251) (lf 828750298675085344) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 1144009971790233646) (lf 990910679236673616) (lf 1187975)) (node (lf 97318390292645) (lf 1026919682764341294) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766901390) (lf 1022395190134030348) (lf 114362766901390) (lf 114362766901390)) (node (lf 2056379) (lf 6125039686479826386958) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 119855827861588) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 8264979113515059462196) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 1022413882771505178) (lf 5973401685) (lf 5973401685)) (node (lf 3178785) (lf 7010510426915794632724) (lf 3178785) (lf 3178785))) (node (node (lf 14563877015) (lf 98961684070428) (lf 14563877015) (lf 14563877015)) (node (lf 16980091053) (lf 1135024762163740726) (lf 16980091053) (lf 16980091053)) (node (lf 811075) (lf 103366441852984) (lf 811075) (lf 811075)) (node (lf 3391829) (lf 846764701210902554) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 1026916384095191084) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 9371927886321861476428) (lf 127008023060679) (lf 127008023060679)) (node (lf 2089199) (lf 6789068428839538032652) (lf 2089199) (lf 2089199)) (node (lf 3473791) (lf 7969930276531855818784) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1006739467) (lf 102263507337270) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 7896044228741662457902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229187940496) (lf 1022435872064864268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544365527102) (lf 990883187016384526) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812127763) (lf 1135024762902249558) (lf 1812127763) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 8265105214304626065460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844703002650) (lf 1022413883174158368) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440941) (lf 103364025892884) (lf 3440941) (lf 3440941))) (node (node (lf 12550627475) (lf 139646432886812) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 1144052852273938486) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 124807858847814) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 120958896783386) (lf 3473755) (lf 3473755))) (node (node (lf 125906229469349) (lf 1008900880973873196) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996939) (lf 126458467663956) (lf 5167996939) (lf 5167996939)) (node (lf 2023669) (lf 990876589812301836) (lf 2023669) (lf 2023669)) (node (lf 119855827861532) (lf 846777896155938854) (lf 119855827861532) (lf 119855827861532)))))) (node (node (node (node (node (lf 155653) (lf 15301926940) (lf 120958896881702) (lf 155653)) (node (lf 8412526040113556504708) (lf 837764094328520748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 1135030259721961556) (lf 13758980235) (lf 13758980235)) (node (lf 2056439) (lf 7010483400919983849484) (lf 2056439) (lf 2056439))) (node (node (lf 11476770955) (lf 117653515976709) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 1022405085873045518) (lf 5704933395) (lf 5704933395)) (node (lf 2089185) (lf 990888684574605326) (lf 2089185) (lf 2089185))) (node (node (lf 10403111059) (lf 125358956404826) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 8265123228703135580212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733373595) (lf 124807187529760) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244337) (lf 990900779605344276) (lf 3244337) (lf 3244337))) (node (node (lf 120409073868947) (lf 1008908577555300380) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 1026932877709377594) (lf 12819308705) (lf 12819308705)) (node (lf 892971) (lf 118759873273944) (lf 892971) (lf 892971)) (node (lf 3244383) (lf 990906277566218266) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597575) (lf 1008900883591462956) (lf 103365904941104) (lf 1597575)) (node (lf 12416524455) (lf 1144008871808499756) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 126459139768406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852433461) (lf 855787292689154060) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552835723) (lf 139646432886789) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 1035945573717033006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 103364026130452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326217) (lf 846759203250028564) (lf 3326217) (lf 3326217))) (node (node (lf 810731505810817156) (lf 138553901154309) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423445291032) (lf 102260219002934) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 69825498701915) (lf 1022424878559035428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 6789149499130388987926) (lf 3473723) (lf 3473723))) (node (node (lf 12819062927) (lf 138546787287068) (lf 12819062927) (lf 12819062927)) (node (lf 13356277955) (lf 9371909862027747311674) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 124807723860036) (lf 1958091) (lf 1958091)) (node (lf 3482023) (lf 7231916398394055458848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122887) (lf 95666437783598) (lf 936853188714823742) (lf 122887)) (node (lf 12550758563) (lf 1135032461966671916) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 126459139850336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986683961) (lf 7010429358823966933006) (lf 7986683961) (lf 7986683961))) (node (node (lf 1433743) (lf 1144016568860000314) (lf 1433743) (lf 1433743)) (node (lf 3959857203) (lf 9372080992216517935150) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1022424877619511318) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326229) (lf 846764700808249364) (lf 3326229) (lf 3326229))) (node (node (lf 3825410071) (lf 95663149137948) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 117653516222518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961617) (lf 124807187660848) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293511) (lf 103364160110614) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164750401552) (lf 1144037459110920220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 1008918473160163404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 6124958620587021942796) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 972880884343177248) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253509) (lf 98964972666932) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 918829986595913774) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1022407284762116108) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756268) (lf 7674566188674247294990) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805715085) (lf 15301910612) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530132) (lf 8043699249423435006004) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622509769) (lf 1022424877887946778) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326241) (lf 990888684977258516) (lf 3326241) (lf 3326241))) (node (node (lf 14563942553) (lf 1135006070465789980) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 1135026961187029046) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1022431476971077688) (lf 1859747) (lf 1859747)) (node (lf 3408215) (lf 7010510430214329516058) (lf 3408215) (lf 3408215))) (node (node (lf 10773132750418740527108) (lf 810742496564248620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 1135033563625783372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657385143260282928) (lf 990873291277369356) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 95666437472284) (lf 846773497975144484) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 548871) (lf 138547391594524) (lf 855775194974240806) (lf 548871)) (node (lf 10846928735012479320070) (lf 1035930180419797036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 139653278580820) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 6493992581253686394892) (lf 2056419) (lf 2056419))) (node (node (lf 11476885643) (lf 119855693643830) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 8043699246124900122670) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1022424877082640398) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 855787292823371790) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 126458870366213) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 9371927873127721943092) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 1022431475360464928) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391797) (lf 7674539171474529533974) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 1144016568389681180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685090993) (lf 963872580610719802) (lf 12685090993) (lf 12685090993)) (node (lf 909355) (lf 12617277534) (lf 909355) (lf 909355)) (node (lf 3408225) (lf 846766900636844064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 1135001673023848492) (lf 990910677089189936) (lf 1335443)) (node (lf 828759099802173604) (lf 1035945573582815276) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 121510062301381) (lf 1144040763551629398) (lf 121510062301381) (lf 121510062301381)) (node (lf 138554908639412) (lf 103363489021964) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 918828891447050372) (lf 102263507550266) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 1026940573485580334) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1130517865612050452) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 990874391325884436) (lf 3326221) (lf 3326221))) (node (node (lf 10256632912558071889926) (lf 1144052852743716988) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 125356808290358) (lf 1531963) (lf 1531963)) (node (lf 12913288357932669026390) (lf 124805576376356) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3277119) (lf 7969741119849947774998) (lf 3277119) (lf 3277119))) (node (node (lf 104464343318678) (lf 125358687567900) (lf 104464343318678) (lf 104464343318678)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 2056363) (lf 124807858077766) (lf 2056363) (lf 2056363)) (node (lf 3424627) (lf 792721501656055840) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1171591) (lf 125356003598382) (lf 972891881338503248) (lf 1171591)) (node (lf 26941055082509) (lf 9372080991117006307372) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415695) (lf 9372081019704308629600) (lf 14027415695) (lf 14027415695)) (node (lf 1024123) (lf 5903633721598635327502) (lf 1024123) (lf 1024123))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 126455917232180) (lf 3959840787) (lf 3959840787)) (node (lf 972895731106496662) (lf 124809334931478) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 125356002885660) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 15435726902) (lf 12685107373) (lf 12685107373)) (node (lf 123709890896033) (lf 1022424879364341808) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490125) (lf 7969930271034297679894) (lf 3490125) (lf 3490125))) (node (node (lf 15100813457) (lf 138553901154332) (lf 15100813457) (lf 15100813457)) (node (lf 1468220762288046086) (lf 1144026463994544204) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1957999) (lf 7969633027961332547596) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 7969849211738563002400) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384593) (lf 126455917215749) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 1008901980485500974) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513262256791060496) (lf 103363489062924) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16980484285) (lf 6125057700878335901710) (lf 16980484285) (lf 16980484285))) (node (node (lf 14027071633) (lf 138547525812308) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 981883680853753908) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687640) (lf 972862188551864346) (lf 123159866687640) (lf 123159866687640)) (node (lf 3260709) (lf 7969822183543728963604) (lf 3260709) (lf 3260709))) (node (node (lf 50029725442067) (lf 5637586972) (lf 50029725442067) (lf 50029725442067)) (node (lf 1432213954964701238) (lf 1135030259721961526) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1062975421309026468) (lf 124809335210040) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211609) (lf 846777895350632474) (lf 3211609) (lf 3211609))) (node (node (lf 95119098552483) (lf 9297969755648862617644) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027399365) (lf 1008923970718318676) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 990874390789013516) (lf 974947) (lf 974947)) (node (lf 8925921308) (lf 972880884611612708) (lf 8925921308) (lf 8925921308))))) (node (node (node (node (lf 548883) (lf 139646903238684) (lf 7674674293757002055728) (lf 548883)) (node (lf 127005338427555) (lf 7896125292435443646508) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 8265123247394833252438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 846773496364531724) (lf 1728691) (lf 1728691))) (node (node (lf 24740957888523) (lf 123151745204231) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510375) (lf 1008901980485746734) (lf 97318524510375) (lf 97318524510375)) (node (lf 981902380672499858) (lf 124809334865934) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3416479) (lf 103363623239694) (lf 3416479) (lf 3416479))) (node (node (lf 46731190509587) (lf 15436906629) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 9371954894725486215220) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053766861) (lf 120957017284640) (lf 139103053766861) (lf 139103053766861)) (node (lf 3424567) (lf 6789122477532624715798) (lf 3424567) (lf 3424567))) (node (node (lf 10805797015) (lf 126457528025116) (lf 10805797015) (lf 10805797015)) (node (lf 1548465) (lf 126456320131130) (lf 1548465) (lf 1548465)) (node (lf 109412288176133264657432618) (lf 120959030550590) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359083) (lf 6789149504627947126816) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106501) (lf 1144008872412823596) (lf 972880885953790008) (lf 106501)) (node (lf 3959808043) (lf 1026940573351362604) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 9298167939321234718810) (lf 130306155323533) (lf 130306155323533)) (node (lf 974903) (lf 990900779068473356) (lf 974903) (lf 974903))) (node (node (lf 9961448974183116652550) (lf 1008908580172857402) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 1026943872020512814) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 124809334915092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 846761402273316884) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044238822162438) (lf 94563637493788) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104749883086422042) (lf 112155823800374) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018385) (lf 1022424878693253158) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 792716004097916950) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 1008926169741606940) (lf 1318945) (lf 1318945)) (node (lf 1459208065340948484) (lf 9298167921729048674362) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1024109) (lf 124809335406672) (lf 1024109) (lf 1024109)) (node (lf 3375481) (lf 7674674284960909033504) (lf 3375481) (lf 3375481)))) (node (node (node (lf 139271) (lf 1135002772535476270) (lf 118759873036376) (lf 139271)) (node (lf 11068532859376786292748) (lf 7896017207143898185774) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13624729743) (lf 1144052859253276796) (lf 13624729743) (lf 13624729743)) (node (lf 2072827) (lf 6125012664882062114830) (lf 2072827) (lf 2072827))) (node (node (lf 5435957261) (lf 117656670355540) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 837768492375031860) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 1022405086678351898) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 7231862348601457147924) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 98959670804508) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021037) (lf 1008923970718318646) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 1022435874480783408) (lf 15101272225) (lf 15101272225)) (node (lf 3260753) (lf 6125039693076896153626) (lf 3260753) (lf 3260753))) (node (node (lf 11208532131) (lf 783720896786710572) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 9298122895628379537484) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114718439) (lf 6051198665889813790732) (lf 17114718439) (lf 17114718439)) (node (lf 3383707) (lf 7674737335355692335136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646761) (lf 1144013270325116980) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 1144009971319881774) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1022425976460066828) (lf 15101206729) (lf 15101206729)) (node (lf 14093884496544902529118) (lf 7231871352502177021966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 126458199195653) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1135006070466052148) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 124804905287706) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 936852086518841364) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 15301263388) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564847) (lf 139653278580790) (lf 1564847) (lf 1564847)) (node (lf 1108016365720846534) (lf 107764756799556) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 855787293628678170) (lf 3359067) (lf 3359067))) (node (node (lf 125906229436579) (lf 94563637575724) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1144031961552699476) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 846761401736445964) (lf 811059) (lf 811059)) (node (lf 8926167068) (lf 846773498109362214) (lf 8926167068) (lf 8926167068))))) (node (node (node (node (lf 1204357) (lf 810742499852582956) (lf 891816092124102704) (lf 1204357)) (node (lf 1035923583082487942) (lf 981879282807242796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124497688531386380) (lf 9371927891819419615318) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958549) (lf 846777894411108364) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 15435481093) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 1144009971320127534) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623812) (lf 1022413882368851988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211529) (lf 990900779202691086) (lf 3211529) (lf 3211529))) (node (node (lf 83418980732527781374738436) (lf 138553767026812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1135033562015170612) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520908) (lf 1022408385884373028) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3309881) (lf 7969714098252183502870) (lf 3309881) (lf 3309881))) (node (node (lf 12819112087) (lf 119852807913500) (lf 12819112087) (lf 12819112087)) (node (lf 1515681) (lf 8265105217603160948794) (lf 1515681) (lf 1515681)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707)) (node (lf 3375473) (lf 747685505382268960) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155205) (lf 95661135872007) (lf 990899682509619256) (lf 1155205)) (node (lf 11611234443) (lf 1026943871886295084) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 1144039664308437082) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783975) (lf 5903624714399380570126) (lf 17114783975) (lf 17114783975))) (node (node (lf 11745239183) (lf 126456319918087) (lf 11745239183) (lf 11745239183)) (node (lf 11879686289) (lf 1135032462100889646) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 1022413882503069718) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 6051252713483388846100) (lf 3195157) (lf 3195157))) (node (node (lf 963853893275631750) (lf 1144008871808172060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399583387) (lf 125358016397366) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457315920) (lf 124805710594086) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162439) (lf 855787293360242710) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164750401552) (lf 1144034160575987740) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 1144039662160953402) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389500973) (lf 124809066037336) (lf 8389500973) (lf 8389500973)) (node (lf 3473785) (lf 855787294031331360) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253511) (lf 1144009971924451374) (lf 972891875030270032) (lf 1253511)) (node (lf 97318390292621) (lf 1035926882019082286) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074081079438) (lf 1022398488668962828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2072701) (lf 6493974567954688507918) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 123151745449989) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 1035930180956667956) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288983) (lf 1022418280818081818) (lf 6510288983) (lf 6510288983)) (node (lf 3211553) (lf 990883187419037716) (lf 3211553) (lf 3211553))) (node (node (lf 10805780629) (lf 963869282075574300) (lf 10805780629) (lf 10805780629)) (node (lf 139100905971885) (lf 1144031961552699446) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 124807187726392) (lf 811043) (lf 811043)) (node (lf 3424597) (lf 7010483408616565243930) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 9371729710346070769708) (lf 12013854883) (lf 12013854883)) (node (lf 14430036163) (lf 1026943874033778764) (lf 14430036163) (lf 14430036163)) (node (lf 17114718383) (lf 846758103201513484) (lf 17114718383) (lf 17114718383)) (node (lf 3506559) (lf 990906277968871456) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1812045835) (lf 112155286749189) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 8043618181331607306286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 120955675107340) (lf 1728595) (lf 1728595)) (node (lf 115457101795695841518534718) (lf 747675609777618958) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10134659219) (lf 1144031962022789206) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1026938374864945204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844702937114) (lf 828750299010629664) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3457325) (lf 7674701299961603538964) (lf 3457325) (lf 3457325))) (node (node (lf 14698111123) (lf 918836583665713180) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866543) (lf 918836584202731578) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 114361826566224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 103364428546074) (lf 3490139) (lf 3490139))) (node (node (lf 125906229502117) (lf 125355868733484) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107521091) (lf 1135026961187029076) (lf 6107521091) (lf 6107521091)) (node (lf 2056437) (lf 6125039685380314759180) (lf 2056437) (lf 2056437)) (node (lf 123154362794012) (lf 990893084231794726) (lf 123154362794012) (lf 123154362794012)))))) (node (node (node (node (node (lf 548869) (lf 15435268101) (lf 103365233852454) (lf 548869)) (node (lf 8412526040113757855876) (lf 7896044227642150830124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663171) (lf 1144037459110920276) (lf 1663171) (lf 1663171)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651))) (node (node (lf 13624254603) (lf 117656670355510) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 9371783754641110941742) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1022413881966198798) (lf 6107619411) (lf 6107619411)) (node (lf 2072801) (lf 792711606051405838) (lf 2072801) (lf 2072801))) (node (node (lf 12013723795) (lf 126458467663877) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 1026940573888233524) (lf 34638441930803) (lf 34638441930803)) (node (lf 1126020867820241098) (lf 1022421579755667488) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260721) (lf 990906277163565076) (lf 3260721) (lf 3260721))) (node (node (lf 981886983751221386) (lf 125356808290332) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564857) (lf 1035940076964118586) (lf 1564857) (lf 1564857)) (node (lf 909411) (lf 14765490275) (lf 909411) (lf 909411)) (node (lf 3277151) (lf 990910675612794906) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204363) (lf 125355869380652) (lf 990896383437815856) (lf 1204363)) (node (lf 11879653541) (lf 8043744281021662281772) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 1135032464785244246) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980549861) (lf 936852085981970444) (lf 16980549861) (lf 16980549861))) (node (node (lf 774698310208405636) (lf 139646903238710) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 9298122879135705120814) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486509076) (lf 1022424877485293588) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 7231799298206673846292) (lf 3195149) (lf 3195149))) (node (node (lf 98966046916740) (lf 138553901228156) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 963872580610506806) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 1022425978070679588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 846767999477399574) (lf 3506491) (lf 3506491))) (node (node (lf 12819030159) (lf 139646433132572) (lf 12819030159) (lf 12819030159)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 1022431477910601798) (lf 1958059) (lf 1958059)) (node (lf 3539313) (lf 7674638256163890004000) (lf 3539313) (lf 3539313)))) (node (node (node (lf 188423) (lf 963865986695086126) (lf 972881985733853246) (lf 188423)) (node (lf 12550758539) (lf 1144039661221429292) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1144039664711090272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958553) (lf 7231790287708884205582) (lf 958553) (lf 958553))) (node (node (lf 1187857) (lf 1144016568994218042) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 837768490630168628) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 1022425977131155478) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 7010483405318030360596) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 963865983540641820) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 119852807913526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305049) (lf 103365905178672) (lf 15101305049) (lf 15101305049)) (node (lf 3342663) (lf 990896381692985366) (lf 3342663) (lf 3342663))) (node (node (lf 1319065) (lf 15436906524) (lf 1319065) (lf 1319065)) (node (lf 1026932878448541828) (lf 125358016462924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980484301) (lf 6493893502061884063756) (lf 16980484301) (lf 16980484301)) (node (lf 3391869) (lf 120958896832544) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384581) (lf 981883683739484212) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 95663149203502) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 1022413881831981068) (lf 6510223437) (lf 6510223437)) (node (lf 16980549853) (lf 7969714093854136991758) (lf 16980549853) (lf 16980549853))) (node (node (lf 11879456909) (lf 15435726853) (lf 11879456909) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 9298077846437966217268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509721) (lf 1022425977399590938) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178789) (lf 846777894947979284) (lf 3178789) (lf 3178789))) (node (node (lf 14564139161) (lf 1144013269854748700) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 1144034160575987766) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705543946405) (lf 972878681226281016) (lf 134705543946405) (lf 134705543946405)) (node (lf 3424599) (lf 747682206847385626) (lf 3424599) (lf 3424599))) (node (node (lf 1315075282931302404) (lf 7896017206044386557996) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 13490512069) (lf 1144040762880540748) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 6493929530858903093260) (lf 974965) (lf 974965)) (node (lf 95666571690012) (lf 7674638258362913259556) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 155659) (lf 138546786828295) (lf 990910676418101286) (lf 155659)) (node (lf 1324083581831888902) (lf 9297996777246626889772) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14698504331) (lf 138553901154388) (lf 14698504331) (lf 14698504331)) (node (lf 2056371) (lf 846766899294666764) (lf 2056371) (lf 2056371))) (node (node (lf 13624369291) (lf 119852807667719) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 9371864819434403758126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022425976594284558) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 936852086116188174) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 1144037459580928096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1026943872423166004) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020317460381850) (lf 972865487086747680) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424565) (lf 990876590483390486) (lf 3424565) (lf 3424565))) (node (node (lf 18143888187405) (lf 112155823800348) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090977) (lf 981886979388637242) (lf 12685090977) (lf 12685090977)) (node (lf 811083) (lf 15235252318) (lf 811083) (lf 811083)) (node (lf 3440993) (lf 7674584212968361459744) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 1144008871808172037) (lf 120958090985520) (lf 1597587)) (node (lf 1400875) (lf 9298122878036193493036) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 9372081014206750490710) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 7674701295563557027852) (lf 2023543) (lf 2023543))) (node (node (lf 918828891648401540) (lf 963872583764852794) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719405) (lf 1035947772740321326) (lf 3288719405) (lf 3288719405)) (node (lf 52232775720983) (lf 972858890016981012) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 6125012668180596998164) (lf 3162383) (lf 3162383))) (node (node (lf 10256777027746147745798) (lf 1144052852877934716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957909034) (lf 126456319918134) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576329145255452758) (lf 1022418281623388198) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3350935) (lf 990883187553255446) (lf 3350935) (lf 3350935))) (node (node (lf 104464343318670) (lf 126458199195676) (lf 104464343318670) (lf 104464343318670)) (node (lf 8338874188302428700867) (lf 9371927876426256826426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 972891875365814352) (lf 1663147) (lf 1663147)) (node (lf 3506547) (lf 846777895753285664) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 125356003614766) (lf 120960239239248) (lf 1237127)) (node (lf 11068262641749675245580) (lf 810743594062610478) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730823) (lf 138553902006396) (lf 16040730823) (lf 16040730823)) (node (lf 1040507) (lf 6124994650483552600078) (lf 1040507) (lf 1040507))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 1135006070465806388) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 138003474464790) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293463) (lf 990879888884105236) (lf 3293463) (lf 3293463))) (node (node (lf 3825475609) (lf 126455514513436) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 138546787287094) (lf 16980091067) (lf 16980091067)) (node (lf 15101304993) (lf 1022425978875985968) (lf 15101304993) (lf 15101304993)) (node (lf 3178833) (lf 990906277297782806) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 139653412798492) (lf 1335331) (lf 1335331)) (node (lf 179225160597510) (lf 8043744298613848326220) (lf 179225160597510) (lf 179225160597510)) (node (lf 1040495) (lf 990869992742436876) (lf 1040495) (lf 1040495)) (node (lf 3506557) (lf 990896382364074016) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646737) (lf 126455917879348) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 125356002951214) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 124807187365900) (lf 14027432137) (lf 14027432137)) (node (lf 16980353213) (lf 846766899428884494) (lf 16980353213) (lf 16980353213))) (node (node (lf 14027202705) (lf 139646903238740) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 1008905279020630068) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311374549144) (lf 1022435873004388378) (lf 119311374549144) (lf 119311374549144)) (node (lf 3309861) (lf 990893083023835156) (lf 3309861) (lf 3309861))) (node (node (lf 32437539397643) (lf 117653515976732) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819325103) (lf 1144037459110920246) (lf 12819325103) (lf 12819325103)) (node (lf 1099004218327990436) (lf 138003474743352) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227993) (lf 7674674281662374150170) (lf 3227993) (lf 3227993))) (node (node (lf 99517145063587) (lf 9371756731943835041836) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270277) (lf 125358687567956) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 6125012663782550487052) (lf 974931) (lf 974931)) (node (lf 9060139036) (lf 120958896865316) (lf 9060139036) (lf 9060139036))))) (node (node (node (node (lf 548899) (lf 139646432673799) (lf 828759094768107568) (lf 548899)) (node (lf 783718705347707014) (lf 9298077842039919706156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 1026940576169934934) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 7010555458514021908492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 24740957921293) (lf 123154362794038) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 125356003196974) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972369429) (lf 124804099981326) (lf 48933972369429) (lf 48933972369429)) (node (lf 3514795) (lf 990896381156114446) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 138553766936581) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 126459139489844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218701) (lf 124809335013408) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178809) (lf 846764700942467094) (lf 3178809) (lf 3178809))) (node (node (lf 10805797007) (lf 1135019264605519900) (lf 10805797007) (lf 10805797007)) (node (lf 1548449) (lf 1135009369000935482) (lf 1548449) (lf 1548449)) (node (lf 1958125) (lf 138003474792510) (lf 1958125) (lf 1958125)) (node (lf 3391851) (lf 846768000148488224) (lf 3391851) (lf 3391851)))) (node (node (node (lf 172037) (lf 810743599364210734) (lf 120958897029176) (lf 172037)) (node (lf 11745468587) (lf 1035947772606103596) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 9371954915616207143002) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523800663) (lf 990906276626694156) (lf 8523800663) (lf 8523800663))) (node (node (lf 1215997189231337478) (lf 125356808904762) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11879702697) (lf 1035951071275253806) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151126) (lf 1022401787874983958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7010456383720266088468) (lf 3293455) (lf 3293455))) (node (node (lf 118207768879251) (lf 963864884028997660) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 963882476215304246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018337) (lf 1022425978204897318) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260741) (lf 846777895082197014) (lf 3260741) (lf 3260741))) (node (node (lf 53328528777241) (lf 125358956036124) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459212463387459588) (lf 9371954898024021098554) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 893005) (lf 124808529166416) (lf 893005) (lf 893005)) (node (lf 3408249) (lf 7969822190140798730272) (lf 3408249) (lf 3408249)))) (node (node (node (lf 204817) (lf 1135002772669693998) (lf 14765490270) (lf 204817)) (node (lf 11068532857727317475340) (lf 8043591159733843034158) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040648847) (lf 16845865059) (lf 16040648847) (lf 16040648847)) (node (lf 2089211) (lf 7010456380421731205134) (lf 2089211) (lf 2089211))) (node (node (lf 3288604689) (lf 117656804573268) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 7896044232040197341236) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 990882087907393556) (lf 3440925) (lf 3440925))) (node (node (lf 10805780631) (lf 837768490630152220) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 125358687567926) (lf 12685058221) (lf 12685058221)) (node (lf 15101206689) (lf 120958091026480) (lf 15101206689) (lf 15101206689)) (node (lf 3342673) (lf 6493974574551758274586) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 6862972516317008347180) (lf 11476967587) (lf 11476967587)) (node (lf 14430052551) (lf 9371909871923351961676) (lf 14430052551) (lf 14430052551)) (node (lf 1958119) (lf 6124985642184786214924) (lf 1958119) (lf 1958119)) (node (lf 3408255) (lf 7969885240535582031904) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7379454317793767374980) (lf 1144013269854748679) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 7527109347266800336942) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206673) (lf 1022431474018287628) (lf 15101206673) (lf 15101206673)) (node (lf 14093884496544902529086) (lf 7305658328797149446158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111379) (lf 126458199597142) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1144013269855010868) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033349713947) (lf 1022407286104293408) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 972880883537870868) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707979) (lf 15435481116) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325167) (lf 138553901154358) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 124807724630084) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 936852086921494554) (lf 3391835) (lf 3391835))) (node (node (lf 99517413531813) (lf 963864884029079596) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167996995) (lf 1008926169741606996) (lf 5167996995) (lf 5167996995)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987)) (node (lf 5637373959) (lf 990888686185218086) (lf 5637373959) (lf 5637373959))))) (node (node (node (node (lf 1335429) (lf 94566925910060) (lf 936852088397889584) (lf 1335429)) (node (lf 1035923583015338118) (lf 1008900880974118956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 1026943874704867414) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958517) (lf 7010591487311040937996) (lf 958517) (lf 958517))) (node (node (lf 81000833945388945089052676) (lf 15436128310) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 8043744282121173909550) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544182333624451366932) (lf 1022418280415428628) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 83418980840614172431630340) (lf 139653278638206) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 1144040761269927988) (lf 3825655861) (lf 3825655861)) (node (lf 138553297944780) (lf 103365099675684) (lf 138553297944780) (lf 138553297944780)) (node (lf 3359035) (lf 990879889018322966) (lf 3359035) (lf 3359035))) (node (node (lf 12819112079) (lf 123151745450012) (lf 12819112079) (lf 12819112079)) (node (lf 1450145) (lf 1026938375267598394) (lf 1450145) (lf 1450145)) (node (lf 1941675) (lf 972885278296047684) (lf 1941675) (lf 1941675)) (node (lf 3408241) (lf 6789194540624220913696) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1220741) (lf 95666571755566) (lf 990906279579484216) (lf 1220741)) (node (lf 11745452195) (lf 1035951071141036076) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1135033564565307482) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114783959) (lf 6124985643284297842702) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187983) (lf 126456320548922) (lf 1187983) (lf 1187983)) (node (lf 797232803100295312) (lf 1144039661355647022) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 1022418280549646358) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227925) (lf 6125039689778361270292) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 95661135872028) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 126457528025142) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 828759095103651888) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211591) (lf 936852086653059094) (lf 3211591) (lf 3211591))) (node (node (lf 1297089471455658008) (lf 125359358738460) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 125907840344261) (lf 1135033562417823802) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315497005) (lf 15235514462) (lf 7315497005) (lf 7315497005)) (node (lf 3506553) (lf 882808891795603488) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1384583) (lf 98964972421172) (lf 120960238469200) (lf 1384583)) (node (lf 103915460059301) (lf 9297969756748374245422) (lf 103915460059301) (lf 103915460059301)) (node (lf 130855844003982) (lf 1022399588180606988) (lf 130855844003982) (lf 130855844003982)) (node (lf 1711436586065756268) (lf 6789122473134578204686) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805715087) (lf 123154228576340) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579221) (lf 9297996781644673400884) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 103364428587034) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 846773496901402644) (lf 3244321) (lf 3244321))) (node (node (lf 12416393365) (lf 981883680853491740) (lf 12416393365) (lf 12416393365)) (node (lf 1135011022429913260) (lf 1008926169741606966) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 882806688678707256) (lf 1876195) (lf 1876195)) (node (lf 3473749) (lf 7674566195271317061658) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 810742494550982700) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 9298167931624653324364) (lf 15503777987) (lf 15503777987)) (node (lf 1958063) (lf 7010429357724455305228) (lf 1958063) (lf 1958063)) (node (lf 3539327) (lf 990910676015448096) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1812062219) (lf 112159112134710) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 8264979110216524578862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 124809334849548) (lf 5839167571) (lf 5839167571)) (node (lf 1148555360443678910) (lf 846773496498749454) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403094675) (lf 1144031962157006934) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1035945574119686196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388194831515674) (lf 1022418281220735008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3506477) (lf 990896381558767636) (lf 3506477) (lf 3506477))) (node (node (lf 12550627467) (lf 102260219002908) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 7896125300132025040954) (lf 17114325179) (lf 17114325179)) (node (lf 909421) (lf 124808529936464) (lf 909421) (lf 909421)) (node (lf 3539291) (lf 990896381961420826) (lf 3539291) (lf 3539291))) (node (node (lf 6641602578041397330052) (lf 126455380361260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679563) (lf 1144034160575987796) (lf 1679563) (lf 1679563)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267)) (node (lf 15301050373) (lf 855787294433984550) (lf 15301050373) (lf 15301050373)))))) (node (node (node (node (node (lf 90119) (lf 15436144668) (lf 7969849215037097885734) (lf 90119)) (node (lf 1368103) (lf 8264979109117012951084) (lf 1368103) (lf 1368103)) (node (lf 1794251) (lf 15436906580) (lf 1794251) (lf 1794251)) (node (lf 2023635) (lf 7674566187574735667212) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 117653515976711) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 918829987132964910) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 103363623280654) (lf 5839151171) (lf 5839151171)) (node (lf 17047716064) (lf 7305739393590442262542) (lf 17047716064) (lf 17047716064))) (node (node (lf 14161207443) (lf 1144034161046044762) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 1035947773142974516) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820241050) (lf 1022424878290599968) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3309873) (lf 990910675210141716) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 126456319918108) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564849) (lf 9298077849736501100602) (lf 1564849) (lf 1564849)) (node (lf 1007727) (lf 15235514556) (lf 1007727) (lf 1007727)) (node (lf 3318163) (lf 120956614590490) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 125355869397036) (lf 855780692532379696) (lf 1335435)) (node (lf 12416524453) (lf 8265105209906579554348) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 1144039664040001622) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549813) (lf 972880883000999948) (lf 16980549813) (lf 16980549813))) (node (node (lf 918813498284261508) (lf 139646432886791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 9371909855430677545006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1022425976996937748) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 7674521155976508391444) (lf 3244301) (lf 3244301))) (node (node (lf 98966248267908) (lf 139653412798469) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 981886979388424246) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 972867686110003236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 7305658333195195957270) (lf 3522875) (lf 3522875))) (node (node (lf 855771900466610318) (lf 981902372551442460) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14161584323) (lf 1026940574290886714) (lf 14161584323) (lf 14161584323)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787)) (node (lf 3359091) (lf 7969786161343779700768) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 963865986829303854) (lf 120959031279678) (lf 319495)) (node (lf 6862972516324592599178) (lf 1135033561478299692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1135033564967960672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 729145) (lf 7969660050658608447502) (lf 729145) (lf 729145))) (node (node (lf 1140973581) (lf 125358016864332) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 963869282075590708) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1022431474689376278) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 7231844334202947633172) (lf 3211543) (lf 3211543))) (node (node (lf 2214797333) (lf 981880382318559260) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 123151745450038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 138001327194160) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375437) (lf 7674728322658879438870) (lf 3375437) (lf 3375437))) (node (node (lf 1319057) (lf 138553766936604) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 126457528090700) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980484269) (lf 846754804666581004) (lf 16980484269) (lf 16980484269)) (node (lf 3416479) (lf 103364831199264) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 1008905281637974068) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 963865983540707374) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 828739303894351884) (lf 5436448785) (lf 5436448785)) (node (lf 16980549821) (lf 990879888481452046) (lf 16980549821) (lf 16980549821))) (node (node (lf 14026940557) (lf 15436128340) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 9371864822732938641460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123159866687688) (lf 1022431474957811738) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173))) (node (node (lf 7969822190145161576596) (lf 102258474139676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672815) (lf 125359358738486) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099008066820260036) (lf 1022435875017654328) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490135) (lf 846773497304055834) (lf 3490135) (lf 3490135))) (node (node (lf 1315079680977813508) (lf 8043591158634331406380) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 846759202713157644) (lf 958547) (lf 958547)) (node (lf 98959536390151) (lf 855787294299766820) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 548875) (lf 138547525812252) (lf 846777896827027504) (lf 548875)) (node (lf 1324087979878400006) (lf 9371783753541599313964) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1679437) (lf 139653412798548) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7010510422517748121612) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 123151745204229) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 963865983540953134) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569923) (lf 1022431474152505358) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 972880883135217678) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1144037459715145824) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1035951071677906996) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977997) (lf 1022435873407041568) (lf 123709890977997) (lf 123709890977997)) (node (lf 3473717) (lf 6125039690877872898070) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635340) (lf 963882476215304220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1548473) (lf 1008908577555513402) (lf 1548473) (lf 1548473)) (node (lf 811051) (lf 1022424880303865918) (lf 811051) (lf 811051)) (node (lf 3490145) (lf 990882088712699936) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 1144008872278605868) (lf 855787295641944120) (lf 1597603)) (node (lf 3154485291) (lf 9371909854331165917228) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 1026943874973302874) (lf 130306960662733) (lf 130306960662733)) (node (lf 1040503) (lf 990896381021896716) (lf 1040503) (lf 1040503))) (node (node (lf 1171471) (lf 963872583899070522) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 9298140893534214635566) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 1022435872601735188) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 6493947549655459119124) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546404981246148614) (lf 94561624227868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751532957909018) (lf 1135009369000722486) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576329145188302934) (lf 103365233893414) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3547567) (lf 747680007824130070) (lf 3547567) (lf 3547567))) (node (node (lf 104464343285902) (lf 1135024762163740700) (lf 104464343285902) (lf 104464343285902)) (node (lf 1613893) (lf 1026943872825819194) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 1022435876628267088) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539315) (lf 7010591498306157215776) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 126455514513413) (lf 114361826525264) (lf 1368199)) (node (lf 11068532859376786292772) (lf 6862999539014284247086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027382927) (lf 139653413634174) (lf 14027382927) (lf 14027382927)) (node (lf 1007707) (lf 846759202847375374) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 1144026463994478599) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1144013269854765108) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 124804636852246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231))) (node (node (lf 5972959257) (lf 1135002771930857500) (lf 5972959257) (lf 5972959257)) (node (lf 103916399665325) (lf 139646433132598) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272273) (lf 1022431476434206768) (lf 15101272273) (lf 15101272273)) (node (lf 3211601) (lf 936831192174034966) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 1144052852273938460) (lf 2617548835) (lf 2617548835)) (node (lf 179226167271430) (lf 8265105227498765598796) (lf 179226167271430) (lf 179226167271430)) (node (lf 909359) (lf 5534689831825006821388) (lf 909359) (lf 909359)) (node (lf 3539325) (lf 7674728328156437577760) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384601) (lf 1135006071070359604) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 126455514578990) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 1022421578413490188) (lf 15101206733) (lf 15101206733)) (node (lf 9335178535360133824700) (lf 6789149494732342476814) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7674638256168252850316) (lf 139647037456468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 125356405850164) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 124809334964250) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162407) (lf 855787293226024980) (lf 3162407) (lf 3162407))) (node (node (lf 50029725442059) (lf 119852807667740) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564859) (lf 15436906550) (lf 1564859) (lf 1564859)) (node (lf 9003074083391570215076) (lf 124806918553656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277145) (lf 990893083426488346) (lf 3277145) (lf 3277145))) (node (node (lf 99517413499043) (lf 837764092583657516) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 126458199195732) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899)) (node (lf 102263641554972) (lf 103365099634724) (lf 102263641554972) (lf 102263641554972))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456412) (lf 855787295105073200) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 9371864818334892130348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 1035947775424675926) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 15301910582) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 126455514824750) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 1022405086275698708) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 855762000834707470) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 138553767010428) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 1135032462503542836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135155916) (lf 138003474546720) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227961) (lf 7231844335302459260950) (lf 3227961) (lf 3227961))) (node (node (lf 12819112091) (lf 1144026463994478620) (lf 12819112091) (lf 12819112091)) (node (lf 12416589985) (lf 1144016568389894202) (lf 12416589985) (lf 12416589985)) (node (lf 1941731) (lf 104460249186366) (lf 1941731) (lf 1941731)) (node (lf 3457387) (lf 7969741125347505913888) (lf 3457387) (lf 3457387)))) (node (node (node (lf 303109) (lf 95661135872005) (lf 103366441812024) (lf 303109)) (node (lf 11611234467) (lf 9298140892434703007788) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 126459139801178) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 990910674673270796) (lf 8523800631) (lf 8523800631))) (node (node (lf 1215997189164187654) (lf 126456319918085) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11879702673) (lf 9371954891426951331886) (lf 11879702673) (lf 11879702673)) (node (lf 103367511405016791359471638) (lf 1022405086409916438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 7674539170375017906196) (lf 3326223) (lf 3326223))) (node (node (lf 14429659287) (lf 125355868651548) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 981896874993221686) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332689952801) (lf 1022435873809694758) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293509) (lf 7969822184643240591382) (lf 3293509) (lf 3293509))) (node (node (lf 53328528777233) (lf 126458467663900) (lf 53328528777233) (lf 53328528777233)) (node (lf 1459212463857246212) (lf 126459139539002) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 892973) (lf 120960775381080) (lf 892973) (lf 892973)) (node (lf 3424633) (lf 990893083829141536) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188963496839135236) (lf 1144009971319816197) (lf 990910678028714046) (lf 1188963496839135236)) (node (lf 11068532859376786243596) (lf 8264952088618760306734) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130855844004038) (lf 138003205611608) (lf 130855844004038) (lf 130855844004038)) (node (lf 2056411) (lf 6051252710184853962766) (lf 2056411) (lf 2056411))) (node (node (lf 5436088337) (lf 119855693643860) (lf 5436088337) (lf 5436088337)) (node (lf 837768498751226002) (lf 8043618184630142189620) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 1022408385213284378) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 846767999343181844) (lf 3490077) (lf 3490077))) (node (node (lf 12416393367) (lf 918833285130780700) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 126458199195702) (lf 16980091061) (lf 16980091061)) (node (lf 1013430876934635680) (lf 124809335144496) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375445) (lf 6789122479731647971354) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 8264925065921484406828) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 9298140910026889052236) (lf 15503794375) (lf 15503794375)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023)) (node (lf 3441023) (lf 990900780410650656) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1138699) (lf 1144013270459334708) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 837765193840148526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 972854491970469900) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902398014) (lf 7969741115451901263886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422724115) (lf 1135024762768031830) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002698) (lf 1022408385615937568) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 120958896734228) (lf 3375405) (lf 3375405))) (node (node (lf 10404368996933625331722) (lf 138546787041308) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 2089151) (lf 139653412798518) (lf 2089151) (lf 2089151)) (node (lf 1071983720075411622) (lf 108864268427334) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 972880883940524058) (lf 3440987) (lf 3440987))) (node (node (lf 125905692598437) (lf 981879282806997036) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107537483) (lf 125358956036180) (lf 6107537483) (lf 6107537483)) (node (lf 111830139851395718072385586) (lf 7674539165976971395084) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9060384796) (lf 792724800190939174) (lf 9060384796) (lf 9060384796))))) (node (node (node (node (lf 1138823) (lf 837764097616855084) (lf 972880885416919088) (lf 1138823)) (node (lf 11342766245) (lf 125355868979244) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 1035951073959608406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389566549) (lf 7231952416195958210572) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000834017446539126980612) (lf 138547391594550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 8265105211006091182126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623764) (lf 103364025933844) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260681) (lf 6493929535256949604372) (lf 3260681) (lf 3260681))) (node (node (lf 810731505810817156) (lf 139653278580743) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 9372080995515052818484) (lf 3825655833) (lf 3825655833)) (node (lf 138553499295948) (lf 124807187562532) (lf 138553499295948) (lf 138553499295948)) (node (lf 3391803) (lf 720658410059857942) (lf 3391803) (lf 3391803))) (node (node (lf 10403111055) (lf 15301509148) (lf 10403111055) (lf 10403111055)) (node (lf 855787295642878112) (lf 1035945574522339386) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1958115) (lf 1022435875822960708) (lf 1958115) (lf 1958115)) (node (lf 3441009) (lf 846773497706709024) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1351813) (lf 837765197128482862) (lf 990910677626060856) (lf 1351813)) (node (lf 12550791339) (lf 9371954890327439704108) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1144040763820064858) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781975) (lf 6493920524759159963662) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171595) (lf 1135009369605242938) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 1135033561612517422) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 103364160151574) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277077) (lf 6493974571253223391252) (lf 3277077) (lf 3277077))) (node (node (lf 1677910037) (lf 837765192095219740) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1135019264605519926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457250336) (lf 1022418282294476848) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 972880883672088598) (lf 3227975) (lf 3227975))) (node (node (lf 1297089471455658000) (lf 126458870366236) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 918844288368394372) (lf 1144040761672581178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980484325) (lf 5460875833932270125068) (lf 16980484325) (lf 16980484325)) (node (lf 3187075) (lf 891816091050360864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 837768495663366196) (lf 120960775340120) (lf 1646727)) (node (lf 95119232770189) (lf 9371756733043346669614) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855843971214) (lf 1022401787203895308) (lf 130855843971214) (lf 130855843971214)) (node (lf 1711436586065756268) (lf 846764700405596174) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879456911) (lf 123151745449991) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 124807187480602) (lf 5973385241) (lf 5973385241)) (node (lf 3277089) (lf 7010555462912068419604) (lf 3277089) (lf 3277089))) (node (node (lf 14563877013) (lf 125356405587996) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 125358956036150) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1022424879901212728) (lf 1892579) (lf 1892579)) (node (lf 3490133) (lf 990879889286758426) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 6862999537914772619308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 9371954907919625748556) (lf 127008023044291) (lf 127008023044291)) (node (lf 909393) (lf 7231790286609372577804) (lf 909393) (lf 909393)) (node (lf 94566925828124) (lf 972865486751203360) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 9597722763) (lf 112155286749191) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1026922981299273774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 124803965763596) (lf 6107603027) (lf 6107603027)) (node (lf 17114833121) (lf 7674638246268285353998) (lf 17114833121) (lf 17114833121))) (node (node (lf 12013707411) (lf 1008926172358901850) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9298122882434240004148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 1130504672277626912) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522861) (lf 7969876226739257507860) (lf 3522861) (lf 3522861))) (node (node (lf 14698111115) (lf 963872580610506780) (lf 14698111115) (lf 14698111115)) (node (lf 12819341473) (lf 8043699252721969889338) (lf 12819341473) (lf 12819341473)) (node (lf 893027) (lf 118759873077336) (lf 893027) (lf 893027)) (node (lf 3162463) (lf 7674737332057157451802) (lf 3162463) (lf 3162463))) (node (node (lf 8412490009117514285188) (lf 1135001672419295276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980291) (lf 125359358738516) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 6789122472035066576908) (lf 2007251) (lf 2007251)) (node (lf 15301910556) (lf 936852087726800934) (lf 15301910556) (lf 15301910556)))))))
set_option maxRecDepth 524288 in
private def p34233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15742b5456f8aba15ba337c6530cdd4636325918ca317192c8c5514f8cae453a10bc04f042d1a263448016811302242d743ab87c615841d58614a32b16a412282430c2a464e245848d006146462d485a7011e44828c7cff3201e0c3c798518d8c9e19445d5518b8c9e19346204fcd80a2132a77ec63518512afe2e88abe9c5f38bc77e818d1f9946261f483ed0759461e0c3818d1bf142de784818d1c7141ee32590b68e3b42ec150465f8c96197a34bc6970e391c3e38786fb8f461bea7aacf551d7e062c6fe4f53846641ea6fdcf531bf6062c75e50f5890a149c27c465f8cbe19d687a8674a30b149c3395183a30638040c58f58a307061c0c68df2a16f42dc38e44bb897618528bcc65104660d84196480b831a202a857d0af0bed028602b917901411ab608b880a8163010c3df86ad0161460602180b08d3b1ec434e8056a2c7015c8b181e2a2ff055c03a517d898206ba8bdc7690d8b1efc36247a98f8e1ea42fb516ba2d61b2235dc7c10d7545e6352869aa2ef1b740e151758e0e1e1c35a517381e604b2389c7b90e251eae3dc87ab0bed1c2e3e3870a8edb1ec43b651718db245be3df86aca2db06ec3b6916b8f621b728b4c36116f11a963e086a481d3058c0748074a2cf0d8c1b28a70920703ac03a49019206240403a51658eae127a8b1c6e70d351a7e02b869f0edd458602582a88dd31ec4374515f923a248403a515d81c201d28adc16500e91976834861f0b0219728acc2d505a644a28abc7270e5e1df284ec65106c619da3b9d09d0ee51d963dc8764a2ab03b403a50b58ca205c485a51018e5e1c9a3e8c65106c6440233ac7d10e3a17be32686750bde0cb28a9d0a30f854546242852109ed453e2d3860f0a15453620385aea29717742d7506587fa10f2831c65920c60d1483282d305aa44b2368c7bf0da1452636f912b8d3e015a831c6590b5a090c12290628e2f1ec438b471b8f0e1c6a37bc48509691a5e34b86f68f2f173433945938f2e164a3e2c6590c260b4c16a912b0a191a4e34987c4a28f196411f836d0685423e061845c8cc7193c3ba8663211d44e689c8764a28b196411f837b0bb60cfc304867c8cc71dcc33986970bca198a891c7d30ee5423e32784fb09f2162489146798c9a19e23c7c659211d19de31b86768eeb192c3e887d50d2e1a4c3e1877522891a5634a878ea28b13ec27c85810bce19728a1c6710d0d450626b84b489d70aac1cf44e789ce01c4275511f8cb2447a89fc65906e219f289ec659030241ca268c2110551132e2688607099544ee2e8864d0c6e0d9c33a51398f721f5a89bc409080a00c289ac55f0baa0f8431f857aa2670ff488b5131843e15a210bc55f0ac6085a3c9c6970f26164a3bdc6950ef544be3e38774a25b1034895c40b006144a620183ff0061449e339909ba1361dd2892c3530b8e09e2891c5ed0ce544862b085630061447e1b783468e931e8c3a4511d82fa00c288dc7c50f8e1e7288cd0670f35445e2e490daa22b1734889c64d0ce944462ae86250b7e15a2887c1db04394436061823f06f20a92885c23f054944262ae85c321b5441e87a87d0a20b08bc156828ca20716942d0834d067d1e563ca8592a2030b1c19650ff84660b1c19a50fd8b6643ee325865ca1f3167c2ca90f88ce7193433950f98c4a15a23a3c4f708361dcc3e98746a1ef1dcc87ac7d30f851c063d18700a1e708542eb8218a1e3013c10a85d721791a7e3cc869e860700fc10f81d304010be617c86010605029601d8269014943be35d87c10db543b62448506a1d7033c0dc40ff820203fc30a50e9859a0cfa873c6090c261322872c03d02ba01d2871c1d303fe07f431482fca1c3074c0ff50df8442087c13c50dd87ca0f9c21e50db8cb208e42d750d98baa435e1fe85aea1ab00ec13984330151433602790cca1a7013c1118074823f03f408f50d181fa057408f50cf846a172420085aea19b086401783e2a197157c32a863b0c29432613790c0a18f03f4179811ea18b430405385c904f1430e1c283991f41430601d80a48dcf1f0437350bb809e42ea85ec21f217942fe1c18397071a405a85ec04f03a6086285dc219003a01d285cc04f0442086a1e5c00f000e000402b83cb0d321cee3df873aa16f1a5c331c7c30cc542d619985f509f942ce85986630f861a5c38e87a7065a163c2fb50b38afe160c858c5f7065a42be3d587b90e4142b60c090ab86de425a854c0fb0249421632b9084a14f177423050a582f605fc01850a38fa61c72850c64d058e18dc19a90810ce9427e845853aa13b1f4c3c4509b8d261f52284c6570a114186830850ca1330f6c0185041a082388c20a9042a12f196411c834b06851c7e326871f0e4a1a4c34a87d50ef619cc2c484faa12b16f483e50938b8e0d6413e5091859a0c022b3c55d0acd423e1a083430c021674337508d8ca61714200866f0bfe142a845d0670f1142261dd8030a10f195c2449085880e141283ac65720e9420e31085bb0cbd42063ea907f8f8e1c7a83ec09904a941ee161832ca0f319343b987750d2e1a4c3e187d50cba15f433950778d5a1efc3a65075880e41ce244850ca0e319342e8822f0cea164c3ea87958f8e1e52837c6190b72197a836c2c7066541ae1698218a0d3193c23f84f6a0cf1f4c3e850658a16184c1a250638a16418624784910061) (ReplayFast.packedGroup 6 0x184c2665269821a00c2933c233052141861f29060a4cb08dc2d75263839e078a930c26503fd497e3328625078610f21dec567077a418292ec5bb0cc1496e0af8126a4b308e41a15257a20e198292ac2d50689494e26b811724a311f424f524f81c602b2926c6bb0d8d492e0f09094a4931c341715247822e0b8a922c61921f9490e30f9198a48307841d7856ea47f026408b8190a47b01a4090523b821e0c6c17e52398baa48de31f83e10ae548d616087aa8cbb11fc317865ca4670d2c8f052318c3e43f2917c235054948b611a85aea45711fc27c522983f60c028cac2cd232a43a2913d09b09f5466e314919aa44b09fc21b856ea447127c3ac87d4a44318fc30a521f88de474e1fe85d523a548762e0921b8c52159a90cc58d09ed485e2ec867ca42b01fc01851e98bb647a2904c36d2411484e31090faa423136424d520f8b4a4742906c1fb0ad1482e12283428f2708bc3c95209847e4742903c62121f9481635087c2a40745240dc52018d3a1ac28ffc07323fb01bc27844b9879212e28a0c47d228147ee2d6827ca3f30b1c19751f781c611028fac223043547ce1ee8030a3e301a423c51ef859a0bf28f6c3870cf947ae13885aea3d30dd433e51ab88fa46aa8f3c1fb0b8615ba8f2c06909e1478e2c090faa3c308e419f51df859a18528eec23106650b7639c875b0f56127c16e8648a3b718bc30c9078a3b308e48e851d7810643028eac47f0cb9430e20090c2a3a70f8422b51d1869243a28e7c3a7077d471e1b6919ea0f341e427b85810b1246e232ec61f0cba41e427b87d5238d47363c587890d26419c87d91cb8afa19ca8e4d06709ee471e2c48672a38b009c16b51c3879215ca8e0c77b09f146e68df86728af315cc2bc85950bae44c48dc8214a37f441c87d51bd8bae15ca8ddc1d703f946e60e98568a36f43ec8dad153065d46ce3b386a28173090405c82a4a36344bc27b51af8c3e43d28d6c3b10e5a015a8d5c4d909650ef62e083bd0acd46a611f82a8a2a316fc8a851a78d261ed28d2c2a5054e08f410c51a38e0e1a6a8d0c15d0245467e11f833ea33b16542b3519b83f60bea8ccc5bb21f5197689786930cb9465e34586aea2e704bc3628690a2a318942b3510588de0ff422b42b7856e0ad403a50ff87ee1e9a3b9c7730a7943d62dc90faa18f08cc86350e3880e144428250c7a1f6454c19850c589ba14ea861c50f0a0942d615d82b900e942ce39c8776a1431224282506d84660cd22fdc55d0ace15ac2fd8629044a16bc12c81fca0d31d9425944598b461162830c3a307c53d4e1fb9068814300cc05047478c9e1d1a3e9c64b21651f1e1fb90b48cbb192c32e47c18cae41823dfc03f21c51ee601d90c48f6f0d8c85047b18ca23d4a3d7c04522e51eb632690f48f4f193c8a847a38b9e4412268c23d09a11e861b090fe8cef193433b47998736430a3c8c15d218d0cc63288330823300d408c41e5806e07920f3c03703cd078e01b81e2876700e41d943b180720ec21dac0390769027e019809e813700cc04d409d80660272097c045025d04b6022812c826701140994131808a04c2095c0450255047601a811c8167010c05940b7808602da05ac04301690836023820c841f011c107420b808e082a1dbc039076d07a601b81e8823700d408d47618ca241b21e6c04907990f4602483d0879f01241e747598f8e1d62350c7d30d411d4e3e987608d1b1e6434647358f321cd2379c7990de51bae3cc86ea8d531e6435447058f321c12359c7990d651d063cc87528e7f1e643a046f18f621bc2364c7b10d911af63d886bc8e5f1ec439f46ff8e5e1bfa3b3c7910ecd1d7e3c8875e8e971e443a546d78f221b5a2c9c7a30b251e1e3d187a08eb71ee43db470d8f721c3239cc7b90eb51cb639687388ee31cb43b847558e5a1d523a2c72d0e891c1e3c387068deb1e1c37a46ed8f0e1bb2345c7c10d151cce3e087328d131efc344477f8f7e1dfa394c7bf0e511bbe3df86ee8bef1ebc2fb46a38f5a17da350c7a70bed015e35180568d371a8402b46998d36015a348c69900ad005e34880168d1b1a3400b468f8d1e005a345c68b002d1c9e393872f0fba19ea196c65106590cd63288334865f194419743338ca20cca330c64b0cc141be325906e8cf7193433d44fb8c9e13ea27fc64f09fd13de32784f689f3193c27c44fd8c9e13f28c4c5612311443e027910ea1e3087c87850f3809e43ca052c0e5014944c62ae9130a24b08e4892510d8bba4432839c65720e543b632b90eca1d3196487450e1843e4382868c03d21a1047e01e811ea1ab039c86a4215809e085210cc04f04310876027821c87c701441f1467d8caa19f210dc04f043507fe01f81fea0d7013c83545078cae141a1a3c659068d143632b850c8a0b195c282450b8cae142a846c513211902ae01d80aa814f00ec05341df8ac6077a1d6c5610759049601e8124824300f4090457b8abe15ea854c03d215104ee026813a815300ec05440ad807602b2091c03d0245049e01e81268ad315742b4456d8aba15b22bcc55f0af115de2af85768aeb157c2ba45738abe15ca0fec03f03f9081601f8204840300fc1004203807e080a1e0c04107810efe02083be878b01041e243c380820f0a1e3c041078d0cfe32c833e868319641a043438cb20d0a1a2c6590689420e32590828ad7)) (q (ReplayFast.packedGroup 6 0x157c2b193d127aa4e8497582d9004a0864053843127b232f43238cc8a7b34f643238d5aa7b301146b38daf1b3e34dc6a9814301b200e4187935aa7af0d6468153d582a603ec09053d399420b7c68f53d180de07d409353cf8a924b429e6c431014d49d693a81e8a79700e401b8d22a2c7073c8b153c99942061c66f53c7819e035c63a53c3886e0f129dcc5c70bfa0d64337860f277215249e1843101ce4aa494a8516a78b00d401c8ca4a78716a41cc827ca7730e649dc53c198da063465053bf803e016405353bd8b3e169c22b53bb85e64e5a9dcc359275d4ede6be85391b0136d66da8d0f1a3214cc6854db5a76e36bc29a8db4a76f14e429b8dbaa76b32bc29c8ca8a767178464d53b19a16178467c53af9afa17846a153ad8d9604b29d5cd07030e338a9d4c5930e460cca9d3c5e11aad4e962ae855f18454e8e2ae855f13894e860ad8126a73f0514256917b825a45ec270539d81fa04929cdc0c722554e6696f86d8a72f15742b1936aa72b35ac3238db8a72700940535391828204b29c7c55f17dd4e36302860f09994e2e05e845ca713157c2b18218a70f164427e538582e24e0e290848509f14e062ae856107851f8e3f187e500e94dfe21583eb07814d9601e9364a6fb0574093537b8abe25829bcc3eb01ce10b423c537798fa063465953759a2a31f40c6818919664cec67752d181ce4b429b9c69d2699468e8d182b0a6e305fc0bd9120a6df167c9b6c5a700960144230536b844e08029b4ccfd19ea0b7c64b53679b5636ec2578cce8223044416282e2a6cb03f40409120a6c7189433753618b9a18bc889520d8c5248329afc5270a462e6a9aecb990a4a2e9234fc69f09c14d6e34d871b06454d662ca859d05494d5e2e18566a5630564958535582b213041f484eca6a70e8c1e15351880e11729a7c4c5098e18529a6c6dd03814d2e1118218a69303ec0a9813aa68f074c0fe534585163fca9a1c3030ae94d061698243067d3d867b08e0d03163b4299fc5c1077615ba99ec5c904fd4cee0af811ea67338ac7f7824b204547de07591f6a66f1374317908ba11614f299ac04d009606c2998c1810f8a4cc2999c4010a1e1422998c181265e0d1a3e2c6130f894cbe2d68243048a1f02996c63722254c7e2008504a62718fc8ca53078f6619224a4d0f709f925064a08951129218ec4a64949928225444a3c5d9227d1f16286840d0f8925062e6894112921a144a785b3263e251c20393072626184c9965313880e1a144a7931321f61f0c833911306be4cb43f187e5091e12440c0834704860914018532d8302143298fc94112921a144a785b3262643ec2e687c320ce461498f532787c218fc26451858c6a46128bbc69d22ed4c862e1827ca63f251491c894c929744f40c085ad068d250698385cd264e19cc3ea8693248a253c3428949069a1a044a8862f0b9a4c9c33987db0d2a252c312931f12821194990853aa64f14949938944a63f171498f866ea65702041a1532983020d02993c523128e122499150d98abe4362992d1010fba444a991c18125294c8626e8942a63f18bc3428949262619942898943128e137423f85230f2e1f5c39c849b075e159c4a5531d8e161ed298dd1130b160cb224ac70d0eb61eac17184950c914c6631f8572a62f0b04350531584620cb2989c61b12854c4613c827f0576029a987c46f20c94c3630482faa6170b3484882fb02ba0482984c1fb0b8609e23d2c6ff0f494c1e31b893ca117422c3395119a23219ca906c5c324194c1653b930386c629928cac65923294c0630f90faa5ff11e40708460826b00ac012813524d94bf616f81e2820b04ec08381050c294bee1e886b78e8a1ada97cd2df0d214bde24c92f581e60472979c5950b461102223c4470b3610fa978c43b085216ba977c2d304860d12976c11906461c6c36052eb82b60482974c2df08be078c973c6ed0e6d4b963a8846aa5c7055c1118328a5c30c4c10750d787860efc2e090d6a5bf1b1409552dd8066034c34852db8b3a16b422152d9831a046a96bc0f5030e046a96ac7450d9d117e24c83a10761116622c845e9e9301240228f48a57b174c33e46e5a57a1b92969c0ed08f14b462188478841704ac008820aa59f16542d18442a59b1cb436152cb8d8a1eba964c59b0b5a09e2963c325073d4b162e384338c4e19ba211c423086616ba961c14b01e612bc09752c18a9e11e295fc10901020ce40c252bd8dde083295dc1090c294ae6079811aa49b046c92687aea56f075c10052b58a8613a2959c21f04294ac6260813aa55f153c27852ad81fa0482955c0f50316046a954c081014d4a9e37686c0a54b0c3c0e7820ea54701e48c0809d0d4a1aba950c119249a04b294fc079016517be328929d0b261c8c3ec85eea53b17ac2f9929ba2264a66840832ca52f020c07380a6a52b101c2865099a32649b4264813921314a4e1128200a523089c0ff528f828249ec07c86b10d9204b2946d12b00ae1b2c3a2812f00260f42945c48909994a2629391daa50f414c82585371f854a162928527185d4a0e2be9112a5031a843d9527f81f204aa93ec0cb01923e9293dc07d230149e606b80cd1cb549de01a8039006e3b4a722c0350072391293ac6ed0d3549ce66384ad1b6949c6242847d17f949be30d861d15e9469e8d390fca4db464c266526b8c12) (q (ReplayFast.packedGroup 6 0x351c36780c5019e504c06480751c2604ac73e81650d8e403c35d811905b20b7c7f190d503fa097c22546cf81623e7ca24901d004a3b74367946b831a384c810945981ce4f32a24d4311dba00d40588f9f01ae500c36e94491e62040c09c8f67030e06ec29884e6a893012476e8035286202c47cf80d70d221b143d784b120451b3e02494311dba00d405892031f3d02c6811946b203651247989459203a058ca188edd096202c41f6901907420f443a286cf0f5d02c625880450042006c9f780751c26031406e92dd079602c473e546ba8923cc40229459203a058ca18802100360fa49f780751c26031406e92dd1cfa45bc03c9180a893058ca35901b07d21304a2484eea8d7516480e94311dba51a60818f67006a066473e80cd2806519e358927aa8b30fbca2c54319dba052480781472861519608c92df0d71518e2a3816309e151860738431252e1ee2a2fc499285a10dc80c4281818a035c9548431203909de13b859d0501517601081031ece061c0c58f9f1c2605549f7545b81ae061c0a380f1093214e4877545982c603aca00545780d20ca2a0dc0c928355156069901ca82704a4010801b0056031403a816502c6403c8c78f9f061a08540649412a8a710c48105451a5aa0f42a27c3d10e8a1b3c096544d84be4bc4053438387060654917544ba4ea1b62a24c5472041511e70984372041511629a9022a887062ca11544183fa4d5c100543f8316384c071943d886e029aa1dd4371c254e669cc81b8a873008400d83eb120550de207943581c6029aa09d4131cf950ce07190c0a8630e6c7cf542f814e384aa16c499077e4062a15c3a307ca0efaa14c3ed09d1509e069841501395096323941ea84701ec04e54218c7a485aa0fc39b201d507638d86cca8374074a0cc44f1cf9505e2cd8460a82b01e40639180a8270a6c80b5411820604eaa07c07f01b6029aa06c44f20360e84a05c4b107a150261f7855109dd501e04087b8a80b03f49f5540380921a72a00c01b004201d29ffc1d705ad006600c801f00e94ff607f8120a7f701a403684f0a7f3011490151ad886e0efa17ac049074246b2174c2e904010bae09182eb05ea18529fbc5d50ae94b5e0a392d6a1a30bc48684085810602142d753f5806a070c36d86dd0d761a74004811aa68f087c9a34ca1806a32829f9c3a107994fc606d90c0a7df00ec07180748897112c22885aea5830fbc96052c587420f441d887330e790d6e1ad92c48533114c22a85ae852b0a5414c85ae88bf01b4398845f081e029a9f6c4af0259095e07a82df0231027e125809e849b09342c18256a7d7057c09053e9839e079a9f3c2270ad14f8e39f912b000a0f429f0c0d526e543be0dd90ef02354f7e01c912aa7af0fac21583bea7a701f405953cf85ea4df29e5c6270c4a08029e2c08722414a3e064928ea77333b429c8ce69ab74f4c6ad53b38192323a9d7cc970296343a93ac73b0799437e09f80f30255337e1858322998315742af8b14997b053c0a38cae994344ac35f811a84ff49d4650827f0b8e0d642fe866f279e4eba13fcca10c220d6413f85fd197a4ee413282fb27464f246ad925b27bd328613f8cbd06b24e8c28accdf031231b213fc3590b52171c650851504fe089413e45158b8e16a41ac8ca121be01bc035805d0ac215742fe866f24ea0f0c65e92a926ca103c28a8431278a13c466082251afa34c49db80d7008e4ecc0a392e58d3a4b92660c06f00ba16a49bd90b504f132869b7855d0b8e17f41ac93b90b5218442b193d7194201a407293e09943171c1ac93b927ae15842ae85fd0cde49d41e18cbd036616a49bd8075027a4f8c04092a926ca448428a810302ce139c25392a9086209949e59365194233046be804527cb035c9658690a7c7171c1ac93b90aba17f42d486110ac609fc10082fd02be356c9efc6471b014dee01f803b04fd49d665e93b90b8e17f41ac866f0b5218442ae856300be019c036807100e64f7c9eb927526f64f8613f8201255a0bf29bdc26526ca18442fe82fb1ab64f4c9bd5275a7ae09246ad814d27c2099404092a926ca347c890843708624f149e981031afa330406b804524e94f8695693c0a7af16a4308855d0ac617f413e827926ca4f5a9efccbd0b8e17f41ac866f0b524e8c9e493df04fa01b46a193e1014e10c42f08d7ca7c301c40128120a7bf0d6465e93a3279201c49dc85fd0c22337c0c48c6d04ca0bec09353dd819e4da603d809a997b0d649b48cbca5cf15742b19292997b15742e385fd06b219bc65e854525ce4f6c30893b905fa16a42b1827923fa08029edc15f09e14b9e2ae85c70bfa0d649dc85a90c22158c036807100e64b9c9b4827d04f2029c100802527b3048417e5369873a340a973ccbd07d201cc2b0855d0b8e17f41ac8d3f277216a43088563081e4f6417e820104f20e746838d0926d233d41d0824903d24b9c1d953d98b8e17f41ac866f197a151427383e927aa181430784d2a7a303640658c8e9a7f0fb41e14cbd8b8e17f41ac866f197a4ee469f93d1073a33f29e8c5c706b217f43378cbd27a234fa9ebc2fd04014f461ce86471a1d34fe2d4855d0ac24f0c13e4cbda7ae0e7430885a906b2171c13c827d0aba4ee42fe866f0ac632f417e820100e64f3c6c086471a7e17846b14cbd8b8e16a41ac827d01c609e49dc85fd0cde) (ReplayFast.packedGroup 6 0xe0c93d8e7c870702c407d8f3102c23e7c0a0804501ae1a441c1901b01fa3d9c17a8e130042006c06d83b1203e057c1dbc3e900e90ec607880b101f63cc40b08f9f0282011406b86910d8a1b3a1c1c0b101f63cc407881611f3e050407e8f670d8a45bc39d82f51c26035c010801b27da407c0af927b1cfa036c03a83ed27e6406217ac1890066035c140c14127f10586058802102b60584a0093ef1c2603f47b380fb1e62037473e807b0066031402291810d62408434e8145203e151c9ed4161816203ec79881610286507a0b0d425203e0fa480d83ed20320e8405880fb1e6203c481184b1289d02c607880250042006c76e8035286202c480f816102063d9c140838302aa0ec480e80eb287201d480c83e70932406c02482f51942103c0c5942e876305841c181550162407c76e83b1093240641db80490086406c73e83e501ba50021dbc0251dba05840818f67070602c480f83b109324064810943f050250c401a802d0d321a941db806d01c650b470986ab881e508a1dbcedd004a05840818f67070602c480f83b1093240648109431050200d4348916f287a384c03d9181286d0ec61c1828102c2040c7b394311dba00d401283b128ba062c0368e13204250d40cc943d081e39f480c80430d321ccc1db43b182c20e0c0aa828128623b7407880250042006c650811b0092010c003800b0d7e406c73e86a90e6a037403a83e52032509ca1d83b087070a040b081031ece02c480f94311dba3e7c0c38383203a14e4355901909324fd2355c53902063d9c0c380f121de14e40818f67030e00d435583e52036351602491768d57408429c81031ece061c016942d28be103c709807b013a117e355875508d50e0e76e816102063d9c7cf8187050202c480f9431006a03c401683831c2601ec92683eb08be1a6465086a51a8a50b2926c2810162407ca188edd01e249321c1cedd02c2040c7b38f9f030e0a04058901f286203c41c1924da0321264650845f8092010ca0c901a8707039c1c1428182c202c480f8edd005a0a0424c90192042117c7cf80d7019e407470983eb28bd117e062802502aa50e4a1e9412850303140b080b1203e008400d924d02c25154140901b02c2040c7b380b1203e50c476e802507d640641d092ab1c26117c39d83d10162407c140945ba8b6406a955d2ab0d721cec1e8945b8956408aa2ad01d01ae03347cf9437833239f2140c0b1203e3b7401682812837126480c902107ca50aca2f842b28275154709428182c2040c7b394311dba03c4140811b25ae51747cf819907ce504a140c0c502c202c480f802100360a0480c83e5249b01d40ab9448850305840818f670162407c76e82811f3e516ca0d42818d7e1cd40b080c5004a0554a0083e7203a034c7099437076d0586058901f28623b740788f310502058480c8499089649320b0c2811e6202c480f94311dba03c422581611f3e4934a36844b008a51cca38546d808a00d41f5901d01ae51b2a39d021006a00b4a16945f081e10ac709901d019e4b74a01873b0d4e027400783d0a8e340840228035005a406c1f2942b28be10ac709901d019e51b629c91768537103c2354161804a058470980e32595058614d901b07ca0a0479880450162407ca188edd006a03c40168647201e0584a0080c501ba1a646508e7d0d4a51b2961c42b20410a6e1408f31008a02c480f94311dba03c4012802d28e60a6c96186c70d8a1aec08d9021287a384c96e901d07d610aca16429b9dba50c4058901f1e6201141409473006a51d4709829b1cfa0e0c80e80cd28e1463e3a2805687070094a35429b9e62463c76e94310162407c7988045050251cc1e48025005643cc10c8215053615cc80b86090c0e0c34086900f07064302a3ac02b1e6250c476e9475042a51dc06980c7203a39f4a1c829b02c2405c186900ea8ef011401a9470a8eb3cc48c7cff3231e0c4c85f5473806a03c4016806d018a038c06e94031942384c73e86a728db50b403c8d45881e0272140cf31008a02c480f94311dba351480d84af050251b47cf54718d2251be39d83cea8db02c4a12901ea8d710b405354679c264b2ea1e90208503407c012818d28d60a04709902107e201b4a1e4d459e6202c480f94311dba35141f383e5203a406424c844b204614cc27092cb0ed10a0601a8025005a061c0c6946b1ece384c810901d0502517c29c869e9a8b3cc46a280450162407ca188edd006a0094010801b0d9644ac062807528ce40742278e7d018e384ca2980a6a8cf035c7cf81612893191c8075413a03a033473e4d459e6202c480f943101e21b3e096844b895a408a058d4311dba00d4078802b01623e7c225901b07d21b3c80e80d71a8a517479880450d2245bc362812d0256129ca098215050602d40618e7ca827463c0b284ec9a8b1b3c80e80b11f3e035c225901b07d21354a188edd006a3514798810302b23d9ca0080bd236739f402190d5a40249ea6a2c0d7006a03c46a28d41008a1a448958ca10d8a1afc08c862321aa04b4095847d0c7212cc16091b2a1ab035c29b804522ed1b3e225901b089e02c4a188f9f1cfa032402180251dba51ac01a9202889750c476e8035289240741f7844b1e62040c0ac8f6728020314070940328ce39f2225c0251dba02c47cf9449203a51ac1f7943101e2008400d802b1a86)))) (q (q (ReplayFast.packedGroup 6 0x1a049f75157a2ae0cca9fbc4fb27eb426c33d53ef980a15f42c181710f6e2d1a9f2c57d0b064a6a8adc22922b54f3e11281fca79b130c09d536382ba4d8a1d8c3bf07620f0a9d6c0e701594d8e9e793fca51b12ac1e8412fa51a4f8c00186cb025d486e0fe921b03fd0a76120829d01114d362cd845ca5c3054434e52cb8242049c012940103ea4302961c0e508bd41de83b846aa57716942d68460a573039c21892a8a56716542d282788dc31bb437052ab8e0a1b7a931c08d011616ba926c0eb08f1477e073946aa36744c410c51ad859e00c28a4c1d32565446e1d193d69207055448150ef8cb2477a86ac2cf05a244da85fd11b0bc5406e90982c124090a9e064934c853f0a9c2d2829e9fe7173c1484d478b7e4d8a650c6010cdd1dc687486270e7f167433746d1872a0bf2099c133087910fe21f84430b824d4a35ec5f90c120bf2355c0e308bf020486044538c3246e2225c0a302ef08ec047416184661eda099c5c92182111a05bc1770da21ae200dc13f2571005622c906128560ff42ea845c800b0014039806f002a129c229801500363cc407d8edd02063d9c0028073005a02dc39f942d09ae4074207902128be384c069845f288502de00a945b0266006c79880fb1dba00d40818f67016e46cc05b80050266006c79880fb1dba03c40b08ca1008e1aac7f9416180363cc407d8edd02063d9c0c381991f3d02de00d8f3128aa00142278e7d02c203247cf80050d5600141cd822a802b001405b901f002a05861139448802b112c80c8d47016e407c00a901b0266006c79880fb1dba00d40818f67000a01cc0168fe302c2506ca16840f204210dc70994430d4e1af434e8257008e403c1118ff282c3112c80c8d47016e407c099801b1e6203ec76e800500e603c4016811b0d861dc427090230a66058480e4d4780363cc407d8edd02063d9c002806b004a062ca33444b80363cc409c80b7203e006c79880fb1dba12641d7801520360014039802d1a8e112c2fc8647201e089c2b68bec9a8f02dc80f80050d57088ca2440b7802a406c00d93551e610056099801b1e6203ec76e81031ece001401280151fe6087c05b818703163e7c8108e1328c251a480e40b780363cc407d8edd0266001400a8ff3043e3f8c111900f02063d9c12b946f0d71005602480151cfa04cc00d8f3101f63b7401a81031ece00140378073027206648118f9f030e408405b912b0dbe06ec298853509d2407a05bcf9f000a01ac01280d7019e1aac80e401580363cc40818f6700fa42fc0648f9f0336405c1458d47016e005497d50bf80363cc40818f67009204cc07d8edd006a43526a3c3cf00363cc40818f6700fa012409980fb1dba00d4002806b01e2009439e873b0d161a441d080cd018e406480e946b1c2504ce00d8f3101f63b74002806f00e6052c80f813909d9006e00d800500e6129c037813308a713b480f444ba7ee0f8a085c10b257504ce225801a816301e4229401b80363e7c0588133201d02c60588647203d1cfe0028073005a1264a1692c3203102c600d8f9f016215448ff80048d574f347094453818e0272099d0bf000a088c7f982271fc6073c18981330d9a1bd4970413381e204ca058c01b1f3e0014078901d016204fc0a18edd201e088c7f98453217e0c4c0994453800a089c7f182231fe61b3437693e905b24e821d8c5c10ad102c61d880b11dba03f47b38045000a01ac07880251a86351c3559019025a1b2c36286b322564f8c96e927b006e406c70990c1014e39f47f1845508a610e439ac25f0b5d1aae1d8804501e24f7c9d643b1800a01ac078802501a603347098e7d2182503c124840f025a1b3436386ed0e660ec47f9821f1fc64084a1e9019076600540f243b181e2351c0668e7d01a6384c6a180b11dba04b4365873f0d9a1bb4002806b004a4304124806f204250f480c838320361154a268fe324c60b64093438387420f42058c035008a0e0c89580cd1cfa034c70983830dd61cfc00d8f9f000a01ac0129021287a40641d880b11fe50ec6002806b004a43041248d431a8e0ec47f1944d08aa4fcc80d43b1839e0792058c00500e6088c8078647203e518c810401b808a050400d8f6701fa3b7401a80b127ca40721c1c6cb0f5d02c600d8f6701fa3b74078939102821b2c39f8035008a02c473e80c92255058696183be803703c49c886cb0e7e4a3c73e801b203a02c60588383203102c6a069022803701140a080f127221b2c00d86c70d4a0014039802d01ae40849ef9019235a384c35583be8037001403580250312384c81092cb014e40642188039203a035c895400582c23e7c00d8e7d0192001480e80b101f63cc40a080fd1ece0114016902127ae406401c90d48037001480e80e10036384ca29940e803702c4002901d0036407c07d8f3102c23e7c0a080fd1ece033c0c483b1288a06ea00dc0210036057c1f7807487630ec480c8039016203ec79881611f3e050402291488763001480e8383805a4f5c810400582c23e7c05880fb1e6203f47b3802505ea384c1c180392032001406d92ca800b0e0c00280b102c23e7c06b80fd1ece39f41d8901b24f61b3e358872f07990ec61c18039203200b41f283bf070600e480c80b101fa3d9c07d8f3102c23e7c17a9446870702c40b08f9f01ae03ec798814101fa3d9c022869122de) (ReplayFast.packedGroup 6 0x139c5ef89c3184255c604c84d91c4d54862448657099a0684a909072aadb3604ab6556f807e00f4180556daa46389aab5c5db2ad318f433e556782d241d2ab2c31702521332ab1c3c908c15586304867ca24f05a4a4a4f53a24e3d4aaafc0c3053d541e87e95070f85557656c8b032ab70b1caacc47f2a91555e0c0945aaaab118c84755538a2619baaa8c7ab225e4862aa4c64d2a91537629391d48cbb4d7432e514f8ba2444a285d14f29ba142aaa7c7c320ce4d82aa6c5cd0b6646faaa5c0c3035d551e3909546aa934a742fb87ab2202551e3eb931aa53b163c94e53f9a7f21ec232ecba5176619745da554587da13c2aa1c5ff09a5550656c9235165110e61be8181087144fe31e913ea9bb123c24894dd0b5d54fe1fe8440aa7b0fac1e34bdd88fe44bc349949509fa478c5ee553b83c218942b4546581e604fca325539a90615caa9bc35323c11dce3b9922aa62f18cc98b522d8b8e09fc9165535a09619b482c553387da0f1aa98c46308b1535ea6b812caa5f18f48f4552d808200fc2b75489a91215a28f2d2c107de4792a95c61b0e721d6c32485ed2a4954a618d9484a96b11f4a5a4fbd9c023f0420a8fbcaa4f1364a92d50b0935548e04280aaaa4344b4a8fc5a70c291f4e163861f0fa5529ea538332aa3b143ca62512d859e44b2a8dd1ad0c2954662c785f306591f4e23e87d2aa2f084ca29551583163822a89c549211d544608b8872aa1f06041a1550d8bba1172a85c3af0acd523e237948eaa130de4a2e47d38c721f4a379c6f30dbd541e851912308fe05c4a655505830e127aa81c489210e15149935501809e01442bd54ff8b5a09ea370c6e103cd53f6a7b94fb8f9243f2a7bc63329ed53e61fb841aa9ef0b0424a54f58b8615aaa79c467019e178c2c4841aa9e345c40dd54ef976e487456d54ed8b82159aa75cbb7241a2b6aa74c0350072128aa73c5c10ad5539653c94e3a4722a02a70c6290ad903fe07f81248d1f1bd434754df880e1422a6ec241047a00c2a6dc407211d5366087849ea9af1a3436554d58ebe1a8aa69cd6909294a069409484a497492c17f54d189121852a67c3bb0acd5336897907f299713f42c88330a90b186ca42521188fa48428a6c5dd229953260408184a98f05c4a4a47a58f4a178aa62d333288a42928abd15729291bf60c786d70df9530e89184fca983061c7b754bf8e4252f627e858d0f5552ee7b7939d1dd951de11a947b28ee43c413c428d8e020a341038574a9731bb4347543f859e50faa5bc5d30c7615d2a5ac4d9093d52ce32887770efa1eac880858f0669125630d8494a9630fb41df543f846e50faa4dc3fd293552be91c8bbca95b00fc01d8276a95710442f154a987fa110a914c6292451529e2f98592a46b18cc91a54a5a7e206b2a51c0990b7a094a054c0e50151528677b8e29031a3f12a4fc15d2559527611c82cd069e0d12a4dc46f08b9526611f8342a65f4cbc3e28344a92f16b41a250898c52422221cc3470b4a16b433e86070a19109e21384390b5d525623f949387ee13f2a48c085014d523e1fe908ea91b0394056548b8b2a168c21e473f8e7e0d12844c5c10ace42242b4548983e600c2a35c56728d60efa1d2c3a5077d521e2b4856d07ca0e8c2e083bea90b18c426c86489ed33ea477181871ed1520e02883df006152062d1850ca8ff039c22f547d8bba0a8281fc08d0102110a81dd03f1dda126481d547b84fa503c14f547988fe13f2a3bc27d281e48baa3ac04d009606baa39d42b0acd51c62ae914ca1f34f3c87c546f810e0a7aa36d34721f151ae039946983fa15a2a33c5b704a5518601683b0a8bf193c23f87a8a8bb030c0d6508983e642228ced19d0ae5423e2ee908ea8b708fc1bc8346a3634614242852723621f52a2ac08101554f6616693d901fa424494882fca7b30b3498581ff00de089c9ec530d8bf24c32a29c5d70ae9513611f90e8a8931004284512d8c260b44896850ca88f0f7422b45078a0e1424248840d00615116247840b0a0950fe0f781dea87708e413c53a98ca24ea2995c48921854a4e2e4933d252609f2041c0ab01064caa37fc6ff0f9d46fe8df9112a873484c8a987b0a86f0b0c98a412f808a04baa0cc5b3283148962e09224a863180491942eb82ba0baa9f1c04927c54bb60a492eca4bf171492f43ab80a20eaa3a3c3f70e8d4c9631b9324a81b18a4a06535f80d24ab2229c62f08a54d769af935c826b018c09a43bd8b820ef294ec58525391efe10f87bea8370b1ca0d532d8b9a4cb2481c04d1205095e0a48256a85f033493d409f81a2027aa16c0cd23014fb60a293eca5b3051c96c52a3818e4a8a97bc14525ed4f360ac93cc8ee30d443b8540982c65022225c40308950ba611382e8a7bb06249ee529f818e4a7a930c22524c149f6066927ca4f3036493c47af827e1eba3d0c6510f411e4601e8790927f250449f53f180fe4fc2a13c15b25594d4e1f29352a84b0fb49c052bd8c764af28f3c62923cd43c60e990f0a1c300fc870541f8bba030c154532586c64c943e8541b84620d8c19651ad85a246b2a0cd1bf2659504e0c68ee4a81b07ec8f3843726794fe688087cf21f94fbe0b884fa97872f0c2db8a1c97872f0c2d98c02978716c432985b517864fbc5c7823921b230029f7c5b117fe18941ac866f0b6a2f0c4ce851317ea)) (q (ReplayFast.packedGroup 6 0xfd431786511a8e364427387bf1296304c9c389a89b23364483f912f06c60b1c317900724420b1c94d8aa8a00f0d8c1639007244311fc9c39580a00f145c5188235281a281c5814d91a0fe506a484c0eb058e0d8c9b087d50b9a0fd4317861b185e517c2c787b702e226f21fac62f01d619440df890907ea0d5c4b88ac90586045c5b4923909ce56945a94a27ab2a4d821fac1bf12122d9c2df86250aba03ac329955312e20fd41b28a6b174a27e45b485d72472289a60fc5d70bde28f698c83df859e44b41ef90a4944f548cab845ef891248821facb390b6a25c45b385cd111e224c9b087d90faa1bec83f81d113f22e94535920d0f622b220e8c231286e17bc84a832d07ea0fe40e881e7059652e2282c4010a26554c2ff8504921303ac4848a07863a0d8c163862f0ca2551c94e94f6921303ac1b182c70c5e06fc48486250b7e281c9b087d520fe506c4f483592aa62e9494d8a56940f289c9068a071479289e90681bf0c4a16fca96855d01d60d8c163862f0ca2194c50393610fae1f5483f8d91183e139c4a58a26983f18fc2448c1f0c29364616383350f4208b48a689d6983f208c0b4912c9767515483a4909961a310c0758363058e18bc32881bf0ca6189c1ab9553140e28ec2e38ba51212139c9b087d712963072484c55f06c60b1c31f84890c2a0b3c16893610faa2424559907f2aee08ccaea8334974b0acca3b4a0781d622ce11885cd264922c611893248f7f11fc23e8c128d1b045c35095c481d706fc3408bb116522ed434680eb24722e6c9ae87be81d72ca45da868d06ce29f445888b3037e101ca6d80c3214e0f9c1ee8a0708f24b4c075829f28ba084c8524a07880e175c32985c50a264364ace850a8f7f11f4ae087d70eca1d6c8ed468d976a2ec432693610fae48e43ad8b290c6606fc30d84e7173611f426c94851296364418d8307057e55048038baf0c4e0d5c2df920d0ad2128408787be8cbb18fc5d7862507c215e205dc06b017646920dfcba50cba06fc6c98ba50cba281c62392bd037d06f634681bc940f2e9432e81bf140e4af45d9952f09ce0b1c31986510c3648c43e48c1f08fa13643d585191b6d48663e487c30f56448c90c51db8c661364a42830d096906fe50381bf16d62d745b6847f23b6149c5a99569a4722da20dfca070c3618cc1b18c4b2ad230d20dec6df037a01540df5569a1fa11fc16386510f921f0c3d591230b1a55fca3c4a078d0e364c3438a072ad24af46235569a57a186c32882c70c66139c91887c90f861ce485189bf183e11f426c957d0f560e542c78d0d2a2f54143b050cf83c20952503ca072ad655a42e98b6917670d8455a4a079766224444a8b6d06ca29ac5b4863f0bae545c98c83df140d2ece1b18361156e31245c0c5d7246d281e85295d88cbb57245d8861b17662ed45d295d30cba2e6caee90f51702195c594836714fa157c2eb90cf2486281aaeec4d908fa2ca41b38a7d0c661f243b2875b290a0c3425b840701860f2485355d3a4722ec2acec08b047a5672ae8c72706692e96ae98ba50c36574434395dd16d2311c3e98c1eabbb1224ab595690b4614340b495dd16d629ac2d990c6abbb311c8dac2c7236a43f2aedc1692bb341cc87684010a3d560eac190fcabaf05a487655d582d241caae9cbb12ba34af434355cba62e4c1aa83c5cd2831252e30d894aa61345242bb518d846a4c226c9d2bd16d12e968c6861b0a32364cae58ba508fe541c31987ab0e421ddc3e495d1270e43f45d9538782e24e1aae8d0fd13814e1e9c38334974b572c28c8c33174a2d74ae68a31208e0d541c78b03063a40e2ae5c61b2ba2541cae58686aa0f2dac4b89507165157465d282c716b9573e84e95b30fae16143d555cd8462490c8a9832cab970b1cae4d2bd1761571e9ce812505aa0d02ae2c70905c5252e23e84d91b221eaa3e2c1810f8a252a941c64b0f521eac3ea87c92505570e98b87c2ab8318bc3cb55bf8ebe127aadec7ad2137426c8c255bb8c4e0d448ca55b98b9a4612adbd239189156d69318184ab67193c33995518fae55443ea55298c4e54a417e55b187c2132aa53c2310b6e529aad7c513210d56b68409360aa4f11f4a935435810250d2a85c7390c36542c25255ab9afe0e5468655a98d421d5ca9255a786ca4d82aa9c5c52aa5569626c91652b4719b46db55a18c624592250c4d908fa186c39c950b0941567e161862f25370d942e88233253556760bd8030a2cb186c23e84d90d424592acdc74108d5488e23f861b09b2488c8c255998f561ddc27b50b3893e42cc27b55978186177484785ad054956563ea907f286d564e36c81c0a163364485855918b1e1a82321c47f022e186c16181710c8613f42c8858d215e0cca834d0690fad563e0f08250ab1b169413e558b8f92562639c849ea5074a0c87d558787760eb2ac2c61b09be0c8432455838f86419c851931aab0348e44df465d8cba2ed2abfc1711385478e897869323c651e2351c2330665190e161861b0eee1df43bd87390e1a440424f82e30666190c2c786a2a38718c426c847d0eca470c259557d8c3611f426c86311afe1eaaabdc2c3240a484a6a8c3931aa155e6a428c1ea47748eca4255778b5a102c206937b006155d63368e36aae7010401e903aa91354b4a44557189ce2ce4ab88b52a92f0604a4b913c97bf) (q (ReplayFast.packedGroup 6 0xdcc9b087d520fe506c1638633112a483494d89d6912b0b1c319929b156519768a1865d0b7e2eba32ec0eb06be4d843eb870d1306450c30d865d15b20c74160811705ca54ec5d7465d81d60d7c9b087d70e72450c30d8627175e2ec432e95271735224653e8a0714ad1efe18e9484837b15642ad81bd1a251c2683d832c89274a0c2bf8585237d06fe103831481d706fc075849316d61a045b6834d2682225444887bf16ba25c42e689bd1592045c9118b530e12171c91990972862182430982d502fa19bc018851707fe42641ed918909a6243e09b84f08e13571c9a0889511221c242e28ef70cca26fc16a8b67121e533c88e49bfab8e1c249a0834102fa05e4a348b66937b1a045b685cd069a225444882cd068205a4ade8b532b7618fc5b447bf837e03ac2498b6b0d022db4317864d069a060c4b894cd0a261efc2738b5309b226f45648125022e1c246569233057e45924dec34d1ac91efe0df80eb112222543e24709967225c44fc80830132376a249c1bf1b26196c34343078c3652d20dfc1bf0d020c1c62392bd037d0c1e0df92bd01d60c1c1a4861b21fa1f24587870d0c360c7416082e3022e26fa183c1bf01d60c1c3c89232860f03ac9a081bf0d02186c24995c7153e14644e090fd0f921f0c38487bf156a28c4183816913790c1e27391230eb6192c0df86330c3651e42c692bd246a1a8410e957915f20c1c26c900c9463192c581955d14612ad60df914501d5270658889c11553045c77b4a9f81d606fc92489bd86821e4630492168e1350840df449381d64d040df86810c36482416690e9068216740b48493137a1c2441193d9153e07e43c891ef06362ad43da8bdd155230ca55ad5790c764882249c0eb059a0d040b490e9048a16a49049341037e1a0430d89bd0e1255bc41193d903f21e448f7831b153e124c31d95790f6a311c554c69323c6466451844938cb243bc0858492953f169489f49bd9aca03aa487d34106860d04122860105aa51a247fc58d224651e2249c49300464222433c22921c91c2607590e90b4a06fc2fc867c837f06fc4338b1305820c74487890d01d61a1c1a6861b1386571c08b8ca305c6327c384931708fe11f461a87c51841219e0df890f121a03ac343834d2682189c3b891d9059a43a41a0824527b205e40c090890a2d1e4607e94270f2204841cf884980d20af2411c2cd060203f498541bf904603ac343834d2682219c2e382392466425ca1882bf0c260b5433788ff156a304c2e3866f02d208e49bd86332aa648940f089bd037e57044248aa90a4e44a40be9195153d26f6319861b0fae1f5438689bd160626cc18e811705c92ad62e3866f12120acc912909303ee10dca2048ff8b8e03ac1a694310cde48cc30982bf212e4d0447f8c130b8e19bc0b4823926f618ccaa99293014610dc2148ab5037e57045868aa90a4e0eb41ed8a9e956b186c3ea89bd185d23fe9199097069a4d04159912506060ba414f8195073d219e075868710460d349a088ff0c4a351c4338343068216b4122861305aa51a4286851690cf03ac343834d104623fc6a38c1301d605f443349bda25e11fc27e858d28bd219e075834d2b8e23fc4de85bf0c4a54b49a094cf2aa62c3455a861b08fe219a586c633037e21240bc803090cf05a432687d70faa44bc27e858d246a05e44338030956b2c0c4d98aa9022e0d9c77749bd869a4d042df8d470cb208fc8a391c705aa26f428b947121f251b4a3e49bd8b7e18942b3855d084a16bc87c946d28de51a247fc0eb069a571c55a8ab306ce26f447f8b0c956b03ac1a69147238e05a415f8611156a0604617861b17b652543bb89bd161a1c34618c117063a0b8a55ac23f0cb217141fe914a91ff045c77748238d0e03ac1a692090ee2476416686270682440c874824526824f6461888ff08fe05a4116956f0c662ad40df87d5225e13f42c081792616078441187d90df654a6156824ea32b55040184ab5859a0d040b4956f10921734ade8a9f232a18fc55a4c3181d60b341a08c138302145a47fc6272ade18cc28988ff155228c41b381bf0fb21f5c380875b0f46081c61890890aea03f431f9529182555768418d852b85491e18e82c1248d55061dd94d387b60eb20c1c2d503060d02a34c5c12a5a51a4a67805d00615336075818129bd51de026804b034d49260c080eaa16349243e44d9189e2133a411c82321113596166932887eb192c18e94f6837f0d9c8a740eb837e0fd40758bdf8d022db2075c1bf0d020fd48588c2109b2139c5ef847f037e36442df862501d60b1c31986511aca4a066bf84d9231b186cad450b187ea56da803c2b323192f7e0df868107ea30d41fa90071842136423e84e7037e36442df862501d60b1c31986510c363594aa98bdf174a2adc119836121612f7e61084d909ce28fc5ef948d275a407c2f0904a9acb136423e86330c360d5c1c78b13063a3594940500787ea31240df80eb07ea36448038513263316fc312929d8c7e48862b3942b0af1401e16386330ca2351c1ac8357071e28fc5898231063a534c39095d70ec136461fa81bf0d023112484c5c717490fd607583f512122d742e6897102e256f45a989092ad1252e0b8847f26c253343ea490987ea18bc07581bf0c360d8c4848357140e5572484c1bf121203ac1b193610faa41fc89787d7058e) (ReplayFast.packedGroup 6 0x18ccaa3870d13ca0c7417081e122220d8c5138a1e895318cc1b182c72a92551c3ad87130e1a279418e82e30c920c5c079813f095245ea5d2c5f109f92e6e0b89492953f05c4a5e4a0787c2134a4f2c67113ca2a7c34349e58c66186c1b182c72a9211f423f8a0706b20d5c9b087d520fe47e4a0d816913ca41d44f34a9f8c362ce41b18633058e2a7c3428b9b06aa55644598a3697371a1454f861b06c618cc16395590c362ce45038b0896d7026463d4b398c661f42588c61b058e30c2564c63f091241d41f081a109a52a7e30d83630c660b1c3429549140e11f43e88a9f15fe17341aa9325046228b254fc36326c21f5483f956723f11f46163836327ca43ec3e88a9e937b18fca2947bf80d6515a133c63f07b2132212cc25904ce16ba0c1c6710c36060c1b189bd16224d8456487d70eb6541c60c87bf16112c461b1861b2a0e48e461e4ac986c64d843ea907f159230e4a0d920d146d26f6338818306c60b1c07586330c3626f45888ac916722da65038afe962303ac3388183137a0d8c16386330c362b249b087d520fe506c5888b3988fa5522588cc25241a28b23dbc2c70c9a430c999847b02d21eac2c787b6937b0d8c163848926562c4456493610fae1f54389907f167215145b489bd2a062c6a5b4c63312c6272c18e863f2ac92ce6876816923f12c4656488b316224834a818c4c9623540c52341bf85662e9411a839f0b2a0a8418d81be95930d8c4474ab5a35a466a0b0c5d102c1060e0c180eb0c362ad45648bad17822e8c2d990fb0f921f0c39c875b22460c1ca42810f06360c740e48adf17762efc2ea862905f20bf458786090b8215d45c49149292a0dcc5a94ac98c66186c2e68ac908fe2c445d084d90a4e46143eb87650eb61bdca4283092b652c462d991d52a0e43ec293835f06ce1f0c53c91230392523ca2e912716f92b262e686330c362eac5cc85b308fa1364447835f06ce29ec0e4948f018651745bf81af21ea04a4081813b0f961f240ab87870eca0e7c25b82ab079254c42f14ab5830603ac55a8ac9295e0d9c1af84a70c3616cc58890fb0f86448c59c81c929ca48e45aecb85292a2d4e0b4945c9673129ca4794e4962348e45d44ab5956a2b22164c55b05921a82564d239177d2ad630d9507295d07462e0912903a200c2275c37328b9060e275818301d529d61e484b6938308e499047b1a7aa13320c1c18306de1ec24dec75b0e261c34319861b063a0b0408b8649062e0b9426a812903c2133426585f90c7e50ac2b68c4c911f186ca8347b1830244f42d6834283070dbc0c081c928ea060c99881ab00c604ea275c0eb0c66186c3d884eb1782262c32585b321f61f2c3e487c30df61ce4386875b14ae2efc56f888f17122eec3149503174611f41839485161e043c18d83050b860be43508ac9141d223e30d932b174611f426c8307290a126c087831b075e2eec17c91e70b8207e40f9921a89d70d9c2758a83111e2e8426c8407211e15242a79050911f2704275cab506ce19341af86330c3616cc0e490fb0f961f243e186fb0f0e1ce438687650eb62c444478a5709d629e453a8a4f08fa0c1ca42810f06360c1453f920d073e0be435089d5055607842c789bc89d717341af840728ba030c847817b035e118c09d85e302ae13aa447c3670c6625fc49f898708fa1364447948496232c44a818a809623101ca899086959307842c7907c956b0d9c55a948f15052ad655a932b06ce186c2d990fb0f921ce4386875b14ae430c2ff8613291e29e4527923b060d2ad61b3948f127d223e18685d7096e101c061956287bf122432b863f112a0f7c26447b18c66186c44787b117822e244c5864b0b6643d43e587c90f861bec39c870d0eb6295c5dd8adf0c522ad45d1847d060e5214587810f0636170c17c82fd141e078415f80992b22095255ad503177d1ec630d93610fae1ce43ad9507118222fc4c48bb913821ec41839485021e045c18d8add177a18a417c8b0f05fa07cc2ca8609225a15cc1ee90a49383540c5de488f8c364cac4478bc113162e8c2d990fb0f921ce4386894b94ae2b7c5dd88938b8218a4587488fa656186c9b087d70eb61ec4a42831d266605ec0bf9507118222fc56e908917711ec6a838ba083a30eec21e40eb81d60e0432e8971156a19743408b6d03a22d74075835f12960dbc59441d1956a19745ef8ab50cba223c44980eb06be17349b087d90faa1bec83f8b670c4a554c4b88b390b6a270459481d113f2483456487b106e629aa587c61b2a4d2c3611782ad29452ad607583770d0d2ace31494888d2f08cc04c82ad065a1a5ca334a9fa7ca46fa249c47f09251f463e1858b21461f424e0c36f01d51976075836f0c3603ac1af8633138219741bb8bb5138630d432882c708fe05c4518d4b3297e4e1a4e0c0eb06de28c434089c1146216fc312865d0c6603ac5da8651058e0e0454f84e7184211f426c9280953f19744e08a310b7e189407583812aa64a746244a3d8cae28f444a4a3181d628c41b88686946303ac1bb8a3094af186c9234a318cba03ac1af861b176a312c3e98c212bb646d24ebc2330e11270632e80eb06ee31124dfc5dd24591976075836f0cb9094611782ad04a126f604c8250912b157c2f7489183f6479c21b82768cbb1974163863301d622541b9929b11212256075865d06be))))) (q (q (q (ReplayFast.packedGroup 6 0x24e2f7835f037e12040c186850cba1374ad783570c4e024c23283c70b7e483434b80990e4651549f8924f03591c8e71291e51c4d17be0df848103061a1432e84dd0fea56bc2f78b1926322c722f7c1bf09020b1c0c195af06ae189c04983c70b7e54b490685ee8d2f4a7452445efa0ea51542f786970132388c5648373158117be4198a490baa28f21e3c4890cae248448e8c4f0abe17bc1ef8a3d225a0b4416785a302fe4294a419189078e0eb2049c183037e1204342865d2b5e2f842df88d1119e101c83a817f02f62acc1ed920d142e024c54684838186429a219c357086512060df861b0306120c391865d09ba205c40989cf2bb216cc46c816926e24c044b289c90f8618a485187a112a212044e64723830606fc24184890c364cac40b8813139e2724391836112a227343c0896511b2135499347818aba18a4240472383060b1c4cb89c90c3643d43e190a30f921944ae6893b241a259418e951929ed120ead789c90c4a16fc94e89cc8903195c60f4209a2a6235a0dfc94f0f02060c91c8c3e812716dc11884dd0fea0d8446b82ad0e461c8437d8701140e094c12787a3090612040498209037d1fd630d8633063a2c4498e86488f03129c3fa852d858e18cc30d88ff030611fc40888150ca2196c2d990fb0f921f0c90c87ab22460b242c6855928f205d40b9868b0f021a1c298852c92670d8452f47f58306288432e8a510a2e1fd434381830c660b1c3288d470c4a16fc1c7835906ae24cc6b4831d1429294651086870cba18cc0c182c70b8a194451a81710fea11fc503877709fa18942c68932946b48e44e64a2188fe186c0c18633058e19445108685139e2f9c0b894c70eee1df43d591010b1e1d8250ac96515ce27b40b88a14944328841b081830d0a28c6a478ac29443060c31982c713ca1a144e74a158462455a47fc17108fe194487e87c90f8623fc3d54a1186ee4af2503c5bf0c4a137430d87392a4926f61d79150929f0ddca10493389ba11fc8c648d98c660c748d3864891af0b1c8bc47f5a472313a3f9c0f325411fc631f8a068fa30e8c1e047b7817a03ba366c51f29bd162e23285b50bc512a62da8a1486b714c434343178cae4532140c633062e19220c1c1830a620a048a143178c8e14f429d80d71469060e140867103061a1a18ac14522f506fe01b94b927d1060e1b1858b0306191414084a9037e0c5430d8316862b0a040df84a9062a0c5e4d1817102c22a648038c08862b0d8c319955a837f0d8c31982c7062e1874163836326c21f5483f8633062e235c4d1831d037e0d8c9b087d70e260b1c3198315040e1d6c4f294851396253c4de8b68862f2bcc4f28962837f13cc3eb875b0e261f541b18633058e05840b88bdd02ea05cc4d1880d10120c74a2f94850ab20c5a0c1c58b06c60a04254832b030619141408bfb037e2bcc906835a837f0a041b193610fae17342548633058e187494d81bf1531162e1b18281095218cc163832b0b16186c0c189e5092622cc49c458b86c64d843ea907f0b16191630c95068b17506c51041bf8e260d8c16381c906e61edc0df44f5a7ce0ca21adc7d118110c5e3198315062e1924104814529ad0a0636684a906c618cc16386510d0a28442e693610fb21f5c3ea87db0e2641fc34a835b11b21fcc3f887f50fee26742918a3112b2189c4cf8d470a2e162c448893309ea573c32286330a7a14ec2348a3505020c5a51ac31f240513d62f884f50ca208c42db859294630d8c9b087d70eb618cc18e861d0c92268426d9239133123661b193610faa41fc16388d782e20cba1adc36326c21f5483f8a110d0a1b3425488d711b2506c50d8a310c4e0d6c28b889117ed28c65fb8baf15d5284634286cd1421287691c89a6942303ac26e861b0c660d8c9b087d70eb6192418e87d520fe1ce41638a1109521944a0d8a1d0c4e28c42df920d161e289491c8a34946330dc91c84e72afa305250ecb0713ce2c142e38625161e48e457b4891a81a07ec448823b267e0e6455a4a11858e194450849e582e22792508c52308fe573a366c4a90a0a28c43428c2f143a12a42df862506c64d843ea907f0c662ebc366920d06c64d843ea907f28361f643a485cd142216d42328567075e105c2c893248d9b506c16389e30d9a4a6c5284a1d86c64d843ea907f28362ebc50e920d15d930be518836326c21f5483f941b095218cc1638a1f0d9a4a6c54a4baf8b7e0d8c31982c7063a1874aa3870d2a760b82518c36326c21f5483f82c70c3618ccaa491f908f605a494a4a2785fa182491049bf8ca626fa4f2c6510c3611fc51847dda97207922c5c3350b1616449fb46cd86e62422254c7dd06c60b1c31984a92a8e1d6c389870d0fa24a6c51389e514420d54610894f14ba0c7430e82e302220b8418b83150c9204fc26d8baf0d9a04b2610c0c306e60acc2ee922e975f073c5d74bf189b614ea3eec9e5144e12a43e88231264a506c88087dd213a14942e58c0d246e2fc2275c1c909d52f7e88087dd0e4a1dec24285270cf6162427f4bdd961205c44b144a9944e279425487d10b9a4c94118835514411f4631987d08953289c4f2863309522bcc3e8c6190fa112a630e84a88dcb073c37281e697b7030c1514baf8dea0832513c9e506b20d5c513861d175d289e1ab835913ca289c5d7c8b313c5289e1ac8363058e) (ReplayFast.packedGroup 6 0x289e2e685cf177e54bc5404a21804e00ac0c24a158186101c85283db214d0a4e11081d905260852105c6c90de2082a134c2692585140630a810b0a0206124f2c3ed0082012c06f915a823f056c08f48ff897e1162388d5bf0e2123c629084d90f6a1ef489787590d2a48ac18381870a792366299903091a308fc8a548cf82e20fdca7c84fb0a6e063a44ac3f70b2522462e094ce826b016c09a47f586aa401a3c0c65711290ba60eb82e885db011c97c42dd8c3a0b720dec621203505ce85b8fe082271ddc3be87ab2202163c1994093837a044c23e817301260bb42bcca1115f906f60de81130be2186c328831d29f90bb60de865b022611ec0b9868305da42142bc851e8cbb18a4321c355112115e620081bd022611f423d81730126186c163850d02d243f43e190a3065e1d841af8231257a308c9068a2a85db197426e809309ce06f432d811308fa11fc23d81730a32414460a8c170c5218ec86582ed290e15e218fc1d9043906f6089847d012605cc3408a111851044e0b980930c3618cc16387810cb6044c467865d09ce137446c87f50b1e15fc2ac855b1b6e43ec28f87c90f86103c39c90a309360ecc39b86ed03ce349c0de95172b5506f632189608227186c31982c70f02196c0b9809305b2233c32e84e709ba1fd42c7857f0ab2156c6db90fb0a3e1f243e187cd081e1ce43b2875b21461a54a74849f093619241d7831f07661cdc39887330dda079c693921d022606f43218699138a06dc2348540822726ac47881128feb186c32887a98f5653ea3c0c1730f02233c32e84dd0d020ddc95e8b1b0fea272a3c0c7a902e6024c467865d09ce13746db86810a3e1e042e086290ace10ac6d68d7f0bc235423d4c1730c3618cc16386510f521ed4467865d09ba192418e88d10d020ddc95e8b1a91a318cc0b98651058e186c3d48093119e139c32e84dd0f6a192435087570d02126c1d787630c520fd42b685c10c8642f428f900d06ee0c2c82b48cf8d0605ca449c2ab29451e8e06a94f28f0305cc3b1ca111899190e2e9863b0aea47a48a4416d8a3e4212089c113066605b434445098a4205c4915417382e61a1c284847d0126060c0b9865d09ba26c43fa8b010d2e190c6138629185611ec2df83570ec654aca85831b021e289a3b1c5bf0aba195c39088d7154e4a548a68169045a1d82321c6870a5b144c219c5c50865142630d8633058e194429687ab29f61422296c1730cba137404984e71b6e1a1c3368d7e8a1305cc32e84dd0c36060c31982c70ca21eac3d486a10df21ed43ab864909360c741d78509163e314432185c10c520fd2284c1730cba137430d86330ca20b1c3d487b50c920c743d5878d0a12459404984e7030614b43b186250b7e0fd23b1cbe11632272423283570a8206cc0c3818d250e3ddc71392b920a114b6163861b0ca218cc35087570f5214240b9865d0b8a14b43128b0e8a5b137430d86330f6a192418e876303060b1c58c862706ae554c4e48c3b0a42476c4f2450982e6197426e809309ce060c31982c713621fd458086870ca2137461386290b7e0d5c6bf83f589ba46320b9c0930c36060c16381730be211f43428c2d21fa1f243e18c2707ea428c58088d7154e07241b9920d145e08c45a9833282e7186c0c18633058e19440b990fd0f921f0c39c875b0f56428ca74850909b2521418f87810b1e14c42a485450a9a36b42968d0c8f03163ca7485311b6e153c2a98db11a2614b606b9517102a45da284c651058e186c319818302e643f43e487ab0b1e1f0c85180930ec2235c0b484eb154d05ce28481730126060c29684d90f021e8c2888c5317ce15242a28dad080e17549a88457281e50ac63b84151b391e8e0b981831b6e1a142a789cf17ce314462987f5163e48342ea935114964fc45b547818ca20b1c31981830126142429684d90c361eac3d486a10df21ed43ab948509360c741d786850c87273c5f38c51163e16d49068629149615b41188099219d14260b984010a1e190c30d8633058e194487e87c90f861eac851858f0ec205a4284464382e6143c0c1864309b21e046db86850a9e24ac49689cf18a2430c99987f50b82124458f903f21111e06321861b030618cc16386510f521a843da8757290a0c743428b1f11263142321c093030614b63428c2c837b012402284b682e7024c30d81830c660b1c32886970c86196c29690fd0a3a1f243e187390f56448c85194e90b1e05cc60d89bb09b236dc19985532a0a344a0b9c58d0a62186c0c18633058e23fc27e881502ea05cc0e481bc8a5b186c0c180930a5a306c4dd8c3b09b243f43fa85c10f921e04585452d8c3618cc0c182c711fe14b44e484d90b66170446c90fb12ca1f243c0c6290e471ce458746438306024c34b861b0c660b1c32887230d0a31044e78be702e2190ca6383f718a22c7c3bc87770efa1eac880920d0b0a529c5254723830618cc16386851882273c4f2836114611a5e23f847d183517be0b484ea8127253c04944818b7e54b21e3c68301d506fe8a987608127024c34381bf2a060f1c2da8183012606fc30d907502d20b1c62990fd236e1f0c1b090a315821d84610823114910f1e0df932b0126120430d818317ce234446690fd0f921f0c5f0870d21462c4446b8ae7151a1e045f240938902060c342865d09ba1fd404992391639)) (q (ReplayFast.packedGroup 6 0x7fc17d4d5188160eb2217c4850a4e10ba689c169215532b6311811705cd328e1b7839e98f704949ce925498ef16e4909434f869e52741669229293e466a628c36f23b1312e04080309893195ca6847278bea17b41b2872720d930c661890fa988f06ac04381ae988b11c49c54c398c4e0b34ab79312986b189c17d9363060130ce0f990e10ae930c68a983328967407c336902a861312cc37b83cd06124b540954c2f8a32417a612c3812841307e502809313e930260498a7a97cb011c8b14bdda90219f25dfc09316c92ef691c8bf2976302ec0498b76975f18c48d54ba99782024c5bc47f18baa0f843f8819f08c1137e26f811509492d365a680ba973f4b7c38a83229727523c59a4b85a0ce44ea5b5c367237d2da65c78183168d2d760c18b62969b060c5ba4b49a246472259fcb9303062d2a596c18316852c4626e80ea95b70fdc8d84ab383062cfa555c3db08ad29460c189769463172421e4a0b83062d324c3d2390175248626b9250923708c43b0467ba27219ea48cc19f08b11d8e31a94dc8cf3173433c4719855a3fca314c3dd0ae5189e31387190c5222646058b490ec62a541b386172a0d22ee1b39506913317e451847638e3218a45a487190c5217e43b191e918151d8e0c1920917211c6631386290c021c64490862f0ec603ac58885b326021f0c833841b113222ecaab9239130d22663148627124218bc3b180eb11322c4455588990c521804536809314fe21361a489188ec7282c3e1906712424d8448d86291132212c4268a0b0f86448c49087190c0217e41af876314fe0d2419f9341068216941228169266205e455595390f5a2a8244cca0b0f86419c490862f0e3218a42e8913b22260d7c1b28b2b0c5218042fc8349067e4d041a08899112e169452847638c52246c3b14a0b8c4e185c87e491ba4120dcc38c89210c4e18a42ff85b30b9a2acc3e190670392246c45d9185130e487ca2e8a0b157705a4540491ba9b6152484248bb923622ea559c6270c2e43ea490c719142224824c3cb9d01262d52490c629130e0dbc4904a81a92a43dc8d749218c52261c9078629130e1c643148921123a18042fc834923a24d041a08a51848a15cc0bc91f28ceb174411983650cea48c2524c60112330dbc9944719923218a462786270e3218a430b90fd0f86419c89d8b6e944f0f6c269491b81262d7a48cc919012618a45b749198bf2251c05d491586920d0245dd209174d1d8e0498a6c8e3318a455c8b6f0126482405d46278c52189c38c876318a11c66313862912362aec2e8862f181222ec07584dd122a246416c86170c02292451386730fae1f543ed875b225e1a54324853b029a035c89587190646024c5dc836f06920d040b48181245630e2524d337144f14942918c251872101c89e8a26923718a43138c0916e2024c9048bb8917718a43138c09144e189c31488bb18a218bc48d89170c0217e41b78349238e4744998834126822dc455d85a5048a30e40b481790ba20d9c51e8c252a72313251ec52727ea1eb245dc6270c5219c445d4a2796e2024c5dc4a0b9706024c59d498796e6024c5dd48bd9302024c4b748bb8d06314245cd5c1116f119484f47a78bb2115a3a3c3e907c50a06203848281770a0405d8ab28cbb16f404c87468837149431a8796817702ec5cf8b9309ae11f41408681177e149452487d72b810a065de8a27176202ec5cf84db177a289c5d88281177e02ec5cf86350a4a106c29d84630cba1f0c922465d977a289c5d88281177e02ec5cf86350a4a448c83386730b1217443d38a8129b62ea220dc61923990a065de85b3165a0ddc30c80bb173e18c45138bb109b622e445e90fb0f961f243e687490df61d6c36b864906360c7456d82810a422ea490b85f90c12181c94a816902f605fc5db94eb130e42245058b85013211940c8841b021e1644925428181762e7c30c8a271762136c3e4875b0f9a1a5459688bb116e0a0429d8465170a19745c94a27944e1a0c5df4a2781762e7c31a8b93144e53745d44a27944e2e145c991af0f86419c51e840714a2544c5404a51972629448d74a3d8176101ca228ab5147a2a0255ac0c3211e429c23983e2944f261c5c980bb173e197626c861f08fa16cc87d87c90e72127c24d8117075e53ba217c63520f102ee596894f177e2ad45d48407085e56bc24490e301762a0431b8bb1170a2e4c513913b0fb21f5c3c3875b08ca16d42f182ad1416186c26e8649063a53aa268c3ad07d64bfa05dc5dd06e6423c24183e725a602ec23c442f917222f455a8ba920ea4dc4203908717262cb45de84d10a3e253c5df865d1502423c50a842f16a708f418b465d917222f489d87d50d26490c9038bb71416197456d4ab597262ad42688b930d0a2ad65d8894f177e2cb431b8ab51623148c8ea4ab5956a2ef2579c5231ea513462688bbc95db18bc291908a9593058c03a83e907de116255acab52b82148c5594ab588fe1f5c52484dd15671a145d84a498c361ce424d83af22a22eda268c5b309a20d7c4a78bbf177a289c52494191659292630c8bbc89a32ef45248a810c322e4c0e490fb0f86448c45c88bd15662ea40619075080e28542ee94db214e06bc11e84d107ce11d409b90bb283d2acea478b5c949329245de4a518f86419c51e4a49929e2efc92b8a3da2762cb2518c377242d) (q (ReplayFast.packedGroup 6 0x352c0ab8d5f0712363c1bf8c710606043c30885fd1a662f6c142830b0da229321bfc009031a1fca0f4c59f0b52157c2b18197032a0a9410e409b8a9a341a008c009002231c40c6922280230e74004922d275500260f481571abe05240048cc301e6026c63883030232491c008430382ae357c2ae856305b20b7c6918d7504de080a04dc009198603cc0f48d9b02ae357c0a4810f01a6004408c82df0136348a008c04502ae357c0a4803522561afa004c1e91b36055c6af8149006a0dfc35f923b0012322c02186990dce0c0c69182df023200440f346a98ac6158401d8c4a860707a46cd8157021e026e90785e11a9500260f48d9b24760dfc35f804d02ae357c0a480350aba158c3548d4b0012348c01f915319c603d408c82d90606080c6ba8d33049209bc9128c710d4a026a004c37f0d7e1aa46a581e91b3648ec02681571abe052401a82df04ae046467180090022454c34c803b0dce31c412581e28d53055c6af810f241e348c12b819f19c50dfe0f4924706fd085e1108297042d0dfe01a81571abe052489580471a66055c6af855d06fe0c0c69182df0fcd0dfe08786110abe17f485e82fe83d31c1467180f502ae357c0a481e905b20464360871b021e18442fe82ff05fa157c85e8d3319be363c354837f1a0d1aa63828ce301ea055c6af81e905b2043c30885fd05fe052408c86bb0db6483c8d541e98e0a338c07a81571abe05246cc81190d761b6c0f48d070d5246ae9258d4a8d53055c087920f0e0a338c07a8d5f0292366408c86bf0dd646ac8db41e9873a47e4691870519c603d40ab8d5f0292366408c86bf0d52352c0f48c710496026a0f4c1e9275a10c46d041e9a3f2348c3828ce301ea055c6af81491b32046435f86eb049207a28fcc70519c603d40ab8d5f0292366408c86c10e3615741818d3323f20c8a04dc07b01a2026a6ccc70519c6055c6af8149021e00d42ae856305be348c6ba920f04060c0c1378d4b049234cc63880d1008e4da434e86a68e0b1c143f9cd07072a35d2382c1571abe0524087870501aa033c0648d4b18e2322c907803b04d2012c8a98d5b1b46330c91487f28e0b055c6af81490372055c6af86dd0dbe1c149248d231b320b6491b4d9982ae357c087920f1a96052401a855d0ac6080c18182491a66500c1588d99050e113c645523782ae357c36e86db0d76052401a9236a4931b7436d86bb029200d416f92378232002434e4157a492352c1cd8d07028e055c92592370db9492e06a81b8a46f49246a5839b1a0e03540a39255006a1a720abc157246e063463892b91b4148b61348d7482af4944683922d0d4a338c0ab8c710316492c1cb8d4aa49703449259368a4a3338c0ab8c71245a1a949ee924b250235d20abd25524a2055a92ac04724a9055e6ba815725030e2c6a541579a0e051c671803501aa1a74358815719164f4c1439255a36a34ca0abc0351a0e051c06a869d0dba4eac01d9237021e183c30885630ac2012c03f8031021a055c6d181bb0a6214d46cf83ef09e148de92492371a9549461c68d74a49715742b1824904964a4469151e581ea4792924c38b1ae9491e6cd923b81b203340698d4b191631c40528d74a45b46d491652378bc2366a916cd330732352c0238035246e1a6406a922ca46f051c916c39b1a0d48a6253855f0ac212b42588d9f0e8e3662912c0470d31488e1ce8d06841702d410586b0a41f18442fe826305fa4b9a8fcc30f0616330c0cd8d8ea3e709bc9f840a580fe02928f2c147023143466af90d11ae90aa615491ab0549478e06480d5190946ae2af8563044208628b0d1ab009e167c2d4837922c246ae30891aaa3b700f42b18561010e03f40184bdb8b3e16a45ed51cd8b5218441c38393067d2ea65d48c10a39315742b0937ea36f348c9f48d32a36b157c2b1934aa3574654a2d51a7a80204828cbc2f126f946560bc817d2241326e64d8d52926724cc56f518d96822f2c0498b88a31315742b19156a2f7318467c824b19e945e621683c0a2cb157c2b084c107c534a616f8d28a2c702fc22e4c9b993612646a54a3f88ca28fa8aec55d0abe313a131c55d0ac6098c8abc22503fd454e08193c49fdb0b7c7f6514daa22204a8a5c0eb180945161f7915c9f1f3e3c7d4824b1c11450e2ca934c91bb03ac46e513d8c5e148c30d8b1116924c1a89ccb110c9142c685890faa24f121494451258b2a505a88ec489263d43e62ec83fd08c118ee2e9863b2a0143de1f483ef08ad4396847907b0905141ea2290a50a0d2136166884ca1c7013402884d2a1c3465c8c04bdda7aa50142654439830210e4304861317b90ede02883b6a19f1efc1cf4915859a2452865c34d2aa6180419f4c338b8e19ba3f8c489080e1fc20f7c1ef186542ee1188365216f17442f24bdf8c6a2f7a346c64f08fe188c34648938462224a84ec3932289422e0c68e2289a30ff4a86448f891e0f7426847a58b6a173c15687a5294541f608b9588a0f70f9c1f150798c4e195c2d3840d2a3541b632b951f0a19107e20480bf08c1106620f85810831197e88087cf0cc1179632f85e50bd24a622f2d1130bca197a81fc3632659406e31b931aa00f1bec7a9c7cb0cc136c63139149042a088c17d4d9da5de0d041a186010c120b542ce85a5048a159c2b983a30061364e1698243068d35a61c9910c9acb) (ReplayFast.packedGroup 6 0x694345834702ea2eda04ec07f009600ec89080f128b2003e09480550012113c6718da9025a0e84a28400d81aa035c8f18d051a9e01fca2c8d5680130024a1280a10012110c8e482630aba15840068daf001e4f0c0ae8c79255a33b417a93d51991003e0068d651b4e003c1318009088647246d780d70aba158465e8caf006a500c36e83c5086e070c63c400f8012110c8e480a104c60e3c9db400d8012110c8e4826302ae098c05880a100123594353814f0aba158438280350d32015c35286bb0e8a0f1400484432392359413185391b4a103c21b8c75031a0274006800f25b2135c1e8470584c602c429c80a10012110c8e48d650d4e053c18d855d0ac24ed49e1815d078a32a43828c75081e1a643528c62816300242ae85611b3e110c0508d650161070e131818d038502c63538263029e0c6c00491c9008215742b09381078a017c0388437278e1c1434c80570d4a1d542358da518ea318c6548ce7031a027405883cb191e12bc8a98cc698c70624a114705806a00dc0198c6318b51a9e8da8cf482af031435993c700fe50f2050c009088602842ae8561078a10dc63c864718d10286131800901421a9c0c68189193a055c66d46a7801202846948263019e00cc6608d751a8a3582050c263019e00cc66080090aba15840508647195e4e041e2935300e2103c6d392ad280633b435381890e0932a665492ad19cd02861318cc1001235d432380a11b4d34a61318cc10012110c8e4855d1abe4ed46b18d6701424d4c6d340a184c60634067803300120124a0186a700661a6435d855d0ac615849c083c500e6103c04e80a1001a092408c81ff1a51358e13180090886472429c86471ac535966ba80089abf098c06780331982002422191c90aba15849c083c526a601c420792ad277201ec0c4809d0d4e500c6d385391b49110e0048d5f08851c1604e80b100f632446258cec888700242ae85610b2e1c142d384430789318e63193bb18d131c60268c708e0b00243828db31b0e0e4c9d34d4ba5560ac2682c0d5019e319267bc14f0282332267ac049008e34d2669ccc31b5133060a78ca5829a359a359c0d72765098e00482630d6650941cd9394992f33b43238cda93cb25b40c1897e8d67098c3598009072a0e6c1ce85fd008216a4308855d0b2e158c2b089e527864e049d0827d00e635924f2c6110bfa0bf44f28c899ab633024f2c5a90aba165c2b182031b3609f2359c2630d660e5464442ed81f20c52131c0090d66320c65293b11a1615742b0826301a631849e18d1484c7098c10b82ed19ee011c67a803713ca1a6c37a839919fa33dc9ea92a5196d2796a128d0f028a4f5465b42ed9a16325c6a58c6101a64ec41768149029633f44f28d0e85db098c67a821719ee011c01b80410aba158434c86a505da334c6cf944285db085c67b804b0ac615840439153006232dc07882ed0626068c6824d9f881e0f12134c60f0c2204341348d029a97352ca074263994a4ec41318d029b37158c2b0804b00fe00c43078611033206540864d998fde060c3f64d8f86c645726a5c4371a29330e6dc84af19951ace35980091986352a6bac55d26a5352e05785a70b3e352c22d8d5f87d64e026a5c5a90b4e023c02086050abe158c0289061284a4262661c0af0012167c2d3845d0e0b15742b083eb22f11ace05780090b3e169c3828cc30d6602048ef845c9a730e2433e4ce39b7a36a42588cca8d6702bc004859f0b4e157c671819308c241842538cb318fa332c3d78079018e1b2c359918099c702bc004859f0b4e472422e4cc5a6ce338c25584ad1989338e6d384b11991330e05780090b3e169c652845c8d53013408186a8994b472468a47058012055e07e815686ff167c22e4157a70201c4090409b843234e2008c3e922c900266d08157013600240088ce28013002465293d51b460dfc0ab853119861c1436286d90a92366c06b81c086ff00241bf8ca49a671814307804d00a2133a691c04b2429341e0af8cdf87de13ba645c55d0abe310a638c0fb22412f6e21893ac8fe7038c860802525d51f9e2fe83950cdd055e6d08157001232943f38bdb1b46367c29a87f29897012c8ed4c1d8abe158483d4bdb97b6368c0048ca50c0a183c2ae93d5198613349148c1c97b7055c0048ca50fcf0fbc9ed46c18862145a0abc1571b36368c0048ca50c0a183c30885fd0a6e14cc6838d9f280a1b020abc009194a055c68387e7284e338a3f3c009194a181430786110bfa05a4360d06d0d811c1607c922902591b4607d803d009a44842cf85a700fe1172360c5a70b2e4bac28c8517004a09fc22091f72181055e0048ca502ae0dfe0a093d51985055e6d18d9b01ae002465281c10db21b74362876d02ae367c9f58009194a03c407d8cc324524e420abcda300123294181922902ae03ec6614303962213820abcda30012329401e859f0b4e48a4661804d22c64482008c009194a50146cf864721a100260ab8d5f029200240088d4b06fe31c401d83030d82341c9d580d50102368495c8d9b1b4614dc3688d8f03824dbc36e91210e2e040c191830d19851b460088d4b0d82341c06a81571abe00249d58149034207046618da30db203cc91486c527211b061c4837f18e200ec008810f0b3e183c2d486110abe158c2b086c1009e07a410e82a500fe066493446c18022)))) (q (q (ReplayFast.packedGroup 6 0x21a4412831d0ffe00f401d8099022e3762356c3a111c5125e474861b06ea18bc207864d00c600f401d804100ca227c35f920910de0ca435988ad0d5a387c6ec8c67092e1264ae548ad80c6019c278851f2ae51ab647486bf24121acc0328063065221bc01e80410d5a22b401e8041207610542a7903c8d5b23a435f92090d660194031832910de2edc20a803d0d5a15247744bb7807a0104456c6ad1dcd229602291728fe31fc483a488586ea48e44568183110922662f687968fcf148cae044e987fa11121e2c34b07890dee76695151ebd0dd61bd837509d11f4601e803b10264534395cddb1d860624759471d829a3baa353c0c32576507a1e3c63d25150dd635383c706f61a9c1ba87c924621a0435fc89f012622fa1bac6a709ba186c3ad86bf06ea1922382c6eb01261bd645a83a1117d1bae44b83a1113d0dd61ba86eb257a2272375c03f0082024c18e88b529c2217a35fc6330c621ae644e923911091a9e1ba92bd11cd0dee1bd86a6872f0d4c1cb437b8bb60dec11f806300c2019403392bd213a1c72359c89f063a21ba353c8a511da4824439831d0582019403183290c3621cc01e914d1dca0d341a5892b105e16ec85844e9914a23b404988c2890300fc02094e6888744ac39543c5856652b21d0c62509010e5e11a85c726f509ae0218e511e92113c1358f4e8723352c0e0438d87ca1f42135c26b0bc23cca149c17905aa516a135c0471e5e010c7288ccf19a23d241358293053109ae0238f2f0086394414b822101be0af41358f42871700cc021939a85eb43cc917821484d3496c31393fc84c701bc03981270242189ca3041cf82824e620e1c0eb1339029605d80a5247225fa052c9850176175405289831132262c31a85250bf218944c4897d23861f243eb91cb260105d612d91d6814b0294341898a814b25f4052898712fd02964c2862712aa185c2ff862513121d8c4c090c312f643d43e4875b290a0c744b340a18d0a262204ec5970fcd003e04e80a10aaa003c05081c3275a10c49f880a502e9070e04e81cf02c602841f781c30c0a183c274839d02ea083e22784d2839f070c050938d183a36e46d48cc316224e3a0e1c27f0142003c30792b908624a5428d41759aae032c64940a1814202961ce809c8143028404e800f0076366c05241578756115a050c00f013a02840ab80fd018a0094860827f0b2e169c00483af014e10f42a686050c1e18442fe906d0a31055e0ad86110aba158c2fe809702460294930839105f5028604e800f0142025c1cb80a5a7a232140668d4e81434eec04e800f018a16a4012838d072e1ee204ec00f001a027400680a5001e0284007809703510296006800f02ae02946854157801e003406680d9190633e404b8c4b04d1029695c8d1481430094a2c8d14813b342c06680d9190633e40528d02812f00ec2b185611a45003e04e80d10142055c9c68c1d02ea353465d80d11aa612bc00483a1018e321404b8c4b001e336204bc0d100120ebc64d8999012e4b120bac17502af055c04e40a1813a02840abc0d3001a342c068839d1a9d02860ba809d01a2031c642844f02ae058c1f780a10c0a183c26984e882eb0e740abc09d018e0034641844f001a342465b86050c1e15742af8d1909a612c461140a1813a003405081570aa2150c68a415781a600342a98d0a8143181430784cd001a02840ab81c302ea32dc2a58cca8387343c2a58db882eb00342ae855f0aaa34242578c2282af4ef4050c09d01a6003460e81c91a15027604e8c73001a3184050815718b102860068c61089e070a04ecc5d0142316c0798c7f096200241d0809c82af032c0ab40a198ba05d405041c398ea03640abc39d18c902860ab83c90141055e00483a118ba312c62f800f81f20272006c009019e032400693c718b2113c63983a1001e31740ab8c5f01f2070c1e892d52721070e2278c7302eb12c463f41578012113c63983a11896316c63f84b1016351443d7400f819e00340648c590162012c8a9800e816315742af8912801f033c00680c918b218142cf85a90c2215742af81a518de0d1c05d867d1b1e2dba006c0d7001a003c35980a51af9014e0e786f50dda083c18e93e8801f003c02980a18b3e169c230409d80aa513a029c0c9001e18143078c1d07ce324c02984cd0a864b42029c0c9001e0f9c6498c9522ca324429a8c910012014c24c93d51901014e2ae854917fd003e02992b900961aa401d807f224203c40078cca80a7158c006855d24c202742278053042e0024302859f0b5218442af8cd719aa32d467293f3039e06943a1867d068e338405d86f522ba0d94106405380fe027405081a500a50286a2c8cca80a7030c2b1800d0aba498403f804b00764484078809d089e028430885fd0c0a183c83682170366167c2d4867d03560d1c8ae8c7100a6329c69a8d25030e055c37586bf04ae02c20abd3e905be02c66bc838b1ac1014e025803b00fe4484078800d042e158c2ae926100a600241d080b11932061c0ab86b90e760f4425592850a9e34da0abc2170ac615749308d1b04ae34b41c58d30816300241d0855f27e602ec39e80b11a420d941b18a6e8163002401c855d0abe073c3458175186d028630885fd0c0a183c836800d042e014c00480390b5215742af8d3b1a5633cc6678dab039e0e849f98c370e7a) (ReplayFast.packedGroup 6 0x93604a82af049912062a68516872f00a4016818486eb0074304861321c6534c01840c1848203040474207894a179c24e40678b8e09dc13e81d5040101961c2923280c739747c982871f39018600e804d22fd00f606680b480770c3486f401d840e007403282150076189c01e806300c2019403387eb22be52dc48940419b8a063471f403f8b5a110201dc49506ea00f437a892b240e00f437a88ed007a081c37a8859007e230c119803b105e0ab424a8481121a0dd43e190a305860ccc0b481c906ba1f4201dc03d040e1bd442c803f118608cc1ba892b092a0b0c2d98621102600ec48692130f921f0c39c90a3066605a40b8890720ea23b447d914d124100ee37a803d1026081c42c803f118608cc24a82c30076233402087c90f861ce489190a30f8e0ccc483816920ea23b447d914d060d01061ba803d18ee24aa01dc03b008211bc1fe86be807f00f437a8375125616cc24a8621040e21642e7803f072e2434240882f0c8a233487a8465217d12061ba803d125616cc10388590b9e420c3e5891d0f0e178c2328481119900fe01e820710b20aac156803f105d0e5e01e86f500c6018401d804100ca019c1cb88cd08de0ff422085c122bd0e5e01e86f5092a018c030806500ce1e4c356803d06ea24ac2d9864b040e21642e7849500c200ec0208065057a20bc11790831a82406470983970f951e4e1ba803d1256081c42c834b105e1f7c40946ad84724dec2e1915e807f00ec01f86ac8deb00fc0208377242e4af42fc856d12251bae2d983612871185e16f8f88892b00f44398377257a21b2208c18d030e37ba1bac68106e90e8608b84dd1e0d0dd61d0803d12390d1e76f8e15031a3e8201ec495007a0e841ba820700c60184032861706520d1c15e8411069a209443482ad063a403a1a3c617030600f41a385c706b24dec11c86f48c2f0d1c3754495868e12543758411868e060c37a403d8c2e10441038061007e01943c982bd007a3f8a3c9c347007e01043c9403d807600fc705803d1d9e0d1c1ca880b1f11185e1a383750556185a208c347040e018401f804100ca104415e8793a9ea245a35fc5c9088110461a383750822185e156882b295a0d2c35f44118fc60d1c1ba84110ffe1e6a208c81d068e0dd42e8864d007e01042f18917090215ac30b88cb0b861054208882b1a921e4a40ec3470b6a16dc465882b295a191435fc6bf117d185e3f588e90c2e1d5c2f18481124a232c20a9211247223da3f5c03f008215b23f1c34706ea00f401d803f0fd61f8c1c9839905f221bc40dc2df1c351f8e1a3803b0fc60ab441594ad06960d541c78381117e21bc1b282df1c391f8e01d87e31c25206631390908fc70d1c01d83810fc638523ffcb85113d1fae1ba803d0076376c1a3803d00760e4c1c08dd71bba0ab41b2882b069622fa3f1c367113d1c16161929a8d7f18bc1ba834725360b0c1aa886e8d67140c0c24375840e0d1c42983a110950d1e3598375068e081c35f883f167220e235fc6b30d7d0d1e30b861f068e238a359c3750c8a12543f186b30b821c123f1c5b30b9a081c40c881d104218dc1b3861f237d1c16103884b11c6490c3e190672276225a359c2070e0a210c43186210d651c16103806300c20194033861f21fa1f2438686b3107220d452b87e28d6743f43e19067007e010489d856b112d191601d803f04720d2c99e43758d661c14322835f06ce220443e8375103a42b484b8abb11150dd68d787cb0df612541ba47dfa1061bfc58646458fbe191443e954f235d1f7e30c85cd28322202382c6b3092a081c41a8841108646bc3e4875b003a00fc02080651096085441c831d290a2144422863f0aea16542b546b3840e1afc4208843107e46bc3e190670d651afe35f88ab10f2187c45d46bf8b66125a35cc117060d125e1b284968d6740fc41c46ad869609da2b7c6350a4a46e224bc233216d0dd61038839045e019400e8215007a00ec3f583750132528c1428dd4892b00f401f862706924242209c797078b441c87e43978826164a1bac7eb022e21721a3c03f008217042b7420786ea0e5c30c862f0c9a018c0208065092e1f243ad86ad0652081c471889710d20c7424a8648840f0f1410382310d5a0e5c24b87c321460dd40c1885d05860ccc0b4889d065600fc020856d0ad617fc2cd850d1116449c44242078d5a125c3e190670f921d6c3898375072e186401f80410ada15ac2fc85ff0c0216542ce85c1040e1acc42f886106da0d1c0b48a812aae2192359c4970f9a1b5c3e4875b078a0dd41cb86190c5e1acc324831d10f221f41b6834702d248fc3f546b3872e019403186ad0652125c3e483750c3218bc326804109b21ae424ac70d063a0b0424a82e309323572103c62f1102239c4318575063a0b04ae082070c920c6426a8129095a133446946ad807e010431392090ada238c44b80931169125e1cb925d078b0dd424b8821078a22ac0c18880892f0e5c24b9209078a206c3ef92070f921c3452b881c892f00ec01f8497103e08d4159827b0b8622d224bc375007600fc0c1881d046a0acc13d85c3112d0e5e24b83971196120448b4497872e0e8446383a111c6125c434837500c601840328067112e1c1418e823f06da432c480868508fe44f446e4497a4121c121cbc4970d5a0e840318065112e1c1490483970652)) (q (ReplayFast.packedGroup 6 0x1d643858567086e3eb4171818d1c351d665a78633063a1ed43248c0f09b62ef21fad34122ba2c441fa88a907fa2ddc2ea865f02f224321fac47f0c9e0b0418e863307ea54ac2bf858d0b0a33ec3bb879f09ee14dc2f1452f85ca1a0461d852f05820c743198681069a272416c8c0b022e1a3464f937d1ab114be3408b72862f16dc327822f0b9e0ab42f1879d225e2e943ca42e5a15a0d341728d470d02302c340834d05ca252418b88330a23060444543179a8e0b6418b908d273a2aa44e4431797c2272408b80991dee1b5471442e58a221a0417285130cd242b46028bcb08ca26948ae8a230a5e1d6418b8a9a8eb308bc3d2452f845a08fc3d28a9a85cb144c28889490d02285408b82e517c218942df8b111682081e31182c1063a18cc10342e7a2620852172ca1505ca0d3452442e58a2203ac588894909e61a041738a3c840f19243da87590e16081c92082e485cf18cc18e81170c46119432487bb0f6a1ef43a487590d2a0b9c41082070a7615041d781b7036a14bc3c19151123e1a7251ec68116e6252408b8511162216fca85878d01d611942a081b306de51d44694a1583021a041a6881711ed2526340884d10ee1072499c181211924ae2e285c712564eb4334904c925719a4714492780e247c248dc16912350f161e2841a924b092c9ee492392660d8c1b38a4e922308a41138276921710b41df486f861a07048b5886e8b2716d43c394ab0b25241631785230ce514fe29f818929f123ce2c485852b31239633c85232381237601a814701aa1a42464c15f2851226e07c84ad025919e629187db0cf10cd6163817106690cbe2fa832e912b0fdc4a490f490d71374a92484f838e071403a48298c9e2252402c3ff07591c3e091802b03f91b5605580ad004a48f2369c0330072387c3238e308cbf170432c85af048a22440184581806600dc01c80351daa374c21b8ed28947208431184a28afb16cc92b841a894711f4a6a42518b6e0942173c03300720b9a20ec36f11a5095612a890b083a1a14491425584aa241420e89230afa232428984a3124e00e401a908711e618d429288e509ae081c3ab90670f2d15f62988039006623942be875d0e920b9a2bec039006a2c4410344a3883a1a0449142e788ca106212ac805006600d412a85830b020b9c05d817103221b4c89190a309fa11ee2fa833285cf095417385b710510b9e1738255047210744918353006600e401a8c7b1de2376c77b84370b6a2322173c2550b0215f420e89230ca600e40048033006a189c16685b7105252748ec816906be0644369912320ce13f423d85ed090a185488988f30c7a249a12ac2550c36239212ac033006a09540c886d50e72239423f94e884ab05a40b880bb083a248c0198037006a0d341b78341122a425c1a182bf10d620a411682e70e1e0952213c5c90cae1004287926511b9107640284271192107448285b3006600e401a86610f921f3439c86d7032205a494a88e508f6187c25144278cbe109c05d465f909e1f2c32f90fc909f197c37d83fd0b6600e400489110b82218442782511052436c2ec89271176226a128c033006e094232fc61f11c910762d9803300720fdc20e87491ea5109e2d9865f0b6600cc01b8427109e30844148231200e0952213c8d711350f0601781d5084e0f0248ec143061a2e7a00ec01d2289245e00e9160922700748ca490d803a3672483c01d20f10ede00e83b68a0f00742834903803a2852480c01d159123ee00e953887bf00741ef41d1803a074247bc01d265d190e00e864291db007485247c5803a1f12474c01d2a41142e00e850a91cf0074a8e48e3803a422246ec01d2989234e00e933091a3007489648cd803a240a465c01d21a9231e00e91ac918700748ad48bf803a4dc245ac01d213122b600e926c915700748c942b7803a0ada44fc01d2321227600e90b481d300740744897803a4562445c01d20c5221600e913691030074894487d803a44823e0c01d0f8121e600e90d2806300740184075803a01d2431c5d110c521ce00e83ef22a921be0a1812a84c7098c03780730242049c01681f9078521b6298913c8f4716d43d141cf81f2073a26fc61b09bd21a601b8be490cb03ac5b448638c6a28f2430c65911a11c9e2e8872690bf186c908485d87fa311208cc13f023121660c391e481831024060443986fa10e2429c48b29a5214631391ee9097189c87742fb8c4e0bea180c62706010bf631382fc8c57189c315426b808a09aa422c651294d08d611a947a9087189c9ec41bd8c9606f2249c61f092521063279218907f4e0486b48238c4e208a41cc62127f120d630e9234905f50b429b94f0823303cc08c482b84ca4b0a412c69320fe0b0c9098583065920863119252903f016c028804d00be17e42ff8d90903b38247ed84151fa1204e0a7814d0c91202e9189107083509c6138825d05310bfe31382fe8fff061c12b47eba2da0c0a347c0470d1e08323f1c49915dd1f7e2d98b708fa300e406b814d0d3115ee01980c70d210de606185dd06f246a220fc01d0bba18fc1f0857b0906107c1099137232604e42694793a666503a37ac3ef25a51afe01a80331ba109a60af82688d5b5074098464585120a1c80445e79d0639e41428e94894b119487f852122461e245f8449d856648bc14f90f1256512562db822f2a51) (q (ReplayFast.packedGroup 6 0xfdc2e689171209107e34089bb12de26cc1a6841f0fae1ce43ad867712ba189c4db872b134e26d42df8b0f13351cae3fc836f1871107e3fc841b2276269c4a0910d238e107c1bc82b520d519de30e831d0c6e26cc32489b709b62872319d1830e55082e143820a814319dc05084b9057e1fd43ea907f0c664c5449746338142060c31947f58c6612e49b04677814218cc0fd86768f23148c4d34677830625ca319c6330d0225e2319c0a101261a044d2449388fe148c47995b281430b34050898312ce124c4c484b9059e184c3008681131619dc3eb8739130a16fc319852d130221ac4be4633859a124c4c48609130a16fc05d86012441028616680a109270b344b38633131618dc25c84930f86419c88a4493859a1e444c189670c66262c31b84b90c260afc3fa897d0926430c4c047f5859a41bc4bd47918c260b3416784b912ce18cc4c586770faa1a4c918897c8cef18dc8a78677127e149462c897e8c670ddc3c844b9859a0d7c3fa8967097224fc1b38791131512e616687f50972186c4be44b98fea0b3425c898312fa1fd41668c5b12fe1824341898b0d0a26243f782cf0ec6260446888ed01760f748de44b98fea0b3462d897f12ce18cc30484db18be31744c486811316106c3eb87650eb6192405d830d097246f262fc52523d2262a62ec7f5059a0d7c3048c5d242e262a62ec7f5059a316c1e2897e98b70b343fa87ef083e02ea62cd52f13161fbc291898112064a525b4c137156d2b6e88391988feb1fd4304835f242d25c61f584788feb1fd41b180931349232e2e386868feb232c4bb897906ca24f43fa89710c3218bc1e2841318b625b23fac8cb12ee25e41b2893d0fda0b3c15f861915b625bc47388d112d205a487a87c3214625cc3fa91dd125d2b6e4bc82cd15b6523c5b44adb8b9a1fb456d896d083e25d2465c8cb0d0a25c2465c97906ca24f462c896d1196316e3f682cf0a4625bc48188d0919714c44bc88cb162225aa465d5c10fb61a543f688ca98b31fb426d852508361f6c34a88cb8a76118c465908e988b06146a88030922f11944de87d890c3245c43049bd8b6a1d244de84169847220488b45e5846217925f2d0a320ce0b1c1b1901a97c316ec85d401d809600725dec3eb25a50bb658882ec976f052c0a781511d811b3e367942e974b021c04582a4973f10dc9544b858c9655ea435c47f0c3621aa424c06f10911c4616181170e2232b20efc1df00612db626b841b0a4a427a45bc4d70836149445b4a438bba290a535ceb51eb606346fa491f804e29aa413c827123d076e0ed821896d325a44cb836312f52d061b08978962701cc23c49a99352149c4d947a5845e11943d24a399472148c2928a24947328e42908a2e960718dc31a8b5695f30d841b28b40923f247c5074aef974614845d64ac9831606247624ab7838a059a06fc0df00e92aa6623818488b70ff42ea845a95030d949814a6b804a0b5a527ca1b11662d12524c7890a7929164b382c10c6e56ca521c0c3234914fe3a4912f0d2a14fa49bc2c3126d29060858615238a061251fc47508e601d251eca3d0a46149457b4a3d9606149c57c4a3b96262c2c2908b00915322a47dd4a3386ce24fa514ce2b1df206347e34a1f86c6254a4e8c9dd06ce274250ac06d00e60af2504cfe9049638924fdc24b1c4d276e736824b1b8d27560619358923f27541b389ee904f209c48f49d993b22ed45b68361156d27664ec8a7d06ce2ca24ecc36506c629aa4a4c1712b7916f63bd86d70b79233e0b888e480330064a0081848b7b02642de88ce926f2b5c1608b26923f28041b089da904f0d941b189d288f741fc897817127de13e42c8847a8e7f189c16683510e7d1ef63de8a0906de209a3dec7bd123e2912494c6211671247e0c189fa921b3f9c81782df1ddd22a68458eee904f24dc4138a430f7a29142e68685147622a45198523120a1f5c3ea8739225e287c26e847f266e48ac30d95048a7f0fdc2da84650a7e13ea413c9fb0f7a291441381831412243420e8a32921b18643de8a45104e449ca838a2906ce276420f8a40920f0b3c0ff48a993f61ef452281831412209c469488b83ba16ba3dec377257a2902198c23306ca0cc23ddc40b120d0b9661a862700de089c9fe82fc847f1a1411f82e50d020d343de840f0f76145c6a38b1890ef145c3b847bd8f7608fc3408ae716321a0411f834d06de20cc9a087bd163920ce16a817906811ef643b888122ba18942ea865e8f770d341b7934105ca1a0490482cd0ee243a448a91d91b62440c12281790a2e210c3dd88e300a215da3ddc92911c51e7623283168ee7186c89c470b96221dca11fc36f047d14be77c82df1fdd0fd651f8a16847f0d3416c95c70d0214bc93786250d0a16fc385823f08fe2c442b383af09361d7c3de83f512f21e5618e86330c910fd65888117040e2ddc77a923909cd08fe1a683f50a5e351c34282e50a2e18942df8681047e08e484984370acd08fe47793411a8e16fc31285671122288c212823f067e0d0c16a875982fa00c211fc8ef22ba169411f865f0eb22a6a385c52f0d0a0b9431285bf0d021c2a3acc2ad00090fd6297868505ca16fc312868107ea1c2e5fe89bb16ca2c4408b820687eb0d34297839d07320aac6a3868505ca145c340914b05b249bc31285bf07ea2d3c4d282c1063a) (ReplayFast.packedGroup 6 0x142a1efc62707bd39360c48c7c9c9306bca3a8103006138ce7ce81491d7d36ae02480431d35111e223863d8c7a176434344479b560e542238e329c7f035406b90289c670e04718c359294936ae1ca84471b560e049ea81aa9abf4f540d4463d8d0e18f46af4e2d8cc2187cac54e1f9262060c4974dab872a36aa70ed1cf2856134a6d5c44706f6387402583810356130c25e8139017e508491c887d0d0e36ac329835906ae18544e2915122220fb48fe91ba9c3b111c70bc3810359385631b89529c1f17e4aa1490f851202d2432c16309e2017c0398900907f21948a540b5819602d4274d1750561111e48781a3284236ac48794050d0e194c335834d06b20d5c84393f1010e06541cb8185005613a49f88d9d088e48e4a3589c489d34fec1f784e901861144123883e921f0e544874e0b88b20dfc25d490f921e0e046fed17d08b10dfe2d3837e921f0e041f7890f035d37de00193909beb0c341858f2c8b332a6c2928a8e888f52a49678599088d37c61438e0e9bdf0ff4a45845682670ff40994de99e223e7475f8fa11bc7185c01d4d499a923c0a6cccd99102d32ee13790c900d607fa51ec18316bd270e1c090a903550a862ca859d0541046e0a3811a935332ec7d947918f22270c51e89b08f2326a451e87909bbf25bc0c189809bb33bdc7e281871ef1375e81185e1209d374e7c38f09030e3f82050c2f901420bf26e8d149043a0b3c17d4dcda7fe0b5c0ee82789b8f4b0ca504dc5828e3bb26d5c6670d0d36766a885e11b3a352a6d3d1190bc536962db87bc840b241c1024da3804e07643dc4da1a12e475c1a14d9b81fa06126bed39325d531d62d985b51329031e63a80c69a9f353c0c481871bb134a66948eb71afa3d72694cd291afa06246f04d299a523b226b3c8c70601354e0be82d30061323e6cd8fc89907076410a441188223d5263ac0d518e919166478c82821b1824086437b9aa60dea2f3c6450bce359c8124d9f9fb63676782818d1c69366e716818d1df5363e7cf8d8f1db936461258f8c888f111c96d83fd07da20fc1d184568417050c1054d8f831a384a01fc59d007d100ea12843c811f100c0474d799f8a38a40c48f7883b742f40ed82fe9aa335e47d444119aa210440c48dd69afb061c0c68df69a47348c7244d799c320634771443d8b2e169c21e4d758b2e169c2224907920e0bf248bd3411066245a483c90705f10aa62d482a89acf0a2c7fa4ccf8c22183c6674d65918e0bf26b1d0bd03b60bea56cd2c908b92b46568846515b135869a0803084170c3c1054d5f870219f26aec68309cd355e036806909d9354e8c38eb90312378a6a8c4111d5d353e6f8818d1d6135366f5818d1d55352e7d485e11fb5191632285e68e071a7438182b1050a0a2472c4d49831a38ca6a2c03b1f9134ee2cb85a904f934de09980a69a6b3bcc0c38f749a633e7c696c5e11f8134ae2cd91fa9a4b1654ac64c9b9fb634947c14c939926326a12ec25d23d534a60c58e069a4b061c7824d23831a3732690d411035d346e0ea82029a333f8c80782df1db9342679a902f06263fe239ac2730e6934162cd94fe99f7051c9014ca7994e3b0a679d0311de60b7c7f44ced82b25042672cce51d91185e75f86171f39339e770901305be3f92254c5b30b6e12a252cca59055a1ef2672cfb305be3e32671c049008e010c73a4cdb806a00e40198dde992b325466d4c9b99363a740a18ec099c3011c0228f0e992b035464a4cdb992a03640688e0699b300d401b80331ba5335e8bd87bc99ab089c1944cd1861a0c4c7fd4ccf821a21f2656c0451959332622c840507c5330e06b9176995f01146574c8f81aa323a2edd2bd0bb64692660ccc11d91320e6418c8e9927051c6494c8381b2320a660c5e11d7d32ee2f08f9c996b15ec8b7929e995f01240238f26995b011c0218e4c9953013c1108074994f3eb416f8f8a993b0ddc1cf471d976e1c7264dc149028e04fc78940df8096037a0fac1f5064a0be264cc22504520be264acc95019e035c70b4c959bfa034c7d248a1910a429a063c8a11cb6031c6fe41ed83da0bfa649c14d02823a82648c04b01b601d2647d27d24f239fa450c0cf0192371242ac8551142058449644e989d211e2642c19b09a531ce0a38c728113090404482a29907032c7314c8180a20f9403a4c7f81f24e7a63dc1db217a0c0263cc63f217924966f48f21124a3c2a0dcc147037131de12587bc98eb032c0688dc098e7052c09f8f1a98e305040a78ea892e303844b84c6f850a0a2471e4c6981ce11e248ec0f91239319e1868b64947b149429089ba947728f451d4c6582b213ba631d339104d3186207942a98bf0d8c1b28a6898bb165c2d3844098b7189c1778614815309940544c59808e010c72c4c1394a2262250ec3b723790f3e25793ed25aa0f3a14bc2971367088410a49a781b64fc411b87b893072b54580836514a500ee09f830d007650741914917a41600c2011c34d1a8e008c31285bf122e014402585670856116248bc36f069a351c011872b0c4a16fc419855d1122159c212865f006216940be834290db11fc4364023869a351c3428023215a145a011c36f004523de23f88e490d741d428b4023869a16fc312934110d61a14a3580231a8e145c1a688f690d70d346a3868518251fd6291922712091cae1b793408cef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c53b847d14ae136442f948512460ebc1868627157a12dc2b683c926110abe5308b23060e217c08b83af16562b148f3921d13de2c3459041158f5617342d98497022a1f1c4a487d30bba186444941158b66125c3d581c90b9a13cc08a8b2d0c3e48c459c87cb14ce220c4438b930df60dcc61084eb2a96114c4fa94110a5208c4a5182af027a1dfc3484115839217342d986350c32553487e8115106e0d7c3e584eb29b6552c3c384632822178c03782ab148520de2af8635039217342d9954d21fa0d7c3e594750f0e0454275828129b605ec0bf83dd08c600c42f18b530556275208ad0fd0f921d6c39c87cb0df62ce42d9849714ca20ec41b830710be521408a8117075e2af4526935b243a483453189d304620abca5147c78b66125c92287c32246428c5f28a6716a22e4c61087c7046227d2449c5cd129218d40e490fd2a9a2ce43e5835f18be1becaa5945d291e30840818185166e27dc4498ba48d73449c56b86b9171917ae30c86310586228c90344fd8be217ac2f9811309f91f4e62f8a690fa62a427aec18315993d6e0c18a709eaf18bc8a74f55812629ca531ca631eaa2a1a5f5c2c317d53d561b187d29ea7060c5a84f5183062cd27a7c8d715612a7e5848705155d229e3ea86932489228e3e191230f92192c2428a9e849b16cc31382d9114e228c5a7847d246213643e587c91c5a1bec39c875b022a217ca4283af16e6479c2b6935b140207841264f49959e2d3c23e8c01822e13647164beb822e5682508cb3911ae2a6a197c171065e532a3d5cbeb01d613ee5088c0089f343ec3e1912302e213ec27c85910bea30c2243c559090e1eaa7a1c5c90e6a1102799c3651e652fae5f5914a837b188487d81bd0f861634a614e3983021b325ffce390cda38aa5fac0cd20ee49ea5f5c83f17fe21342e6836f01d624540b48beb2b7a2fd2430c3fd10c12ffe41f8687004603ac5ff48d383024cd44694b6b8c422daa79bcb530a0d044e3288112973712145cd433186ca56b41984b858c422e1279ac64b0c3e11f490292309bff23b494a4d4f9a9e37fa6e1c1ab035a4d246e1478f86de0d343c74e4d86e6552a701c36f122933be68a8e4d19dd37769e48d0295930dec3368632820b1824082452f8a5e40da535ca6b1592380c0c38ddc9d83144ca2448bf8c1e181445f4dff9d8237fc0c58f5682e705cc3368a289e67453c84083309b874fc43194d219a4206b257ccaf9031a370a45fc611117e41b2749ce93206e3d0c81190050417032c1054ee385120a2c7fb44239dc6108c18f822a817343cc05c4f2f81862762777c211053d388e7b98eef0316388a772ce1b1dca062c7b54f2d984217748eb82a49cc3195c2cd85a308025242638cc7118e63b2a62ec009075e31724f0c9e1202d34ee69d8c5b04ed376e01a80331bb52786711902f20823bbc4f08fe69c1b089c0fe481b9bb6206c7064e0589b62e2a6bac4dd09b62ba265ac009075e35d21d2c3eb07490f2e65a80b307963812054c0a904ca009c9e748598092010c73040b781ea02dc42c48d191a20bf2793d17103813c860408d9a9c23384434380eb1a8e2ffa789d3d505f93c2e9f186de9e130e7c48883289e0b084ca0f4f038c420b0c6184ef1828a3bc277dc4db13313b8e39a80e71dc64eb249ac4db12693bc60a88f12819303247d38e651f6a3c6c1058f969dd705340a08f369dbf3b7c82b49fb9fd627ec80f4e7785120a1473b4ee9830624f2771d1d708453b8689389e4839f035c0e74edf9ea20c4c8064edba05a40ac29a8fa89c1338e471b85351c113b662ee82a49dab24c41b1892e9da718d431b896c9d9f16cc2db89389d73039c9544e81960619ca064ceb901aa03247404eb99f4e032c7324eb782863c6a75ac4dd09b62a3a589c9270f7e2c4c1944a15942a4b4a4a1c62f12862564382897c875b0fac1f383ac8547084c1514e5586c627fa528ca5113112af655e8a6d030629fa27fc5cd213613fa729c5cd2b79390e58884db17e538468288fc50a6a4152705ce111c1614d429b90589c233f747f085331fb5382e82e853920bd15ee8b7857a83db0c940f64c85990a19f2489c5a90c22244c88f4df1958645a45e04dd382e6117c6e941ed859e07b26a6cd4d1e39348e6918e669b93384476d818d1f31294652889ce98df31bc6e1cdc9050a0a246e14dc99be23722637caf9031631bc14282891ca531be72a82871ec52be66378ed9050e390a546ca8d15f22e224f0c2df0496278247fc8ff1c153abe75789a49d630dbc0d54eaf9316024c4bc4ea98b7608c46184ea18b4e22fc8394e9b8096014422c4e9588fe42ca19bc1af066e06a23c4cb490f1113461fe829509a118f61ed8030888f0e4c31e8446905f01f44174e4b9c960a1c7874e838a6e06ea73fc1871dd139e69f8845f036118f6336863c9ceb03e49c847a787fa1e9a736c2ad141d398e534852314e5381e30c91be9b23381c6c88fa49cb703240dd482f81ae20ba481c90320e937468fa8dd09aa705e46a9471d828e1c7249bc2d9126d1ace04686b29137053c44d457b808615ea72cc13f25e935f60718d7c8553167c15441f586aa07d2638c14718e1242e1f5890a87ff0ffcac346f58a9e1bd2429c40510a50c262fa8308851b173c1464e518192460247dc63f11f5190e313864291d3189c474450b8cae) (ReplayFast.packedGroup 6 0x121429391850fb21bec24a861d05b656ca170c2e3072640dc170902e85c7404480a82e186ce1ae2088c5d1145a27fc2428527230a0d9c6cb811085932d8c51b831d06ce0ab40b7902f072640420dec36f11a631040e481bd0427084c04a41bd963e2de418e8c2d0c620dbc5618c530752292c156816f037a35641c98d3c837b0c74160868d182105be1cc838f0f7e00146e191a108be363a088c8350fad024607f8091012a04440b781bd224e2bf20dec621240e10bc3e19067154644ec5ab416f81fe0254088836f11a62c1c55686210c5e2d841b3954c812b0dbc886837907260ad404a411181fe0dbc4698c3f163a30ac5608b770c7212141958b770b6606f46898110812b41ac8cf40918b661eac07f81c904260ea40b7861921f61f24386809114ce294c52b8a8e812316cc30c90fb0f86419c3e4870d012244ec5808a5717e502462e785b30c3243ec3e487390f961e1c37d8883110e27d458682ad04a62d5459a85e30122025423785c12a7e4b9426f8b428527306c32e8a9c84270dbc0e494750526030c1bc9509042605f472483dd114105be3d581c90b66192c07f832b075218643188335090a10bc87d87c90f861c34389875b0222215c52f8a730f2a0b0452b81bd05920c74243884102de05ac63f868f063104462e786190b6643ec3e4870d0f961e1c38086fb0f8610bc2428631022208bc1568253092a2c342f1809508d61d443a686e922de1ca4a0a8ff3051e0dac185831127d206f40c582e282231c3424286310c32192c4f68831105a2804160831d037a0b24243811105c205bc3ee43358c320dbc46985b321f61f24386833514d2295452b8a90866b16cc30c90fb0f86419c19a913b09362c2a19ac5cf0b66186487d87c90e721f2c3c386fb111222344fb8b0d055a094c5af83350bc6024404a846f0b8254fc97284df16890ea61b794750baa157c89990ab2466101430482d30752354a33dc36f11a5197689d8b508ae735541c98d8489bf0ebc26f449b98822ff49388c0088a717342d98452884f175c15244098576433a1d4c34b0ae60ea4884934304ee0ae410a8574880b503c95480691a410cd65eb8bd915c62a2c59b85b30c6a2daa198cb5101262fa2157c705151d0aa63828a9084a716dc156822f04a507ee26c95a11962496c6db41bf83062d1207fc7ab0d0a03fa08aca8b12922a2207fc7ab0d06045407f87ab178206fca478b8717420724610837309d62834aa581030552101c0fd94da855323045d58a21090a149c44295550cb906fe08a80ff0f562f0454181bf174202ec23783fd172a174431a88c10abe175442e910507920f5c597842706ce2eac293867b175d06fe5e08a83172a2e1c5d0847d0b6a2cbc1b3861b09b24d843ec87d717721bec39c875b09361e541d78add241a189c506856d055a08bc04c958e81ff1eac34181150f5603fc0e48ba9037e1734a478ab31416030c154851d055e05c4a6383f718420dcc3bc877d275a44043d188451ca90aa60df840703f707ec55a854928890a8e11e82a283f70a041ee805106e613ac476823d1e0906fe061908f29b6101420481c906e613ac5108e4881ff1eac08a80ff08de0aa45d4854929be05a419840ff822a03fc0df8ba881ff1eac08a81c9175203fc77e8f5b0fa63a6c3828f5d03f6430c47393330922009c0b488e3066907ee3138efd222a1f6438085d1107602bca07926705560ab4523835504ee07ec3e3483ba2861164a398c4c8f8f060c5b840ff8baa4d4474d84070abe115c05e83d7084e0f745d487d301fd109e2879333084e117c21f40ff880e02fc3e085d50abe195ca07833102d24a543e385ff0c26181c1c0863301fe07bc61a433186623d6a41bd0170bc2410a3e9d1671be11f1e0d681ab27aa1e4c53547c191da1f023d1c1af269238ba35cc52716b110661c9854929410cd60b08b7085530aa47ad8ac2855308cc15781bf185a2de46f882a9066906fe0c181be855f2d7462042a98e4a1dec0b88bdf17362f9a0dfcb5916f229c45b1836502e2218a08ac7ab0d0604520c7c2c71145045608a87ab037e2e8c5cb818f0c3e16cc87d87c90e1a1ce44a58b30849b48345dd418f97122e5c23e861f166218e40e485b321f61f2c3e487c30f9a1d243b291230dae09340618373184213ac0d78a0f02d204a404c949503222eb414094db0792118c0c784b6849b2e5c30f85b321f61f2c37d8b89150a2c3450787c90e1a2cc452b8bbb241a2b7a0dfc1bf16b62fcc91887c32146235c5538c2109d6246c51741bf8552523c61084eb02d209340df8639058e41bc3e190a30ec2163c1188f35144506fe5e58a17246208c40df42a9849a49143e190a311ae024c54d424d8b6609347a4418f8932106208ac7ab022a063c1548b2517162e64447836714f2523c2758abb16f90aa631a8619085e43f45938b8d0f92541c23e84d90e721d943ad83670c921ae453d8ba7061a189c0618b0f096e0f24892418f8f56072427982a9164a2e2c31b861f111e43f41af83670f961f0c3e68a790e921e1c83386d7291e3084275954b0f2e2df45028169282214a404c818f027a1dfc3d195928553186431a81c90b9a16cc87e954d0f960d7c3c39475055e030ca6d82a908c6178c15589d50a923cda157c61921fa1f243ad87650e1a1ce43e586fb0c6a553405d85d5055e)) (q (ReplayFast.packedGroup 6 0x1f5c3ea8739225e0c4450c42e39ea62e62162c1fb04260b8c109867b063214c427385051d821714289839507260e040bd817f273a51147059475006221f4238947f16a6374c6a882c5055a1662171c67b0a620b8c18c862f0a62139c329835315123ad404c8aa1154616fc2ea83092ad90d4e38287a516f90c6660f8a1883f7084c2988a2f047e18745d182c3046207ec60d8171080a0cca0fdca2f042614c42738e4317e60b140fd8bd4858b3b04289939d07410aa629885231ea64d7208bc117074e0aa410942af947a2e9a154c53109ce149426d90530cda417a08bc115042614c408b83a7047e0aa451d887510e22c2c4f68adf0c62136c23d817104621e2c3da93830a7a1df40db81b522020ccc3b085e926b61922154c23f022e084c318861d0552044c30e82c48553084c08b823f09b614c45d6865109ce2ff45f595a31afd044e24282c302e2044a08bc2130a62045c27384db06b614142898ec1273a0e54705947f1fba3c1c0c68e08822f084c29882a909ce136c08b89ed15ce07ee04c830903f6389a08bc67b022e136c6bf81fb1c4e0abc2478b8883f7493c9d69286822f136c18482af17122f2c32882c3022e19b40fd42af81320aba184c30928aa55d2184c66d29bd0abe2988a2307ea283c410865117d61d743de858d13790aa6109867b06ba14c4273851f09b64142149c231058605c438f8332840f0b743eb416b9eb62a0a08ac353022a0ff41098207052626fc0b582a90612173415743098a6228ec57b8ad514a6260c0b8872711c90abe184862f0a4619cc3eb87d50e7244bc30e8311055e2e2a188c52309ba11fc9159505266d0c265cc959f15390aa613f86530b9208e48998023215643642e58169182a148c74087d5225e48ac5f7416b87fa26fc18c85250b9a106c3eb87db0e721a540b58d750552394c4a4853d15a6061c18342a98e720c4424a8aea82d7106c3eb875b0eca1ce42e685250c6a208426d861d0c920c8415484851ca646c4ad9816b07f60c22154c2a917190c66292827f0ca6172411c9133004642ac86c85cb02d23a043eb87d50e7244bc3d6831197ee20845824293840e0d4c109831118420c64149852306f2114c57f43798c3a18bc2098ba10e0a2a9218cc5250c6a17341bc8319224e252456e431988a60c621bcc41b0faa1a4c3eb875b0eca17342928635240e0c642428e532362136c30e95b3096a05ac1fd864902860c22188c20706a6045410983110b9a42ac0b483791ca615f45844353822a0ff41098531040e0ea41d389bf06a62c0460d8ba3154e18740b882c30d4610167218bf30e421a5c83e435386b249c4937835315be2c2c57a85090eee281c58c4353a4e214c472184e7058a19441618d7f0c6217dc251910117fa2a6c0b886a2858b14c47218bad15de2e5c3278631022e20844788e950eae1924ac2858d07f61d4c25182c506110b9630c85b309f1081e08a83a706b2141208ac213080a081c1728c21022a14c41a9848714762bdc57083352b81121e2e6862f0e0a2a2454e8523066a24121a9c53126ba18bc5cc8b7d066a1e5a08ac5250a62173420d87db0d2a045426d8bf111722b444a48ae2822b106c3eb875b0b9a149431a84db0c3a1e5445c8b210e0a0452172c53106b608ee2e3835306de145c6509232840f1014109853105ca0e9c243820715aa060c563420786b218bc29884e7080e26fc13f85c70cae081c3828a89108e3ad4232904b04762a8a103c5c70a620b945c584dd022e2e7431282071649121e29884e706b2121a24ac47d140d121e29284db20a50b961728e38880b084c1d483a7080a30842438b0118362f545d18aa70c3a0b0c0b883f70b6a08cc2e784fd2751121e1ac853109b6139c28b9050880b0e9c2e3865307524574109853109ce390c1ac8487080a23f45ea8465209608ec615448795be2bd40498ace880b171c32984051afe121c247c65117d62f2a243d15d0a6211948258927024e3bd408b88ef181e08ee20385d50b5e08ec11b848f0f8110165cb8117177618941038b30875308fc1d3c35b04250c461098c210b92196411c90ab21b205a4581831118510a4e57b8c19240e0a4c3e143798c6a149433987d50d261f5c39c8821240e56f45fd436b8586128a05ac28701690cd63ec87d50a7e1f6a18cca9f17550c46298831114762bdc3ba87968623188490384130f86148c149d06705250b8e06183730502536c1f382e285cb08e40c0932306a6184c1a242e3924e4934690411382264e0a170cbad1e9e2d9216dc387034606841c083851d223d0481a90210416400a164c48509fd0b067db94c11dd90a367768fb7031a3882109c7ab0d0a04420dece1b28263eb20b7c1ab21522b22088c7ab0d0602463d580ff01220dbc0e49475069220cc8e88245048600c42d485a50b3a0b349198e03241219646d881110c82212c17283a72436208a088c3dd0aed024607f87ab0122084c0de836f11a6462c1b788d3039205bc58d81c906de234c0b78abf022242ac0b48c3d2b7a30a20b7c62f06de51d448985d50752044457f8acd14ba2c244f585272b720d9c2e685b7045e0ab43ec8d97204e0a348388829072617e458b83f315ca1cac419865e822318bc0888aa514e22abc24285272b720b0430e9550822318bc1b782c902220ab40b782e105b60c745ac42db8ba2) (q (ReplayFast.packedGroup 6 0x8ac648418ba69e116200ec54d072a044400e819303161cac0bc817d0772145c1d6842b099601441d443b989361534343818b004600740c98669072a0e240e281110a2e00fcaa29353099500fe01f8441067e225c304861321c50ea64298030831700740c98195023e126c2a686870cca19a43298395073a0e6c088818b0a2e10ac1d684cb271a0ea41f0844d04ee42f48a895b5000a16645888c06875b0fbca3143a99442159c10184cb07c20e8658a852f09fa20fc1d085231622293c5c643a19622302a0c5c38903160e74acb418b893615343438669038a062caa2953f0a2d07a651081e9043a18fc520418b803a28840c981950936153434386650cd2194c1ca839d07360444265883f021605de25a8e930a661664259410b843a18fc2b8810a81a327642998704803b126c2a68687072a0e241ce839b02224cd400e81390a2e0344011872b2156451c1a189170682225c68d85a5048a122c47d910f0456213c1dc83ad007d03462a6801d03320e2499a81c701a247fc48040d18222007424d854d0a2e066485486870cca19a41ca8389073a0e6c0c58421085605dc2518283053e4d1c068424b93be278c04989dc81a3336c77283a907423d84068865d13b627ec1258043019605446f9920127a50346202881b05be05440688eb31c8215ec9e94177a66a04e444f86532126112c11b8dcd02ee22ac9a788048947153428b842b0222007424d883f03320e2485486870cca19a41ca839d0736388c1d483a1104e159c251934718de44d455c44a38946276c49182891cc5062e00e90a90936153441f83950315133e0c589d91c4500761c49335093615343438395038a04440d88517003a245c1a084cf09161824107401d8a9a07141c493a10a2e06c424d86870cd20e5438691ff003a5514a9f470d822220fc0d884cb089e062a382c9d90e0a17345768c5f08ca2dfa384c31d1a111c16546846513b11baea9a864720611aee12382988d73020434646a39f6a05240a68eca8cab372c32a8e648d2f4524878910a8d1f1ebc6f2818d1e21137e26f8fc28d1b28844568139030919fe02280431c9d19764f689e90a46279a32ac18d1c8d14261bc8539250d05de0d8813902ee00c20c5c509075214cc7bb8e2703163bd2328c5311cbe2fd47ac414b8ca23b0c0a58fc28ca3053c0a38ef48c8334d47e044f9873e1efc27c845e8c73410c50488268bef4aa420494548a2b145468144b5a0623cf480e84b51d1913e627c92328bd33a8c0c68de68b3340cc79f8e8f041640022c6c1891c4d15e67458f3b04163ff229fc2891ce1133e0118343068200fc30486132a8a4d4c26745099eea3bcc0c58e248947206c1258f6086d73bcc251836a8a0b3b2478c8fcf0f5e3f6436386bb25ed14067128f7503120daa27fc1d31b4513f6202903289f30ba4a1d43fb84fe0fea274cca7103606341258ed089bf3bd40c68e26896b082c7ff44a3831a389224dc94f0221125654c8a7101262a0a247ce5f1f760a2c7ca44878cde52843008081067e0612085c55f24c6042c28088fb0d66222a238c04900863a1a20dc047008639ba09ac127024a496c09a44138a6a14cc7e044059dea0b7c7f543fb8472171c6928d2b0b5d0fd69a28e7c87533dec77c818b1c5505d6072817525e10e9e0c58ef687433b74709818b1ecd0de61b584631c1619b47e385331f850dae7ed866d1f810d6e46c903286a70f9c92643198b8a2182184cb4914910b8e23d87d4858b2bc405d809315950a4e5fc809316c108ce5bd81831665063e27480b282db281c3eb41159e0e3f740c68e368227413c29c8fc6822304543408115022615e4089811506ee4af458d8377242e18b495e8111046605b4149861921fa2b2c05d818f160d0a4e90b86070bf24af42988407210a439428f8891162908ce1bb92bd022219ec26d853105c62c1a0b6c6190b662b2c52d80bb06c208cc1638708822704540898377257a05b46148377257a05b490387c90e1a2d5c52b8bee82db0ddc162816d06ba485c31692bd0222136c29884e7017630346c18d7f06d505b60888621240e1f2439c875b104205b408892070f921ce441092170c0e17e495e8531080e4a5484281690526120c830851f29da301a149d207052602ea162c2c506ee4af433d81110a62136c61e82e38a42139c61742c58cf6044431092070f921ce43ad882102db14c4273851909b61e5482f85211689044e08a837718424af490b86090c0e48cc0898c29017605b40b48171252a2d443758a9c82db481c3e190a301760b0c3518aa2822730841bb92bd242e1824919862d022205b405d82c50c3a044c61e42c58c42481c08987c321462ab446b8b6082db0ddc90b86092466181430392bd0222176432a8407252a05a40b685c90b5e08b405d82c306661c8488087390f9e20849038c0c82db0ddc90b8607022214c40b642a9a29242e48fa8277286a0e7a149c61d09b60b0c3e487c30eb6428c3ca86a314dd07ee26d81178c3a1e52088c7ab0cfe044208ac115022e0e9c109853103f62c041498a3b15ee57043ea82a908f62b52154c02315f50a4e33d8ae915aa024c56341fb842607ec1628309063218bc30e82a905c60a4c2e695c10fae1f5439c912f06222e2a18cc023182a148c30e85cd2b821f5c3ea8739225e0c445f643099472289430e85cd2b82) (ReplayFast.packedGroup 6 0x11478d8e9d012e3c5a04fc42919b232540e086d90dba1b1464a869d013e01143478e9e813f1db434e80450bc23d2c75380971e8d01062148111026e067c02082b904561474207809e845711047ce409fa8ea14c422c80ef19b232541d18c8100623bbc04f8c8f1b2233944e889ec813f11ac972874f0086001c3528dc1013e395a020c51d0a62067c2148c9503821b7466c822b0082010c34e422b833e103c64a8cd90852070436f874108d608aa15cc51d033e4bcca4d422b88524f84021848b1d11062e00e818b000904360e0810d0db21ca40efc28506160da20c5c36f057206aa086c10d1baa0624756410d831a061c6f6409789321382002c49b0d0e151400e8111031600140268139026e08aca648097070e0394159826504b622740d6807f281e487c1ea943d2172439c42981de812f04440028139045653248548137009a062c24d86870a8a007416b809704de0e7c0d2851d04de10a4298840f02190f86972803500723b1a086c6451a6207041f08d34812f062c24d801d0d0e1514002804d022204e409b90a90456532416b80970702069408643b98d3a0ecc02380431ce5025e0d6839f01b601fca07826104ea50f42c081ad281e103c04b807f085214c4088921f10a600c41dc8299094612cc06b8404896733a40c38caa894733fc3238d10877307341248111094e53d41dc84b5094612cc06a8ce7162912d606c80d71f4e3afc30b87e31f450ee621483b9094612cc0e086df27c63dfc0c38f0089673f647e98fcf1f1a4ba476444a39eda39fc7d943b9a5ca11ac02487550dc607047d886471fa90b5e1c2838f0f7e0ca40d6822700fe269ca1e83a88457001408881390316007411583930572067c51081850d660b5c25184590a3a31741dc845c8947022c8a1827a8917191c32a444b8c8e3f62220c6471f4d0e4657c839088531c745db86a287731684979934f0aca4d4a15cd0a90822178469441eb83d601d2115c005009a062c0888137003a42a431981a11e1222741ea801d000a42a448c8632800b062c24d86870a8a007408884cb00a208acad882b9000a0e041308275035e311c0d5868d0c06181414c43b199ca14121adc0d901ae37a215cc3870572311c6cd81aa800b00741ad839f06e608ac088849b0d0e001451081a32992087407880fd192619146568531094e12d41d8840f0a390ec61dc92e5038200d4761410da5662b62002c01d06b608ac088849b0d0e15142658051031614c425381a907b60f54a07840f021a049c092813d01e200141d883b9038234c21dcc6d90dbe1b143a0812d08d63cf2086c0bf017a2adc03a810d03d6269a086c8ab116a0434018435b8222007424d86870a8a0e140d58a2109960144623868d0c7e4d2c0c2937d0732062c1248531094e001441b835b0763036406a8fc086b7052c69881c107221b6414286c51e4a1ebc76b422b8222007424d86870a8a062c1158393070206ac62384cb00a21a343028603035e09c40d584cb00a2311c34685f90a3a17240d583971a0a11041f283b08457062c1dc83871a4a34ac11581a308b908ae1dc8385070e007424d86870a8a14c4319811106b60dd464a84a7024a03c4002822b03821b64362812d0bc23cf21dcc111003a126c3438545099601440c58531188e06ac3468a21030a18fc07e82b9073e2444194813d07710ae60d784cb07320ae455b83d501bd0ee66ed88a904920e7c64a8d8f269634c41c893e1050a0114792418b89361a1c2a28531003a04441ae818b027242a40a583b927e253240d68641070e49e428e840f0ca210160e083e1ab361b7a1dcc01d06ba062c85486331442068424d819f077206f434385450c8e137a1dcd0a911520e649718e0d1b1e081614f88270bc228220c5c35d09361a1c2a28531003a0444265805103160dcc1c3838507724fc40d4864528aa117c51086b9081e10dc21d806b26be17e430194ed021608146498cad096a160497243b983160e141c3837309361a1c2a281110a62007428e840f243e32541ae83b91442068c9ce821d0cfe324c6ed92e509690ee664a8111094e18cc1ad8127024a0dd4037802b01e200140fe822b03821b6436d86df0d8a1a943a0812d08d624921bac14f1de10d6e7e1858d1eed08ae3238fac8317126c34385450222132c028801d035e311c0d593f10d1a28840c286030c0a18fc07e851d0316523c35d418b86ba126c34385450b82080c26f80a307324d2c6c782a10bc218e2051c6470379007624d854d073a0e5434386690cca0074051843118d24a5ca2c93ad26f201cc13c80272881028e00e854d072a0e240e381110a2e10dc21480a30e56368441980810d560dd491940a3803a1534088849b072a1a1c3348665073a028c09c8199031507a6679852f0a6610141ad418b8ca607a413f8dcd031507a6a19891f08b20dfc9a740a38222126c2a686870ca600741c481c71cf2199411583950a2e028c0c2839b073a12340ca849d03d2042441f88ff02ed08ae2a681110a2e474c24d8389072a153400e822b28c647fc26a851707360e740d881c7107e39e421481b3018643dc10d85cb2566078412fc2c50c3a1c2412f862f15da29a449b929b164d097e5b28b31169e11fc388422b871206c424d81110a9a1a1c334801d038a071c1cd8e7904fe194c1ce84cb0532030c1ea825f063e)))) (q (q (ReplayFast.packedGroup 6 0x1b04336801d02de01049ce851708560e6401f8a2102720614045915125264f3c91c83a082df0444564810ba152496c033c1a900c7113c26540418006152424d86870cca1b0400e866d273a363c28b842b007e2884334804106e60e1403191ff22a2019c1008a5909d21ef2031c01d0222000c2a4849b0d0e1994360866d0cd200fc9ce81730082068c06383850342324c1b9883f0a2e10ac66d8d8f0842288432984a709964e340858cad089a56d493185af01e2091c34882490d8a468c0968e4b0a6a137a020d39d02220e7c02081af089e07f42654041873e363c088813725c6067c27a829f24722ae457c848e807f0444001854909361a1c360866d003a0dbc395883328ea05bc0be80310a2e10ac42940038082000c342851718ba077c00e8063070e05bc01f8a21072e19b492d817306d613541cc86650cd2194c24d8111107e14dc6fe84d12a7e474c14b819f1a7e15a40f085df04bd00fe001801d0082077c3368063070e05bca3a86850cd20444011872b106647340be88ab006200fca998852807f20cca3a8653007e2204aa283a3026e134c0d78609052a54dc42441df800600740208063070e05bc336849b03be0994139d0a901fa2aa2132c68504e5077e001801d0082018c1c3816f28ea1a14336811100461cac419817d006222acae381de80c7010400186850cda007424d826505722b24280925b00c50ae6020801d000619b415c925b06d617846c742b9803a000c336826500821a1424d939d04e7018c1b542658082000c342866d003a0444011836f0e5620cca3a839f02de46840be88ab0062077c0b2954510a5077e336836b0cd214240ef83a3099218fc62141df807e145a020c0030d0a19a43368653003a126c088804107320e1c0ef800b27e2503c132825b21b20b5c0d590a9107e190415c827285af000c3348041022200741c3849b0cda077c00593f104ca194ca07825b21b20e643428f21107e09cc15c8cf305890ae629b852f058909ce65382c483bf51d4072872b106636840408b9f0751010600186850082077c0fec16523fe0ca20efc04124b60074001866d0cd20014342849b03be190441f8d310a6e375a0efc01d000619b41cf81a3022219a4002804129920424332865311fd062e04093fb2181010600e80030cda19a40028685093601041c2883f0a121baa086cf1f1f563ee47cd820b1cd1018e284883e8083044400e80030cda19a400286850936129ca3a839f0016036c03f940f287a474c9be80410356454451094c9269620fc078936b0b02043403181b706f104360da8c7318e2051474e40638a12018c02380451e51018e89586cb025a3cf2020c139026e067c16b400b835e06b409c94c8800b008c1b784f9073e1efc6d04003803a126c08886870a8a00141b794750006018c09c813700160e4c072872b1b42117c0409233113a00c41e990e680171a1c2a280630a62002c020406386de51d40d78c4727e20d2c919872b0c1222b2005c36f026e42a4005834b246609cc1cf860109ea0ba2005d34727e206b422f94550f7e103c21b8429001600d401c8ee70c8e3bfa005c6450016070411585e100c5002e36d87330dba1a7400583b880830dbc3438545013e0e7c1a593f1035e42a4020409f871e1efc6d0845f0472501a020c36f28ea244c32c8531073e10a41a593f10c8a06b495f9455081e10dc21d85810ad618ac9a780410d3a1b740e083e100c7112c7d940418092010c23886471d31000e002801d06de51d424d86870a8a044402080030726089439581fd212e48cc0be809e8007001400e800321524e747584003800a0104086849b0d0e151400e8063000504361c782270e5608044e081fc80070dbc0888531192a0cac253839f08520d2c9a380030d7e338402b86910eaa1b14394810d031614c414d851c8317323c7d281df1f65000e21481c10db21b14001812383821b74091869c800700d40198003025a373a091c047008a3c8c3238f2a821b3c3c3d78ebc80c70104002836f0222007409b8063073e1cac7848e0c80c700141b781110082007424d86870a621514086819f0d2e3254a3a89130cb2129c1c783390852048c671818b0d7e08ac34e86b10572191c72e80630795062e6718429192a070436c86dd22de1a7401a8033000236fca168de0824710a40888c95269e062c66d812318b21a44115916f057217843238fb2857319547e58fd91cee00f2091c18b19b610a4091418b8aca18aa091cc9503821b6c39986dd0d3a002c28e840f0771043664a836f065642ac6c9841114d638349a384291a9e043435f8dfb008e110c0ef4041800a0dbc0888041072620cc0c58135024618240378069233e478415e418b800a0dbc020839310661cac00e947509361a1c2a281110c6605f40188337003a01041c98633033e116400e8041072618cc088800506de20cc395947502fa18f2020c18b273a00140c5817d02f200741b794750222126c343854500820e3c395803105720cde1ed84ca857300140c5801d06de126c343854500820e3c0cf82b9067e16942d6845c8573126c00e86870a8a00140c58041071e04441b7817d28ea1cac04fc609116901060be817906de51d448981110cb20e7c19d834b0082132c19b809f0a3a10d414c409f8a62129c04f83b1198226a42f083471bc63c4204bc76d0d3a) (ReplayFast.packedGroup 6 0x1a74294826a822b336c64a84290762025c3c185e10a523eaa005c1c90222000c1c094750d0a19ec1ae838f072615142a4932b0a62126c09c81372152536c83a84070fe205fc0cf845d08b2450c04685a528560f540e6800b01de07ac13d400b8c8a10a4124826f255249dc035821b0016070408a822b0bc23f2208ad2770c8a10a462c810b0d36185c7ce871b12460c8a085cc590e05002e36d86dd0dce1a740238043083639ac97e8e3c8007000c9d0800a81a34cd448b834307b64aea047c0311156289a046ce9b0c7a1162001c0030016010424d8687038e0e540468389073a07140d9811109e247fc02f83ef07aa0fb491c8901148637bc0ca878f01a1023608880030082126c343800b072a351c1c4839d011a01340c9819902164d4c22c9125257654f421683eb0cde023c1e185f9005e22d2046c1c70222132c04683d50cde30cc2e289d5015a49348a181950f1e133a085c1110006010424d868700160e541c4839d0736066408a8127249a0f9c892810a824f066404e8653038e17141fe846d0cde111446685f90bfe3cb42649327089a108a08ac04109361a1c001800b03261e3c0cc839507120e740d9959722864194068d04d20aa0344823410b8cde17e42ff84c8811b17e42ff84cc80cf38a41d38f7880830724005c1110082002c08580030016019c24d808d06f637649f883590d0d0236001800b1c2e3762033c00b0082000c088854f011a37648548066811b002c4e1800300160dec0208381035a11bca07400ba73a01040468003294251fc088849b022a049c6108eb9085a214c005836f144248e410e82da801751fca3a81312992002c09c848d041d04c66a99232824f17e46198686822b11bc75c408d8702126c0988687069a09cc0988111088e0e3c24d8041024e04c4343834d06b219ac3338381072604440018d51051a0e5c510849b0d0e01040b9883f00c6031c046946b040604540b785351f1d023665a883f1c5e35441cb8a210ca639240469263088a0fac1e1946d053e209c1568e6306163722098c381008204442a78131215207f2031c19f00c505be7178e491a4601dc144818e8263126c02081270a9e000c1c7828d0c8e0452093ceb928fe0d6423786868083000c093813100823764854838703550106098800302de4ceca50812701ca4aa46e3826d04b602041c3804109361a1c6a38487005a34fc099416f8262000c0b7939d294105be09392c304da0394954808102620104001849b02221a1c6a3866f0bf217fc2649353026504c61c981278006049c09894a1273a35e2098c131070242a49ce81aa82630104088844700820e3c09380030852325408884a7022a382c07588db11be1a7a093c0410006126c00281311bb21a1c0928127005a00ac012807100de01a405390c11a8e30cc10081de826300141c08e310082027e24d8686800b0204020800309361a1c0988d47000a027c1cb8a21031630cc9fd91ff1a7e34dc9e592c8813f0dbc1cf8165013d0016001804109361a1c098811102de171c61980050bf2207c35c416f8006010424d868702620444a2a845f0b8a0164002866f0bf21ae2098c04109361a1c088838106b20d349f8800a8083000c2ab925b008252841c986850082325408880030aae496c6a8837b2942138c298838f07020a34717826104920d2c1328c471926061409880f1021205bc4378d4c82df155c92d837b072e32549ba8d9f09c614c435f8d1704ea0a541df881d02dd0a5635f829484cb0dec0cf890f1a450986088855724b60a347178c9526ea0deca5084e30a62129c1ae8659067209940cf8c93026209d415c82611a910ae6088855726ea496ca50835d0cb20dec19c853109c60a347178265033e324c0988275192a129c7eb8d4d061a04ba14acc951b3e14c4207816e84eb12fc25d4131992a129c2fc8e0f04ea38746a68045061a04c436586c527be1b640e08fd084eb0ff421f42659bfa0442130cf0b0381010608880030aae496c020826107263762130c55709c61394961825f870e51d444e40418d0a0102123c0450db21b743628df70d39077e964925e80830444001855724b614c40208dd919363da41c7838101b20b040d581ad02724ac49f8940f04de103c0ef814d0809077e2078f690582326c06c853103be05be7668fd70292012497240418222000c2ab925b0a62129c020816f06de0e140d081a32992324c32280f11a96070436c86c527223d02105ce671f323c747db820b1f5105be02081110006155c272925b0a62129c1cf809f2992002c0788139281e103c6a58e3f02de11ac826416f8ea21d5436486e3272207040a38eaa813f335404f40418222000c2ab925b0a62129c1c7838100825324510835d001603c409c826104ea09bca078c93081e100c90f948f043a05bc12f8299195e103c64985811c7e070436c86c5025a091c7a6425f9ada365471f886f199905be67081df02de091e649835b25c9077e01a80371d7505be78c8ec919ca35147d940418222155c1a593f11bf900fe93b8dab26e600760a681472975000e088801d0006126c2a486870d8205bc020803f070e28843348517273a20fc210842b02e6077c1f784f1026e06bc22892390bf6313c2918c3683bf000c00e849b0a921a1c08886c102de01041c381df03fb018c0d741df8222000c2a4849b0d0e)) (q (ReplayFast.packedGroup 6 0x14c407f400f800a003c35481579bba4e8a007c0050c2215742b1800f24c20c041cc8c88801f183c3028005099a167c2d386110c1615742af85630bfa003c17e8205040201cc0ab42058c2207a617e8c88801f003c1028531001200e42af8563269607a434e86dd03824ec212dc5fd117d086e2d493970f7e1ee20a2c9590126254a020cc4b06fd00160028c5d0bfa22fc28e4005800a4d941c986d1071e097c207860f0c0a13340a2821b0a62002401c859f0c22182c2af85fd220a0eac039938903d21a449728c970d8a342c6638daf24e639d2002c3930c0a183c30885fd071e0014354906d04b647cc17f80412745096e1c086a9035900161c7825b04be143c2ae8563010232ec30882ff000a4e8a12fd40f06fd096e6678381188d085e078813a841f083c10b8cf4849715746368c771a3d08de6c085351b1908ae00483af0b2e158c113921a8437003468580d919f1051667b814483d707ac6528d0e841f01240218c8c840b32f49d741f19b7a36cc29b8d14823b126408e41eb82a2053c67e41459a1e051465b41e9808e011465c41df80be016423c41dd8042016c09041d9962238120ebc15d064a469a0eac9db104d074e9ea84f1271904163138104839b1ab419141bd86aa000a0d4c60d021256d20cbd3c11a05063e9bb8d1483173e7c76e81871ecd05de1ba8eeb1d6e3ed20bac759122d018e03183f482e708e48eb4127824e342479d830f1ff905be7798e25031a3f020b5c3d507e104c67368a8482470394091412f9ac20612093cd09061a0c2c792412382ea524208fccd11bea3ce208ac38f07365282089c113029a3712089cfb702923b32088c22305e904360b58ac281930e046bc409f9d422d4c4814063850a14fa01fd02f0af2405a00ed2870826044a001c0030222421c088800320ea00fc1ce803f032a002c0e281c7003a0eb48ff83b708b10076001809f0016044401f81932b5e0e540ca801d09960d4c0318d2526a1018e005803f0006044404f95af0326132c1a9839b28561224266863f093606040cb883f072a065408f801d02ee42f40f489e11bae092c03189fb0a662822031cf311a323b7401d900e807f0074001809f273a00fc08895af00c6032437a836b001647fc9fd838728ea3a84454839902e6199433481810a0605fc0bd849b107e14dc08689090fe237f4154819f022a12fc08884a7192606f47008fbf1f2a3c54069830b025d045624486571892134c04781dd0531043684782bc819300749ce803f00c60e64051c0a309bd018e031801d007e000c04f939d1b1e0444ad7800b27f64b042f0836a80c7000c088809f003a4e740b986650cd256bc01f81810a06002c2448657093620fc0868b1300c60e7c0d084cb271a01441ed844d28e637fc2d7823703aa0764064853513f61ef2064cfad0c8e0322086c50906d5027e005809e807f002c24d866d0d0d00760018111003a038c01f810ba0e6169c730403f803a000c005849b286a144c343401d80160444001849b0d0e56bc9df8ea1007e4fec954801c807f000c08890750006002c24d8687022219ec41f95af1766503c33286690cda05ec95c92a90bee01ac15d87bf03420dcc6e68781043605da00ece6120e5002e08880032656195c0e4867b0d0a002c85090ed0b36168c2d3939d021a007401f84e309ca153c12f8d9d039204440018657265619ec342800b2142166c2d185a721da4e74086801d007e1394271825f0a9e16b429884a7281e4efc0d786450a0e0e041c282791926074c1058f41048e070201fc5570892132a00ec0030cae044499581c90cf61a1400590a10b36168c2d390ed273a04340bd9445009a04dc0cf81a10a0e073408584e30a9e4ac4a58889d003a341407781ea803b044485085a30cae4cac0e4867b0b36169c876939d021a14c473085f70f7e09bc124811121da4e740b4803f003a38cc08a8e3b121e3b1208ac1491f6d00fe08890ed273a49dc322824902d213cc253803f0c8a216489586990f0a1b9c0f285291f2104361ae95232941042e0018111001643b40d0819f273a42842d185ad0d0a19ec0e4932b0a62155c1d28eb9294210647178cdb071e0d746a880c7054a10a41248d0522920e44085400b800604440058097a73a41d2005c111094e000c298932b039215142a481150912133431f84cb2856025c0058111094e137c0938d8f192a052c69681c1048e17a204bc4f3281e06a40d7939d25520dcc1c3838500d60314214821b012e048c0e080350072091c7524097995a10a408685290f061e1404b93df006a3b1a08ac00b000604442a285490d0a072499585310cae013409c90a91d42045483986410c66166c2d685a3081610343c98e612a464c44018806d018a0aec3df81f103a6075c1e084290c5634c49a781c119c61b6436e916f0d3a0004a168e44822b000c088800b0a8a1524995819f022a04c4a158458826307240268111026e068499585f71e1222741f8804d022204dc0e481a1265617dc78483d5113904560cf81c90a920444001932b0a8a002c0d085f7215204dc33d849b09be0454093c3990145045685488a9073e363c9718329044e0812005c003022215142a486850cf6072499585310cae13cc2538393071e0e041ae94751d42002c0d581af09964e74a07942b0852325466d8271022a070436c86dd0efe) (q (ReplayFast.packedGroup 6 0x25e341809681470cc45cc4097814608040058175243e025a0b7cc5f164e44ec53d40a3801608040b78175114e487ca47820514de028c5a541758016052c100416f82de002c1008ba90297052c001416f80160804001921f0c3243f43e190a302962ec45cb948f03e1052e16683490e56380c1b78179246602f442183bb10a504be156829080171a0c005851d285604bc005814b0a3a05bc757942b075e304c92287c90f861ce48338ed3080e536c22b85cb0baa444c4d0885f12fe0d944a2416f883a14720b5c18312d1059e1b18a3282971a0c005851d0a620244a15812f8912132c48c9294824b0d2442840bda68205d2051c6750175025e5a68c52811b0dbc701834902fa04ba007c96f0a4e25b2005c08d0016003c087851d0d06273c4d29245024a1f244e486270e7215b418382ef13621e044e6408d8016003c28e867b011a025c1ef8c13248a1f0c83380a2811b19ec0878c13248a1f2439c89e5060e01964b5818312f9002e00793d50a3a14c4032841d001603fc1e383df16ee02ec0498c0e80cb003c9ea851d0a6219c420e800b01220f7c24484cd0c5a2d349ea810f248a1f0c3e690670dae44541af81ab02d2081459e819116de02648f389fc801f02340078683017a019475740bd801e023428e8065182649143e1906726c212e405184070baa115c9a883d707ba02fc05e87c103da01d4193816705fe067c0f7860725290236007851d0d0614c404689650296122499389cc8297273c92287c90eb6192c4d28811102a26c4318847d09b2561416e8dad19863432046c51d001e31d420e8c13248a1f0c833808d09124c9c051c20512e9023692287c320ce4d841af87c90eb61d9431789e5011a101ca6d85d51286115c23e84d9290a0f2425b8129061a06ac4b3893d02d23cca046c0bb092e536c4a6400f8a3a13cc29880a3083a002c07f83df094e1a0c8c6818b001e05ac514852b0efe1b640b78fbd0296119c0e0400fa81e2ecc0d68355001e0aa40bf817b287e02320c5c38507021af447440a38a3a14c40c5841d0016536c051400f85660d540fa8c7b001d028e28e83df04062ecc051816b871e0e4c5b4816a840b40fc05d416b8912214c6ff87b703da05ac03a42038a3a41d40bd817f09120d546e8943f11da0f6c622418b8ce2024205cc0ad291a01ac05c406586920b3440c82fd044e0e1403291d12682167490d40a382de028c2f083991b1d048e00286330c82048c2f0818a840314c40484125824a4e7424892948173503c05580ad053e009c05c41f194222d3a0ebc1d726f907ae29382c883d3135476d40b7830e02da0e9c5311c85065e26e88b8801b01c4006418f8bae0a8a0abc685083d04d60a787ea80830104ad9409d9c9206b204dc74b0b7901062c388f2802314c4385400f854208d2006c073143900262dd85e4800b0024007800d02c60014302859f0c1e4fec8ff84e7076e02746428686801f00146dc800d0c8e0e6c6b54009800a00241d7859700224c3c002800f18fa01040028d87232e4e52020c0051b7200340048cb3093204d420a85551b65003e0068d7d001d00462a9800d801a016c02f801109e20102006c0051a2a00340ab801109ce4fec8ff84a7013601d41f780110abe157400281f11885026e00480050072157c2b1813d02be05940ac8cb31ad6332c07988a5061e026a0abc0050022157c2ae8c431a2a36e429a8dbc808334cc028804d000a157c66988f4802301042a7800500120ebc21e80410a62157c2b08d15001a4ef43a38011094e332c1bf814102ae06eca078cef280a063a0abc141001a091a09ac55f178d010600786050c1e010409a87b1183904d60028dbd1b72181430784c91b5212ac9d24041800a155a007c005001236e46598499008100162cf936d000a0e741028201000a003c302861102ae09fc8c48203073207ac17d8d8d026a30741078d03001a002401c869d0dba070429a8d80800b003c0028009075e165c2b1815704fe065c0ad820103d2086c90d807327aa074c60e8cc52749086e0ab8205032e003c13f87f3045507a60ab827f001e065c3f9815b03d23174240419782ae19b413f820317b60804007800500120ebc2cb85630d02322c10d93bb243601cc03781e9255a074c28a8791032d086e2ae823719ad080e10080051b6a322a100c00f000a181430784e727b60fa49ea84d283d3003c2d3860f0401065e6b786471b75055e002825b0a31003e0078157032e09fc308855d0ac60e6c17e82031911065e00780050c0a167c69c868682af0e54007c1e902ae065c00786110abe086c90782fd04bd086e1cc800e83d3003c2ae856324c2055c30883010abe07a49618ddd04c107a6002800f04fe18142cf91ed0d0d055e1c9800f8b52165c102815704fa003c1154157840a055c0f4800f04fe001464e868683d3055c308820503d1055e10280050c0a167c0ab800f04fe1a1c1c2867c82af0814308830102ae020410d424b81da092a130c39904bf356c4b0424b87de230a115c24b1a85003e308855d0ac6003c10142058cda00141c08605242e1a1a002c54900090806956850c800b151400240418aba157c603400f84560bf2002c6850a9a003c002804118ba181430786110bfa41b428e4005801e00140cb93a2801f003c3688005001e4e8c2d4860f0c0a13343089365068a) (ReplayFast.packedGroup 6 0x1a046cc401182c2203c34082ef057205a40c087f928ea06cc0e487fb00221fda15cc161101e380c011880284ff150c843416184fe205c2e685b3058a05a415c82ef02c21fbc0c086630ff1058615c82c502d209fc40b85cd00961fb449488b102c21fa43f087e506aa1272177c81728ea07243fd85230ff219ec6cc42b9858a05a413f82b9102d0b16162836f26690b1613f8d9885730dbc1b987ef024e05843f6427f8c76201a127c5bb092e049a121c68100dd08b630c919920de27c2104c1e1049d07ee10490fc835b189c463809682e7012c0288e9b21f2077a037c683129e1eac1bb92170bf24af44a7808d02e6308406181fb04fe090c0d68a432abe27540378211044642f48d98d21072a4c3400189c4835b0ddc4a792bd0572030c90b86090d060e641c9839d056a552c0d68d21269205a4038892705fa43e4866941f045a3c0c16242b98186423cacb8cc9073a01c4690424386ee4af412181fa84ff16c42548da521f241842b3424384862dd20fdc377257a023405d417386ee4af404680bb02e607ec13f894f06ee4af490b85f9055a173c2db861923321f2c3e187872146162c2f188d7167a118c5b783bd0f4d09fe1bb92bd16ea0ddc95e8243812630320fdc173129e0ddc90b8607257a023424a85b70c3202ec5518a6f058e08c4618919902d21f0c94a9123155a4e14093417386ee4af4046817314de0ddc95e80bb01262a5a0b9c94f06ee4af40b98b7513fa16cc30c90fb0f921d6c5b7920d000607a20b9c377257a023405d837701264af460682c706c20bba046c5d9227e0df434187ab087205cc95e86190b6602340b48e03000643ec3e4875b03d325844ba81fb135902362ec913f087205cc0f4885d128e18241be86830f5648cc95e86070486023400142438c3243f43e19123048507a62ec913f128e18241be86830f5610e40b99233257a025431685b30a3607a48e88915063e05a413f861909b643ec3e487c30eb6448c3249383063604949a48d5d1dbe0ae213fc27f182e2a8c51583f70f39090e4d69383136d07a60018941248a1f0c8918243246649143e191230f921d6c0f4834102d226b49c184db022e25720f4d2450f921d6c1ca839303d2045c4b041e983d20ab449a424392de25b487f896882e7176489f837d0d06251c30487ab24664af404a89cb00060c042ec885d227e0df434189470c1248cc95e8607011b47441a489150b3a090c0b988330a320d241fe844520c21184025808d07fe210a180cbe3122a05a42328c3d07ee1294552831714590bfe29187790fb2226427b42f5886e35f2060c08501810bbe2d9861913ad07ae1fb81ea832303ec0c8813a85db4bec93d42eb861e050493f42e58006049a16dc4ad0a660bb216bc2d90005064626184bd03210b260a38187105d0b0670f893a857b175489a817b2262320a15dc171119e19e42f685f50ef64fbc2c885892ba10ae6a5b8b60855303ac0a542a387de4aba14ec5452a89093e2dd91990dfe093a14cc04d1f990a5620783af2856105c1f9846112e2115a0a5c14b09f630120a5c299171e23844ce87ab00060b3414a8c0306a2525c1b7814b10ed0a5614a8a93168e0d9c2e88bc305390a861a78022853b18bc7034295852a0a649048b8e85330cac27d883e852b000c4ce429389121eec839426d84da024213dc27f17a61a1413d42918c3218bcaa6427f8cb609ec29886830122263a13ec00b0aad09ee13a827d04f605a4366427b931e09d45e9800304fa21345be827f142616ec118827b18620b1c59a427f931e000c13a8bd304fa21345be92450f86428c6108a890f422cd213ec98f04ea2f4c5e6827f16fa0b945e68bcf0a462f541bb827c84ff09d428d8bcd131e000c5e7836f069241542918bd504fb4af45e8427b84ea18645e94275931e000c13a8b7d06de213443b42758d023d445ea427388fe148c184427192ea024c4d041cf863a25e20c5c77b0d2a1d9c9c1853d0a76073c37b4127824e062c4a8412786ee4af44a6403f809e00fc093883c807f018c1cd803e84df18d48c28527090a41a2136c0030e7e03fa135d2bd28420f8a134c5450015099613089511682262a130c16712ce0d9449e4031910a2aac018425f852602ea12ed34905f9096e6048a68837f06fc5c6416b82d625ea12cca67247229ba005c6850015091e54d8f55150906a60498a00801715240054005800a06a2082c005020908de00286ba846b00147a1422b800a316a10dc00516a5083e0028734840b001412e4203800a308a044c00501110806002865e83eb001412c41f1800a09a20f7c00524c507b6002829c810b00140424191800a0baa0bdc0050b5d025e0028614801f0c941938a3e8017002c2878097001e26e4341850f137618bc92287c320ce4454a47816712dd003e3418097001e29440078097001605e430f8eaf1dc2474ca47817b03173ba449f417980ca2692007c097001614c400789cf101a20244d18179135e474c4e541798c3618bc23f852709b22d2482d8fdf0f6605d606b881322ed003e04b800b0a1e05d430f8179001e474ca47894102f743f43e19067227625d2007c61f1da643f48ea87c320ce523c9b08167001d05e60ba81791362474c4e64179800a187c87e87c90e72217c4e683af139217542e0913329364fc4a9f4175934a449c4cc91d31341))))) (q (q (q (ReplayFast.packedGroup 6 0x2f49ea8c9f031a061c6358cdd1b0a03945cf40bd9a0235ec6bf853901ae35fc68080551b0a002c3f5407180e2321c0219349193e00d401f8d011af600dc6bf853901ae0e646ac805525c21b740dd800310a203fa038d349193e00fc6808d7b006e35fc29c80d7034a35c409f813b00e204d46bb827d074609ac05e8f2e827f00d40158103052e33746978187008e33ea09ec27d0f55037e2ad8559027603c434486d9037500de01f8d01073235646bd83ed02b2035c02a855b0ab200dc68e82250032037c0728c8718d6010c01992dd00f204f410b8688806f00dc09e8ced2692337464f814f254e1ffa01fc3991ab206146bf83ed007e04fc1128d2f1a3a06449a4819b0332327c6b88c8705be0a2c372419181ee014c3a14185873205463238d58826b35fc6bd853901ae06cc0cf8d8b04fa33742558187026901861f580ed00c1053e2ad82df03cd05262ac84990769051e06b8e8282830fbc95a413f844200fa09ec4c11aee012402a918f01ed049606b80d51af63504110818481ef156425384c107a235da02ac0551a02050465f8147193e05346ac814f1afe04f462a819080ab01540c98cbf027e509c64f405580aa156466e839b1ab205440a481431afe327c65f93490332129c2608c8705da35da009c5b301ee05a44d2847d0c32136c31890fb0f921f0c39c87650eb6448c24f8649270605244dd81811316024c09292ed28ca0c8c00984b724ea1c52092c61921f61f2432582dd0b1e3c0a07bc9a508fa14c425384e70c32192c26d863121f61f243e187390eb6127c324810f0636073c4b281251316024c97680f701ea33ac35041cf89b6186487d87c90c621d6c0e7864880df0a844f2806f13610a8634082a085ff20cc05e42a193ca26c211dc54b0015055e001898a825f055c0978685054208ec17f81f285430d340ab872b06a2008c150872b06de20cc1a78e0286a3267c1a0c36f06a10bfe11f82a90b9a0d3423283f705fe26f43c387bd0b161fd41568169228e2a520abc34d06de20cc05e80290d0a055c6a3802300b6145a0abc68505520d341b7934102ae0d0411f8003058b148c23f85cd0c5e2c444369337058a053423487fd1002480a1a8c003068347644218e0282af0d340ab836f26820d049198843000626d20abc2cd0006055a1a7c17d00b6210a11dc68504750cee1a782e50c4e538c53c863106b62a0c19d8a850f2e1f5c53f87390b7e2c3c53b433b86b60cea1a7c35114fa538c53c8525069d0d6e1a88a7d29c629e42be834e86a314c4a7180ff024d0d3e1218a848623186c1884347833209f21a2c0e901750cee3408a82860b186c31b864d09260c1443643378fe202ea198c7730c9218744ac42e785522c4477d42838baa18a2119c331140507ce0f98243179507ce0f98a87066e482411941f383e62f2430c88bb166507ce19b8bc522a250ac88885bf0c4a2f1c14181f305ce17542bb433980061e4219bc00313190cc60c189f2837f1a045fe81bf025f266c19b800306762a441a28b4504862ff41b393610fb22fe470187870e021a14198872b0ba2286c421822f0b6e0ab40978d470bc602bc28b84630672116a1a2c24317fa0cec5488b4506ce2fec30c8f57066e1f5450d869323310cc61a483308677266c904800286730d24313836f106602f439591d123b20e8c2ce856710850cde62883318006266a026c683146a1a1402692391395013619b83310c361394271923912ea0134a834337a47209c613880ba86630cc434189a486630cc4342829113450cc627284e312d60194026c167009a4432195c159030906b62a4854d0a8a09f2008c011035909f6008827c852700441494031802200c2007c011001d002e008800a84d3004413440bd802202f2194c01111a1092e008824a813f004404f408f8022023a18fc0110f810c5e008884e861300446ff43018022144215bc01110cd0a660088d6484ff00446b342038022245a100c0111141077e008820283bb004451f41d1802208020c2c01110e505ce00887ba82c3004461c40e980220f7a046c01103a101d6008864280bf00443e2405d8022142a02dc01111c5016600888c280a3004445a404f802222aa026c011056d012e008889c807f004407440218022221200fc0111101006603a80118096014422c805b00b2017402f804d011a00440b081df2b5e4cd40b98018802302340268011000607740ef827f086602340ef804d009e008400f804b0a2619b40c29477073a0e6c14f803e84ff0044026808d000601440258351257643a20eec0030a6203fc2a48770811b02340b0c04d039251d2046c08d00de058446081df07fa0134028804b214e4cd40b4885482c3013423192450f9a1a54a3a830103661eac0b08540811b0234343417380220144025800325764742026c46300b6016402e805f009a07740ef830902e6004400183fd00a2120c0b4835f03020c0429687ab04fe24b4462885b11de16cc30f90c684ff09fc46a857d11d509fe5b688af108e19d447c41dd8a6201340088021003e0dbc0c280ff04fe0a62026c38903ba0e0400886331bb210c49df403f809a012c1ce803e86130dbc00c430786fa03fa180c05b00a2013402f84f109950bbe2e68da6858b1e2429d42b9a13e19ca0b0cb1109b62352008c161101e1a04008836f1b3100460b0880f0022) (ReplayFast.packedGroup 6 0x31ac00d8c9f1b0a00e42078001197e03cc022855b0ab2503c643801d014e01dc34586af1ca100762a293fa8037005c02a8c550ab2057c1d9840f0036340400e8d59054635ec20a80d718d6048492d81f10daa00ac01282d905e609240538d571a3a21a4035863f043234ba00ec01b1a02156400b83b3081e057c01c8001197e01142ad94050242337407882a31af610543e88c6b0d16503c03e8c868037156400b83b3081e057c6be942718d610546bd8d850aa221ac0a04017802e340439886c50e6e1bb40008cbf003635fc01b8c9f02be00f406280d501ae049400e8d411af634bc66e824b05d6356201ec0390e5a000465f804500aa015a01bc0390e5a006c6bf8001197e011402a8057002e340439686c30e6e1bb40008cbf01aa033c06b8d4118d635ec01f824b0232356416c8d85029e10c40548d1c8037005c680872d0d86000465f80550036327c079811d09320b5c08d401b803605740a8401d8ab603540678d4118d6117c415824903ca347200dc731002e340400d92ad19b9006e3628001197e226c6c540178072006c00e8d7f0932327c0ad92ad2742005c66e401d8e5a00e40008cbf008a015400e80c500ad007600e8d7b02c61cc439d80390ab200dc1e68d76806f1cb439b8001197e011402a83e9076e015c06c8d41195201641128d2f1ab2014c68e401d82c60fbc2a884f080371cb43618001197e007464f801b05ae396200ec7310d8a00e40008cbf008a01542ad855902b64bac07880fd0d12337403e8c8701ba0674096812b1b1635c4258830d062612b46bb8d591a5e35fc11183b6802f0b6439886c50e6e1bb40008cbf008a01542ad855901f21a2403e807b190e31ac9f88249033a078c0958d711a3a0c341798d58800300740008c9f01f64baa000c01d032633740aa80011ae600e42ad855901ea0664643804300fa1a2434587310d5e05246bf8d85002e0504a178d7a802f00046b98559007200740c98cdd01ea066464380430ab601f43448731029235fc00b8745094e13041c18d76803b362c01b801d0a62340429b85351af635fc1f78c64806f4f5464f801d1a0200046b98559094e04e46c585370a6a35ec6bf92b11aee01241c1873d0e761ccc1d9840f0dea23746a0401d80c2337401b8c9f269200f4253801d1aed00de0308cdd033e321c0008d73006e35fc68080550932052439986db0ed6396c270803f094e04f2030c0011ae600dc6bf8d0100c2327c24c8149259a4b5a030c0011ae600dc6bf80552692129c01e8d7707061cec3b48134807b4d24680803d01aa035c6a08d7b07ce039201ed349098a131c680805518aa156c85482d90456347437081c0806f362c0ac8037282233746809349193e061c01e8d7707d213bc1348d84807b01542ac8d85028235eca258146806f00046b98559094e13046bb83830e7a1ccc1da8d850a8a03aa00ec0011ae60e0c3978d0100aa067c1538c86800f15346c24001806e35040008d7b01b2015400380610326067c0d08d01190e35c400e82891e4e00f2030cd8b19ba00046bd80071afe14cc0308d7700e206646438c6117e901c666e80611aee00046bd80071afe14cc01b8d4101b20154680827d00e2069464382c900fa327c8c093490d62129c3b6830280e30e8c1f28d710406565c13589d880c300046bd80071afe14cc01b8d4101b201542ac928d09561cec1768769190e0d1c181400780c23374003807080c300046bd80371a82156408181a119da067c9588d71094e321c6bb828907a21adc01e4007806a018468080371a8200046bd80d900aa061c06580072405032e07a80611a02061c01a80011af601542ad85591b16051c36c868900924d546bb4061800235ec01b8d410ab615640c9819b033233746b88c870d9e0a24021807d1aee00f495886af01e203ec3458035193d000601b8d4107d600046bf80df1a0223340c98cdd033606646b88c870512032c03e80b30d621cbc37486f100c234bc111821f1ab234740a780f72692327a06fc0df0a6200046bf81592a89037e03880bd1aee012401b8d4101aa00046bf815900aa00d401f81bb0db21cec070813b2822037c0168cdd121601ec63540e18ab2129c1e840bda2363612000c3eb000202f401a8033193e31ac0a980e7003102f601b8d41000202f468080d507d601540768d771b1614d40c284a7026e006407380e118d6321c1c5876f027d061602a9349089e327c643803f008645da076c04901aa01542ac912b0d221b7c39d83d1094e4d2464f803f037101862ad8060800300dc6a080bd00023402030c20d050a0a1c6b881a5190d000603080d500aa156c0008c87034a362c6b88535050a083437981c08003011c2ad8287041a1bbc37886910d62000405940bd87d623340c98cdd006e35042ad819b033235c464380cb05124f4c35886f1041a0186697822302a100de01b83eb00c235640c28d01017a03b4a044185806e01846ac81852692327c01f81911afe0cac676822519ba347412b92a7029d064601b81b31b0a1354215800b1779061601b80611ab20fac05e80ed81da05641958ca9044a34bc0c88d1c80c308a4030413f89aa015409ac30301ff002c6c240e581da054c15b8019195235641128d2f1a3a064405ec6471afd01c69ea8c9e807f06340c38c6b19ba4ae46c24037807e340401b8071094e)) (q (ReplayFast.packedGroup 6 0x32629284db1171031691c8b6e8183000c4b940bd864e0c9400c40b19dc639ec1428e848153088c10f82fa814f11fc2918b490eae186c588809310da007c24f82c305964bb201dc5ff0c0e15b49ab919d0aea0f249a384b705b200ea04ac00300890226120808903da0a9203dcfed206900de11c8095007208e4a1a81c906de543c8f080370a3201ea04ac389068501ee16682d305aa038c11c833d286a0654a0381df093a43c42f382e480f30d4c230403980f601e401c807f83921a1a03dc07b194501f60d6868680f708e44e0827705d20e1419f40799a4a0dc4ab091e080e31194033c16b132d01863e4875b0f9a148431884db022e062a02cc2431315015e0e1896f0ba2186456d8904808b01140a2895500ae04bc4b140578c3205144aa804512ba090c4b2842f21fa256c3e1906700ae44544a981671702025202bc2431c2a2592029c7e70fae14c423f8a070589011602b80530386011430c824312ca0f144ad405380b22564022824312ca143c4ab91af0f86419c9b0805312b648e44b0405992b2421c4ad80450c32090c4b2862f0b9a16cc02991be808b258c342804500af1fc44b04045838601144ac851312ae090c4b288b712b501161218965210e256c4af85bf0c4a351c1a689550306090c4b281c30a4a57043eb875b0eca136c4af862f12b20cc48a0804509410156610812680a71d8c4ae835f11a6287c4aa404b8d06070a024c3c904dd011607992ec8087402c81382871d2d00fe0f780c0807b148c15d40398cb20fea01bd0cb025d00ce0b2829c80631834082400d80da0032016c5430475007e3278492803b007c0e8401b823e006a00bc907024200ac8ab8006802b00549f881bd002e411c00a93f1002e000c00e8243035607140e4802d24b200c47868f87018601fc06d940f13b200cc648846d02663e0c1f685331f0900ce19280371ede14842928c668063005400b8003003a06ac0e482d900fe036ca078f4120aa00c418b8325123a40d2018c46d026641341f682db20a100b6a24940e803b06649ea8dd8802f000c00a93f106aa503c2e480db033a06941b98d891bb20ff400b801d1462474c6e8943f005a132c22b815f07da1694965804b04f100b6a0783fd27e20d542e4807f01b6115486e820f0062075c003401da81e113c237846d27b6132a00bd40f033a0ff49f883551bb20ddc03f80db005a14c470888c91a0e34da00ac017003a3d7c00a80031af20bc47b7814d1bf2033c16c803306461c5c36e81c107023e1c7af8cf10a6a06ac7c280fb279a07c2019c01d1af2000c00b801505e23dbc01983811ef900ce18693d51e19007600b819d03323df47868033061a0072019c003002e3e1c0cc801d1e1a011416c8df90066050c01c84b11f02113c7c180d326b500e678682d90286073201bc2d9064a3dbc01ac143061a073200ec39b1edd005e00b801d019100b6183826c803b0e2400bc0170736000c00b8199003a0b6481a8f41123a411a00dc01b201100761ca80168037047c7a2830f2071005e00a801b27aa005a00dc1290355005e6f581891e390056033839506f5001e16882fa8003001c6bb8001197e005400d8c9e800f005c6b980bd000d005600a815f0546001a00ac007002e35cc0008cbf00aa35fc01f8d8522364f5c6bb802d007a4bac39d8d010ed2002c01c8302800f005c6b98c55000e35fc1f68015006a095464f815f03e218fc27640159af6005468080d7002e35cc0008cbf00aa156400e8c6b1b1614dc01b8c9f031a06ec36c86df0e761d04a0580491aed00de0218036803b00dc00e80171ae6036c5cf8d8480930a6ca15401d806e35ec0008cbf190e010c64f80f3003a01e46358d85002e35cc0008cbf086e50ac6bb801b803612c46c54043800e50146bf40379af6000465f8cdd01f200dc643807d003900de66e803700ee01ec63580db002e010c6b94037802a34040008cbf01f2005c6b9804500aa156c2ac868b0db600dc63580db00fe010ea1e8d84806f062487540158ab2156c0008cbf002a337407c803718d600cc022807b0d1635ec06980550d3100de00b8d73000e35fc6c28437006d005600b8d730086129c0ca80148087000465f9427193e1ebc3659427193e00d46bd8001197e011402a8195190e0334895401b8ab202c2003c01b1a0235ec00b8d73000232fc02280550ab615640038c9f1b0a509c17a92eb19ba31ac078803300f61a2c363812d007f000465f84ad1b1500760668001197e011400e4007800e362a00ec55b0ab24382003c001197e03cc2568533062a001c588401b9af6006c26a801c807b156425783d0803b06cc07f401b8a722c440a540178ab2005c00d8d7f02920ecc1da8c9f081e361400e8d7b082a31ac6be800b1621007600b801b1afe052464f801d02b615646c283b3081e002c49340398a6a362a00ec017003635fc0a48c9f0ab20ecc2078d85003a34040008cbf255a337407c83cf1aee113c6438d8b095a4a3a00ed2eb0a96145c016802b02020c2200dc0170ab200746bd83ef003634042a883b3081e493200dc01d1af6006c2a18d848037361401f8c6b019e00746bd801b193e00e401e403f803a35ec1f792d0807b00fc0008cbf008a0154901401d8ab2005c1d9841518d63614207801d1a0200de0718547286a145c08584e6803b156400b83b3082a) (q (ReplayFast.packedGroup 6 0x425429a86fc804b19b4003846500320264124840f0086389200bc00708ca006404c82490a621a0420781e1004a00c433680431c4a19b400380990492103c70989270732285415a9111002e000a018c0311c6a386437a8393073a3842018d3ad291a40a2012c02503c2001c2328019055a00c40014043a49e51549d686d50c8100c60038019013214c4340840f047e0d5c495824704920dcc05c8a09080e249c2ee809f018601e46904025800e1a040f08024805730ec5dd80c1013608c40b887250ec100968888c4f247230ec2528c268033000c00c8681047e00940088093049900969068c0a80331a0411f8a0f0352288a003c681047e4634342802b006200ac0038359047e351c03a8024800f00640188625055217143298043134a288c0b88231169e1d84392877b270a2fcc1fe8007181d010e11f8eaf0126189415485c50ca605c41fe804316b6001c5bb4043a7061c8c3bb40319816024c0604019847e3abc0188019177d00c600c81be805708fc5dd8b89131600ac00c8bac805708fc3128685176a262c2df8653005610cc03a8b97141e2c4423f83fd140e1be43bb878d09e600c45778007017500c691590c50a7a118c0c4908f04a60cea015c23f02ad00960018eae803314b40014011a41a0302006c5dd0186069c9ea86330862048a003cb81057900160e48389000a000c12181c32472001c343800d136e3abc0298064800f001c12181c92b5e1a1a003c0072472090c002809500060e6c1c4839503920e740e281c70022049c00c88d3006e4d04006851b043a006c4bc897700ae24ba00cc12703860994033801914a201c42da80250f36419c9b089cc804b173c2f189c5055a16fc31291110ace0b040fb95451902132a00cc62121ea1f0c41c9067131644ec4b34011a4720e240e4839d1486565c039924c801b017c0974005848600340d98395039201fc01792390ca60e6c1c48007073a07140e380311d5e001400882fb05fa509c09081b10056009400a866909020ff402184cb089e0f5422a82370032098c11a404389e20fb490e8c4e8023001c0e481c70c12184c16782d1099a004443240059486557c4ea85dd018602a400281b080630aa4018852304bd00c62e69337167d00be426812e802302fc047400da0ea001c244817f0cae003426983db002100361ca839b0c12509c17e4007872a00340cc819b073a001c14f8043032600bc12180d104c900be018819903360e74003829f0086064c0e480031c060e6c0278681005e018c4ec833b1cc60d8c123404f848601fa018c19903360e74003804303260e541cd80b1053e049c0018e03048602c419d8127000600bc058803106c62ac40b88f6506163dc2018ca6902e23dea017d3d5065100360e2813b001a000c0cc819b073a001c14f8043072a20cc1218264801b07141ca839b0061001e1ca819b001a45240178007257a47d46e88095215214ba003c02f001a4524021819b032607241ce81c5038e013c10e821504460224132800301520be43068613016a00c4003930d1a764acc47d88cb010902d68a482f9104e1fcc99c4089868620cc2d2824511f604ea027d14909fe364c13b8c62805f090c00691490086066c0cc839d038e00bc01b827709fe04449ea82f900060992017c00d0086066c0cc819303920e740e281c72292013c11192e3042a00bc01393d504fd013e8a493d505f2000c04a81271a320a24027821d24720312027d14909fe364c0ea400d833606641ce81c5038e003400c88790422087c02780518272177410082a50982131c1208050809f066c0cc849d0326526402181c9073a071409d8031004a041ca1982430006022499c9295067100360cd8199093a0e740c981c9038a01cc2ed839b009e025485480b5001a031619c813b020e4a52006c0731486109c2d5800c816b4d1c29740899daa24ea027c0730bb600c434386531ac600369ac85d7031e18fc1ec8089001a013c26440438736010c0018395038a00c40cc819b073a03141ca81930086032c12180030526380c05a40cd964e2ca42918b30816b0a7c7b98e8b202e3ff4143833b02e244d461f8a69116602d2065c3950086000c3048f12818b010c0018395018a032c63c930c819703140218003072a4f5417e82f90c26087c8a490bd062e003413340c58086000c1ca81c50061010e1ca819b0332064c1ce839b0086031406693490652032a066d0730912032c2d685a302e60a948a4930c818b031406640cb812a42a4065890d093a4522066c395033607240669048806300c412e40cd84861e42062c395033606640c981c9018a4122065c09521524d1c48640c5848603440e180c91d5d010e0e481c3072a066c0cc8193073a0a7c0938043048603143c8913501a22734064c5231bbd03160c9819b072a072483a82e709ce4112060c0c104862dca060c0c1019a1f0c06580c50d0a2d9a062c0cd0f8625cc06480cb018a04bc5af8b2b019e00f2066d06726c225cc06480cd0cf62cac067c365019e29b2066c9730192419c0678a6d2b4e2cac0978b710c320332067cb8116dd033687e87c320ce0d249048a6d019a3d5c1af816116dd0336064897281972dc43ef86608193000c5aa85cd01961494064845316762dc42968b5f025e252459540cb8ce22d9c3428090818b03145aa897300061a142968b3b16ce) (ReplayFast.packedGroup 6 0x8bc1568208812f017430c80590386523c121898b0c5e0994aa6404b8096016602c897d130e01bc405805c812730841324091848601e2047c18312e90226024898b0c3246643e190a311ae25e2042c0e71d7211dc05e407f835a537a03ec09726ae46ec2b6407b8a62084a028ceef00a1004e0098048800f001c03e4079800e294203ac007021901ce003809080e3001c7674067800e2022032c0071371018e003893880c3001c4bb405f800e26ba02ec0071311015e00389ca80a7001c4ca404f800e2032024c007139d010e0038ac28083001c525403f800e0d7201ec007141900c600389c6805f001c28e4001812a0b0c23e86230c6200c4000802e8063160c2c78b84805f192c61883330afe42ba000c007012a188c1618631012600bc01892130f9211f45c280c10e7200041ae81690b862c3c2ff92948063192c23e8030805f18c404a82c30c9611f4311802f006315fc3d4402f805e18c401882a9012a0b0c23e9213170a1f0c2c7906721463c0c1968169007a1d8c2f58eae807b2efc275816e805f00c4017403384863aba018c007012a188c91887c90e722484410847d0c961d6c253853109ce135c318806105ba52142bf858518ae00046db82df0ade349c28f8eaf117a07a41ae84010ba60812017c683055100ae03d8ef6804f0064298800713f21a0c4978091247227f2003c685000d0096a5083811c5d008e11786fb0b26094a00fc1ad210d00661218017800e1a1a006c519000f001c0018016800f00bc00382a90c4e005c006852d0032007c01181972b821f5c5c180bb0b7e1c8c3f88007032e09d2011c017001a007c05d800705521494006852d00461fc413d4023800e0aa40068017003e14940118007055211942da86530fe217545ce85bf004a0cec89d87d90e920a548a840258baa101c10d8281007e0f7418f4023866e2c9200fc0070a5a006458884f30552060c00f8525004609ec3f88b3c8047001c2e6818306ae18bc23280c11a8e008c88a95a706be00943c6879f0a82162c0d982ab22224544906839f00860bcc01984de804b16fc1ab86272a56542c18d810f05f20bf48a881f90c1250ac12c922103b61a9a011c5bf08ca189c16c87d90fae1f543ed89bd140e542c83f86950b220fe42fa8541016e0cca00fc007030614b400c8b110552001c31382d90b9a065cae0933710f621fc3eb80c1036e06d42df935b2a55006615481f30032060c00f88b909aa136c5a180e91695007e0c1852516861fc45a540198552006429283371715006615488b909aa0d140ec400d800e0aa41ab80170ca6006400f81bf0a461f9c19a87d503e61714219847b004607643f38523066a07cc1fe85dd02f608f401f83730186001400683970139008e3f38523066a008c0f9401f800e0d5c1548b11003e00641578d470a2e0ff4847842b22a1008e1fe85cd0c5e555415c401f8c3618bc291801f08fe21b415f8b4906360bf43ab94d88033001c15480170032008c5888025004e096c62f8367164d009e18280c0804b186c31782af08fe09cc33c88f70ebe5412011c007055206fc011803d1721006600382a906ae189c00b862f0ca616fc6a3851700ea00642e68233037e148c3f385b70fb21c04011803d067608bc156871905de02ec057846307fa0af422d8b8b03b20122011ca81260a0d9c5914019800e0aa431786710032008c2e8836506ce0334593867308fe05b2011c33b04b6148c17187e68033001c00c833b007a096a00cc3571a8e16fc00386270c5e194c2e8914f0fae1f5439c8723225e0c440519151084a0af412f4017800e18bc01181270ba2006400b80450c4e0d5c2968685025e00941308065222600c43eb4025838618bc4c289b5014e267a00bc019002e0d34499812e802f009c3428025000e18bc0e18017014e22f2012c6850386009c0038023024e17444c0897d16220092013c0190046049c28986850386009c052955306b20e541c98931055a3b6c22384e6804f567c00340258c3a18bc326852308fe24140158206803300644c891512222264c011942b0baa4c22011c019000e00940b58025004e00640118990804b0c640038065000e173401283591c3e171401380450d0a070c5888041117a144c200804f0a4a4474037404fab821f5c3ea875b20fe045c4b38975058608c42eb833302d20172012c00700ca009c02286850b9a010445e85132aa6351c01280a4808318740e1862f0a46029c23f8a44804f001c34281c30c5e4824013852d0192019445e95c1014e11fc3eb8a071309009e003816b00330064013802f004500c62df8b112a56542c18d810f0141009e34281c3004e001c018852500de1fc41384031800e065c032402b8be217cc02040278d0a070c00c8007004e060c4b780190d0a070c33b8006804f001c33b8980804b060c0604019800e1a14154899f0b9a18bc45b8af3135626d43f889c4802f0194003c0070d0208fc75740078d0a0aa40038019013209242988681081e119400b8025004e249c9d6802b19be38dc26d8c271a8e0e54704402b8032001c012823f0d02421c00183571a8e00aa013ce351fe2493c0569455015601ac0348c9b004e07fc38782f71a8d009600380190132005c12485310d02103c11f866d004a249c5ed8517054600c40e98e26806341d43f88169017602641188e2717fe)))) (q (q (ReplayFast.packedGroup 5 0x5c02480571ad2007201bd13b00c1008e005801f9ad200ac886401d80160db48e391470bae4d04300810902d200740298013247201940f5805e802701fc12180130302007a00ac1ad0029006e1b780332466425c1218c510472000c011801b05fe10241cf8039280e089c95486130c1218040198c51047219642e48279256e0eec03e403386aa0d2c005400d807a00da005c003012a0004005803f184a0154016959f1d5d002e001802d012a0b0c015800d03861a0c03c8621240e1f0c851800b05823aa4a1b816909d60992005c02d00021a0c019804d00f216cc021800b0126411a021c35f06e650e4093400d8486000c03c8003005a010c04a89290c420b0c298804b12de148c0069054809700b40008489252a05a43178ea92b06024c70f4043812a000c4bc80330c4200b400081fb024e030c5c0837314860144726401f803e0002020c36f06e60ddc1af80411d5e005c0098043026200dc30c90fd0f86448c851832f05c1010e1c38381000e4082020c36f06e60e1c1af800707024084148803d80ea0ab40138183007900ee09382ad00c500de02082ad008500be1a0805b010600bca398bdd2941008e1a580228057090c00dc399000e0e1c01b800110660c04015804b00020e1c9a0813b1366006c02c402b806e000401d8851008a0e1c9a082b3279e00aa025c03700020c041c39341073a26cc02c804b00ba3842025c03700020c0402c8387268226cc01d82ff1066012c1c3839d04fa01760ac801a80b325ac4b6806112de1d8c4bc404b870e000442492330c12214402293410cb20aac2318021050600ac0fa85cb00ae16cc85f924480770e1c41995c7024251346288848806f0e1c1ce80370386013413e803b27aa07f201dc037038601341ce827d16d207741128c990056011201bc531002d00ce002800080470e7401b40138a62007c03940118b9e008a000c06f0066090c03c802d0306004c09383650c6a174488987d5104a0114008800080273084000c013007618d4121802d058201e40bc800100e2060c116824f08fa1d8c26c82d912de1f2471682810eca519453a4013848601e412182c1005a00ec0098be1291e049a01dc02d048624ec1188049002618640449199024e1f0c85189790bde1d82009c2430026070c2be80908027004c0e1402d80b2070c02e8619012e25ec2dc804b131618bc04c802d08e617348dc91bf20de1f244c387390eca1d6c4c2806f0176149c2ea898112fa421426c847d093e52148e7803a813301640e181c90096262c04b897b00ba1864052827d009a25f403791af224e1f244c089850e46101ca6d85950b86115c0938931290e) (ReplayFast.packedGroup 4 0x6b4002836f000e411a004c03300825292003c0050392004c298835f04864d0417f88330052000400180730c4e24548e891d90b3a00ba002c349000600061218017000a00244d88001000e21344dd84851c0605f40b4834906de20cc395802b001606b40e4839f258e1864193889503ba265c04689c88013001400080072412049c426800b0012229c89d400980b2001651a8005005a00241308b81011d002651a8007000a00b42e6800b00120b0490692391389001600b8007000a013413e834906de00ac007839e8017024412180490016007c01d8071002e015c009862f00ca004423182ef0a4e48e402f4011800e0d2439580570baa0dbc41982ff0042511a005cc51000f002c00d8045003a481c3e190670046049c018913b004e090c00b8531000e00c401181270b9e011400e92070f921d6c3e587870e021bec310864b00e20944156822f04a6178c069862f08c6072413e84d50c920c8400892e52546011c1474011855a15cc00840318046049c2e78045003a481c3e5878700e2090c49d82ad0bc6118c3e4875b002e072413e84d5022e25e200ec0310486012400b8071003a049c01d8037008a187412180490c5e14c42e68067009e1f643eb87870eb6178c0ba800b04860124022836f0392018418e81670f323eba00ec00b0486)) (q (ReplayFast.packedGroup 3 0x38bc08a80350519002e04393f100660a6404280bd09c609f2002c0190026000c0078005000e0034040845f072e288404e8033001500360028019035a0042002c019035a52840028019002606b41bd8a21072e05a469194a1072600940198381071e35440638289013a0a3403b808b01661ac435a87170e0e0ac476c800305b200640d68683001a0cec30c8ea9058e044c191400f803211d400c81cb001e00640d6837b2942000c03d82d9094e0e4c012838f01de0a340cf80351a99003e00c81ad01c6003c008c0091bb1003e036806b00d2324407180190102000c0098007072e288404e838100170e1414c40078032) (q (ReplayFast.packedGroup 2 0xe00c86830a6201cc00293d500320724002940504fa11bc0018019039206b4298827d099649ac75c844f035e0e041b98387070a0104810919b05f645240bb838d195a1b4c9f0820a800b00640e48019035a00146ec800906f500160038019035a01ec002819f0346129c00182d90026003c1cb800b1a9a) (ReplayFast.packedGroup 0 0x200640e48003000a357c00180150031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34233 : (runProg 6 (evenMask 217) (s34233,get4 s34233 0) p34233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h52 h56 h60 h64 h78 h79 h91 h96 h103 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u56 (R u52 Z2671 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2677 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2683 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2684 52) 56) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4027 u50 50) u78 78),(R Z7592 u30 30),(R u1 Z4 1)⟩,⟨Z914,(R Z5101 u91 91),Z914,Z914⟩,⟨(R u117 Z1905 117),(R (R Z5769 u51 51) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2934 121),(R Z6783 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4330 u91 91) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R Z5230 u51 51),Z1128,Z1128⟩,⟨(R u57 Z2091 57),Z6030,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6977,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4626 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,Z5389,Z1339,Z1339⟩,⟨Z2328,(R Z6309 u30 30),Z2328,Z2328⟩,⟨Z3540,Z7152,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z641 79),(R Z4818 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5525,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u53 Z2724 53),(R Z6550 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3752,(R Z7379 u46 46),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u106 106),(R (R Z7648 u30 30) u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z5155 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1952,Z5801,Z1952,Z1952⟩,⟨(R u57 Z2953 57),(R Z6835 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z254,(R Z4364 u91 91),Z254,Z254⟩,⟨Z1177,(R Z5279 u50 50),Z1177,Z1177⟩,⟨Z2160,(R Z6130 u30 30),Z2160,Z2160⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4692 u50 50),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u60 Z1410 60),(R Z5419 u91 91),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2402,Z6366,Z2402,Z2402⟩,⟨Z3593,Z7209,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4863 u51 51) u78 78) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2743 117),(R Z6614 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3829,Z7425,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4206,(R Z7733 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5178 u50 50) u51 51),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z5837,Z1973,Z1973⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6891 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u103 Z323 103),Z4416,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1239 57),(R Z5306 u51 51),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z6194 u30 30),Z2224,Z2224⟩,⟨Z3418,Z7071,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z551 4),(R Z4772 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R Z5453 u91 91),Z1496,Z1496⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6453 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3647,(R (R Z7253 u30 30) u46 46),Z3647,Z3647⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4887 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1761,Z5586,Z1761,Z1761⟩,⟨(R u117 Z2785 117),Z6716,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3868,(R Z7447 u30 30),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4266,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,(R Z5208 u91 91),Z1110,Z1110⟩,⟨(R (R u103 Z2029 103) u111 111),Z5970,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6939,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4564 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1310 u30 30),Z5354,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2264 u36 36),Z6258,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3473,Z7112,Z3473,Z3473⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4794 u51 51) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,(R (R Z5483 u51 51) u91 91),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6506,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3716,(R Z7310 u30 30),Z3716,Z3716⟩⟩,⟨⟨Z864,Z5076,Z864,Z864⟩,⟨(R u103 Z1808 103),(R Z5697 u50 50),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6742,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,⟨(R Z3980 u78 78),(R (R Z7483 u46 46) u111 111),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4041 u78 78),(R Z7601 u46 46),(R u1 Z9 1)⟩,⟨Z928,(R Z5109 u50 50),Z928,Z928⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5777 u50 50) u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2938 121),(R Z6789 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4337 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,Z5249,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R Z6062 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R Z4652 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1344,Z5395,Z1344,Z1344⟩,⟨(R Z2345 u111 111),Z6322,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3563,(R (R Z7167 u46 46) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z654,(R Z4824 u78 78),Z654,Z654⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5531,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2728 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3758,Z7399,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4169 u51 51),(R Z7674 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z5159 u50 50),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,(R Z5809 u51 51),Z1959,Z1959⟩,⟨(R u121 Z2981 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z277,(R Z4368 u91 91),Z277,Z277⟩,⟨Z1181,Z5285,Z1181,Z1181⟩,⟨Z2193,Z6146,Z2193,Z2193⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4708 u51 51),Z493,Z493⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5424 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6382,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3606,Z7221,Z3606,Z3606⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4869 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1698 65),(R Z5561 u51 51),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R Z6638 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3835,(R Z7430 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,(R (R Z7738 u30 30) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5186 u51 51),Z1076,Z1076⟩,⟨(R u103 Z2004 103),(R Z5846 u51 51),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6897 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4493 u51 51),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),(R Z5320 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2236 u111 111),Z6214,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3425,Z7076,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z560 4),(R Z4777 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1527 96),(R (R (R Z5467 u50 50) u91 91) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 Z2494 128),Z6461,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3675,(R Z7275 u111 111),Z3675,Z3675⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4893 u50 50) u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1765,(R Z5670 u106 106),Z1765,Z1765⟩,⟨(R u117 Z2789 117),Z6722,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3876,Z7455,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4290 u50 50),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5214 u91 91),Z1116,Z1116⟩,⟨(R u56 Z2050 56),Z5986,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 Z3198 128),(R Z6943 u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4582 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,(R Z5373 u106 106),Z1316,Z1316⟩,⟨(R Z2290 u106 106),Z6272,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3491,Z7122,Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R Z4801 u78 78) u91 91),Z599,Z599⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5489 u51 51) u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2608 u116 116),(R Z6517 u46 46),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3725,(R Z7339 u46 46),Z3725,Z3725⟩⟩,⟨⟨(R (R Z890 u20 20) u50 50),Z5081,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u68 Z1853 68),(R Z5753 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),Z6758,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3988 u78 78),(R Z7525 u30 30),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4045 u78 78),Z7634,(R u1 Z15 1)⟩,⟨Z944,(R Z5128 u106 106),Z944,Z944⟩,⟨Z1928,(R Z5788 u106 106),Z1928,Z1928⟩,⟨(R u121 Z2943 121),(R Z6814 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R Z4342 u91 91),Z228,Z228⟩,⟨Z1153,(R Z5269 u106 106),Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R (R Z6997 u30 30) u46 46),Z3327,Z3327⟩⟩,⟨⟨Z446,(R (R Z4673 u50 50) u51 51),Z446,Z446⟩,⟨Z1352,Z5401,Z1352,Z1352⟩,⟨Z2377,Z6332,Z2377,Z2377⟩,⟨Z3569,Z7190,Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4843 u50 50) u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1646 96),(R (R Z5545 u50 50) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2735 53),Z6581,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3763,(R Z7408 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4187,(R Z7691 u30 30),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z5165,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,(R Z5818 u51 51),Z1965,Z1965⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6858,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4394,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5291,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2207,(R Z6153 u46 46),Z2207,Z2207⟩,⟨Z3385,Z7057,Z3385,Z3385⟩⟩,⟨⟨(R Z518 u15 15),(R Z4754 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1471 u30 30),(R Z5430 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,(R Z6410 u30 30),Z2454,Z2454⟩,⟨Z3632,(R Z7228 u30 30),Z3632,Z3632⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4875 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1734 u36 36),(R Z5567 u51 51),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2753,(R Z6657 u46 46),Z2753,Z2753⟩,⟨Z3854,Z7437,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4234 u51 51),(R (R Z7759 u30 30) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R Z5198 u106 106),Z1099,Z1099⟩,⟨(R u103 Z2013 103),(R Z5862 u50 50),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6914 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4512,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5328,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),(R Z6224 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3441,(R Z7085 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z566 4),(R Z4783 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,(R Z5473 u91 91),Z1533,Z1533⟩,⟨Z2498,Z6473,Z2498,Z2498⟩,⟨Z3691,(R Z7283 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z819 1),Z5057,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1791 u39 39) u51 51),(R Z5675 u51 51),(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,⟨(R u53 Z2821 53),Z6733,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3880,(R Z7464 u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4309,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R Z5220 u91 91),Z1120,Z1120⟩,⟨(R u103 Z2060 103),Z5998,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3211,(R Z6961 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z387,(R Z4599 u50 50),Z387,Z387⟩,⟨Z1326,(R (R Z5377 u51 51) u106 106),Z1326,Z1326⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6280 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3501,(R Z7129 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z609,(R (R Z4806 u78 78) u91 91),Z609,Z609⟩,⟨(R u96 Z1583 96),(R (R Z5497 u50 50) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2658,(R Z6533 u30 30),Z2658,Z2658⟩,⟨Z3732,(R Z7350 u111 111),Z3732,Z3732⟩⟩,⟨⟨Z897,(R Z5090 u91 91),Z897,Z897⟩,⟨(R Z1865 u116 116),(R Z5759 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2926 57),Z6768,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4009 u78 78) u106 106),(R Z7553 u46 46),(R (R Z4009 u78 78) u106 106),(R (R Z4009 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4122,(R Z7644 u30 30),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z5148 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1946 u46 46),Z5794,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6825 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z248,(R (R Z4348 u50 50) u91 91),Z248,Z248⟩,⟨Z1165,(R Z5275 u106 106),Z1165,Z1165⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨Z3351,Z7017,Z3351,Z3351⟩⟩,⟨⟨Z461,(R Z4687 u50 50),Z461,Z461⟩,⟨Z1365,(R Z5407 u50 50),Z1365,Z1365⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6338 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3585,Z7196,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4859 u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5551,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2739 117),Z6602,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3823,(R Z7419 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4194 u91 91),(R Z7701 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z5171,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,(R Z5826 u50 50),Z1969,Z1969⟩,⟨(R u57 Z3015 57),(R (R Z6878 u46 46) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z310,(R Z4402 u51 51),Z310,Z310⟩,⟨(R u96 Z1219 96),(R (R Z5298 u50 50) u51 51),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2214,Z6182,Z2214,Z2214⟩,⟨Z3412,(R Z7064 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z532 79),(R Z4766 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1479,(R Z5447 u91 91),Z1479,Z1479⟩,⟨Z2472,(R Z6434 u46 46),Z2472,Z2472⟩,⟨Z3641,(R Z7244 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4881 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1739,(R Z5575 u50 50),Z1739,Z1739⟩,⟨(R u53 Z2761 53),(R Z6674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3861,(R Z7441 u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4250,(R Z7833 u46 46),(R u68 Z160 68)⟩,⟨Z1103,(R Z5202 u50 50),Z1103,Z1103⟩,⟨(R (R u103 Z2025 103) u111 111),Z5954,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6933,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4560 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,Z5333,Z1288,Z1288⟩,⟨(R u60 Z2245 60),Z6246,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3469,Z7098,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4789 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1541 96),(R Z5479 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6493 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3708,(R Z7297 u30 30),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R Z5067 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5686,Z1799,Z1799⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6737,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3884,Z7474,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4314 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,Z5226,Z1124,Z1124⟩,⟨(R Z2082 u120 120),Z6010,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3235 u64 64),(R Z6967 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4616,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1335,Z5383,Z1335,Z1335⟩,⟨(R Z2318 u46 46),Z6302,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3530,(R (R Z7134 u30 30) u111 111),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4812 u78 78) u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1593 79),(R Z5508 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2663 u116 116),(R Z6542 u30 30),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,(R (R Z7358 u30 30) u46 46),Z3738,Z3738⟩⟩,⟨⟨Z905,(R Z5095 u91 91),Z905,Z905⟩,⟨(R u53 Z1881 53),(R (R Z5763 u51 51) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 Z2930 121),(R Z6775 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4020 u78 78),(R Z7578 u30 30),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4028 u50 50) u78 78),(R (R Z7593 u30 30) u46 46),(R u1 Z5 1)⟩,⟨Z915,(R Z5105 u106 106),Z915,Z915⟩,⟨(R u117 Z1907 117),(R Z5772 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2935 121),Z6784,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4333 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,Z5233,Z1129,Z1129⟩,⟨(R u57 Z2093 57),Z6042,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6978 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4628 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,Z5390,Z1340,Z1340⟩,⟨Z2330,(R Z6310 u30 30),Z2330,Z2330⟩,⟨Z3547,(R Z7154 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z644,(R Z4819 u78 78),Z644,Z644⟩,⟨(R u96 Z1638 96),(R Z5526 u50 50),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2725 53),(R Z6551 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3753,(R Z7384 u46 46),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4164,(R (R Z7649 u30 30) u111 111),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5156 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,(R (R Z5802 u50 50) u51 51),Z1954,Z1954⟩,⟨(R u57 Z2956 57),(R Z6839 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z264,(R Z4365 u91 91),Z264,Z264⟩,⟨Z1178,(R Z5280 u51 51),Z1178,Z1178⟩,⟨(R Z2161 u46 46),(R Z6131 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3359,(R Z7043 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R Z490 u106 106),(R Z4701 u51 51),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5421 u91 91) u106 106),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3594,Z7216,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4866 u78 78) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1689 65),Z5558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R Z6618 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3830,Z7426,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4214 u106 106),(R Z7735 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5181 u50 50),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R (R Z5838 u50 50) u51 51),Z1974,Z1974⟩,⟨(R u60 Z3062 60),Z6892,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4418,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u57 Z1242 57),Z5312,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6202,Z2225,Z2225⟩,⟨Z3420,(R Z7072 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4774 u78 78) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R (R Z5464 u91 91) u106 106),Z1497,Z1497⟩,⟨Z2491,(R Z6454 u30 30),Z2491,Z2491⟩,⟨Z3649,(R (R Z7254 u30 30) u111 111),Z3649,Z3649⟩⟩,⟨⟨(R Z784 u32 32),(R Z4888 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1762 u106 106),(R Z5665 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2786 117),Z6718,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3873,(R Z7448 u30 30),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4274 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R Z5210 u91 91),Z1113,Z1113⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R (R Z3183 u30 30) u46 46),Z6940,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4566 u50 50) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1311 u30 30),Z5355,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2273,Z6262,Z2273,Z2273⟩,⟨Z3475,(R Z7114 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u68 Z590 68),(R Z4797 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,(R Z5486 u91 91),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6510,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3718,Z7323,Z3718,Z3718⟩⟩,⟨⟨(R Z885 u20 20),(R Z5078 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1815,(R Z5700 u51 51),Z1815,Z1815⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6744 u46 46),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨(R Z3982 u78 78),(R Z7502 u30 30),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u78 78),(R Z7602 u111 111),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R Z5110 u51 51),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1914 117),(R (R Z5778 u50 50) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2939 121),Z6794,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4338 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,Z5250,Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z6070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z6992 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4653 u51 51),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,Z5396,Z1346,Z1346⟩,⟨Z2346,Z6326,Z2346,Z2346⟩,⟨Z3564,Z7182,Z3564,Z3564⟩⟩,⟨⟨Z657,(R Z4825 u78 78),Z657,Z657⟩,⟨(R u96 Z1643 96),(R Z5542 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2729 53),(R (R Z6557 u30 30) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3759,(R Z7401 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4182,(R Z7678 u46 46),(R u65 Z31 65)⟩,⟨(R Z1018 u116 116),(R Z5160 u51 51),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1961,(R Z5810 u51 51),Z1961,Z1961⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6845 u30 30) u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4382 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1182,(R Z5286 u50 50),Z1182,Z1182⟩,⟨Z2194,Z6148,Z2194,Z2194⟩,⟨Z3380,(R Z7049 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R Z514 u15 15),Z4730,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,(R (R Z5425 u50 50) u91 91),Z1447,Z1447⟩,⟨(R Z2424 u15 15),(R Z6390 u111 111),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3610,Z7222,Z3610,Z3610⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4870 u50 50) u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2750 117),(R Z6642 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3837,(R Z7431 u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4230 u50 50),(R Z7754 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z5192,Z1088,Z1088⟩,⟨(R u103 Z2007 103),Z5852,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6902,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R (R Z5322 u51 51) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2237 u111 111),(R Z6218 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3427,Z7077,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4778 u50 50) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1528 96),(R (R (R Z5468 u51 51) u91 91) u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2495,Z6462,Z2495,Z2495⟩,⟨Z3677,Z7278,Z3677,Z3677⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4896 u51 51) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5671 u106 106),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2806,Z6726,Z2806,Z2806⟩,⟨Z3877,Z7456,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4293 u51 51),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z5215 u91 91),Z1117,Z1117⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z5989 u30 30),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u128 Z3199 128),Z6946,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4584 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,(R Z5374 u106 106),Z1317,Z1317⟩,⟨(R (R Z2291 u106 106) u124 124),Z6273,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3493,Z7123,Z3493,Z3493⟩⟩,⟨⟨Z606,(R (R (R Z4803 u78 78) u91 91) u106 106),Z606,Z606⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5492 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2609 u116 116),(R Z6518 u46 46),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3726,(R Z7343 u30 30),Z3726,Z3726⟩⟩,⟨⟨Z891,Z5086,Z891,Z891⟩,⟨(R u68 Z1857 68),(R Z5754 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2920 57),(R Z6760 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z3990 u78 78) u91 91),(R Z7526 u30 30),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4046 u78 78),Z7637,(R u1 Z16 1)⟩,⟨Z956,Z5129,Z956,Z956⟩,⟨Z1931,Z5789,Z1931,Z1931⟩,⟨(R u121 Z2944 121),(R Z6819 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z236,(R Z4343 u91 91),Z236,Z236⟩,⟨Z1156,(R Z5270 u106 106),Z1156,Z1156⟩,⟨(R Z2131 u106 106),(R Z6086 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3331,(R (R Z6998 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z447,(R (R Z4674 u50 50) u51 51),Z447,Z447⟩,⟨Z1358,Z5402,Z1358,Z1358⟩,⟨Z2382,(R Z6333 u46 46),Z2382,Z2382⟩,⟨Z3575,Z7191,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4844 u51 51) u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5546 u51 51) u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2736 53),(R Z6585 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3801,Z7412,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4188,(R Z7692 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5166 u50 50),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z5821,Z1966,Z1966⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6865 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z304 u39 39),Z4396,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1210 96),(R Z5292 u50 50),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2210,(R Z6154 u46 46),Z2210,Z2210⟩,⟨Z3386,(R Z7058 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4758 u78 78) u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1472 u30 30),(R (R Z5444 u91 91) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2459,Z6418,Z2459,Z2459⟩,⟨Z3633,(R Z7235 u111 111),Z3633,Z3633⟩⟩,⟨⟨Z758,(R Z4876 u78 78),Z758,Z758⟩,⟨(R (R Z1735 u36 36) u50 50),Z5570,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6658 u46 46),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3858,Z7438,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4246,(R (R Z7760 u30 30) u111 111),(R u4 Z144 4)⟩,⟨(R Z1100 u30 30),Z5199,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u103 Z2016 103),(R Z5868 u51 51),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6919,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4554 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5330 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),Z6234,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3451,Z7087,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4784 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1535,(R Z5474 u91 91),Z1535,Z1535⟩,⟨(R u128 Z2499 128),Z6474,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3692,Z7294,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z840 65),(R Z5058 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,Z5678,Z1793,Z1793⟩,⟨(R u117 Z2843 117),Z6734,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3881,Z7468,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4310,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R Z5221 u91 91),Z1121,Z1121⟩,⟨(R u103 Z2061 103),Z6002,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3232 u64 64),Z6963,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4601 u51 51),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5380 u106 106),Z1328,Z1328⟩,⟨Z2295,(R Z6282 u111 111),Z2295,Z2295⟩,⟨Z3503,(R Z7131 u30 30),Z3503,Z3503⟩⟩,⟨⟨Z618,(R (R (R Z4807 u50 50) u78 78) u91 91),Z618,Z618⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5498 u50 50) u91 91),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2660 u116 116),(R Z6537 u30 30),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z7353 u30 30),Z3733,Z3733⟩⟩,⟨⟨Z899,(R (R Z5092 u91 91) u106 106),Z899,Z899⟩,⟨Z1871,(R Z5760 u106 106),Z1871,Z1871⟩,⟨(R u57 Z2927 57),(R Z6769 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4010 u78 78) u106 106),(R Z7568 u30 30),(R (R Z4010 u78 78) u106 106),(R (R Z4010 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R Z7645 u30 30),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R Z5149 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1948 u46 46),Z5795,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z6829 u30 30),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z249,(R (R Z4349 u51 51) u91 91),Z249,Z249⟩,⟨Z1172,(R Z5276 u106 106),Z1172,Z1172⟩,⟨(R Z2157 u46 46),Z6122,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3352,(R Z7018 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z462,(R Z4688 u50 50),Z462,Z462⟩,⟨Z1394,(R Z5410 u51 51),Z1394,Z1394⟩,⟨(R Z2398 u78 78),Z6350,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3586,Z7197,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4860 u78 78) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5552,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3826,(R Z7420 u111 111),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4195 u91 91),(R Z7708 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5172 u50 50),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,(R Z5827 u50 50),Z1970,Z1970⟩,⟨(R u121 Z3036 121),Z6886,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4403 u51 51),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1222 96),(R Z5301 u50 50),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2217,Z6186,Z2217,Z2217⟩,⟨Z3413,Z7068,Z3413,Z3413⟩⟩,⟨⟨(R Z543 u91 91),(R Z4767 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1481,(R (R Z5448 u50 50) u91 91),Z1481,Z1481⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6438 u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3642,(R Z7248 u30 30),Z3642,Z3642⟩⟩,⟨⟨(R Z780 u15 15),(R Z4882 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1744,(R Z5576 u50 50),Z1744,Z1744⟩,⟨(R u53 Z2762 53),(R Z6678 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3862,(R Z7444 u30 30),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4252,(R Z7834 u111 111),(R u68 Z161 68)⟩,⟨Z1105,(R Z5203 u51 51),Z1105,Z1105⟩,⟨(R u103 Z2026 103),Z5958,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3158,Z6934,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z361 68),(R Z4561 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1290,(R Z5335 u51 51),Z1290,Z1290⟩,⟨(R u60 Z2248 60),Z6250,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3470,(R Z7103 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z583 68),(R Z4790 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1544,(R Z5480 u91 91),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6494 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3710,Z7298,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),Z5072,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1802 103),(R Z5687 u50 50),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2847 117),(R Z6738 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3885,(R Z7475 u46 46),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4321 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,Z5227,Z1125,Z1125⟩,⟨Z2083,(R Z6013 u46 46),Z2083,Z2083⟩,⟨Z3237,(R Z6968 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z415 65),Z4618,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R Z5384 u50 50),Z1336,Z1336⟩,⟨(R Z2319 u46 46),Z6305,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3531,Z7139,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z638 79),(R Z4814 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1594,(R Z5522 u106 106),Z1594,Z1594⟩,⟨Z2665,(R Z6545 u30 30),Z2665,Z2665⟩,⟨Z3739,(R (R Z7359 u30 30) u111 111),Z3739,Z3739⟩⟩,⟨⟨Z908,(R (R Z5096 u50 50) u91 91),Z908,Z908⟩,⟨(R u53 Z1888 53),(R Z5766 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2931 121),Z6780,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4024 u78 78),(R Z7584 u46 46),(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4029 u51 51) u78 78),(R (R Z7594 u30 30) u111 111),(R u1 Z7 1)⟩,⟨Z916,Z5106,Z916,Z916⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5773 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 Z2936 121),Z6786,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4334 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,Z5234,Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z6979 u111 111),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4629 u51 51),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1342,(R Z5391 u50 50),Z1342,Z1342⟩,⟨(R Z2342 u111 111),Z6314,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3548,(R Z7159 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4820 u50 50) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5527 u51 51),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2726 53),(R (R Z6553 u30 30) u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3754,(R Z7388 u46 46),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4166 u50 50),(R Z7656 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5157,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,(R Z5805 u50 50),Z1955,Z1955⟩,⟨(R u121 Z2977 121),(R Z6842 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4366 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,Z5283,Z1179,Z1179⟩,⟨(R Z2162 u46 46),Z6138,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,Z7045,Z3373,Z3373⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4702 u51 51),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R Z5422 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,Z6374,Z2407,Z2407⟩,⟨Z3595,(R Z7217 u30 30),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4867 u78 78) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),Z6630,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3832,Z7428,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4218,(R Z7736 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5182 u50 50),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z5842 u50 50),Z1975,Z1975⟩,⟨(R u60 (R u52 Z3066 52) 60),Z6893,(R u60 (R u52 Z3066 52) 60),(R u60 (R u52 Z3066 52) 60)⟩⟩,⟨⟨Z334,Z4420,Z334,Z334⟩,⟨(R u57 Z1245 57),(R Z5313 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,Z6206,Z2230,Z2230⟩,⟨Z3422,Z7073,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z555 4),(R Z4775 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R (R Z5465 u91 91) u106 106),Z1498,Z1498⟩,⟨(R u128 Z2492 128),(R Z6455 u30 30),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3651,(R Z7261 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4889 u50 50) u51 51) u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1763 u106 106),(R (R Z5666 u50 50) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2787 117),Z6719,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3874,(R (R Z7449 u30 30) u46 46),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4282,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R (R Z5212 u91 91) u106 106),Z1114,Z1114⟩,⟨(R u56 Z2044 56),Z5982,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u128 Z3196 128),Z6941,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4569 u51 51) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1312,Z5361,Z1312,Z1312⟩,⟨Z2275,Z6266,Z2275,Z2275⟩,⟨Z3488,(R Z7118 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z592 68),(R Z4798 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R Z5487 u91 91),Z1568,Z1568⟩,⟨Z2606,Z6513,Z2606,Z2606⟩,⟨Z3719,(R Z7329 u111 111),Z3719,Z3719⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5079,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u68 Z1848 68),(R Z5701 u51 51),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),Z6752,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z3984 u78 78),Z7506,(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4043 u78 78),(R Z7623 u46 46),(R u1 Z12 1)⟩,⟨(R (R Z940 u20 20) u51 51),Z5113,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u117 Z1917 117),(R (R Z5781 u51 51) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2941 121),(R Z6796 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4339 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,Z5257,Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R Z6995 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z436,Z4670,Z436,Z436⟩,⟨Z1347,(R Z5397 u50 50),Z1347,Z1347⟩,⟨(R Z2347 u111 111),Z6329,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3566,(R Z7184 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z663,(R (R Z4839 u78 78) u106 106),Z663,Z663⟩,⟨(R u96 Z1644 96),(R Z5543 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2731 53),(R (R Z6558 u30 30) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3760,Z7405,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4185,(R (R Z7682 u46 46) u111 111),(R u65 Z32 65)⟩,⟨Z1023,Z5163,Z1023,Z1023⟩,⟨Z1963,Z5816,Z1963,Z1963⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨(R Z280 u78 78),Z4386,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u56 Z1186 56),(R Z5287 u51 51),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2196,Z6149,Z2196,Z2196⟩,⟨Z3382,Z7055,Z3382,Z3382⟩⟩,⟨⟨(R Z515 u15 15),Z4732,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1469 u30 30),(R (R Z5426 u51 51) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6406,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3613,(R Z7223 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4871 u51 51) u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1706,Z5565,Z1706,Z1706⟩,⟨(R u117 Z2751 117),Z6653,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3840,(R Z7434 u30 30),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4232 u50 50),(R (R Z7755 u30 30) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5193 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u103 Z2009 103),(R (R Z5855 u50 50) u51 51),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6904,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z5325 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R Z6220 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3428,(R Z7078 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4779 u51 51) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1530 96),(R (R Z5471 u91 91) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u128 Z2496 128),Z6466,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3689,(R Z7279 u46 46),Z3689,Z3689⟩⟩,⟨⟨Z811,(R (R Z4897 u51 51) u78 78),Z811,Z811⟩,⟨(R (R (R Z1788 u36 36) u39 39) u51 51),Z5672,(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R Z1788 u36 36) u39 39) u51 51)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6727 u46 46),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨Z3878,(R Z7457 u46 46),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4294 u51 51),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z5216 u50 50) u91 91),Z1118,Z1118⟩,⟨(R u103 Z2057 103),(R Z5990 u30 30),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 Z3200 128),(R Z6949 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4586 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,(R Z5375 u106 106),Z1319,Z1319⟩,⟨(R (R Z2292 u106 106) u124 124),Z6274,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3495,(R Z7124 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z607,(R (R Z4804 u78 78) u91 91),Z607,Z607⟩,⟨(R u96 Z1581 96),(R Z5493 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2610 u116 116),(R Z6520 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3727,Z7347,Z3727,Z3727⟩⟩,⟨⟨Z892,Z5087,Z892,Z892⟩,⟨(R u68 Z1859 68),(R (R Z5755 u50 50) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2921 57),Z6766,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7527 u30 30) u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4047 u78 78),(R Z7640 u111 111),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),Z5136,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1937,(R Z5790 u50 50),Z1937,Z1937⟩,⟨(R u121 Z2945 121),Z6820,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z242,(R Z4344 u91 91),Z242,Z242⟩,⟨Z1158,(R (R Z5271 u50 50) u106 106),Z1158,Z1158⟩,⟨Z2140,(R Z6090 u111 111),Z2140,Z2140⟩,⟨Z3337,(R Z7005 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z453,(R Z4685 u50 50),Z453,Z453⟩,⟨Z1363,(R (R Z5403 u50 50) u51 51),Z1363,Z1363⟩,⟨Z2388,(R Z6334 u46 46),Z2388,Z2388⟩,⟨Z3581,(R Z7192 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z733 79),(R Z4847 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5549 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u117 Z2737 117),(R Z6588 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3803,(R Z7413 u30 30),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4190,(R (R Z7693 u30 30) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5167 u51 51),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1967,Z5822,Z1967,Z1967⟩,⟨(R u57 Z3011 57),(R Z6870 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4398 u50 50),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),(R Z5293 u51 51),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩,⟨⟨Z523,(R Z4759 u78 78),Z523,Z523⟩,⟨Z1473,(R Z5445 u91 91),Z1473,Z1473⟩,⟨Z2461,Z6422,Z2461,Z2461⟩,⟨Z3637,(R Z7238 u30 30),Z3637,Z3637⟩⟩,⟨⟨Z771,(R (R Z4877 u50 50) u78 78),Z771,Z771⟩,⟨(R (R Z1736 u36 36) u50 50),Z5571,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6662 u111 111),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3859,Z7439,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4248,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u4 Z152 4)⟩,⟨(R Z1101 u30 30),Z5200,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2022 103),(R Z5914 u30 30),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6923,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4556 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z5331,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨Z3454,(R Z7091 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z577 68),(R Z4785 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1537 96),(R (R Z5475 u50 50) u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2500 128),(R Z6477 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3696,Z7295,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),Z5059,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1796 103),Z5679,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6735,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3882,Z7469,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4311,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,Z5223,Z1122,Z1122⟩,⟨(R u103 Z2065 103),Z6006,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3233 u64 64),Z6964,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4604 u51 51),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R Z5381 u106 106),Z1330,Z1330⟩,⟨Z2313,Z6294,Z2313,Z2313⟩,⟨Z3505,(R Z7132 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z619,(R (R (R Z4808 u51 51) u78 78) u91 91),Z619,Z619⟩,⟨(R u96 Z1588 96),(R (R Z5501 u51 51) u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2661 u116 116),(R Z6538 u30 30),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,(R Z7356 u30 30),Z3735,Z3735⟩⟩,⟨⟨Z901,(R Z5093 u91 91),Z901,Z901⟩,⟨(R u53 Z1877 53),(R Z5761 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2928 57),Z6770,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4011 u78 78) u106 106),(R Z7574 u46 46),(R (R Z4011 u78 78) u106 106),(R (R Z4011 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u91 91),(R Z7646 u30 30),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z5150 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1949 u46 46),(R Z5796 u50 50),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6830,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z250,(R (R Z4350 u51 51) u91 91),Z250,Z250⟩,⟨Z1174,Z5277,Z1174,Z1174⟩,⟨(R Z2158 u46 46),Z6126,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨Z464,(R Z4690 u50 50),Z464,Z464⟩,⟨(R u60 Z1398 60),(R Z5411 u51 51),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6361 u30 30),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3589,(R Z7198 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4861 u78 78) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5553 u50 50),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2741 117),Z6609,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3827,Z7423,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4196 u91 91),(R Z7719 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5173 u51 51),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R Z5830 u51 51),Z1971,Z1971⟩,⟨(R u121 Z3037 121),Z6888,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4404 u51 51),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R Z1231 u120 120),(R Z5302 u50 50),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨Z3415,Z7069,Z3415,Z3415⟩⟩,⟨⟨Z546,(R (R Z4769 u78 78) u91 91),Z546,Z546⟩,⟨Z1485,(R (R Z5449 u51 51) u91 91),Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),Z6449,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3644,(R Z7251 u30 30),Z3644,Z3644⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4883 u50 50) u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1750,(R Z5579 u51 51),Z1750,Z1750⟩,⟨(R u53 Z2763 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3863,(R Z7445 u30 30),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4254 u91 91),(R (R Z7837 u46 46) u111 111),(R u68 Z162 68)⟩,⟨Z1107,Z5206,Z1107,Z1107⟩,⟨(R (R u103 Z2027 103) u111 111),Z5962,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6935,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4562 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1291,Z5338,Z1291,Z1291⟩,⟨(R u60 Z2254 60),(R Z6253 u30 30),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3471,(R Z7108 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z586 68),(R Z4791 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1551 u78 78),(R Z5481 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6501,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3712,Z7301,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),(R Z5073 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1803 103),Z5691,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6739,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3886,(R Z7479 u46 46),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4322 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,Z5228,Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z6014 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3263 u111 111),(R Z6972 u30 30),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z418 65),Z4620,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,(R Z5385 u51 51),Z1337,Z1337⟩,⟨(R Z2320 u46 46),Z6306,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3533,(R Z7141 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4816 u78 78) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),Z5523,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2721 53),(R Z6546 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3741,(R Z7366 u46 46),Z3741,Z3741⟩⟩,⟨⟨Z911,(R (R Z5097 u51 51) u91 91),Z911,Z911⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5767 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4025 u50 50) u78 78),(R Z7588 u30 30),(R (R Z4025 u50 50) u78 78),(R (R Z4025 u50 50) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4032 u51 51) u78 78),Z7600,(R u1 Z8 1)⟩,⟨Z917,Z5108,Z917,Z917⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R (R Z5774 u50 50) u51 51) u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 Z2937 121),Z6787,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4335 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R Z5248 u106 106),Z1135,Z1135⟩,⟨(R u57 Z2097 57),(R Z6061 u30 30),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6985,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4646,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1343,(R Z5392 u51 51),Z1343,Z1343⟩,⟨(R Z2344 u111 111),Z6318,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3550,(R Z7163 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z653,(R (R Z4821 u51 51) u78 78),Z653,Z653⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5530,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2727 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3756,(R (R Z7392 u46 46) u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4168 u50 50),(R Z7657 u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5158,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,(R Z5806 u50 50),Z1957,Z1957⟩,⟨(R u121 Z2979 121),(R Z6843 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4367 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,Z5284,Z1180,Z1180⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨Z3375,Z7047,Z3375,Z3375⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4705 u51 51),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),(R Z5423 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2413,Z6381,Z2413,Z2413⟩,⟨Z3596,Z7220,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),(R Z4868 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1694 65),(R Z5560 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3833,Z7429,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R (R Z7737 u30 30) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R Z5185 u51 51),Z1070,Z1070⟩,⟨Z1976,(R Z5845 u51 51),Z1976,Z1976⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6896,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4490 u50 50),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z5318 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨Z3424,Z7074,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z557 4),(R Z4776 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R (R Z5466 u91 91) u106 106),Z1499,Z1499⟩,⟨Z2493,(R Z6456 u30 30),Z2493,Z2493⟩,⟨Z3671,Z7266,Z3671,Z3671⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4892 u50 50) u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1764 u106 106),(R (R Z5667 u51 51) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2788 117),(R Z6721 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3875,(R (R Z7450 u30 30) u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4288,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,(R Z5213 u91 91),Z1115,Z1115⟩,⟨(R u56 Z2046 56),Z5985,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u128 Z3197 128),(R Z6942 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4570 u51 51) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1313 u30 30),Z5362,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6270,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3489,Z7120,Z3489,Z3489⟩⟩,⟨⟨Z595,(R (R Z4799 u78 78) u91 91),Z595,Z595⟩,⟨Z1571,(R (R Z5488 u50 50) u91 91),Z1571,Z1571⟩,⟨(R Z2607 u116 116),Z6514,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3722,(R Z7333 u30 30),Z3722,Z3722⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5080,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u68 Z1851 68),Z5707,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),(R Z6754 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z3987 u78 78),(R Z7522 u30 30),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4044 u78 78),(R Z7633 u30 30),(R u1 Z14 1)⟩,⟨(R (R Z941 u20 20) u51 51),Z5114,(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1924,(R (R Z5782 u51 51) u106 106),Z1924,Z1924⟩,⟨(R u121 Z2942 121),Z6809,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,(R Z4341 u91 91),Z225,Z225⟩,⟨Z1152,(R Z5268 u106 106),Z1152,Z1152⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z6996 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z440,Z4672,Z440,Z440⟩,⟨Z1349,(R Z5398 u51 51),Z1349,Z1349⟩,⟨Z2376,Z6330,Z2376,Z2376⟩,⟨Z3568,Z7189,Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4840 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5544 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2732 53),Z6570,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3762,(R Z7407 u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4186,(R Z7688 u30 30),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z5164,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1964,(R Z5817 u50 50),Z1964,Z1964⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6852 u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨(R u56 Z1198 56),Z5290,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩,⟨⟨Z517,(R (R Z4753 u78 78) u91 91),Z517,Z517⟩,⟨(R Z1470 u30 30),(R Z5429 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z6409 u30 30),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3620,(R Z7224 u111 111),Z3620,Z3620⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4874 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1712,(R Z5566 u50 50),Z1712,Z1712⟩,⟨(R u117 Z2752 117),Z6654,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3841,Z7435,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4233 u51 51),(R (R Z7756 u30 30) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1098 u30 30),Z5194,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2010 103),(R (R Z5856 u50 50) u51 51),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6907 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4511,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R Z5326 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R Z6222 u111 111),Z2239,Z2239⟩,⟨Z3430,Z7083,Z3430,Z3430⟩⟩,⟨⟨(R u4 Z564 4),(R Z4782 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1531,(R (R Z5472 u91 91) u106 106),Z1531,Z1531⟩,⟨(R u128 Z2497 128),Z6470,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3690,(R Z7280 u111 111),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R Z4903 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1790 u36 36) u39 39) u51 51),Z5673,(R (R (R Z1790 u36 36) u39 39) u51 51),(R (R (R Z1790 u36 36) u39 39) u51 51)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6731,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨Z3879,Z7462,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4306,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R (R Z5217 u51 51) u91 91),Z1119,Z1119⟩,⟨(R u103 Z2058 103),Z5994,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3209,Z6960,Z3209,Z3209⟩⟩,⟨⟨Z384,(R Z4588 u106 106),Z384,Z384⟩,⟨Z1322,(R (R Z5376 u50 50) u106 106),Z1322,Z1322⟩,⟨(R Z2293 u124 124),(R Z6278 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3498,(R Z7128 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z608,(R (R Z4805 u78 78) u91 91),Z608,Z608⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R (R Z5494 u50 50) u51 51) u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2611,(R Z6522 u111 111),Z2611,Z2611⟩,⟨Z3729,(R Z7349 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z895,(R Z5088 u91 91),Z895,Z895⟩,⟨(R u68 Z1862 68),(R (R Z5756 u51 51) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2922 57),Z6767,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z3996 u78 78),(R (R Z7528 u30 30) u111 111),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u78 78),(R Z7643 u30 30),(R u1 Z18 1)⟩,⟨Z966,Z5137,Z966,Z966⟩,⟨(R Z1945 u46 46),(R Z5791 u51 51),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2946,Z6823,Z2946,Z2946⟩⟩,⟨⟨Z243,(R (R Z4346 u50 50) u91 91),Z243,Z243⟩,⟨Z1161,(R (R Z5272 u51 51) u106 106),Z1161,Z1161⟩,⟨Z2145,Z6110,Z2145,Z2145⟩,⟨Z3341,(R Z7006 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z459,(R Z4686 u50 50),Z459,Z459⟩,⟨Z1364,(R Z5406 u50 50),Z1364,Z1364⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6336 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3583,Z7194,Z3583,Z3583⟩⟩,⟨⟨(R u79 Z734 79),(R Z4848 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u96 Z1649 96),(R Z5550 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2738 117),(R Z6589 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3806,Z7418,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4193 u91 91),(R (R Z7694 u30 30) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5170,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R (R Z5823 u50 50) u51 51),Z1968,Z1968⟩,⟨(R u57 Z3012 57),(R Z6874 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4401 u51 51),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u96 Z1216 96),Z5297,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2213,Z6174,Z2213,Z2213⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4762 u50 50) u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1476,(R Z5446 u91 91),Z1476,Z1476⟩,⟨Z2463,Z6430,Z2463,Z2463⟩,⟨Z3639,Z7243,Z3639,Z3639⟩⟩,⟨⟨Z773,(R (R Z4878 u51 51) u78 78),Z773,Z773⟩,⟨(R (R Z1738 u36 36) u50 50),(R (R Z5572 u50 50) u51 51),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6673 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3860,(R Z7440 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u20 20) u36 36),Z4249,(R Z7787 u46 46),(R (R (R u4 Z158 4) u20 20) u36 36)⟩,⟨(R Z1102 u30 30),Z5201,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5934,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6932,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4558 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1282 u91 91),Z5332,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z6242,Z2243,Z2243⟩,⟨Z3456,(R Z7097 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z580 68),(R Z4787 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1539 96),(R (R Z5476 u51 51) u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2502 u111 111),(R Z6478 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3707,Z7296,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),Z5066,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1797 103),Z5685,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2845 117),Z6736,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3883,(R Z7470 u46 46),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z175,Z4312,Z175,Z175⟩,⟨Z1123,(R Z5225 u106 106),Z1123,Z1123⟩,⟨Z2067,Z6009,Z2067,Z2067⟩,⟨(R Z3234 u64 64),Z6966,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4614,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨(R Z2316 u46 46),Z6298,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,(R (R Z7133 u30 30) u46 46),Z3527,Z3527⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4811 u78 78) u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5502 u51 51) u91 91),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2662 u116 116),(R Z6541 u30 30),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R Z7357 u30 30),Z3737,Z3737⟩⟩,⟨⟨Z903,(R Z5094 u91 91),Z903,Z903⟩,⟨(R u53 Z1879 53),(R (R Z5762 u50 50) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2929 57),Z6773,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4012 u78 78) u106 106),(R Z7575 u111 111),(R (R Z4012 u78 78) u106 106),(R (R Z4012 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R Z7647 u30 30),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z5151 u50 50) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1950 u46 46),(R Z5797 u51 51),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2952 57),Z6831,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z251,(R Z4362 u91 91),Z251,Z251⟩,⟨Z1176,Z5278,Z1176,Z1176⟩,⟨(R Z2159 u46 46),(R Z6129 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3355,Z7041,Z3355,Z3355⟩⟩,⟨⟨(R Z487 u78 78),(R Z4691 u50 50),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u60 Z1404 60),Z5417,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6362 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3591,(R Z7199 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4862 u50 50) u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1653 96),(R Z5554 u51 51),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2742 117),Z6610,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3828,(R Z7424 u30 30),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4198,(R Z7723 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5177,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R Z5831 u51 51),Z1972,Z1972⟩,⟨(R u121 Z3039 121),Z6889,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4414,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1235,(R Z5305 u51 51),Z1235,Z1235⟩,⟨Z2223,(R Z6193 u30 30),Z2223,Z2223⟩,⟨Z3417,Z7070,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z548 4),(R Z4770 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R Z5452 u91 91),Z1495,Z1495⟩,⟨(R (R Z2478 u46 46) u64 64),Z6450,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3645,(R Z7252 u30 30),Z3645,Z3645⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4884 u51 51) u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1760 u106 106),(R Z5580 u51 51),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2784 117),Z6713,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3866,(R Z7446 u30 30),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4258,(R (R Z7843 u46 46) u111 111),(R u68 Z163 68)⟩,⟨Z1108,Z5207,Z1108,Z1108⟩,⟨(R (R u103 Z2028 103) u111 111),Z5966,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6936 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4563 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,Z5339,Z1302,Z1302⟩,⟨(R u60 Z2258 60),(R Z6254 u30 30),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3472,Z7109,Z3472,Z3472⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4793 u50 50) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R (R Z5482 u50 50) u91 91),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3713,(R Z7303 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z859,Z5074,Z859,Z859⟩,⟨Z1805,Z5692,Z1805,Z1805⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6740,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩,⟨(R Z3978 u78 78),(R Z7480 u111 111),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4323 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R Z5229 u50 50),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z6018 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3293 128),Z6976,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4624,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5388,Z1338,Z1338⟩,⟨Z2321,Z6308,Z2321,Z2321⟩,⟨Z3534,Z7147,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z640 79),(R Z4817 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1635 96),Z5524,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u53 Z2722 53),(R Z6549 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3750,Z7377,Z3750,Z3750⟩⟩,⟨⟨Z913,(R Z5100 u91 91),Z913,Z913⟩,⟨(R u117 Z1903 117),(R (R Z5768 u50 50) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z4026 u50 50) u78 78),(R Z7591 u30 30),(R (R Z4026 u50 50) u78 78),(R (R Z4026 u50 50) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34233 ok34233)
