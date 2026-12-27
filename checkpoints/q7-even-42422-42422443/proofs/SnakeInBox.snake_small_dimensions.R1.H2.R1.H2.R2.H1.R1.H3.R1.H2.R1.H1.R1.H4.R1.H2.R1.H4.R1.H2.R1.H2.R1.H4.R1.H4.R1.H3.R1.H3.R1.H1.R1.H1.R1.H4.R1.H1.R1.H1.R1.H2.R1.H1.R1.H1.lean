import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s22368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035953267547095140) (lf 90117) (lf 90117)) (node (lf 11068532859376786292748) (lf 9298122882434240004148) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1761491) (lf 1153025967607234572) (lf 1761491) (lf 1761491)) (lf 14093884496544365527102)) (node (node (lf 1663115) (lf 126450683084828) (lf 1663115) (lf 1663115)) (node (lf 12148170899) (lf 15436021862) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701911) (lf 140750106050582) (lf 69825498701911) (lf 69825498701911)) (lf 3506491)) (node (node (lf 98966248267908) (lf 1144001175227105310) (lf 98966248267908) (lf 98966248267908)) (node (lf 1144019321196232862) (lf 113257751642190) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 109412288176133264657432618) (lf 846777896021721124) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473779)) (node (node (lf 11476983971) (lf 126455514972206) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 103365099675684) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 972891881338503248) (lf 2023651) (lf 2023651)) (lf 927837185984806917))) (node (node (node (lf 1597587) (lf 11677319196) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 12483166266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 140748226936846) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 43433863667727) (lf 6420241643651337650206) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 7896134307331279798330) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457348696) (lf 103365905481776) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293511)) (node (node (lf 5973155865) (lf 95669054717996) (lf 5973155865) (lf 5973155865)) (node (lf 55531042054213) (lf 139646433362004) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501029) (lf 855787295105073200) (lf 8389501029) (lf 8389501029)) (lf 3506557)) (node (node (lf 1368103) (lf 927837188266770478) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 1022431476971077688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564533) (lf 1153042463637340222) (lf 7852564533) (lf 7852564533)) (lf 98964972896308))) (node (node (node (lf 1237127) (lf 16912449564) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 125358150811726) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287348809) (lf 828750302298963988) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 3288473615) (lf 102265185058846) (lf 3288473615) (lf 3288473615)) (node (lf 12819341499) (lf 927853679062138956) (lf 12819341499) (lf 12819341499)) (node (lf 9003074085041039229124) (lf 107764757299268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277151)) (node (node (lf 1532043) (lf 126455380754476) (lf 1532043) (lf 1532043)) (node (lf 98531217821735768159698950) (lf 1144052852273938528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 1153040263674527792) (lf 7584210991) (lf 7584210991)) (lf 8926396444)) (node (node (lf 3825541157) (lf 12080283700) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 17181728956) (lf 1695823) (lf 1695823)) (node (lf 66527500640313) (lf 1153040265822011472) (lf 66527500640313) (lf 66527500640313)) (lf 17046757502))) (node (node (node (lf 1384593) (lf 113255335444508) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 14362214486) (lf 7583703087) (lf 7583703087)) (node (lf 1810635) (lf 8117423157731438084116) (lf 1810635) (lf 1810635)) (lf 3227943)) (node (node (lf 10134659219) (lf 918821191845249054) (lf 10134659219) (lf 10134659219)) (node (lf 4228341807) (lf 1144026463994642508) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 936857584882286662) (lf 66527500755045) (lf 66527500755045)) (lf 3424615)) (node (node (lf 10671546511) (lf 963864885774172204) (lf 10671546511) (lf 10671546511)) (node (lf 5973352521) (lf 140752723279892) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510795824) (lf 7969930289725995352120) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 11543085061)) (node (node (lf 3154485291) (lf 918833287546896436) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 8117243009348296425484) (lf 1712209) (lf 1712209)) (lf 141304224719037) (lf 1135020364855738446)))) (node (node (node (node (lf 286739) (lf 139647037456496) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 98963563479092) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 1153035863212032012) (lf 1728659) (lf 1728659)) (lf 1153061708850118846)) (node (node (lf 42334217674763) (lf 139646433230876) (lf 42334217674763) (lf 42334217674763)) (node (lf 31339638464533) (lf 16912449648) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701855) (lf 936831192174034966) (lf 69825498701855) (lf 69825498701855)) (lf 3408193)) (node (node (lf 118207768879251) (lf 86868935573534) (lf 118207768879251) (lf 118207768879251)) (node (lf 21475344432) (lf 1026938369496236116) (lf 21475344432) (lf 21475344432)) (node (lf 1941675) (lf 140750106165284) (lf 1941675) (lf 1941675)) (lf 3408249)) (node (node (lf 55528894341157) (lf 139649654702126) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 990910677894529112) (lf 1859763) (lf 1859763)) (lf 95666438012974))) (node (node (node (lf 172037) (lf 927840484519739420) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 113263388508236) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 855787292823371790) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 81605370723245044590043142) (lf 774706004842872862) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 66524279119913) (lf 963872580610719802) (lf 66524279119913) (lf 66524279119913)) (node (lf 843875) (lf 990888685782925360) (lf 843875) (lf 843875)) (lf 3457357)) (node (node (lf 10805780629) (lf 783720899605282860) (lf 10805780629) (lf 10805780629)) (node (lf 125907571876035) (lf 1035945570093285462) (lf 125907571876035) (lf 125907571876035)) (node (lf 8389500973) (lf 140750106263600) (lf 8389500973) (lf 8389500973)) (lf 3408255)) (node (node (lf 127005338427555) (lf 95665565368366) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 1044959920468590648) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547829) (lf 1153040265016705092) (lf 16443547829) (lf 16443547829)) (lf 13825515598))) (node (node (node (lf 598033) (lf 102260219002908) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 138552290541646) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526426865737) (lf 87970863104020) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 5436219409) (lf 117658348077086) (lf 5436219409) (lf 5436219409)) (node (lf 12819325099) (lf 927853681478058060) (lf 12819325099) (lf 12819325099)) (node (lf 1892455) (lf 12617777246) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 156136825397260) (lf 139649520484396) (lf 156136825397260) (lf 156136825397260)) (node (lf 127008023109831) (lf 1135033558256975974) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 1153049059767681072) (lf 8523735087) (lf 8523735087)) (lf 10604290078)) (node (node (lf 11342766245) (lf 126455917625396) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 1022435876628267088) (lf 52232104501263) (lf 52232104501263)) (node (lf 13872496542763149099064) (lf 1153049061915164752) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 102263641866298))) (node (node (node (lf 1646761) (lf 1135020364117164060) (lf 1646761) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 15301640288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 68725987057749) (lf 1153042460818767892) (lf 68725987057749) (lf 68725987057749)) (lf 3440941)) (node (node (lf 1237139) (lf 7896134291938117009438) (lf 1237139) (lf 1237139)) (node (lf 8523341871) (lf 113257214541902) (lf 8523341871) (lf 8523341871)) (node (lf 128108541542568) (lf 990906277968969808) (lf 128108541542568) (lf 128108541542568)) (lf 3457387)) (node (node (lf 88521290481808) (lf 1144008871808598060) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399367) (lf 12617777251) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 8117540271112959230008) (lf 958547) (lf 958547)) (lf 918828890909671468)) (node (node (lf 11611234467) (lf 927840485727911988) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192781) (lf 855771899526365196) (lf 62128917192781) (lf 62128917192781)) (lf 139104664395965) (lf 125353251864660)))) (node (node (node (node (lf 1335429) (lf 11543085084) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1144013269855305780) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076821) (lf 1153042460281896972) (lf 51133264076821) (lf 51133264076821)) (lf 17249059068)) (node (node (lf 81000833945388945089052676) (lf 1144039658134208540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 139654889193596) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364353055) (lf 828752502127525924) (lf 69825364353055) (lf 69825364353055)) (lf 3178821)) (node (node (lf 963857191877664902) (lf 1026907584512950302) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13356277955) (lf 1144031961552699476) (lf 13356277955) (lf 13356277955)) (node (lf 1859787) (lf 140750106181670) (lf 1859787) (lf 1859787)) (lf 3506553)) (node (node (lf 125906229436579) (lf 7896125293534955274286) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 124807187660848) (lf 1663115) (lf 1663115)) (node (lf 8389599349) (lf 140752253845596) (lf 8389599349) (lf 8389599349)) (lf 1144009971790233646))) (node (node (node (lf 1220741) (lf 13825064988) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 125358016593996) (lf 26941189316623) (lf 26941189316623)) (node (lf 972895731106496662) (lf 1153030365788028942) (lf 972895731106496662) (lf 972895731106496662)) (lf 3293449)) (node (node (lf 113811198828687) (lf 783713204097630238) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416516248) (lf 963872582355566650) (lf 12416516248) (lf 12416516248)) (node (lf 1892579) (lf 103366442352696) (lf 1892579) (lf 1892579)) (lf 3211601)) (node (node (lf 14563942553) (lf 7896017206044386557996) (lf 14563942553) (lf 14563942553)) (node (lf 1026932878448541828) (lf 1144031961552912470) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 7674737344151785357360) (lf 15906676909) (lf 15906676909)) (lf 3539327)) (node (node (lf 1035923583082487942) (lf 963865985822670894) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793800333) (lf 107764756799556) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 936857580453101638) (lf 8121147479) (lf 8121147479)) (lf 15301910628))) (node (node (node (lf 1253511) (lf 1144016568389681180) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 15301640276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103972048137830297584074776) (lf 846777894947979284) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293463)) (node (node (lf 14026940559) (lf 10604118046) (lf 14026940559) (lf 14026940559)) (node (lf 139100906021037) (lf 1026932871938080844) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777095) (lf 972881983854805054) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 52228882882575) (lf 918828888426643500) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486466157489772093574) (lf 103363489062924) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911023) (lf 972880885953790008) (lf 16040911023) (lf 16040911023)) (lf 963857190736281630)) (node (node (lf 11879653541) (lf 139650057355316) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 140751448006736) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072701) (lf 140751984640088) (lf 2072701) (lf 2072701)) (lf 102263507845178))) (node (node (node (lf 9597722763) (lf 125351037141020) (lf 9597722763) (lf 9597722763)) (node (lf 97318457409704) (lf 16912449632) (lf 97318457409704) (lf 97318457409704)) (node (lf 68725987057693) (lf 855771900197453846) (lf 68725987057693) (lf 68725987057693)) (lf 3309873)) (node (node (lf 46732801187861) (lf 927828392710619166) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911243935) (lf 963883578008715342) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108407095464) (lf 990910676015480920) (lf 128108407095464) (lf 128108407095464)) (lf 3441009)) (node (node (lf 88521290481808) (lf 810743596881182766) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 118757994029144) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 990893079400251448) (lf 974899) (lf 974899)) (lf 1026915281966759980)) (node (node (lf 12550791339) (lf 1026919677798547508) (lf 12550791339) (lf 12550791339)) (node (lf 114912858317001) (lf 6789140486433576091660) (lf 114912858317001) (lf 114912858317001)) (lf 1153060609204125884) (lf 138547525812308)))) (node (node (node (node (lf 1204363) (lf 94564442800156) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 117660227125306) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 103364831592462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105598)) (node (node (lf 918813498284261508) (lf 8053981212) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 918836586618650682) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690051153) (lf 103365234393126) (lf 53332690051153) (lf 53332690051153)) (lf 3342661)) (node (node (lf 3825410071) (lf 9371981904228622581790) (lf 3825410071) (lf 3825410071)) (node (lf 14161600707) (lf 1035953265466703956) (lf 14161600707) (lf 14161600707)) (node (lf 7584194661) (lf 846777896827027504) (lf 7584194661) (lf 7584194661)) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 927837186387722286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 140752723509296) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566565) (lf 1153035866567475262) (lf 8389566565) (lf 8389566565)) (lf 918833288956182580))) (node (node (node (lf 188423) (lf 15301640220) (lf 188423) (lf 188423)) (node (lf 97318524510375) (lf 139651667968076) (lf 97318524510375) (lf 97318524510375)) (node (lf 1108003719927611542) (lf 1153040261392826382) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244301)) (node (node (lf 7600842271574581174406) (lf 7600869293167915466782) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1414197357364863026) (lf 1026922976333529146) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 107598678076773038304280644) (lf 101165807943736) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 12550660235) (lf 11543412780) (lf 12550660235) (lf 12550660235)) (node (lf 98530627489893313900199942) (lf 1035953265466703968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 936845485825196080) (lf 1957999) (lf 1957999)) (lf 1105948)) (node (node (lf 3288670247) (lf 95665028595758) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 120958896332892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783975) (lf 990900775981645894) (lf 17114783975) (lf 17114783975)) (lf 1089656))) (node (node (node (lf 1253509) (lf 112157702848540) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 17046683732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311374549144) (lf 8560117993903508357140) (lf 119311374549144) (lf 119311374549144)) (lf 3195173)) (node (node (lf 11879587985) (lf 837756397747126302) (lf 11879587985) (lf 11879587985)) (node (lf 138551150198956) (lf 963882478497087564) (lf 138551150198956) (lf 138551150198956)) (node (lf 8781695141208057757862) (lf 936856485370658884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457381)) (node (node (lf 10805829775) (lf 927836088755142700) (lf 10805829775) (lf 10805829775)) (node (lf 5973286983) (lf 103364025933844) (lf 5973286983) (lf 5973286983)) (node (lf 1144045712428351662) (lf 1153025970560024632) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1144001175831429150)) (node (node (lf 15637815465) (lf 7600977391653600460852) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 140752723837016) (lf 936862535504150670) (lf 936862535504150670)) (lf 1711436586065690716) (lf 963883579015348302))) (node (node (node (lf 1171595) (lf 139646433132572) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 15301804132) (lf 1466419) (lf 1466419)) (node (lf 68725718491165) (lf 7674638250666331865110) (lf 68725718491165) (lf 68725718491165)) (lf 3359035)) (node (node (lf 810731505810817156) (lf 86867861733406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015844126878) (lf 113257751511118) (lf 105015844126878) (lf 105015844126878)) (node (lf 909411) (lf 140752253616220) (lf 909411) (lf 909411)) (lf 3539313)) (node (node (lf 2886000675) (lf 11677630510) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 127558583844968) (lf 15638143177) (lf 15638143177)) (node (lf 2023669) (lf 972881985733853246) (lf 2023669) (lf 2023669)) (lf 1144008872278605868)) (node (node (lf 1417261) (lf 1144013269855010868) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 1153022669072302092) (lf 114912791199888) (lf 114912791199888)) (lf 69826438225983) (lf 117655797940229))))) (node (node (node (node (node (lf 155659) (lf 125353252028516) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 9371909858729212428340) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 8117450174931155845132) (lf 14430134467) (lf 14430134467)) (lf 141304358953151)) (node (node (lf 1155085) (lf 7516979228) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001951) (lf 1153025968278323222) (lf 53332690001951) (lf 53332690001951)) (lf 3522875)) (node (node (lf 10256524826167014998022) (lf 963857188119035934) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228325425) (lf 1135020364117442638) (lf 4228325425) (lf 4228325425)) (node (lf 1958125) (lf 7231952429390097743908) (lf 1958125) (lf 1958125)) (lf 3539315)) (node (node (lf 12013887651) (lf 11677859886) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 124807187562532) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 114361826525264) (lf 2023635) (lf 2023635)) (lf 927837185984806919))) (node (node (node (lf 1597603) (lf 95663954444316) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 12483231802) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 1153012773601722382) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 81604190059559036492267526) (lf 94568603549726) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424645268) (lf 927843784262795322) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457348688) (lf 855780696961564720) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342663)) (node (node (lf 10268893333) (lf 7527055302971760164908) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 139646433427540) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 972880885416919088) (lf 7315693645) (lf 7315693645)) (lf 3539325)) (node (node (lf 10846892702916925472774) (lf 9298086850338686091310) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082829) (lf 972878681226281016) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852433461) (lf 140750239809598) (lf 7852433461) (lf 7852433461)) (lf 98964972961844))) (node (node (node (lf 1368199) (lf 17046683676) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 126457662455886) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769431) (lf 103364831641620) (lf 66526963769431) (lf 66526963769431)) (lf 3178773)) (node (node (lf 5435957263) (lf 112160789856286) (lf 5435957263) (lf 5435957263)) (node (lf 12685107379) (lf 7896134317226884448332) (lf 12685107379) (lf 12685107379)) (node (lf 9003074085041039229092) (lf 114361827065936) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3318163)) (node (node (lf 102265185779850) (lf 11543642156) (lf 102265185779850) (lf 102265185779850)) (node (lf 118211393151171) (lf 9371981942711529554020) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735143) (lf 990888681353740336) (lf 8523735143) (lf 8523735143)) (lf 8926461980)) (node (node (lf 3825606697) (lf 117659824472116) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 1044959920871243838) (lf 52232238784583) (lf 52232238784583)) (node (lf 13872496543863466164312) (lf 990906273539784784) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 918836587491065914))) (node (node (node (lf 1646737) (lf 113256140750876) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 14362280022) (lf 7583703085) (lf 7583703085)) (node (lf 14765670602) (lf 8117504222524730900500) (lf 14765670602) (lf 14765670602)) (lf 3260711)) (node (node (lf 1220755) (lf 918821192918990878) (lf 1220755) (lf 1220755)) (node (lf 4228341791) (lf 1135019264605814860) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642343) (lf 108862389338182) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)) (node (node (lf 12819095703) (lf 963864886311043116) (lf 12819095703) (lf 12819095703)) (node (lf 7047094345) (lf 103364160151574) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488242360368) (lf 8117504242315940200504) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 11543814188)) (node (node (lf 3959791659) (lf 918833288083767348) (lf 3959791659) (lf 3959791659)) (node (lf 53331750412365) (lf 792721504743063564) (lf 53331750412365) (lf 53331750412365)) (lf 141304224653533) (lf 1144027564110495822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 1135006070466150452) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369477) (lf 8117540246923703418892) (lf 48933972369477) (lf 48933972369477)) (lf 140754603131070)) (node (node (lf 42334217707533) (lf 1035953265466703900) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716797751741530132) (lf 17046683760) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364418639) (lf 1153035863883120662) (lf 69825364418639) (lf 69825364418639)) (lf 3473729)) (node (node (lf 118208171548823) (lf 1144001175227203614) (lf 118208171548823) (lf 118208171548823)) (node (lf 21475295280) (lf 1035945568885194836) (lf 21475295280) (lf 21475295280)) (node (lf 1958115) (lf 1153040262869221412) (lf 1958115) (lf 1958115)) (lf 3424633)) (node (node (lf 88253503491431971867082756) (lf 837765193840148526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695947) (lf 140752723410980) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 118759873036376) (lf 1728691) (lf 1728691)) (lf 95666572230702))) (node (node (node (lf 303109) (lf 98962489376796) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 13690896460) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441649815) (lf 140750105985038) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 96216999387275) (lf 9371720695450234617886) (lf 96216999387275) (lf 96216999387275)) (node (lf 11511308765289616048152) (lf 102262635135034) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811075) (lf 96767761432624) (lf 811075) (lf 811075)) (lf 3490125)) (node (node (lf 12416393365) (lf 8486285994806401679404) (lf 12416393365) (lf 12416393365)) (node (lf 918844288368394372) (lf 9298194958719975735382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315497005) (lf 7969849220534656024624) (lf 7315497005) (lf 7315497005)) (lf 3441023)) (node (node (lf 783718705347707014) (lf 1144009971320127534) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960662733) (lf 140752723574840) (lf 130306960662733) (lf 130306960662733)) (node (lf 2023543) (lf 1153042464039993412) (lf 2023543) (lf 2023543)) (lf 13825531982))) (node (node (node (lf 598057) (lf 102261024309276) (lf 598057) (lf 598057)) (node (lf 105015105872015) (lf 139651802185806) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526426865689) (lf 140748226986004) (lf 66526426865689) (lf 66526426865689)) (lf 3211543)) (node (node (lf 9731956877) (lf 10603986974) (lf 9731956877) (lf 9731956877)) (node (lf 855787295844221098) (lf 9371873843126332932172) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731273252903) (lf 127555966599272) (lf 57731273252903) (lf 57731273252903)) (lf 3440993)) (node (node (lf 1279072873654419468) (lf 7896044227642150830124) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7896134315035445444742) (lf 1144040757645934694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 855787295641944120) (lf 7449731119) (lf 7449731119)) (lf 837756401169678366)) (node (node (lf 11879653543) (lf 12080513076) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 1044959922079203408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1024123) (lf 990910671586295896) (lf 1024123) (lf 1024123)) (lf 1026922978548154426))) (node (node (node (lf 7379454317793767374980) (lf 1144027563506122780) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524526761) (lf 15435874400) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555767837) (lf 140747421237268) (lf 53332555767837) (lf 53332555767837)) (lf 3457325)) (node (node (lf 1466515) (lf 927828391100006430) (lf 1466515) (lf 1466515)) (node (lf 8523341855) (lf 113257751412814) (lf 8523341855) (lf 8523341855)) (node (lf 1049465172316979368) (lf 114359947477072) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3285391)) (node (node (lf 88521290481808) (lf 1144008871808729132) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270279) (lf 15235252384) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 972878680890736696) (lf 958515) (lf 958515)) (lf 94566926155820)) (node (node (lf 12550774955) (lf 927840486801653812) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192777) (lf 936836692819181580) (lf 62128917192777) (lf 62128917192777)) (lf 139104127525053) (lf 8926396500)))) (node (node (node (node (lf 1597573) (lf 918828887084204060) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 112162668904506) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 675618015739559950) (lf 48933972254741) (lf 48933972254741)) (lf 17249059068)) (node (node (lf 81000834017446539126980612) (lf 126451354222620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 7600977394952135344186) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913153249393488019486) (lf 936838893184614436) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195205)) (node (node (lf 963857191810515078) (lf 9371972897029367824414) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624713411) (lf 125351037239380) (lf 13624713411) (lf 13624713411)) (node (lf 1859755) (lf 1153025969352065062) (lf 1859755) (lf 1859755)) (lf 3187075)) (node (node (lf 99517413531813) (lf 918829987938271278) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 1022421580829409328) (lf 1679437) (lf 1679437)) (node (lf 8121131109) (lf 17181409374) (lf 8121131109) (lf 8121131109)) (lf 1144009971924451374))) (node (node (node (lf 1351813) (lf 688156) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 126457528238156) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108004270019068054) (lf 8117504219226196017166) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326217)) (node (node (lf 6420178585566483398790) (lf 783713204634501150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716906541208) (lf 963872582892437562) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 882806692772347960) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 14564139161) (lf 102266124582956) (lf 14564139161) (lf 14564139161)) (node (lf 1026932878649892996) (lf 1135024762164019286) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980484301) (lf 1153030368069730352) (lf 16980484301) (lf 16980484301)) (lf 94566925828124)) (node (node (lf 1035923583015338118) (lf 9298122879135705120814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629901) (lf 108864268427334) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523800679) (lf 1153035867104346182) (lf 8523800679) (lf 8523800679)) (lf 15435874309))) (node (node (node (lf 1384583) (lf 927853678659469340) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 917588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564376776) (lf 7231952420594004721684) (lf 14564376776) (lf 14564376776)) (lf 3326231)) (node (node (lf 10805715085) (lf 10604183582) (lf 10805715085) (lf 10805715085)) (node (lf 139100905971885) (lf 112158239785036) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777063) (lf 990896382364319806) (lf 131407277777063) (lf 131407277777063)) (lf 3375461)) (node (node (lf 52231030431767) (lf 918828889500385324) (lf 52231030431767) (lf 52231030431767)) (node (lf 1646665) (lf 103363623280654) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 990895284463304760) (lf 17114718415) (lf 17114718415)) (lf 86870479208478)) (node (node (lf 12416524453) (lf 7896044232040197341236) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 1022438076188426328) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020088513050675347548) (lf 1153049062452035672) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1135009369605242938))) (node (node (node (lf 1155211) (lf 126450682986524) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 17046683744) (lf 97318457409680) (lf 97318457409680)) (node (lf 68725718556749) (lf 936836693490270230) (lf 68725718556749) (lf 68725718556749)) (lf 3375413)) (node (node (lf 83418980732527781374738436) (lf 9298086841542593069086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200551866543) (lf 9298122896727891165262) (lf 140200551866543) (lf 140200551866543)) (node (lf 909421) (lf 118757993988184) (lf 909421) (lf 909421)) (lf 3457393)) (node (node (lf 10805772432) (lf 102266258800686) (lf 10805772432) (lf 10805772432)) (node (lf 15638012101) (lf 124809066578008) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 1153042463234687032) (lf 811059) (lf 811059)) (lf 94566926385196)) (node (node (lf 11745452171) (lf 98963563380788) (lf 11745452171) (lf 11745452171)) (node (lf 114912858316945) (lf 7969786150348663422988) (lf 114912858316945) (lf 114912858316945)) (lf 1153060608667254972) (lf 139647037456468)))) (node (node (node (node (lf 1335435) (lf 94565516541980) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 12483035194) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 855771899660582926) (lf 1761367) (lf 1761367)) (lf 2105596)) (node (node (lf 7527046280383705464964) (lf 138546787516444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 9298077849736501100602) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690018385) (lf 1044926383753330726) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 5972893719) (lf 1134993975838375966) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 125352379449428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389533805) (lf 7969822198936891752496) (lf 8389533805) (lf 8389533805)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 7896134300734210031662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140365) (lf 103366441852984) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389566549) (lf 8117540274411494113342) (lf 8389566549) (lf 8389566549)) (lf 98964972666932))) (node (node (node (lf 319495) (lf 15435874332) (lf 319495) (lf 319495)) (node (lf 105015240155307) (lf 13825114190) (lf 105015240155307) (lf 105015240155307)) (node (lf 1777753) (lf 990869989656068110) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 7600842271574514024582) (lf 7896017198347805163550) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1414197357364863018) (lf 102262098362426) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 107598678076773038304280612) (lf 1044936279357980728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 1302667) (lf 117659287601196) (lf 1302667) (lf 1302667)) (node (lf 98531217785703672605851654) (lf 125351842578528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 1153035865627951152) (lf 7584211047) (lf 7584211047)) (lf 102263507337244)) (node (node (lf 3825541159) (lf 1144009971320356910) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 12617277534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783959) (lf 140750776680518) (lf 17114783959) (lf 17114783959)) (lf 16912523388))) (node (node (node (lf 1384581) (lf 112158239719452) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 14362083414) (lf 1450033) (lf 1450033)) (node (lf 119311374549144) (lf 1153022669609173012) (lf 119311374549144) (lf 119311374549144)) (lf 3227941)) (node (node (lf 14027071633) (lf 837756398552432670) (lf 14027071633) (lf 14027071633)) (node (lf 1135011022429913260) (lf 1026932871938179148) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870067985174806694) (lf 990899680899203140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533)) (node (node (lf 12819112095) (lf 963864884029325356) (lf 12819112095) (lf 12819112095)) (node (lf 5436416069) (lf 1022421578950361108) (lf 5436416069) (lf 5436416069)) (node (lf 62129454063665) (lf 7969876246530466807864) (lf 62129454063665) (lf 62129454063665)) (lf 783720902088310828)) (node (node (lf 15637881001) (lf 918833285667848244) (lf 15637881001) (lf 15637881001)) (node (lf 1071971074416656526) (lf 1044959922884509788) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 14020088513050675347548) (lf 113258758144078))) (node (node (node (lf 11476787339) (lf 117654187327516) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (node (lf 16980353229) (lf 1153018271696814102) (lf 16980353229) (lf 16980353229)) (lf 3391803)) (node (node (lf 83572884127876) (lf 1035914782559600670) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650796044462) (lf 1144027563506270286) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 17181179998) (lf 909355) (lf 909355)) (lf 3359091)) (node (node (lf 11208532131) (lf 117659421818926) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 17181728928) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 140750240579646) (lf 2007267) (lf 2007267)) (lf 11678031918)) (node (node (lf 26941055131661) (lf 8486466143189543338036) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791167120) (lf 972880883000999948) (lf 114912791167120) (lf 114912791167120)) (lf 14093884496544902529118) (lf 1135024762902249558))))) (node (node (node (node (node (lf 286731) (lf 126452763590758) (lf 286731) (lf 286731)) (node (lf 103915728511147) (lf 1026919677798645812) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134419) (lf 1153029266142167052) (lf 14430134419) (lf 14430134419)) (lf 141304358887615)) (node (node (lf 15944059559947) (lf 8053850140) (lf 15944059559947) (lf 15944059559947)) (node (lf 837768498751226002) (lf 139653412798566) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701903) (lf 891795195900248086) (lf 69825498701903) (lf 69825498701903)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 8486466131094915432478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926021652528) (lf 1144027563506466894) (lf 175926021652528) (lf 175926021652528)) (node (lf 1941731) (lf 8117396144929766834212) (lf 1941731) (lf 1941731)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 11677925422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679563) (lf 1022421580024102948) (lf 1679563) (lf 1679563)) (node (lf 2023603) (lf 1044949475376562256) (lf 2023603) (lf 2023603)) (lf 95666437783598))) (node (node (node (lf 7158066364012550996100) (lf 12080021532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 138550948364346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 1153018271159943182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567)) (node (node (lf 81605370651179753903570950) (lf 6862963501421172195358) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1515577) (lf 927843785336537146) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 936845490254381104) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195211)) (node (node (lf 10805780631) (lf 7600842279266732589100) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 1144052852273938516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693613) (lf 103365904941104) (lf 7315693613) (lf 7315693613)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 963865983540953134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1022435875017654328) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549861) (lf 1153049060707205182) (lf 16980549861) (lf 16980549861)) (lf 1144013270325116980))) (node (node (node (lf 1630343) (lf 918836583665713180) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 13825343566) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287332425) (lf 855771900063236116) (lf 53332287332425) (lf 53332287332425)) (lf 3195157)) (node (node (lf 3288473613) (lf 113260301500446) (lf 3288473613) (lf 3288473613)) (node (lf 12685107371) (lf 927853679867445324) (lf 12685107371) (lf 12685107371)) (node (lf 8707908163813707907236) (lf 118759873577048) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3342687)) (node (node (lf 51129237020685) (lf 11543707692) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173379) (lf 1144039658134306916) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 1153042462697816112) (lf 7449927759) (lf 7449927759)) (lf 139646903238684)) (node (node (lf 7046832169) (lf 12080382004) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1022435875822960708) (lf 44535523106831) (lf 44535523106831)) (node (lf 13872496543863466164280) (lf 1153042464845299792) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 102263507550266))) (node (node (node (lf 1384601) (lf 113257214492700) (lf 1384601) (lf 1384601)) (node (lf 7583703081) (lf 138552827412566) (lf 7583703081) (lf 7583703081)) (node (lf 1810525) (lf 1153035863748902932) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 12013707411) (lf 9371864810638310735902) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 1144026463994839116) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642341) (lf 140750777221190) (lf 66528037642341) (lf 66528037642341)) (lf 3359083)) (node (node (lf 12819095695) (lf 94565516967980) (lf 12819095695) (lf 12819095695)) (node (lf 7047159881) (lf 124805576917028) (lf 7047159881) (lf 7047159881)) (node (lf 13577312604388730732592) (lf 936849883871707192) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 11543085063)) (node (node (lf 3959808043) (lf 9371864822732938641460) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 828750301762093068) (lf 62127843434573) (lf 62127843434573)) (lf 141304224653501) (lf 117656804573268)))) (node (node (node (node (lf 1138821) (lf 1144052852877934716) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 9371972909123995729972) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 1153040261258608652) (lf 48933972369429) (lf 48933972369429)) (lf 140754603065534)) (node (node (lf 42334217805837) (lf 125351842578460) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447603) (lf 16912449656) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232641437727) (lf 1153040261929697302) (lf 52232641437727) (lf 52232641437727)) (lf 3522881)) (node (node (lf 711652314142883974) (lf 8486529181489698734110) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1597507) (lf 117655261069396) (lf 1597507) (lf 1597507)) (node (lf 1958091) (lf 1153018272770555942) (lf 1958091) (lf 1958091)) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 9371783754641110941742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 103365233893414) (lf 13893197963) (lf 13893197963)) (node (lf 1108019663920054450) (lf 1044953873423073368) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 95666438078510))) (node (node (node (lf 565253) (lf 12482723868) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 117661435084876) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 1153025967741452302) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 113810124972175) (lf 95668115193886) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416614568) (lf 1144016568389894202) (lf 12416614568) (lf 12416614568)) (node (lf 811043) (lf 1044931881311469616) (lf 811043) (lf 811043)) (lf 3440975)) (node (node (lf 14563877013) (lf 783720901215895596) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 117655798153302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484325) (lf 1153025970023153712) (lf 16980484325) (lf 16980484325)) (lf 3473791)) (node (node (lf 8486285992611741450374) (lf 963865984212058158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 104466221916222) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523817079) (lf 140750642462788) (lf 8523817079) (lf 8523817079)) (lf 1089620))) (node (node (node (lf 79791760605869320014184452) (lf 102262098051100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458745999) (lf 14362001492) (lf 131404458745999) (lf 131404458745999)) (node (lf 103971162662587912732344344) (lf 6789140490831622602772) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227927)) (node (node (lf 10805715087) (lf 125354929586206) (lf 10805715087) (lf 10805715087)) (node (lf 103916399665325) (lf 963882476215369804) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 17181409440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473761)) (node (node (lf 1302559) (lf 837764095133827116) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1144040757646000230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 882808893406216248) (lf 17114718439) (lf 17114718439)) (lf 927828393717252126)) (node (node (lf 12416524455) (lf 12080578612) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 140751447810128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1040507) (lf 1153042465382170712) (lf 1040507) (lf 1040507)) (lf 102263507779642))) (node (node (node (lf 1138699) (lf 117653516222492) (lf 1138699) (lf 1138699)) (node (lf 97318524526737) (lf 917600) (lf 97318524526737) (lf 97318524526737)) (node (lf 68725987057741) (lf 792721505414152214) (lf 68725987057741) (lf 68725987057741)) (lf 3522861)) (node (node (lf 1728659) (lf 8486430102297896402974) (lf 1728659) (lf 1728659)) (node (lf 69823216705583) (lf 963883576398102606) (lf 69823216705583) (lf 69823216705583)) (node (lf 1049465172316979368) (lf 1044949473497514064) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375473)) (node (node (lf 10805821592) (lf 98967723868206) (lf 10805821592) (lf 10805821592)) (node (lf 15638012103) (lf 124807724400708) (lf 15638012103) (lf 15638012103)) (node (lf 974947) (lf 8560262128882793775160) (lf 974947) (lf 974947)) (lf 94566926254124)) (node (node (lf 11611234443) (lf 963869282075836468) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192721) (lf 87970326233100) (lf 62128917192721) (lf 62128917192721)) (lf 1153060609204256988) (lf 9060614228)))) (node (node (node (node (lf 1138823) (lf 94563637493788) (lf 1138823) (lf 1138823)) (node (lf 130304812916909) (lf 113262180548666) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132995510293) (lf 747685508603494414) (lf 51132995510293) (lf 51132995510293)) (lf 17249059068)) (node (node (lf 112711552835723) (lf 126451891093532) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 918836585008037946) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913288357932668993566) (lf 140748495519780) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3227973)) (node (node (lf 1253401) (lf 1035914783230836766) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 7516979284) (lf 14161584323) (lf 14161584323)) (node (lf 1663147) (lf 1153035864956862502) (lf 1663147) (lf 1663147)) (lf 3219847)) (node (node (lf 125905692598437) (lf 918829989012013102) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388921869) (lf 936845486160740400) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121131093) (lf 140753059151976) (lf 8121131093) (lf 8121131093)) (lf 12080685108))) (node (node (node (lf 1613957) (lf 14362001436) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 13691125836) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076770979996205891734) (lf 1153035863346249742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765)) (node (node (lf 7600770206283894702214) (lf 98966650126366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 9298122885732774887482) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 972878685319921720) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 12550660243) (lf 112161729380396) (lf 12550660243) (lf 12550660243)) (node (lf 1630279) (lf 1144031961552978006) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 7969930285327948841008) (lf 16980484269) (lf 16980484269)) (lf 95666437472284)) (node (node (lf 1384489) (lf 9371909855430677545006) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 114361826566224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800663) (lf 972886377472131142) (lf 8523800663) (lf 8523800663)) (lf 1089648))) (node (node (node (lf 1646727) (lf 112155823800348) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 983124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311374549144) (lf 7969822183543728963604) (lf 119311374549144) (lf 119311374549144)) (lf 3473693)) (node (node (lf 11879456909) (lf 138549069316126) (lf 11879456909) (lf 11879456909)) (node (lf 103916332548268) (lf 1144026463994544204) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870068535266394310) (lf 104464342827070) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845)) (node (node (lf 52231030431759) (lf 7896134299634698403884) (lf 52231030431759) (lf 52231030431759)) (node (lf 4899528773) (lf 124805308383252) (lf 4899528773) (lf 4899528773)) (node (lf 17114718383) (lf 103366441812024) (lf 17114718383) (lf 17114718383)) (lf 1134993976576671774)) (node (node (lf 15637749925) (lf 837768493180338228) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 1044959922616074328) (lf 131405666967695) (lf 131405666967695)) (node (lf 1711436586065756268) (lf 140753058463838) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1144016568994218042))) (node (node (node (lf 11476770955) (lf 7516880924) (lf 11476770955) (lf 11476770955)) (node (lf 97318457376912) (lf 126459138850916) (lf 97318457376912) (lf 97318457376912)) (node (lf 51132995575837) (lf 87970997321750) (lf 51132995575837) (lf 51132995575837)) (lf 3424565)) (node (node (lf 83418980840614172431630340) (lf 9371873817837565493278) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551866527) (lf 9371909873022863589454) (lf 140200551866527) (lf 140200551866527)) (node (lf 893027) (lf 140751985180760) (lf 893027) (lf 893027)) (lf 3482023)) (node (node (lf 2617548835) (lf 112161863598126) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 124809335013468) (lf 14564335817) (lf 14564335817)) (node (lf 679987) (lf 140749837156408) (lf 679987) (lf 679987)) (lf 94566926450732)) (node (node (lf 12550758563) (lf 98964100251700) (lf 12550758563) (lf 12550758563)) (node (lf 114912791199944) (lf 1153018271025725452) (lf 114912791199944) (lf 114912791199944)) (lf 1139544861982818492) (lf 117656804655190)))) (node (node (node (node (lf 1597579) (lf 94566053412892) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 125356808634426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 936836692953399310) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 139646433427484) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 9371864826031473524794) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555800657) (lf 140748629737510) (lf 53332555800657) (lf 53332555800657)) (lf 3211591)) (node (node (lf 3825410069) (lf 1144001175227400222) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 126451891093588) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 8560118009296671146032) (lf 7584194637) (lf 7584194637)) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 927837187193028654) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132458639373) (lf 1022421581366280248) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566517) (lf 8560262132181328658494) (lf 8389566517) (lf 8389566517)) (lf 963869285364187188))) (node (node (node (lf 581639) (lf 917532) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 117661569302606) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332287348821) (lf 140747018584078) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 1187857) (lf 810734801861902366) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 1144016568389992506) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 134705812644037) (lf 140749837697080) (lf 134705812644037) (lf 134705812644037)) (lf 3178841)) (node (node (lf 1532063) (lf 11543511084) (lf 1532063) (lf 1532063)) (node (lf 98531217821732469624815622) (lf 126451354222688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 8117540266714912718896) (lf 8523751535) (lf 8523751535)) (lf 8926167068)) (node (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 127555966140515) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781975) (lf 8117540284307098763344) (lf 16577781975) (lf 16577781975)) (lf 17046741118))) (node (node (node (lf 1646725) (lf 1135019264605519900) (lf 1646725) (lf 1646725)) (node (lf 3288719405) (lf 125358687682646) (lf 3288719405) (lf 3288719405)) (node (lf 14564262040) (lf 936852086518841364) (lf 14564262040) (lf 14564262040)) (lf 3309861)) (node (node (lf 14027202705) (lf 837756400163045406) (lf 14027202705) (lf 14027202705)) (node (lf 138551150149804) (lf 112157703012428) (lf 138551150149804) (lf 138551150149804)) (node (lf 1908841) (lf 1044942876427747396) (lf 1908841) (lf 1908841)) (lf 3359079)) (node (node (lf 105014166282391) (lf 94566053740588) (lf 105014166282391) (lf 105014166282391)) (node (lf 5973286981) (lf 1022435872601735188) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992464) (lf 8117450199120411656248) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 783720902222528556)) (node (node (lf 8560118009301034123428) (lf 7896125296833490157620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416623758) (lf 140753059471464) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436585663037532) (lf 1035941173053407310))) (node (node (node (lf 13624270987) (lf 117655797940252) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 139653278580836) (lf 12550840499) (lf 12550840499)) (node (lf 16913244364) (lf 1153022669743390742) (lf 16913244364) (lf 16913244364)) (lf 3440955)) (node (node (lf 810731505810817156) (lf 86868935475230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139650796044446) (lf 9298194954321929224270) (lf 139650796044446) (lf 139650796044446)) (node (lf 811051) (lf 140753058922600) (lf 811051) (lf 811051)) (lf 3391859)) (node (node (lf 11476967587) (lf 11677728814) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 1022413883442593828) (lf 5302231115) (lf 5302231115)) (node (lf 2007251) (lf 140750643232836) (lf 2007251) (lf 2007251)) (lf 11678048302)) (node (node (lf 26941055082509) (lf 963869283820683316) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912656949392) (lf 140750105968652) (lf 114912656949392) (lf 114912656949392)) (lf 14093884496544902529086) (lf 1144031962157006934))))) (node (node (node (node (node (lf 548875) (lf 138547525812336) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1035926877187604532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 7969930265536739541004) (lf 1728707) (lf 1728707)) (lf 140754603131118)) (node (node (lf 42333143932939) (lf 138546787385372) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 983152) (lf 1482805) (lf 1482805)) (node (lf 53332689936415) (lf 1153030366324899862) (lf 53332689936415) (lf 53332689936415)) (lf 3375425)) (node (node (lf 10256777027746147745798) (lf 963857189729648670) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 21475344440) (lf 9372081009808703979598) (lf 21475344440) (lf 21475344440)) (node (lf 1941707) (lf 1153022670682914852) (lf 1941707) (lf 1941707)) (lf 3375481)) (node (node (lf 1351717) (lf 138550143057966) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 1022435873675477028) (lf 13758980235) (lf 13758980235)) (node (lf 1859795) (lf 140751448539216) (lf 1859795) (lf 1859795)) (lf 963865986829303854))) (node (node (node (lf 106501) (lf 918833285130780700) (lf 106501) (lf 106501)) (node (lf 8707709976289488437388) (lf 139650460008506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748167) (lf 1153022669206519822) (lf 119311441748167) (lf 119311441748167)) (lf 3383707)) (node (node (lf 81605370723237347941498886) (lf 7895981169550786134046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639541) (lf 9298086856935755857978) (lf 8120639541) (lf 8120639541)) (node (lf 827491) (lf 972874287273410608) (lf 827491) (lf 827491)) (lf 3391821)) (node (node (lf 14563877015) (lf 7895990184446622285868) (lf 14563877015) (lf 14563877015)) (node (lf 97926681115941660810297348) (lf 1135024762163822678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501005) (lf 1044938479454978096) (lf 8389501005) (lf 8389501005)) (lf 3383707)) (node (node (lf 10847144904496058220550) (lf 1026916379263664174) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301381) (lf 1022438074040942648) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980549813) (lf 1153035866970128452) (lf 16980549813) (lf 16980549813)) (lf 12483338298))) (node (node (node (lf 335889) (lf 927843783054671900) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 13825409102) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769429) (lf 990879888884596756) (lf 66526963769429) (lf 66526963769429)) (lf 3326229)) (node (node (lf 5435957261) (lf 10603888670) (lf 5435957261) (lf 5435957261)) (node (lf 12819325107) (lf 8412643151291691417676) (lf 12819325107) (lf 12819325107)) (node (lf 9003074083391570215076) (lf 120958896832604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375457)) (node (node (lf 156136825397268) (lf 138550008840236) (lf 156136825397268) (lf 156136825397268)) (node (lf 127008023044291) (lf 1144039658134372452) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 140749300285488) (lf 8523735119) (lf 8523735119)) (lf 783713205641134110)) (node (node (lf 7046897705) (lf 125356405981236) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 140752723673156) (lf 52232238784527) (lf 52232238784527)) (node (lf 13872496543863466033208) (lf 140751447769168) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 963872583899070522))) (node (node (node (lf 1646745) (lf 113257751363612) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 139652339056726) (lf 7583703057) (lf 7583703057)) (node (lf 53332555767885) (lf 1153040261795479572) (lf 53332555767885) (lf 53332555767885)) (lf 3375405)) (node (node (lf 14161191059) (lf 927828390294700062) (lf 14161191059) (lf 14161191059)) (node (lf 4228243487) (lf 963883575726997582) (lf 4228243487) (lf 4228243487)) (node (lf 128108541542600) (lf 972891879459455056) (lf 128108541542600) (lf 128108541542600)) (lf 3391851)) (node (node (lf 855771900802154638) (lf 1135001672419639340) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 124806919094328) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 1153035866164822072) (lf 974965) (lf 974965)) (lf 837764097616855084)) (node (node (lf 11745468587) (lf 7896134304032744914996) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192783) (lf 103364831576076) (lf 62128917192783) (lf 62128917192783)) (lf 141304224522429) (lf 8926265428)))) (node (node (node (node (lf 1204357) (lf 10603446300) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1144013269855240244) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076869) (lf 990868890144440332) (lf 51133264076869) (lf 51133264076869)) (lf 140204243271870)) (node (node (lf 80999653353768227677749252) (lf 125352379449372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915996995749) (lf 17046683768) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364418591) (lf 140747555454998) (lf 69825364418591) (lf 69825364418591)) (lf 3547567)) (node (node (lf 963853893275631750) (lf 1026907583976079390) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 1135024762163740756) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 855787294433984550) (lf 1958059) (lf 1958059)) (lf 3473785)) (node (node (lf 99517413499043) (lf 7600977388355065577518) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663171) (lf 103365904982064) (lf 1663171) (lf 1663171)) (node (lf 2007157) (lf 140751985410136) (lf 2007157) (lf 2007157)) (lf 95666572296238))) (node (node (node (lf 1155205) (lf 13690830876) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 13690994764) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270019068102) (lf 8117459183229922230286) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260681)) (node (node (lf 113810124955787) (lf 783713202218582046) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416614552) (lf 963872581281824826) (lf 12416614552) (lf 12416614552)) (node (lf 1876195) (lf 140749300826160) (lf 1876195) (lf 1876195)) (lf 3457359)) (node (node (lf 12416458905) (lf 9371729710346070769708) (lf 12416458905) (lf 12416458905)) (node (lf 1026930679425286276) (lf 1135024762163953750) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676941) (lf 1153029268558086192) (lf 15906676941) (lf 15906676941)) (lf 3506559)) (node (node (lf 1035920284480454790) (lf 963865985285799982) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 124807321976894) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 8117504250012521594950) (lf 8121147495) (lf 8121147495)) (lf 14362386518))) (node (node (node (lf 1187975) (lf 102262634922012) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 786516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103972048106303450790821912) (lf 1153018271562596372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3277079)) (node (node (lf 11879456911) (lf 126454441230366) (lf 11879456911) (lf 11879456911)) (node (lf 139100906021045) (lf 112156629172300) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 936853186835775550) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145)) (node (node (lf 34636696838159) (lf 837764096744439852) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 1144052852273938544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 936852088934760504) (lf 16040911055) (lf 16040911055)) (lf 86870478979102)) (node (node (lf 15637749927) (lf 138550545711156) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300559) (lf 140752723771472) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007675) (lf 1044953867785846872) (lf 1007675) (lf 1007675)) (lf 102263641997370))) (node (node (node (lf 1006739467) (lf 6443139100) (lf 1006739467) (lf 1006739467)) (node (lf 797232803100295312) (lf 983136) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332555702301) (lf 103364831658006) (lf 53332555702301) (lf 53332555702301)) (lf 3457327)) (node (node (lf 1220629) (lf 927828392173748254) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 963883577471844430) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108541313192) (lf 140751448309840) (lf 128108541313192) (lf 128108541313192)) (lf 3408241)) (node (node (lf 10805821584) (lf 7896017207143898185774) (lf 10805821584) (lf 10805821584)) (node (lf 14027399365) (lf 124808529707088) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 1153040264211398712) (lf 974931) (lf 974931)) (lf 94567060471852)) (node (node (lf 11745452195) (lf 98962489638964) (lf 11745452195) (lf 11745452195)) (node (lf 101553310987325458780586000) (lf 140748226920460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153060609204256956) (lf 8926462036)))) (node (node (node (node (lf 1204359) (lf 963864884028997660) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 12482936890) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 792721504877281294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249059068)) (node (node (lf 774698310208405636) (lf 1144040757645852700) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 918836586081779770) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332690051161) (lf 828753601639153702) (lf 53332690051161) (lf 53332690051161)) (lf 3293509)) (node (node (lf 1677910037) (lf 1035914783767707678) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 139646433230932) (lf 13624729795) (lf 13624729795)) (node (lf 1071986468854513834) (lf 140748629196838) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375485)) (node (node (lf 125906229502117) (lf 918829989548884014) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140421) (lf 1044959919931719728) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121131061) (lf 7969930293024530235454) (lf 8121131061) (lf 8121131061)) (lf 837768495663366196))) (node (node (node (lf 122887) (lf 786460) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 13691191372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108004270018969750) (lf 972855591146553358) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3195149)) (node (node (lf 7600842263877932630150) (lf 7527082316872943042590) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957909034) (lf 9371909862027747311674) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 990893083829436472) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 1302675) (lf 113261241024556) (lf 1302675) (lf 1302675)) (node (lf 56630687948871) (lf 9372081014206750490710) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 8117504237917893689392) (lf 15906480301) (lf 15906480301)) (lf 1089564)) (node (node (lf 2751782949) (lf 1035923578652721198) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 118759873077336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 1153040265150922822) (lf 7986798679) (lf 7986798679)) (lf 1106032))) (node (node (node (lf 1187973) (lf 112156629106716) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 16912449620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564376728) (lf 8117396136133673811988) (lf 14564376728) (lf 14564376728)) (lf 3490077)) (node (node (lf 14026940557) (lf 139648580960286) (lf 14026940557) (lf 14026940557)) (node (lf 138551150198964) (lf 963882477960216652) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266394278) (lf 140750240350270) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613)) (node (node (lf 10805829783) (lf 927836087681400876) (lf 10805829783) (lf 10805829783)) (node (lf 5436416071) (lf 1022418280415428628) (lf 5436416071) (lf 5436416071)) (node (lf 16040714415) (lf 140750106329144) (lf 16040714415) (lf 16040714415)) (lf 1144001175697211422)) (node (node (lf 12416589993) (lf 837768494254080052) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656582) (lf 140751984681048) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1711436586065756252) (lf 112159112495180))) (node (node (node (lf 13624254603) (lf 8053751836) (lf 13624254603) (lf 13624254603)) (node (lf 97318323159184) (lf 15301738596) (lf 97318323159184) (lf 97318323159184)) (node (lf 68725718556701) (lf 140748227002390) (lf 68725718556701) (lf 68725718556701)) (lf 3309881)) (node (node (lf 99516071190675) (lf 963857187447930910) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200551768223) (lf 1026933971449806926) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 120957017243740) (lf 892971) (lf 892971)) (lf 3506545)) (node (node (lf 2885984291) (lf 113261375242286) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 15235022942) (lf 15638077641) (lf 15638077641)) (node (lf 111830139851395718072385586) (lf 1153049060304551992) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1135001673023848492)) (node (node (lf 6862972516324592599178) (lf 1135006070466052148) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 941365585509941392) (lf 8117396131735627300876) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089087) (lf 1035945571099918422)))) (node (node (node (node (lf 1335443) (lf 1144008871808172060) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 87970460450830) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 918828891648401540) (lf 1144052852273938460) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 927843783457488954) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12986944728738600517712) (lf 828759099197292592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260743)) (node (node (lf 5972893717) (lf 9372080983420424912926) (lf 5972893717) (lf 5972893717)) (node (lf 55531042021443) (lf 8053981268) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584194605) (lf 1153022671488221232) (lf 7584194605) (lf 7584194605)) (lf 3473789)) (node (node (lf 8412526040113556504708) (lf 8486430111093989425198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 1022424879901212728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564565) (lf 1153040264614051902) (lf 7852564565) (lf 7852564565)) (lf 1026919680013271092))) (node (node (node (lf 1171591) (lf 983068) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 13825212494) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526426882133) (lf 792721505279934484) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 1140973581) (lf 9371756724247253647390) (lf 1140973581) (lf 1140973581)) (node (lf 105016045559987) (lf 1144016568390123578) (lf 105016045559987) (lf 105016045559987)) (node (lf 128108474179749) (lf 104466222415934) (lf 128108474179749) (lf 128108474179749)) (lf 3342681)) (node (node (lf 1532051) (lf 125355869110316) (lf 1532051) (lf 1532051)) (node (lf 98531217821735768226848774) (lf 139646433427552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211023) (lf 972874282844225584) (lf 7584211023) (lf 7584211023)) (lf 125353251864604)) (node (node (lf 3288670245) (lf 113261777895476) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 127558584074344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654554501334) (lf 972891875030270032) (lf 139654554501334) (lf 139654554501334)) (lf 17046683655))) (node (node (node (lf 1253521) (lf 1144026463994478620) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 126458199326806) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810643) (lf 140750106034196) (lf 1810643) (lf 1810643)) (lf 3162407)) (node (node (lf 1543675923) (lf 7600977379558972555294) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1135019264605683788) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 140750643003460) (lf 62129454243941) (lf 62129454243941)) (lf 3408231)) (node (node (lf 105014166282383) (lf 963864884700430380) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047028805) (lf 1044959918052671508) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 1153029269094957112) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 810742499852582956)) (node (node (lf 1400875) (lf 918833286473154612) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 720657313635139596) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141304224719069) (lf 113258758340686))) (node (node (node (lf 1400971) (lf 125351037239324) (lf 1400971) (lf 1400971)) (node (lf 12148170915) (lf 15435956326) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001999) (lf 855787293360242710) (lf 53332690001999) (lf 53332690001999)) (lf 3473723)) (node (node (lf 98966046916740) (lf 86869472346142) (lf 98966046916740) (lf 98966046916740)) (node (lf 1144019321196232862) (lf 9371981930616901648462) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 846773497975144484) (lf 614443) (lf 614443)) (lf 3424627)) (node (node (lf 12013838499) (lf 125356003328046) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 1022418281489170468) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007219) (lf 140750777450566) (lf 2007219) (lf 2007219)) (lf 837765197128482862)) (node (node (lf 11068532859376786292772) (lf 963869284357554228) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 8117423153333391573004) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902398014) (lf 139647037456480))))))
set_option maxRecDepth 524288 in
private def p22368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a30ec7130c39197e389865e8aef1c0c2bb46338e0215da318c6fb0aed0dfe352837e809b18cc026462b8c620132314c62b0099187e314804c8017187c0054e518a7612a472846cf8b9a1b3a15ec5cf05790ae62e782b88bb7172c2ed44bb894e12ea74cc0411d3139de01f8e768633011418c4e738aaa39ca0d6c1cb0359134e0e484d28c5f010c3174241808a090272ac1eb1ca9044e02081129c97151c7254ced839233b207cc03101f1385e0398e168357010c0d541af808606ba0d9c04303650d3e022834e869b01141a6434b808a0d2a1a8c04506a106c602181b0833700cc0cd409d805e027204cc02f0131061625a8184863712cc18d40ff806203fa07dc03101f502de01f80b6817700fc05d44db8962136a087c041021d04460208110817300fc05c40b3807e02ca05ac03f0169026e017809a813f00bc04f40fd806203f2086c041021904060188100898712bc26144d98962136226bc4b109ad135625884d4833300cc0cc419d806606720cfc033033d0cb601a832c865700d41954331806a0cc2197c035065d0cce01a8332898b12bc26244c7895e131a75bc03f1d6d3aee2218dd08c3b1874005407d84ba250a03dc0b300f601f428b4eb99a9235042e08d1e880b100c20280249d6f03441e7807d01693ad602284309cf312d4289819d04410f361be83e307992cae2d985b51655311661682311a252fa609881728e332fa4622814519a519e673c87188bab172c2ea46278c4e19e2759c5990a4238ba335c6f50cd53ac66848c5f0512355a6efcddf060d175e2e585d69bd307946f44e2b840a145a2eac5d50bfb38ac2fe46af8dea1aba757c4270b1919a60c486689d5b0a142c646698b42129c292825d03c212ec0ff86d70e1a19a25c1c18917053aae70286869d53119c6fe46e188fa37c2356c6e10e1a1ab236cc6f50db118ee01b87130c760292753c543099918b6382862d00993a962cc8521094e0a7c0c384bb0baa3a8e36b870d0e393a8621581669d3f1af4324c7130c911bf638d86fd0aed3a7621087d88c8b1c543224e9b81be041274cc12702191bfe38686ff0aed3a5e389863a9d2b0b9451246378e2a18da749c13101b201aa35ac6b50831196e382865a9d23377c1824e8f84260b6218cc40106320d2a746c55307163a2e3078e898b06118a743c47109453a1606d817100ce0fea2ecc5290bb139662aa8e588e4b03640b846bb8e1a1aea341c68f0d051b8e37a86e28bfb1c9433c82b78b9a17f42b882b69d07381438b4e8181ba0ff473fc06904ed15fe2f7857f059539f672685169cf7147c71d4e798e361b2273bc0cf016939d619b84cc9c0711bc295808d1c050a8e151804c8cef1b0c33b4e7385e61832313c6270ccd1ba629e85fa8a031ba42804e718afa118a737c5bb0c0d188631087189cdb0f942b04e6b83e2145a734c0b107b5399e0f882f30aaa0b2c2c2860e9ccb179c67d46018b9a1802731c06300ce05aa367c5470c01188e0b68cfa88af0c2438c871b0d11114e31186ce822703a4089427388a6019c22b427184e6018413844378b961762218c4370b0610c2730c38d071200922e9c5cd0ba638d472fc5cd0b66150c2fe4e5d8702390272dc59b13e917762cd85dc9cb30bcc30446e58c4e1b942804e57810204fc1c78024870f0e1c1c180249cab0b4429a821e9ca7098c2af4e5189be133a727ce330e55393625984b50049392e2da848b0bf51aa637a86a89c93147c1f2837d011a0e82723c55f1c8b1c6438d86ee9c8737743764e418a6e389271fc53d1c7b17342fe4e3b84c6158271cc4af0b4a14b42614e37895e14c47124e359c561c92719c70d0dc1097e0f0825f046d0abe15785009c63146c717c5cb0ba917ee2e685fa9c5b0f842ae4e2b8e4e1c5a337c6f50cdd18be0d58551035d134e02181ab0aa23842151c6eb0c5d0906188834c835b010c269824103590a6614c857f0545039e06c817281cb039c072858c9c5309f41654e27806204ac0354ced82f6066a66ec045062e0e041a54cd999b233741ad8cec99b30d8c1af8cd89c4b07ac28b4e238a9e0e0428b4e2185f2155417e4001800a00040e0818a81f3038c09580f89c3f079c29b83850a2d3876022836d00d5386e67e855b19dd386625885b90b19385e10c80969c2b034c0b44097805e025a32cc7150cb1383e0218e0e9c2307247084e13825e05c2708c04302f606ba707c1af002201aa706c04d067218a434dc7130d35382e29685a50bdd13d627a85db0e2e189c33c86fb056e13f42bb44f589ea13dc2bb82b70dfe1c3433e445580be1152704c55707bd381e09b813b00493816393867887f337d424f43f587ea018c1fc4e0387c60df41d04e0187c6128a6ffc27d054137f621e849e898312bc2604dfb8c9a1c1431f4df983c60aea6fbc7310d1b0c24312c6250d1937d66ee86c69be7176427b82b69be310046f7c38b08c537ae24485cd08e237ac31387170bae159c2b585ff057237b6394867b8e3619ea6f5c5cd0cf21c9415c85710bfd37a613d82b69bcf0f8c24f46e786e613ba157c71b0dcd0ab615780650559379622185b11bc7165c15385c69bc309742a482e9060a17f46efc6871bbb1c9c3924ddb811a05226ecc40108c505be233841682db05b402f816e9baf11fc1be8337079513a602f806504ed139e273806909d1) (q (ReplayFast.packedGroup 6 0x7e41f5849b19ea196413a80d5019e2fbc610806f012618d474b80a5029a054463b8fd381d23a6232cc065036a075c0ec81d1039632f467e8c95193a00ac0ba803b1f9e18a430f86590cbe3f460c684df034d3f3e08e8119189631dc07080fa9f9b036413a806502e53f2e6a38d3b195e126c7e38d409f93034c5f44fc7826205cc031845c9c8f146c7234fc5887632bc74280db02ba0fec1b484309f8703741fd8fc180d209d27dfc51b1f7b16747174fbb8a6a169c2fa43a387460ebc28b4fb9838200ac01c811905453ede1c283ba98e333540a88c709f6b037c0794fb3839206aa7d8c0e301f53ebe25f832e9f5b0e9c1954fab8c32335a7d4c07301313e9e1a5834d0b7a10ca7d2c175034d3e8e31b863c814f01bc0534fa180e2032c05a42b79bba381415b45738b9e15b4280867f0e5a0ada2b6c56d0ae63e7e71e8ded9bda0af2723ce470bb53dbe7308f6e9f3b074c0cd4f9b8b3611a42eb4f99897e0cca7cbc4f31c793e562b882bc9f2704ac1504f91819e090c03d4f8f80ce01a41584f8580c23e127c6c40108653e2e294859b1c5d1a163428652880b10142194f898b66397c72786d69f0f16142c584329f0b017c1584f8380ce0ac238ac3670e293e06361872a9eff367c6b783031a813df630084a39bea128a7bdc12d02013de671a84369eef10f40788f7587fe10627b9c0d3013d3dc6322864a9edf153c28b4ad787c62b5a7b6c5910bad3dae13d82b89ed3017c13a4f678b5a17fa7b2cb1f161a111c5964b1f888610f458f4f638a4e10da7b0caa507c62a5a7afc54f0b7a0d2426a45a18312168425d4f5d8b4e17ba7adc1e704453d660f382549eaf079c28b4f558aaa0bcc30749eb832e0a824f0c9e107c627aa769c5a91da53d4e2ed8e350bfd3d462de858c9e9f14bc7a6c5a909813d2e0cb82989e93048c0864f47832e130a7a0c4dd09ad3cce2ce85d69e5f01a4032845c9d4f14541114e7581a60ee2468c1cd0361060e4688ea71e5e3d043db87b514da12242418487151629845228f33080216ec1c58553150e178c2f385df14a605b42238cc516d639d42c68517068603ac03f8183004939f60a0813f059239f27a2c13108ba018c0b84f4194a629b47978ea71e8228d4233816d19ee3d0e2f38cc89e833cbc5368a53150e111c1c2847b08c61004139816d19e53cfe09782b08e23114c3884f3d80be0ff279dc27d05393ce62dd860e9e2712447894f379c0a1b5210dc21b0a2d3cd6092810c9e67120c2438a611be22912798c5111e413cbe30d8ea69e5b065c29884c69e57017c22e4f29859e17d2793c5570a2d3c962da843d1e4717fc6fa84a09bd70b0417e42ef85de37aa790c27d0b193c7e2cd843d0bae3c7633c84a09e3714842cc85da9e3307542634f1783d638a278ac075012d3c262d68f088293195c0a446c98d921282753c8d114da3a9c3114f1385d61b3a788ce75085d3c3e18a832a9e1b16e42a686069e1714a47174f0985d617fa783c44309411b2636486c70c4237742ed84f30bf53c160b68cd69e07137419a84d49e0303c40a34eff89ba3bf621d85c29df738d47174ef982fe066277bc2a71add3bd6188834a9de738bc778ce83057102ae0f980ab04a93bbe0e781aa9ddb104c6354eeb8a5a16942f64ee98dea170c773c69f0e0d3b362968ecc9dcb01e40594ee38c421c22770c1d305613b7e1f18dc69dbb076c2774edb8c5619940d14ed984aa095c0f781ae9daf07c41654ed599fa33d42e08cbc9bd3148c6f44ed3832e0a6a38dc71b1ba905be191843d07fe167c0b74ed1801618f2767c6490c3d3b362d284c09d9714cc2f64e7780f239da764c07901693b1e07481429d8b155473746db8aaa183235cc4170d721b6a761c46d1d83149c2ed4ebf8a6611ec2f646f387c61bca75ec43f19e93a960f28ea49d4f122424184871516298474d8a449d4b176c74182ba8173034405c4e9b8aa639ba73cc0db02d537f62348dfc817701e405d4e758802163421c80eb1d3137e6074810c9be7165422385c29bd30c8c25c4de18886170a6ebc1e505791c9e0ec84ee87b314341ec471b9aea17046e8471586220d3a389c5530c0d1c3621f85c28e1710f425047058b963a9227ac5cb09e91c0e2e58df280f700fc03d4701895e39e237dc5cd1bc11bd62db8e748de715146eb46eb8b9e37a236ec0391d351b5e2548ea68dab173c6fc45d98b96176212fc54104bd0aee2e782ba8973129c25c44cd895213320c6c02b0319062e015818a864b00b41924327805a0c9a049c0270125023e013808e8123009c04841078072041a082c0390209040e01c810281eb00a407a40a3806e028a053c037014d029601b80a4815300dc05441a5807606920d3c03b034d068e01d81a281e700a4079433b807a0cea19ec03d06790ce601e8338868300f41a0433f807a0cfa2ffc5cd0bfd133e25484ce8d4f1c6c35346d18e361b52318c7270c611a7e39386dc8cc71bac33146418dd6190234ac6eb0d3d1a3e38286948cc31c14330464d8e0a1932336c68f0cd91ae636886b88d571b4435546578da2195a280c6f50a011b1637a86f28d871c3438546758e1a19d235bc70d0d6d1afe38686d68d0b1a1436246998d0a1a62352c6850d7d1a8e34286a28ce31b0c33846658d86199232ec6c30cb90dfe38a837e80171c5400546938e2a) (ReplayFast.packedGroup 6 0x25c04c8fa101660e961c085571fad0d46209831781be03d216dc5030a1a0ee2149c3bf0a0e0eda134c3b3074a145a133c5090a2a0eea132c47b05b508fe2d484c6840f1a8c32941dd87b20f720afc54d0c1d02a6315867104d1029e17482e1144d00f60af8cfb02be029c7868207007a02a46778e1b093633d408ac23f09dd02a6053820702be2dec01e82631e1a02a42aa8fe104e633d408a806100be034431e84ef022230843c18cfc822b0fec1fe83811fae258a054c0a7040e098401e815f1e1a0d442a987130c1a15e4054845b00ca13bc67e898509c62602054c26106a20994133831707fa0e041e08b7b04c633d424b8cf9075a0eac1d38bef0a2e337c013835d03ba06c4277865b193a24ac08a803b1c4a187c17c8e97029a02a40b28c2083bb077478c84e683bb337c67a826304c2096c67e892b098207a40d981dd197a0ab40e98227192a0a4c25b8c4b0826269a0eec25b054a07741048ccc8cb733d427782b119fa32f42e0878f0f1a01aa18bc06100be034406b863d09de116c6108bef19fa33d40378027062d0d461a883fb00be116c32d897a8c7b018402f82b1197900f6103815f007a33bc70d849b06f233d201ec35300d2019c103826704ca057c1ba836906de18f41588cbd19ea339466f865b024200f4187802d1c19196e67a841d19c918f6103826304c2029c1e0847f090e0fd44bd85551fc2181c45385811c3d081e0af80a7040e11fc243863d120a3f84464463d840e0f040538f0d06a218f41fd80dd01a234cc1e48c248c7b081c1f3815f19dd081e0af820707260fa432d863d120b018c0348275195d196e10383e902be029c7f0865b00ce01a4158811119de0dd41bb8caf1fc2265c67a8c2119fa32f43c1cc770b82054420f89068cb7081c1f4839302be18f66578cef07db03741fe420782be029c10383ec842f0eb41fe4207995e03541038cef093633d410b8275074701a411fc06508b5085e5bd8f0d0aaa3f844cb860d184208fc11d8c9d0746116c09384e918ee085c0a885170997230c1c088c48747019c1bc836b022233f46728c77099605442118904840f03545bd8f0d0c7a308410385551fc2183411f823b193a0e8c1fe806706ee0da41ba811119fa339467a8c77099610740a88904840f035413882751f86081c034855307460ff231ec99704e23f0c10b820716510fb60af80a71e1a18f405e83ed195e2fbc67780bf1842265c13a8fc300d201940ec81cb03ae0f4c22d8cfd193a32f4672899b19e918f60af80a70f06196c5f78c211baa32f46a4863c9ed301947b4463d80de029431f863d0c9a198431b809303f209c427482290aaa3f84088860d18ee08fc08c8c9d0376002608180090345375603781d71a92029431e8637012607e427482b09a9305340a8811318ed196e0af865b17dd2ca61e785530a2d196e067899704ea072c0e881d9036a09c40fc815f19fa325464e865b0c72024c03680b70166154c0b2860c8cb7196c33081751fa1265e2aa82430c191e0e0af8cae8c7704bc0b9415f9fc6265c3c18d49014e3c340af806300c202f406c80d3019a13bc7ec8fdf04c209942ad8dc1181230d4013806f062e3cfc6b34317806e0d942e081211362187c241847f0c75057e4cb87831a92029c7868dd502be0c5c0b9499b883a17042658b28862f019409784ef04ea3f7c7ec855b04c237046d98d67083a17044d8415f9e1a0d441a78553003a0c5c30683db02be02ca4cbc0a71fcd1e0e6a480a7132e04c47e7806300d20de40b887831fc209d46a34997933635240538fe31b8e37441f48fcd1fb209844cb844313213f8e7f0816c93373524053899b045209847f38fcd1fb1266e05382731a92029c786816d1fc23f8c7e68fd902ae266c3c18fed1fd1266e7f5855b13363f7c7f6c36d06a13fae6e08c8b083e25ea4cdc3e70936266c7ea8db69fd3371c6e88dbb191e0f9c210899a9fc7154c1c08fe29fcf04c47e78fe580c605ca7f1c3db02be18327f0c55505ee1832495c927125a24ac22184e31ba53f7e6e4849b1ba53f76281850d07753f6e23f8dd09fb3351c6a0849b1a7535260538f0d1db6154c3068d4905ee05b24b1c963088e110c4ad496392ba10f44b14fd78a6e3d5a6a4cd4904c23ae47eb8fcf1ba225ec241815b11593f5e06d806706d20dd40b88db71ba205744bd8fd58846323275cc97b088610f44d44d4981b635247e78fcd02da05cc6a38d4102ba01940978c7b09de3ae420f8a629a93019c034837706d20dd415881b104ea35246998d411d7234346a384cb083a2ca27e7c13108b53b6e06d83fb1bab019c0b940a7814e16ec305815b02d9196670283eb8d0e0c1a053c6591d8a3a6c05383eb1fa91e0e6e387818ab637521f5c06504ce09941308cef1c360f9c1f581db039e07543c08783197a327464a81751f9e3b6a7eac0a70cb23c346778cfb1c36126c67a837909dd18d609982b0814f1964131826704c216ec74d83f5072633ec7ea83fb01a2035c6108bef00de024c31a8e970146121c0534fd586d20dd47e5c401085d3f16034806107f519662dd860b1d8a3a6c32c8fc31f8a35041ba83fb01b632ba32ccec51f9619641f68fd48cb33b142dd860b1f963f5c16f8e6f0a7219641f4851d0ac21a3634686f89faf0f9c7eacfcd19dd19667628fcb1f9a33ec6778fcd04e2))) (q (ReplayFast.packedGroup 6 0x1cc04b4acf8b6e10fc774486f959e21bc2398856959f11e423b8ace986f30dc6df83c51b6933fe0c48cfe970f0d6c18783c3170d3ed608b8fb499bb077438a8fff19ba153c1ed4ffd80ca3ff280cc52f0985405e032806102d140361b5806a844f04c422e421d843a1424113433d840e0cf2076c0eb01d92f660988bd8a0130a1c15640b382b202ca692c49b1a4903b6076858ca00f034c1d88098a003034c04c4fff86220d9c1954fe587520fda7ddc5bb17953ebe0ed806a8223055c0884e1d80de02fc052410f81d2043a065c071019602625c3c42306711d660ea8e1c8eaf1d643ab806a850b154c306417f81c62e1a072c17f050901de07280fa80eb01d403b85169f5b12fc1964f9386e63eba141c235014507260e4828281370184034809b003a0caa7c1c21504e1024e037839901252f6e065809697b300bc069806a879f0f3c1ea851697ab0dd41fe4bcb8aa6183a5e4c2e10dd52f162c88e2e856f0b940f182b697570b4c7dd4ba7862a0cc211ec23d048e145a5d2c42102092e860fe8092834f19940d34b87825a03ea22ac06308a90a5e1b78fac81f30a5c07c4b7f8b4e16940ce4881843e089406a809890ff220443f4b1989c62c625bbc11701be040a5bac37508b92dce019802f04492dbe096845c96db03ec14e4b3d80ce3f921dac5350af60ed42f78b3d16d616042858fcd02da18645b3c2f70c1d2cf629a83b50a26088c59e8b6b0252034c0b94b3d8a6a144c1da821f167a15ec2c484af096a0a740ce806100ca05cc5b54b65896212bc0ed8f8309d92d861568f9305612d7e1d68b5d81ae3ea25abc12b1f612cf629a83b50a262cf4097817301b2034c1114b5583ae0ac259ec3b516d52cee1b5845c9673193c0824b1d80c2017c1594b1b80ce01a41594b1382520402584c2b9028e195c3404a079636137c58e49f1820a3a7c226489981c603fa445c4e309ca222a449c0bf05450ed629a82d3076a224c4f8889916ee2de244cc4af096212d444c8fff02e6019c0328129033a13b45af89c493e3224c1da8b6105a612bc25a84b30a6a13744f88b6711323ffc5f4817316de2e9403380650252179c0ce8b57174e0cbc2088b7f162527c625784b113e213841538a0493e30a9c5034893876a2d8416984af096214d48038b0916f2224c29a82d3200e2d845848b79076a27c2584c4af0962076c276806705652b4625784b5201927c625789f09127224c59c49f189c2138c59d46739c0a19ca449c4e516790ed625784b109ce27c41da85e716f50ed616984af096a0ed4568837508ba01940ce81331ef612cc19789f116f212bc5b68b5516ca2dd480484b711252b464f882d316c22b445bb8b790b820ab45b34ad196e627c629a82d3076a40045b084af096212d4259900717d205cc0338065024a04a40ce84ed16de179c1978ad113e2110c2238b0b13da2c242708b5e93e327c45ea4ad18b02161c21949f1895e2f145c38ba516ba2f4c25b8289112710544f843b596c20b4c25784b1096a14d4449900711323ffc5f4817300ce0194094819d09da0ed42f38b6e876b144425784b3065e0ed45d58ba1178a2e1c5e48b5d17a60e5c25b841515a12e862e08ba7093a2e825d5cbdb179612745ea4b6f97ba2f642e08baa91272dec2f38b6e911b224c270888ca02b02b41ed4b77895e12c42734b6f96ea2ddc5b75013895e12cc197500180ae018406b80dd0e0102a611880a896c340042f382d3095e12d429a8b7b200e22647ff8bab02e60194094819d16c22e2c14489cca00b00c48024b5f97122d7c1448ba89133015c02c8172912b223c44c84df11292dde24c8b76973f1ca433d82b896ff2dfc25b8b9e9103220426f8882a00f401c097805702e5085e06b8216a023035c1fb500f891623aa805c13b20152bb62488aeca01b074c0ce500b826e3932804cb6716ca0a245aa50079ffe18ea802c0e300e63932801c4af0962019c03284eaa00314442c384629fff018406c80d30e013ff603081729ff71ca433d8f6a9ff30de47ef4ff781ba0fea7fac5a50be93fce75583089fe314f42d68e3c876f16a41db4fef8a06142412a4fed86220cba165c38b07b5048e0708123021d0a0e0bd819883eb0a0c0fa82ca81fb04a407e4eef89b63bbc26a4feb898e0754260410d827a04324c7c3e907ce263a32dc5930cb539d606d8e7487b3111c2d683d909413fa660f8c75029e33527f1c0d917d13f7e093845c8deb12a437a4fd98c363a6a7e8c5db1dc6170a7d0c33507c20f5a774c53f0952138c7744f478d3e1c5a78cc16d19d53bee2dd8553058e183a776cefb1c793b9e1a485bd085d3a5e77d85fa9cf313942e14e538a66389623d85f49c4712c47114dad9b5a3bb46e84e0d8b863b9c2664dd58502039415046759c7a13ec15e440d8cea1b0c37f828b081a171a6a4c6c30de1339613181fe993b16f426a4b298a3e394a4d3c5c1082d266e29e82e50ae50f2e19b8e4b09161cb435783ca932f3aac18249818d561bda495c1e30579241626e825b0abd229e1c7832c8f1f161414d43dd87ba1cb23c1c2eb1bee38f237cc27d1bfe0a6c09580fa8da3146c21b46718da21bba32dc4e5097118f60988e788bbb19b437c440588e210da1eec6c50abd0f666fa85fa877f10042c643b78a623d1a1d9c4690bb9042600f801902121012059c0710196) (q (ReplayFast.packedGroup 6 0x25f41709069127907ce15a85551d160bdc2318d5d081207cc0a149b785c226b44ce8acf02be26da6afcd6f18b6104c6af50f5887e257a879c5bb05be182a878c5a71d7d43be8568f6b12e143b66c98c2b02a23202875c13d119543a61628516a1cf0b8c15e4c5185a20ab4628492984c609844944921924224ea5e5c2f71795433e16790ce81f327ac07c8ed2a1cb3e1431d50d9a1b21292871c6cb0949413e12e904e9243228c86d8920a1c304c40b850a1a08e0de48504ed785e63b5a7abc535076a3d5a845c2612115437e6c085e71b7943761b88332a1b716ec5b350d98d8a1b32837c53b09c616bc83750d78a5a131a868c26121a1435623384470b2a429427286b90db215bc38785c2a1a70a9c82850d18a82158211fc0350066131a0c8c191047d433e1799066a19b16ec21746b98b2a0c8c35c90a4a1972f541ba8f2aa13f0a9c4e24b678aaa2d9a660cbe719860e6466041e18a523c2c12e81e1213e1c7a4d3cde90646269a864c43f0e1a13062608416a18f01d404e4905a05216320d4c1a91209431617e8cd2a187155c1ed44c189ba0c742604419823a1062860c2610611102e2e1840b0cb542fe23b8ea58b36146c75250bd8e2e381485644db8086011426d50918a2a0882331c1a30cc6193a458c53b212122a6454825d116142ee2d48f20899f14ec27185af099d42e62aa8f38a16f14bc26050b589c616bc2e250b384c22482756c02100463ab2858c0ed028542be1c58e68a15b0b840f282baa157104c67850a99bfe2f9a386c5950e1941be8378b2892d716544b550a78aae0e2c28b50a58646196a0b4c15b02d1428e2ab83d68e1b16c438650a180ca13c284fc66b040142768308e06a12b1464272855ca0d31b541318ff2803b065c84c801d11013d0626b906909b519be345830884bf150433786c504be3d0459450599652425437742378cde1b1411b855f1e8306847a0499783ca09844cb82bc98af09fc82c4c538a9a16e426b4c5191323142206c5950819103e629840f18ad41660f49058862b0c5484c4313895e14c479683132131130e1318308872b00cc017821c86570e542b0423f847e0cac261509b8cf60aea84ccf2d076e0cae1b9832aa12f0e041dd50958cf61b524f5c5a913d519c61918670a1272c747094f17811a14ac1004225844a063c72b8e7c98df306463781511991356e0a28cc698a7315c20884151ab5103e629840f18a939b61668f1698db14fc7364c17995631b40a88c16a123138c2af5073a0e62a32847c2711a4134661538d18844b220403982248ce31464272865b0ce2157a189c3130a2d035606a809ea11b0c4c198508b8a82157a0c8c19100494226189832a93770bc4833496b8b6210fc2e3492f937624bc4b55081a1022a3a843c045068e0092842c0d71b691a7e34f86eca10713a4392505783b209da4ddc26304ba26ea6aed05708c52d0e2718b4298af35a462b84131ab9420615389d0a0ff010401f8166a0fb3ffc260836d86da3faa83dc0dd04ed24be130892ea0f33a6421c4feb9fd613bc2605077887e35a283ac51f040141ce15389cea0e3130c37384c6a0df35242e1506d85620a7a835c0cf04ed2b3e2ca8ace9cd3155c7344f9d97fa37fe039809c96db1b9437646f984fa1be40718dff1f3a0a7237cc27d0df2066c03281d316d941a61b684f08f1f15e43c74a17942e0b9452c49058aa2094448284d6a0cf07c4714506584c20f72056c0ad03b915b6272856c8ae33acc38b8e051bba16642908ef3057615c427d8e3ca0c714842cc84ba8adb15042b65061880e0e3c231505f870a390282ec03300b600c402c82b105312d865b0829aa0b700940229022a0b3063c0c250578b0e145a1eec53d0a323fc427283dca0971c5c27d904a9bef15241308df70c01414e00d81e9110115fe29a81eb0afd3ef67c08ff08cdb19b43914f6f9f7a3a0c375492b84f624aa58cc4e516313d262588f6e9e4b0da41fd4f1f88d23c7a2c0c4811e4915b628d85808213016408440e181c23d221e5c547079504561bc811489f313e42b647018a0a1c02811c54d20a53eb623d9022974303145d04ba582362e92049c0c301250d4608d835097b70dcc7d6465b8a32196a37ac5450de91b7608b86dc8daf16cc36b407180e22f6a7f6c3671fd9057e2dc815e9e5b16a47964ef586ce3bd2269c17b09a509061b3824099db00cc67650558aae02c412c50538b723bba828c261209d40a61409028a09f0b844cb8bc8a09b1a0c39185d6a097381415e4f5d85a63d72824c47b175513de27984f71f3d411e1bc845ca08b0e146ec44d98aa21362095c1d909e103e609580f8a0330cac80c832ea0870d84064861ea083035c04f40f981f201da81ec161207a40fe2ab8ee4a07b0584764503b8072046c3164f4d83323d340cd50398a0e0f6a7ccc3731f3140de06a8db4a06b033c77250338a1e14541ef503181b605ca817c0db17d10206040807f0a2d40b60a68142a057036c1fe502984fe00927d9c17b1f6519ce06883f6851709ec5e48673051518262aa82f70c11398613f82811cc1409e1be839ea04b39142b0458184c2157a12bc5550c0e160428b424f84ae143c127499f8aa615542a6899ea0470e1429984630afa17d27fac52d1fe940862048462a03f0334764501d82523ec280dc01d0042050a774c0d31b6b) (ReplayFast.packedGroup 6 0x52c167847d027a06440f08615220506460c8893c83c310042dd8f311bb106460f9808902960b3c2ca857914e628bc7aa81e08297022416c85a70296064441b8a1b127a07cc2494495811a26dc6ff8c0a832313e404482d90322179c49e883704e607cc5398a2f14b63f84046843f12fa303412e80d51a81064604482d903e628bc41b8a1b14b624f41398475087e373404680890bca09cc0f98a7314b6232c21f8bd31b36302c30290c68297022416c85a709f2052c2f38a1b03e6064449e8837092728bc53681e30a7a098c15b86671e2d064641b81f3127a28bc0468a7321b609c43988dff17e9052e04482d90b4e13e40f98df11bb241846ff81370276141c24a876d02961f2454a894d032211d40468ab906620c8c601414b83e637fc49e82e5083605340f981e3145e11d4295808d15ba303c0a5868509251db642582e51031125604482d90b4e13e46ec85110276418420081f3145e20dc50d84950eda1dbc4b49029125316ec2c6449588ea07cc6ff841b029a023460789290d0a1252494c1f31bfe052c4658a72829705345ff86d502c61a045f086570dba052a27cc08905b213e455785e712512abe827816d106e09cc0f98aaf19ea023487a4aaf9bfe2fba494c4f9209e05b4557883708ea24a44af88cb20d2060a40cc84b1032215c485886289f305b404482d92162179c86284f905fa335a862cfc11c4239ba858c16d03e620dc5178475110e24a627c90c4910f16ec6ec8511072242c243dc27308fa221c43d886f1251257e139816d03e6257a881c16d08fa2d044378cf8a2030adc33350f39bf60292557c27302da07cc55750a98bce30324afc951103242a44af4aaf952a2abc42590a9887e11d46784c558a8e315255ec2a70b5a1bea485c1e30a562b7227cc90b09f22af283bc27314b629ac83b508f806a00c42074191847e06427cec1f30b2a28bc5348323082e29c435b871d1d810a3e147858c9e6f186c3054089811207cc0a0809d027a24f40f9883702da28bc0468be68e63098c3984a6b90de2b7c23a88868d830ab484f8d568113286c49e8a6b0bee022413989b70c32363a045d0410595022653582e50bee078c0f98a2f0a562b7420d86191af60bec17e8229029a364c0b284931f3a30ac3608089011619040514b91806600c41504add8a8e0df42b94a6b9e6e29cc56e8a1b11970b7c2ca82e305c2232c49e897d21b6296c0af843f14d641bc5364add943624f40f98a2f215209c4536897d04c62b742a08d29172227143388a690a5a423c52d8273087e348a847c5a7080216ec84782f90c0a43cc2c6827f027611840fb8516a15324f40f98a2f220209cc52d843f1af20bdc8545101a1b642a60b68837011a42a2879c5f50a0e3762847c87f211d3cde8278f3705be43cc53990ff8c363f02879c27303e629c452d847321e53cde8278a1b14e216542398ec10e2e3cdc49e50f3887e11f46c4504f83e628ba712c2e9201d3576156909f1ae50786538897d106e02340f04c698c3217c2576c0b1049d2b76153904e92cb277c56e90d3132524a621f8dcc90ff24a44b2873184ba26e2182cc691b9a104c6d541f3a1e621fc712847b070a14cc576909f03e643fc16890eb1aba1cc43128305127a098c5364d5d8b5a38f429c82c51ab943fe23d853321ef18642f94e25a1e62bb44e2840d143521fe57682ad213e07cc30a8d5721e621fc57682ad213e07cc30a813d11960bac1608d5890ff2bb4156909f03e6185443f4aeda1ee389487b90f315da43ae17590ea95db07cc30a90f715da24f487ec2cd027a43ee0b68ccc95db43cc2d6859514e22bb45364e258a66169c1678e24a1ef286c87981f3106e43dc53890f98c3243c287bc2e50b2a19f438b8ddd1fe229b22bbc5cd0aed43ce0f98a72a01f152471e4aed8a7a3152481c903091e403a481caed1205236e29e851b1dd919f623b85d689f3242c17588da881b0b942d685cd054e09ec27c840d09fb19f427e457789f215dc37f868309fb1cac33a44f989fa13e285fc079016d413682686ea92170b94171890a9d7b363c6be841318bd31562948eec93ab0dc422e49ad88ba100e219843108060d324b5c5471dd907ce0f982ad213e26b4139896b1d7a226409e89d5155e212c078843f18a93af60f989ad04e6427c1568a5b087e05b465a4e6b8aaa39aa4b5c1f3135a09cc37eca5b0b9e427c156859507fe10fc2d8896b17461c2437e827b138926de21f8a5a935b07cc84f82ad070a376423d88990c36316c7e08ec5135a26dc09e89d501e2212a4dbc2f90582355a4d6c61b056a21fe16b8d5684af020485841f383e6095c4d6861b10fe09cc0b68ebd14b526b60f9847b0a66169c2fa82cf1435095e1c28dd908f6186c7e08ec504ae21fe09e8a1a84af186c17c816d058233320f9c38514da07cc878825710fe26b416f8a71217e20da4d6c60d135a154c4db487fa1f23c3487b85951d3616ec6ec84011cde3f0487984650a72058c21c82411e5a21fc53890bfa17e25f287cc2b505f23f044d682e3119526b61398d9f087e26b27e0c5bb0c15095e1c285551cde3f0429b81e704ad3f0613982b505b2296c21f8d8e90ff208c130887e964f018c7e0487f910e21fc72349ad964e21ec85f89aca1ef0ad416c892904e234a2567c5551c3d07ce53683850c3611ec2998bab03e6)))) (q (q (ReplayFast.packedGroup 6 0x11fc7544d89890235762da86e89aa70ba46fb449f87ce146c24f86790bb5353e3108f1a8bf716b42fd4d4d83de429a6a4c0b10716381c1a18e0890a3214450a42398396060411c81aa993b0d2483e48519ebe2862330c2eb10a100263268661001131b603780a298ab084c81b4c51819e09d2624cd41189e104c6974c0f99be33d42098c4a981b10a40ee4c038936353a5ffc1f11e4d2fde8318ea31e352fb6362867e89b33bd426c4be18b3619f25e9c2e920c904260288108962b12bc85d43138b360c4a2d0c59f1bd1149629285a08aff0b442bf4ae380c213c2313c4e11689148e291862695bf33dc624814517d92b7628185071d12181a0d2c1b503491db61c285330ed92b1e1f083ba958b169c7654ab98c0e38843054a0b94163c6a11fc52d047d29ae2728a3e8c4f0c8c53542bd8c4e0af21fbc05f07ed13562a784d4941713845054aaf80c63caa538c0b11c1129ae1f190268d7716a413f86ba94b7146427289691a9228fe29f83e70ab928be29d855c94173b8c6f94a098b763c42260c52d0b4a111c2ca86b70d861302502c31d09ba3b32260c4c11be527c628e8c6c93d314fc1f3909490df3bc42eb46678b7a21ba26ac4d50ccd277e1c58818865b0c4419649b787ce15824d6c3e90a3a15824d3c4b10aa2387a4cbc3e715c525f62428e0083e71c2438386211bba07ca4b8c11b13e117c62d385f092d7063c82949698b2639e24b3c3e707d22b1a4b2c46708d621624afc3e913b11b3e24286ce87b3151c24283d892af14d47ae4951803a2c524a6c443093d13561a484d49197111c00e4881890a379a43dc2b505a921be1a48438909712141f3849e8d03058c21c414982921a02108c5bd0aa2135a101c2030422145a360c4010b7a1f24360842e8bdf16542f7482b89ee3bb2411c4d1087120662ab8f568f9312c435d476f8aa232723b6c47b0e6339c42f6410b8216117237ec5030df91bfe28d85da8dfb3f741de836f07f51b0613f83471c0d1aee2008f508817102c7f846b9803e050a333c4010ccd06a60f781a889ab16f42008439085e135435ac10b208d1a160f18f8b1d060af233ac38508f63762333c5bd06923b9c7e984388c67138c26646098b5a1ba22f7c3ff219117360399000892716c4249452785da15240f28f9e892b02040a144938b2a0ffc21f86310d69102e27284a70b5a17342ca872d0e561b64361840b0dfd109679c850d1bb1088e287822283e73e5c2ed41eb9bba381433a40f99ebe3bfc77340898b6210fc1ff86bb0d861094781870c803b03e400e808903d607cc16886190d8107ce0f58615003a07cc23e8a6b1ab906460c889de83d7007407c80890926427c0f5883701e23142249c493003a427c15681f308fa41da249c0f9003a07cc2dd8f37055a427c23e8a6b0582354a07cca1b01f209cc00e86fc81f303e450d431388e63b02145c5bb0c12431207cc0f903d6103453941eb803a271207cc5bb01f21254249801d213e10042ca831303d603c4145897c81f31254249801d0b2a413c07c8a710a4e3dbc4be40f9941611cc07c4495803a427c156808903e6155486d8ec503ce125429a83b51eae429c82785ef0bce178444345ef87ea353c2308ff51aa642341cb8d4c892b186c762431383e600744b28089076a25c45048541132e098413c86710b1a169450241eb9056220c869882281f3282c76087171c0a43ba00ec08903d6169c29a83b517560b4c2f7801d1cda117c79086030c3100760f585a701120b4c29a85ef0c32286c0f58089003a2eac23281f301f20b845178a5b14da25f41ff843f0aaa079c35c831314d103e62e7801d092a07ac2d3808905a614d42f78273175611941da81f30b2a28bc52d8a6d07fe10fc2d8851d0d722edc6bc8a690c060bdc1db80f912fa137413c908b0d8a18ca24ac01d02da09cc04481eb05a6125452d401d803a07ac2d3808909f30b4c29a86190bdd007650d801d09270b7c17090b912f90076200808903d60ed42d385bb0b1a09e4169853503e628bc536851d057219fc36c86c5214a29a41db801d09ba079c845897c83d702240f98493059a11f453581eb04e6296c21f8d8883d711f4166905d03d618546c841eb9be204fc166827d028207ac76b85bb1bb241842838881031e395c82d8055008201444d6449383e611f453586670c2a124c13989b71b99124e50d81f308fa37c4333861514d602242ca84f91b420bec6ec81e720c214341898331092636ac1918a688ccf286c33381f314d611f404490612132296c1ff843f1f39199e0f9847d0112418484c8a2f14e207cc2dd8f3705be29ac2ca85d70a4e3bcc38f871d0e4615d436c86b70c4a29a44d3830689f30b945394495887e3312249cae115b62b7c54a8ac50b5a1484172896a83c337642868e6e829714541c7839116e60092044c93d03c2052c84f82ad01120b5409e816d197907860a5909f055a022416e81f30bce20dc517808d08ea37fc5fb419194120f944f4414b811207cc0a582cf08fa06442fb861503c209cc43d8a5b087e3734437847515bd07860a5819121d616b40f98089059e11f42ca8df103c225444b389570a4e25aa0f0c14b03e60224167847d0b2a06442d68df121d629c462a8a3e832307cc044814b059e11f40c881e1027a257a0f0c83704e607cc23e8a2f14d612520c8c1f30112) (q (ReplayFast.packedGroup 6 0x227c05688cb003a169c308884b01f200045a785190766247c338846b02ee2cdc0c58b07147e0f9c86c417788d61c34388870a800302b442585211d96199c05686710e3a1b0c38683b30002232c0bb88510b4e1844338818b8b5213542738dd31e8a33f20bbc53f01f2292a000c0ad0e3e1b14338884b0a42000451f801c800302b42e1856f0ce21c7436186b70e3e1b1436c871701f2212c143858f02ee062c3df85210abe15740649063037e12e4190802b03e618b435983ef088e00042e4418b889610642e441778ae202b2000c5210abe15740649063037e12e418f8321005607cc2e584a70c5618a432e8b29031600040bb837f0dc9170e338858f015a1c7436188cb0b8519562d78469141516860be81f683e707cc2d043b381f22a2c384884b0caa148433880f9015a163c2be801d11960ecc234871f1de21b1451f8a850d6a292a384c70910a303e4533470981f2169c54885a7109602b407c86710e1a1c2431088510a323b2a428cb4f0a423b2a112c2251cd91b4e07c8a588ce302b442584e50ccf03e4545465b88fe21aa32ac0f90b4e2a422ffc159203d171678e8af88ae311a400e44cb803a05b4243888488e719546ed40f98bfe02b407c847309120072239c4730ae22cb2239c58f109602b407c85d30ae217fc2d6857d0b8a11cc00e8481141624542b8857d1192199c462447388ca11cc26584628b8b03e42ff85c5015915c605680f90bfe15c42e2c485003915c62b8813d1316169c74a80ad01f215f4465884b0b4e239c59788fb133115c609e884b1d661c74361884b015a03e44c585ad0ae200742348df3141613744288a1e86470c8c2d6853d09ca196c33886d30db237743878e3d060617124cccb2f1606199c5a448e78b5a239a2b8c2e50ae2212a4c5c5ff015a03e4240801c922f38b473446679ebe3b9c7fc866691f702b442584e10b5a163c2be85791d2d239e7de8968915f138470645d38a42139475983138a7a16b438f871d0e2e1b143618ddd0abe17141818ff083e73a8c18940f9949e02b42ff85ad1096163c2be8489090a1204728852101f207cc48b8def08ca04f478d87171bba38944c541f391ce22bc47b8e251be21ca42328d4e81f3212c72885210bfe12042428489015a16b42c78a9f1332239c47b8df108ca07cc2e980f911f52a7e72885ff090a04f47768a9f05ca2c02776c13d1ca217fc24080ad0bee212c2d3857d0af63bfc1c58def215e0e94538846507560b640228f1b214e1c5c0f78ddd20ba285c6a48ff11619262e7a8898a9d2f3e2472f83350e5610bc3618efc9603212c29080ad0b5a163c77685471475266617588c6922f26642a482e91dd917fe42580ad1d2e17fc48b8b009d970ecc00e4e979ca202b442585a711963bcc5444b018b4e28944258eb3122e212c05685ff0e2e37743048a20922f04f448b45ff8b5a17fa42ec46b08ce217248bc0ad1602007448b4a658b4e299252bc2eb101d17fe75987171bba0b942ff49178b4e295c48b8eef118d245e23280ad109614842d6858f0afa245c74b8def0a8e239a48bc84b122e3c240564b01815a16b44258b011d960bac48b85fe9d973b2c7284eef815a16b4425858f0a420bac7a94ecb960202b42d684471dde3b2a779c5ad0c123e044b44eef88d611a42d388409ca3169c52b4b2d8b4e2352580c5a711aa02b436488c695f314841d94a8d887a3dd248bcef30e5113ee30085ff09f63e52459c25b04a9221605d8c1e882f0ffc21e84168cab1aa432a46d78afa15e483c842e815b29547aa8a4714de3bbc543853d10962a34442857d15f20e1423184651e361c7c36286e30a42163c2448481015a241c26a891709be16cc2e98e511c8e157436b822f07c20cd485188b2815b2214777848114c615f457c83851dde2a1c4258a8d08c6119478d871f0a42135454084df01592be67aa88851dde169c57c84811e222cb43708b009e232a3457c8eef0bee169c30884691eaa3c4456483f507d211f46e24f5d89be245a57ccf550b4e15f477f8af89eab3bbc442848514dd3d461728570815b14f42be85790dc61b1436b855d066a0f841eb843903ba02b481e4885951a212c54385191ea20ecc78d847711093d467778a870a7a1c5c6ee86011dde3d4409e82e514453d4677782eb11a52a362d38a8c9e8f14f43004dfd87ce0ecc33c8dfc9e83186c3034f318c361c4a788c5a70afa3bfe23e8dee9ddf3bbc5474ef38c423aca777c5a70c362a1c01e8a6e9d070d14777484b8b52212c53c4b19a15a3a0c5e2484b8b52294458c85a91de63c4400e8469088e3bfc28d83b30e2e1c846ee84531b12212c52e8f2b89aa290207cc58f0afa03e2793c51b07651ad67af8ee70d6a199a788cf111de6169c791c61b1e19064e7d981931e81089616482248bfb15240f282ed0bfa2f82788c5a914f93c0e2d3861a9de70074779858f163211a42238ef11dff16a453b4ef38b5229d2778c5af0a36138c7e84ee38a36133c7a385da9daf1b5412e8ff29633169c2d48a7a940f2c645034ecb85d63c8a364c4690b36111c2d686c89d83154c1eb4ea980f23b1a385c4830e1538062438e0093e309844f84e899cc640aa73cc2a71bbf0bac6ef8f669ce3036413b47838a7a098c3c14e5786ee3eba6fbc2a70b2e17126f4c38b14e1378e2218de29bcf098c4f84d9b87c6) (ReplayFast.packedGroup 6 0x5ca088c1250221023e7d1808e86ff0eb48204259825240c2129c44d119611420d7c22105a9067e2f382d882d340ec31f4139825e05a209ac86b0c26094c1da89150c4e094c1da882b1292067c16f850b0a2606bc09a898904b21f042578a7d027216242bd8b8903122744495829e84a712c454284af14fa067c09c825310962ea41818b9684a7067c16f850b0a2624141288989026b1ef43e0819f014e0b9c09a88d6833f067c435421f85820bea0cfc4b1150a12bc53e819f09ba0dfc54885211d661c7c362821f04b623ec545421f84a612bc53e837f1522067c26e8eb30e3e1b6483181870f82144c2828221200a12bc53e837f1522067c26e821f1d661c7c36c9063030e04e42c4857b0e0a274416b82c11141094e3e084af14fa0dfc548819f09ba3acc38f86d920c6061c09c85890af6252429289d1053e144c2858915120a262c12e82531311262e1bf819f043e24545c9898785820b621bfc21f033e24143e084af14fa04e428585130b1212d42bd83b512920dfc48a898717262df40c489d1059e0a7c17d82539256094a4c3c3b51292098c545421f833e12bc53e81390b1212d42bd8987043e2a441da894906fe0a6c4c5421f89ba12c454284af14fa16645fb8187043e096c545853b1c8d261e28284650f7a1f042858511096a2ebc84e8e7d05f9067e2588a85095e29f40cf884b89c22a3a0cfc4af14fa2f0c4cc8a91076a25245df819f171206244e882cf05fa056c5bc419f876a12bc25a884b033e0b3c4c382fa9333174430a421f895e29f409c85130b1214142bd821f053625244c5cb8313a121ae25784b109ce21aa0d7c4b1096a072c0d749878a26142c2588e1104a609440b282fc925700c425a84b300f2038c012491b85820b5a48ac88520ad241625884b5039e06ba47dc53b0abd21ae3138bdc827304e47c790128c4f21ac25784b1150e189c5a54869825e039a0cdc19b10f2227c23488888337066c58b84771681066e238846b164904e625a84af0272074c0cd83b515a20a4430b8bc0827318645b284af17ba2f1c5c584b710d22d1209ac13502723932415c4af096a20aa137c05b00ae09ba473c69b067122865c28b9d05122d6a44dc53b0a7e2bfa442c4af0962018c03084ea90d712c443484e509be2d32434c4af09622d0c5a348518ab62e62425c4af096a0834415c1d103351f9e55787bf86ea0fea3c4c89d142203c4591470b8e16312a3accc9517de07f4657470b828a2fba384c50320711bce00e87e68dcb0d7c76746d384ba098c3c445c79196171a35accd30bce32fa356c6f30d5a1bd2359cdc318760f146dc468d986a0f246d94681808a00fc2b346718b223bc2333cdc71b760f1461e46078b76100430345678716159a32ac55307020f7a316c05100aa11722fdc5470bf5136e2a685b909b518ae1b5837507ad0c4e28d859106262f12314c2610d1a4342308c0330eb1181e0208045087117d676880a48bab206417d45c98ba2186a2d4c5a90305171624d8cce8b87179c30d45a9827a28822d3c41d0842323a2c7c045201915d629a85f4829302340a486d48ae318646e3452388ce148a2b7cb1d0c7515b6172892a8a9315242254569859e419a2b3c55307bd152e1c090c28a8b1adc87144fb84b6093a27bc61b1fc1132e00085110722241225cc3ff0b6a15da057c38d015e0f7a15ec51f057a3392225c5d5089615ac6f6444b9c7a159c2ea441985c63daa1d9c2e509f50dfe0ea819a866f0004150829d03a63cfa190c38f06350c7e166827d13d62d5c76940f9859a03e2145c5750ade15a417284f71056412c717422591962cfc21e8b3483170fcc80a41778002016c019803100b241b207cc00104fa2e4411240ad84c62282050cd230bce34f2000c18b015a03e4050828b0002212c2d385791e6200740bb854d063e23cc24180890d960cda18fc54d003a2be438e8089090623120bbc0ad01f2000400e85790b4e0a2c79880a1087e212c18f84830642028405680f9000200742d3884b0af20a2c798831f15fa13840bb8868866f0cdc434418b815a03e4050884b0316007421f847f0641062e05680f9003a163c42580ad01f2028421f83c10b620a2c00085a70af211fc52d891b0316153404486cb11360cde235870a851704f4145418b9692062c581428b80020cdc2a9857916ce02b405080f91096169c21f841b003a09cc30d8fdb05150cde00085a70af23d02145c977142a29242908b18814300042d3884b015a03e414580a1003a2be438f86c50caa3c8c2b68a7e8143028415a828b045200042d38579066e0be479b43378b4e00042bc8f37066e3c8c5414337866e0a2c2d380f9015a0ecc524854b1196212c2c7857d0af216bc45783350d0102862d38579000228941bf88d5015a03e414582290766292405084ca8767169c0008fd9066d0dfe17a8f36866f299414580ad10963acc38f86c50ada2982145cf03066e29844c180010af2396414543378b4e186c19b80010af2261c2aa8606866f169c07c861b015a212c28c80010af2007457c86550e3e1b14535899f0e2639bc51e432188d2171218fc8f30caa23b207cca53149e3944056884b09ca148400085a70b1e3acc38f871d0d8a1b0c51f80f914763f6452641f38c3600f20c5c5b1066e1514457400180021b4a07cc5b11bc100062d380f90002))) (q (ReplayFast.packedGroup 6 0x102e2108c36878b32141e28c88872b011401f8ceb183e0f14671433d893a33aa159cf271c6a362211ec23d18a10a7e000829e84df09bc4658a6f087a241a137c8f911ee110c47f4253801a395a052c1fd174200140c640078c821a540528007067102d61e980b4847f018c03084ee82ef12242518f46812b16442ce8e5a80bb00a40138bde80b704b419e40598b62110c4b4405780ae2d04237889e80af11b423c8888806b078c873403399ae0c0c65e40318a6e07b404a8220805f000414082a08027046c082401187d20f94551400f823e107c0a882531d3e1b72006c00d0ef6003c01787a6801f0044009803505c2003c796817704f2375c34187231d661ec2007c02f0026003c3a6402f9002004e3da8013001a09843bd4013801e1eec3ca800d00ae016c13a800f00b20acc0098a87054e186c68f40138f2a3efc39186250e920c2a008c7bb001f003c11f85d1001a016402b802f0066016c02e905d09e209d4159821d00221dd4205875b0ebe1dcc153826109ca3472008c23f001e4174019800d00ae016c13a86d30022200c67f87a28023003c02d805d047e13c4006805704ea41743698d2700b20acc68c882a801f08fc02c805700ba003c1698173072a00c42f3845d00220034137845900261e143b5849185c23b5a22cc05b00ba13c400687350e7e1d0c399874109ca0974656439580b2015c0078173001a0b4c13782cf005e1dfc3b3873b04ba2f8c046859f0f8500c601887b5007a00463798a6e801f00c411f800d0022016c02e81ab001e13c4629400f872a016c02c82b3001e1ed43a4805d047e016c276849108b235da248c00d0f1a1f4482887a288b312443d4400f801a016c1ca8059056601742f3845d001e1d2484787850fde1e6c86987ea872b016c02c82b3006208fc006801100ba0b4422c85e709e211740d58c530e920e548478a070fd5116602c805702e60034168826f00b60acc11f85d1005e00cc01a805d08b213b43a48d77193e32445f28cb303fa12dc20544599e1a00c21cac00d0e92423c3c287e90f3619a43b54031872a11643a2805900ae05cc270800d0f2200c4017877904de097461f8be319420514309c5e719510e5622c8613072a1e92309c4590e8a0a1c02c805702e61384018802f00b6202c15982a718822f9465881450ba7179c65b44e188b2016402b805b101613843d282b3054e05cc65e44e188b2255c3bc800d00b2015c017803304de05cc3ac449189ca138440244598ba612443dc85ad0db61ca433d82e908b219f430987cd072a1b543b9467d88b21ee4006805700b609d42e98491006639543b98abd0cfa1e8222cc7b9001a015c02d82750ba608fc248845900662f4c39b87051caa1dc455e867d0f3d1cde24887b917a60ba42d686db0e5219ec2e9823f21a61e7c1ca86d50ee11b6e71284908cfb0b3c82e46138b5a12443e685270f41174e22c87ba8a4f09ec293459983ca403c84d8728802711ac009400f80b601641598031006a1f443cb800f0f890e56006805700b60b4c13a83948a9309d41104491801a1dea176c2ed03ca152222cc7ad0b3600343bd82e90f7216b480787290c4219f439b440b8eee08fc3b843238a7a157a158c53d165106262cc8ec2801b1ed402d8059056200340c487b906461644785871703f217442fb80570a7a098c3098277056e347c3d3880108b10c8e3b187b503ce00340c487b90b2200bc01980350a7a146c191822104b638c438f86c50abe137427284c50f610c8e00681890f72164429885d30f61062619187bb0fae0c8c0c487bb081612443b4859f0f75102e3dd823f0646062420586db0e7a0a9c02d8059056600c402e87cb0f8a1f34278873b09ca03c462c473d801a10343d646db847e003401780330f3e1d7c3cc81e70a6e088424887a104b60f743cb440b8f76062482e82d30ec50f7617283dc83131eec19186db0fae016c02c840b050e0acc0c480330e7a0a9c680473d806200bc0198035054e341c6818c4d17e2179c6828415028a1cf2205c40b0faf1f5c2cfc533005e00d42cf440b881641743ca440b88161e5416787a68f5f37743d7440b83f221ec3d6800d02ee09e4172840b0f69167e1c2847b07790c8e3dd823f0f621ee43d6800d0b3e0c8c3da482b8f3e13943d0480184fa05da2fdc8811bea17ea3dec2a719791ebe24285fa8f53138c400474d85b241723a4c7b908b30a9c3ca440f8a361eba009c031006a004a0f8c48319e5004e66d90ab188d003600687bc801f0a9c207400d8f5a07c4007800d205a1d2402e805921b611643dc86f30e9a10fc02d805905620bdc86d8057002601745b3815f0b0a383c1a781770fa61e543d482a708fe35aa3e9c0b1206641523e0c5bb1f191ebe23f8dfc8e9b1d2486d87ae8e0b1f2c11f87d28db71ec411f87ba84a316bc2718df283e31ef42aa82f303e2016402b805b00ba1b6c733815f1c1e094430d805700b60b4413b449185a21242047c06f017e023c63646d98b2622ba11fc5a5047d12460f3853516e50d9e1b3875109161d321b3c48f09221f62196c3670659198e01380371125189e3178f590355162617582e313190cf67bd800100ed069e0ac817082eb0cf436e404782ea011c0d3457b861e0ce2081c663020514966fd8b768a4300744f745138a1614441ed450597ba21445e7412580a2) (q (ReplayFast.packedGroup 6 0x1d0c36e4033806632ba3dfc0d10f7d144e0ee85131d5d06be6ec85110a2a141c8309045027a04ec09b8aaf1f52211430c87450c0e1c1407281ae908b178430d47eb935612044d240978fd6025a3c0cdc70f02351a001cc8f18d630f46a38d17022e000a1c1ceeb06e20e0c86e4827908a434c41347e99c7e390c191426d84c2098c493426b84da09ac03542bd85320af414e43af875e1fa228cc5190a3e24fa43dc0d11dc920064008dae90d7036c3df483786f21c9a346c4bb106d199e0399021028512ee25d868d0ccd218e16c82d704320a7a42ec0c30192309242ac70b19f1214663b8cfb02a23082425c24900f520de47988f10ce223b2415c7130b0637ba150c2a102660a72150c29d1dc20a823e5c3750f95202e09e82d6900b146c8128e309007059405d4801879230ca2cfcfdd01b6167a1ddccf90e160eea3f7ccf9072e1c2c42a86db10ad0eee3248cee87070a4c2998eeb07760e0c19747eb8a6e082c28b47e980ea025a37cc6f905b91f5e2ad8da48fa334ec68a8d6719161f3461a40038182000a3e6c0c102311f2e2fd845a8f8b082477c44159a8a313c20a8d2e89d7084c06a44b18aaa3d5a0edc2dd05b22c5433e827d096214140ed84ea8f87386c65741fd83fa324a08cc11900051eee1818ca08f4f1e9c66547b98e0a0a723ccc5650f320f9447547b586e242223d8c27f053d026603a80988f5b085471540318b1a082401887048df30b5c37c8e408f53259c57b896707ca2b6a3d3cca10ab6330a3d2c5071d4d088e28182228ebf2f9c6ad8c4281330e1404c46498ebe1d8c1f388528437222c44a42098412086a321c6490c851e8e46082e511ad1de613187788f4314f444d479f8a0e4242265c2610ecd08b621a8a6e83f70984265408f83f608b4047479b99d630741e48ce08f331594470479783220f9c4af47959f8a41ea3c8c34f1d81031e06380c9018a2faa3c6d09f14dd158e2b1891109c624322b1c4e51eb912ce2b18c1c869b0d342598eac815b098405641d589de139c0ea90d68713154c1ed81dd07120d3a3c2c15f0aaa3b623bfc603057f0afc2c641cb8086072c0354195832a335a0f7c50903de079c7a644bf868a408a25bc4bf096d1dee021806a8c9319245bb40c797c6031c652456587d20f9c46f456398e6054467541d783a2075c14f44f38aca13cc2b1431b84fe0a04382873706351de6130892c8eef098c13089248eeb09844914767931e1d9c4c9477387522f6a3aec26304c21d7235fc0d10ee1164e36e8f711f6903861b5842b024e116a01dc16301c100de01d8037182912fe0de81c7192d12de64d81bb1975081e2108ba5040e0cfa1b6c5a50a5a0db47664435950e0fa41f38ac8846316f421a40038462000a1cec3c9096d0e6e1ab83c3096d0e5e1ce839b18220e5c602439b87320e6c6d5439d9b4e30241ce8dc48977199c1e383c3186112be14f82d4857b061c39c883d057a065c41c883f106e164c272851909761afc37889e9211620c4410873310310af641e8187095e12fc13c881103c60af23b5c5cf03ca15045b690d0897f09f441684bf0b0a1dac5b382e110411dc61b783fc8ed70b9442145318b6a20d225fc4af05c6203a257c27d10590c861908024873f147436286a9073e28142ae4253825e036c12943b183ce12bc2988516851f000414741998aa23d5a0bec17d03310e1e03c807f04a90dce1d88fa8835b035c1b78fe482f705ec0d6804306e612fc6768203070e229a375c0011e51132e17086ea87970f2c2ad84ca803f007c00c81f687f310f46c4848107f1073e02181cf00d51da685383f48ecf26e41f2899c8ec70fa41f188648ebf220c42b83e510c51d6e0088f61157500460088a9507ce2a4a3acc0b11fdd1ab650c8a1514361ab4509474d92061224242848111d109261248eb70a2d128e1f484a28e9312247a34745880224a22e3c48919f500361c7800c8b4716542e34573951628e41f48a72865714f40f1826305ca0adc21785730dda0caa25cc5a304f612e22fdc0671e79076e0ea81db053d150e28e83e9145d14ae2958e3a88a3150c37a411b890237746ae410385ca3fec71e40a38236114474f8012801312142fd400584c609744ca40038372002431f80a300060014081442f83c614f4131910120e90cb61968ba721ba10ba2b5c56b1c611d0e6fd8e1c8dd70c2475586ea8e830ddc1fe44378a3642f421b473f8a363de46c4470380e6050a37ac2e51c7a1ca433d86210bae15ac38144cb8dea393c72541b389be1332034c1b1036601a4011834c801b0034265458f801a163a39ec00d1a911b0600686c08e7700347034737801a421a39ac00d21391cce0068e608e0b00348144701801a402a37ec00d1e911be600687008de700347494387801a0e1a012c00d004901ae006806a832b30840a78c76813701a41d4809b032a0cca007c361001d02960df80a4803b0074527445988d611620c5c38103151b6e234885c8da7164477140b581a202d22bdc3550af51aee05f8c6c8d07000479d467d80023c8214dc00105350a8600082a0853b000414e466980021be22cfc50d0df913b62ce904c8297141c0a544e18002375225ac4b50d750766006837903b23a4a25bc151022e037c21180071671003e24d800e88f3335c67d8155184111662d18f7682e3014402781710729) (ReplayFast.packedGroup 6 0x25c3d144bd87ae40fc0ee44b59b3212746d040dd80ca037413b8f691fae17ea257ccfb093633ba228c443087a2b4a213ccbf0f7632c21fbc43d10f90f761ee887687db111c1eec44310d90ebe06b83af20810eee40e8443102d05f60e4817d20a909063248240876314cc7db4397870a0e2c1fa43838aae0ec21bcc06315c50dce4fc843d14050a4e12d829286af0fa423383f88013119c2238008868f0b8c5134247848e331a112c22516220cf6221843d16450afe15f8cf8848b091467c431b8c2a364a149ccf119ee126c674425b84b60a4a16dc06707ed0b0e0f48024848f091c66442bf99ea12746774293867a33ca122c24519f5096e24b849919cd091e24b8cc4848b125c67a4243954e0f8c54d41db91ea380c455408b800210040ed407180e2022a120c76310b108be6068512845b03441fd4213854e26fa106c5970b2a27da102c5b308a106be1758cd482570bd47e0412785c2375a067c01b0d7100c647183e311dd004601880111fc6033c09383b504d1049e285861b1cdd033e30c8b7a802300446f88011019e00c42f58269048e08148534011819e06bc0188fe3002209a4123821305a63dec0938ec521b61dfa093c61905260e0c1224011819e00c42f382471d8a033c0188269041a0b442f385eb0bd23f8c0d7825b0482049c71c8cef045a08bc00883dd0f51049e1bc9047106e04ac09385bd1112131a120c0cf0bce17a475f40cf8486033c1208fbb0c2e00c41a3831b035e31540bf90350aae0afc3d682da857f0e043da847d048b0e5c119885510ad090e0678031035e0b6c10a82130dc20e042a582c3077109061a380cf035e00c412286170c0a090c30b85bb108a0afc0ee8427048109161a3824484873e441218f82868f033c0d780311fc60d1c1ab888a868f00c41a380cf06af02c4123434792360b0400080cf035e07741a18429008a12ba15fc0010c2e181439942458582388473782fc84830afc16b40cf8c36033c12085bb1f820b0455c424182fe033c0188c55063606bc120847d0775090606780311cee0b6c18d8385048a1eb423c824085b709a40184241a08a119406780311cee31540d7843b05b60d1c2a882410d190d1e1b880311ed21172122c2c105fe261c1228e1e863704c4392426989d22abc73f845c819f06bc01880cf09d60c6c86d86171fc605fc134431b8062091e7b48b2708b908be117889307ce2b2a067c0310636033c123813d068d033e06790be868f387c16c431b835e00c47f18385027a315416c821507720c6c0b3812713a90c6e018823b05873da44ea426988fa1fbc3da8dd8846733e4677849919f506be01883751fee0fb41c081af04662dd211dc23b048a145a119c4e910323da20d7c2c300620dd47fb826904660fb41c081af07aa11743d684e8835f0dd47fb8fbb0c2e18f40ca83ed07020c6c0d783e104b637c4232821702fe099448f8f0518ee30845f78c4b03df0ba40f78b7686370d242a783de858700c41ba8ff704d208cc1f6838106360f5405882c2863740bc0b342c38f5a09c2134c03106ea0fb47fb898716ea0e947b442658a364094368423386ea3f7a0d7c53d0a762462018c1af0b8600c41198505205e2dea119c031200622140b98b7a845f0fa4449420b988a08bc1198c2283df37ec35d417586ae05d2018c1af0b8606bc0f7803106f22abc82390a11f520dcc70b8db500ca049c29784c7041613bc2bc857d104609a20edc31b0f9100c60d781ef06f2411c032812709de16f4132803108fa17a42f58401058610e42688080806306bc0f78379208e0194277812700a242845578b6f08f614bc2de889f08020e1426a84d1068e3c941dc86f903b612f4018426583de0de4823806509de16f40938051214206bc132847d0bd217ac200846102761f2421c8889063613443e284c684cb07bc1bc904700ca13bc09390a1035e04f429785bd113e0e1409b813b09a21cdc28b84b503d20992257c2d7077e09fc39d42c581a22f52072c28f01c90b0e076814305860efa0f7c8a1035e1f0c1ba8b6f042e106c557822708ba0ff409383a703de05343728c7683df06bc3e18375155e0ff422e8127026601943f388a1044e2dbc0f783a707560e047af8851058a3d3c26290b70af2227c1e88517041205f2162c56319f907be1ba83fd074e0eac1c082c51dca16141e783a517fe07bc25747c391422abc5f487c29143170c0d7489f880210e23dfc14d02d9001e36e80070c9d1b9602e803917de312c67e8caf19be045c36e81c5018a1b92162c3ab0f7e0f5403c83cf016a0b1421c857d04ad226e1c08ec091173a840ee434d884e0d32149c383052506be0bf888b035e226c822816d155e33bc7d488551be219220fecbeb03fa329244dc89b0a22376244dc1af0eff100430c8845110e1dfc212417785d605da36cc5af0db10cae28e832a912b146c51f41b7836e3e9218bc117062d08de2a082368327065c0c946c180021b02449cafb07ca2b823ebc7d71b311cce0ee851307b60114399458985c2230204bc2e70b1101d603a80968cc30b8c330488b9be241141fa48899e1e3ffc21c488381b60fea0d7d045035e22065578fa8835f37c48228dd90f6a141c200817f035e220c2f688810af2055c0988b3b0871220e55783f517d21fba00ec01d14dd22063f381af07060a4c0bf83ba8e87))))) (q (q (q (ReplayFast.packedGroup 6 0xe140ad87350e020b54745846302be08620f5c01d033207ac25c80fd003a066422f8fe7098e360421b85530df110de3cb89e083d7131c0f5419981fa0664156801d007a10dc3de8a86886f00f47f38436833300740cc861b04e6124c15684fd054e040c52a852d88d6151227eccb90486125c65a4199827a03f40cc84fd0a5a179c7fe815b02be049416a83b5070a3a2c39a846304333a34567850f0b1606c40c282190b3d14b640584fd833212e67d6861a886f2a1c1538436868b35ec6ab83031a51066600e80fd033200f413982ad068a040c21bcf651add0d161568273007a2a1c58f8ef683330d140cc87d7055a10da1a2c19909fa0fd42968fe70ade0d1423784b90ada0a9c51b456d9aca125c6b044b9886a127424c82a71ad50d161a282a7086a12e2296c27304b513f607e81990aa60ab427e845f0df113f61398493097211bc235845115a60a9c65a44b9868a1514251c2a714a9096e249825b07d5124e1f082930bce332424d8cc4886f040c1a243eb99d2179c661437385c2263c4c1434584863f9c22f83450bce35546018d50868b35c46b4849b1ac5090e2e98cb08333007407e8199027a0b5c27b824308e20d12121c243156a2cbc0fd89b284870fd41218d8308fe0dcc553424384861f0c1b9cb0303f6268a1a2c13d05ae066400e83f51e661c741b987d306890dce36183f51bca10d41a2c61b1b0d0a1630d8dc483df0b6c818419981fa1ae417a82d70c360a12081c2a714c503f607e89d101fa299c00e810301fa11c4799871d0d6e116452c410381fa040c54840fd81fa00740cc813d02060b5c18d40fd827a040c00e8345090207bc07e83731e661c5c3908e050cae3c04554856d12b50dce1a28103003a120455a813516650d160818615020603f416e8d9281fb04f407e433d890a28f20f7c47108d62c3a07ec10305ae053430b8ccd067a04dc0ad85cd02b2044407e8d7b17fa30ac64081ef18bd0cf6081801d05ae185c19e8d9309022f0466683a516260d1462f847101e22aa4586843713490cf6081861702060b5c00e8ccd1626317c0788d93090a1204573410382060072195c6c31bc904960278124864311ac6e541eb84e633120ccc481138504d62d682a704f60b940f583ea823711440468962820704f408d8a67026a046c08189fd13a6277429e82e508de0cac28e83e91efa18a4498848512de14d41da81e7214e279a081c11b143204d408d832114c214f417281fb03323df4242827b02060cf41b983f515ce33bc0788b1318c90cf613d85e7067a0dce1c5837301e22c2222fc5fb20610dce3b1881913490cf61fa8ae7198603c45898c5c83330f843e983e9215e2642081c1fb0a7a0b9413d8601090a0cf41c58103161216cc0788b0b0ec606644d2433d87ea1f4c57380f1102d0c8609a811b0fad04d608d853308f643dc16a83b5026a280c5988ab703f626d41d28af507ce2264588846b01e2311c76d8c62826b14cc23d90f705aa0ed408d81350f3a27f44e982e513da11ac19e84850e6a279c6a6832112de27ec2d98598867b14f46a98f7d12de0f9c1d289e6826b14cc23d90f705aa046c50c83b505ca0cf409a8b0c867b11ec23580f1113220da09ac1fb026a12143f583a515cd04d629e827b0c01046e30c811b0eda149c09a8a0f13f20dcc4f283e9094a1b2c35b86c302de283429685a50bde284209ac61902361db429384a30a4e04d419e82731b9a363c5eb85eb05aa124c22f83e90b0237040f3876889472afc54e8aad07d2151208dc6190eda128c3d6811a894718643b684810b6a12e42518a97150e11bc6f187111e0d128e2da8d890e561b0c6f184a3153112e630c876d0b6a09ec17284fd0d86378c25c8a87094711bc2514837988e056c630458183f60fa44d5854588b210f42a2411b890220dc21e858109420b94363811b13ad20de4f989db094712042518d88904711bc2358ac0902f226463147efa1be37023ebc46f08d62b323e9c7d315860fa457747d387ce2b5a3e4c47f07ce2532268c43d09a11f1627186ff1c8a22523e1c3e3132d12fe26d85530716145c0f484bf0e750a16142815b19991eee60590a917f51ed630c876c8f5b11ac23789da8a4f11ac2378ad48927173c572849315a9117e2e78a8709262c821a2ca0113661fec55a852716560c8629b813b026e0e2c2a78e2303d21cd439d845f068a0c841d383d68f5300144a9479584ba2582266c5b509991d8e3b18b0c8eff0cac4aa476392b60cac566473393361584041837b158d12e656989e309722b62392cbed21a11be60ac82ca846f098428e8236899f0ba44b944cd8b5a298a0d0c53b09c6133c26681a1066a1f4a249c27b01e2124a372cde713023922370cd8f1902107c6c943cb89fe0f2a35cc61b05091a3617d8cd68aeb0b442ba460185ca2e7c300463d85ae0b6413f818f053d18be7a18ade8b13300469680c5023102ae31780aa823334b46418c2d1ab2046468945858fae34b204cc5070a1a0262223cae7088e2bc2285c50b07e9159665484971955158e2c488ac8aa30a9c469451385ce0b8c4b944d195d6110c573445188a21342285c795159e3f0a02fc06700be0fea282caab08862aa2268cacd088e2b62263c4c7088e10f44ff44c793da110c4fa40318aca00c2257c4af19e913161b78f0e81bb3da42ab80dc812f) (q (ReplayFast.packedGroup 6 0x1052048cc4f1a5a31ec187814d00de02fc70e86bb029e0f041148d0d05b60e4c04883ad00d1047e80e815b1a5a056461280e918f6107c21d830f189e037c0078d3b01b6047c035877b0d7e343412782350f0d0c3e7fe8cae823f313c1a9837506de0da46a08d2f189234cc08f830f0792107419c869d0c8a03cc2a88769850e01a20e7c377039d03a607481571e6919b61d485cc8a4b4074627444d80ce085c6a28d47092e293a1e2c3c518250a0e208844c829f053c2928282897312e436e45298a523c2c33681fe8d7f010475a43d787be1afc1eb476384e232823afc263126905f60be81c903a22bb23a2c5910b5a236a35ac4871d0d15ae35a8cd6899719ec310856b024d03fe265887f0f520f8c4ac825d1341029e05380fe88af3c2c131845681ff03fc4c442c383da0b0a3a1c00116c1001600287750f5114ae28e852a8e7b3a447f846839f621a0a295c08d0a5626041d04737854e0ab4121434f869e159a126cee510a102e605c824d04911cae43d88508e0333ec3808c768e230344764470182a6335a288c51121d10ed628883b4897f144425f40dd8a220372285c5110a150ebe28883ae892b144424a40758a2201d237cc5111095095e288825684131444104428f8a220a3a124c511049119f6288874482f714440bd423d8a2208f2059c5110165190e2888bfe84071444101405b8a22016a1dfc511077d18ce2888a088c03144472e40818a2202022f7c5111cd517562888ace874b14441d245d38a22429a2e1c51120bd16f6288867c879f14441e740ed8a2203b203bc51100ed138628884e080f7144403d45178a22145a2c6c5110b19162e2c8859b164516262d6883e83af075c835409d813a32fa11dc13d105905a61b2816883533e3c76e40d58b5e027e29d8632813b027466440618b7a06a439b876e8037027c06a8061003505561c590c281970b9441640ab8a22085411d409d82aa306200dc0cb013a027c127801b0155161e08189c28aff120475d41af891206ba2b9c47b076108362c8820c840f0d6410345118a22161c231857f024a15cc2bfcb6b0b862dea2b9c70102d9154620980f489a7015402783fc89a3232c28243ad9f661ec40d541e19a62108463c40ad815a22a2018c03103c10e8e1d18635075912e67b88316896b16443e244478b421ec40fb4223874e11f210ec4d1088d0676111821d0f4a38dc0ce44338aa222d2201c8d30b5a235a1d6c3a308aa09dc019433386d20cca1a6c43d14c50d261378cf4868b2a1c7b2895086670eb4808431b896a367a0f0c799121103f600882728133303c50b4069855a0d1459e809901fa01a41e081e10636106c0a6815716260564774834d027a1db416a8fc70442382c1998ebc868b02640f08ccd027a0b52034c06903c20c6c04c80fd08360534589815702b23ba47e384310eda04f40f78fff05aa162c6ba8c5b18fa309c5fc8d670dba0f1c03780c321e501a604c80fd00d23f04201406982ca058c0f0809901fa05341a290db1e1a04ac13882d500d10d1604c840283c3026418d81e10afe03f47e08535029a10cc7fe81251f8e055c0ac8431068a0d243b68515027640040d88fcd08be162425c87d0868b03f404c831b08663f1c0ab843103c22c4c7e0857f003a0d143b68fff1b5a134c6af45218936359a219c0fd01320c6c29a81e11f8215fc83f84030a2a335c2908cbc869b316c5fc8c7d0e86309a0f0c15b027a03f404c831b03c23a6c1c585d483c303f418d80990802100c2dd8f0d03c2058c219843906d633342f4834c8807007467d84d319790d1650b82211ab10c6e09e831b02ae026416b8ccc8637202c2e983450ae6026407e8fcd1fc63ff47628e7106362f046ab8c8118be363c0ac8c2b0f1a003c26984031b0d174e5898573901615ca2cfcd7318b605145fc434590160d122c0cd9117fa051462f43458b0202641a2459987523ffa2c5cd8f18be35f420982208b0315cc48d8099006501a66408c2b1aae34a46c987cd042634441e480691afd0d160ad83448ae70264666455b9b46367c24d8d988ab3126c2ad8dd283233fbc0c8454987a215622a2c20b1a5a343411a8c24869b10a41a6452181fe420228ac7011a9a1cf2269d081090a084a080cd4b02023482267c04506221cea25cc0ff0ae5128e3bc8a8688070e9422f4221894627020c8c1e7032208821e1c96d054e261204cc0990c310ed62148eae83d707ac40042138426291a0f5c3c3078e30ba084c0d1021106467ac84d3049d04261e98f24820330a463f87cd1a1d03fe17284ce813303f404c80e58aa63eec1c5816302ca0f6c3e0861b0cea432a04cc1eb01fa026430d80e50cea0fd40c887ad07d503962908a6e813307ac07e90db0b76186c07f810102120bd40b184030bc2179416a83b501da1f042008dd90e8a2abc79780e50a2a02642a444038ebe1f0455786751f510426080842501f9040630d85e701fa16ec07f81eb055a32c425180f181e2310a07fc10101fe3dec08441eb81fa07ac0ad8fba832310dc0c841eb82b603f42dd815f167a3f1c0ab8402833309cc67a40fd83d603f400e803d0332272a10cc643062d07ae10c861b03d6179c00e8199098e09cc678846b1381086630d81eb0bce03f400e81991fce086422f815b1d1a10dc3d684c70fdd086607e861b1ffa04940f585e7027a) (ReplayFast.packedGroup 6 0x13ec3a34105809e01541fd8045007e159c027819b008600fc0298617020a39b413b824f04150416027805507f6087c30b873909a605ac03482dd0ea60e94082421f824a185c666420b801e082c3ae878a83370f84027805507f6134c14c86810e7201a40008381008a29c416f813d03d6066c10f8e5283371ce40cd88090f9e1e2c40382b18bfa1fb20cdc01d056220343ea87930fe6066c75242b18e720ac43f287f1069b11c439f42b18e7211ac1fc87c70f0e17f43fd429989a6013c02a83fb07c205ac0288045002e005401f804100a61d4c0a1801d0582159c3ab862d1f5a0a643a7843107f21d42082c1050e8d05c62b383fa82d705c40a68051009e05ac158417182e20114020862d08621a041a6848f09061ffa1a6c7f509121ff20b8c045008218b4218804f00aa0fec1b3834d06da05c43fa436d891a120c3ed4367809e01541fd8051029a05ac02280410c5a10c415b434d829a0d9c3f1848d0ff90cbe25d87aa856f01140208ce318ea33cc1ca8e9c8563005c00a814d028600fc0208cc905823fa2157c73908ee1d3a152c44308fe33ca0b8c14d008a00fc2b381710f550a663aa84690e9d099e6e885a71b7509761308804848f164437f872108a6091c3fb84b50fb1091e22187c90ce21f72101c2b70dda0ac20b8c045007e05c4303875108fe18b41378c3682e3121c0b841f7881636c20f5c05100aa117435f4105809e014c1148261020906ce29f89b6833f07ac359418b84ba206a0c0c795135d047e130882080eb34dc03a8d3881cb126c24e8d42815f15946534075892e34d2038c5e5048d007e38a83d68037007c5e590db016215e42d585b900e2047c00e807513be006c41f8a81128a098c29d851f03c601f451b854b0caa0fc41f083350e2a158421786f114f238cc0d9407d9e2e17744d6401b8aa6007c86d82f7179616e40388273023e277c03a85cf003a16ac03e851f055e297c41d8443015e006c519808d08de1eea057c01d003e2f2c2dc90db0aa63f8403880750b9e0bdc2d5807d0a3e0abc52f8443023e09cc4ef85790162152c1c085330caa0fc41d7871503aa0ef421785e714ea13946c6407d8aa6007c86d82f7179616e4038811f13be01d42e785ab01622504157851d0a3224d432a871506d901d608f801f05ee01f403a89df015d01f641f807d144502be408893300fb15a4034407580e2007c5e585b9027a37a48578a1f066a0f84131844c80e329b400f8bcb1fc20aec08f8a8721b6298422190cf0b060e2c857846304e620640cf847b08be331200fc01f00d220f400f8069027a0d3200fc071003e047c2a9855101ca0e2c00e8273040601d403e8985146e2954130846f054a028203ec07d12f629343eb82611196028203ec44300fa25e4515826108de028203ec44308d601f44ba8261014101f61ff85b1088614741f490d5094a1b3436586c5098243444bf4075905e20cc4108835107e14741f484670b620ffc86a90d110721304378407188aa047c41e827314a62a1c530843f003e28d44c18553027a0e2c510820305c201d40388943011a09745f9407585a635e40ad8cc4803f047c2a9838109da1244139801d0406007c4c18a53107a0d14235847b175601f469e401f8922000408f801f1f1e06042a983810316007401e8edd1ca6000429985e700ea0a441de90612031007e08f849109da007401e80010302154c29983810a2e062c14c8f15097e179c1678267077a007c1f88715015e16840fb8447004603ec197806520e112fe08f84910002394a14cc11f20921242101c0011ed209c45aa820305a61e3c03b8298892306042768069055a0aec1398833107620844128835107e138c130843f054e346c6b683b1964e1c9a15dc0691079060608f8533097e06020f4c19305a613820c0c11f02be0bd40c085530a660e0428b807f03ed060608f815f05ea0b7c2dc85530a660e0428b81df031606040f484d709ba11ec78a83b107c2124427a82bb12e624cc28f862889eb19fc70286c50d0e13cc26190b2892328844c18491128513b633a811e889b138c06a869f09e50d36410882d107e434c4124315862a3cb2183c06910490a96465834d14dd047e2a9844d1e4607cc54486b905ee07cc2d48a5314c20b7c2a9859b07fe29b44c18a7f08d23e6c0f285b709da13d438e8723139609e435b8625151a03bc1c5811f054a0c1a08fc29d053e061c104811f1285154601e801c8a530004382858c8a4b14dc0f4851688ab154c226c0e51cdd07ce0f9801c855f068471986f101620abc45881df116510be2978fea855f12a429d84e303421b7c71982af0de20dec48b43f791960fda20ec51d07d21c945e4441599e63a246df43c799a23a146cb43ad8a7a147c13181e3056e10bc37687328737070c0e3855e86734344410430f85d6289a0bbc3e902ed0b6e138800e852b144424a42358c3639ca0a7c2e50da9047e12e8528820b09d40074091852a0722007ccaf02da32bc6a3852502b230940488d3b078e21740078d41026203a463d830f029a045c06f839b1a6601141b5858f17b22fd470e863f0c9a041420d84548123056c6968159184a003c6a08131061e036c1ba877b00d6343412782350ef9003e0748c7b029a107c0ac815b184a047c094812f189e1b74007864b0c9e34ec31b864101222fd42268b5f0cda))) (q (ReplayFast.packedGroup 6 0x76443b8467011e223c29186a90d9a25f2047c01d10ee119c1be853f073e1cb42c486e8801301d40d0801d1062023c43880091121023e86a89e910f21ebc376407580ea179c232883103fe0e4c1fa801d17a22f341018843039212140bb808f0e59080e00e85e7007901d60ff839307ea007441f80fd00ea080c07e82111b7a232c40a4211803a119c40a407581fa00740fc826305263ff4738807484072eac156820b0ada358a0d9c1570f81023e1be853f0a3a1aa435786c50a020e841e6808f036507860f08d3483ff0f9441841e39f7e1c5c6ee81c983c60ad40e481ff0b6620ec09e880f1e26135441841ff8a7a08fc71e41c98a7a14c40e48e3c83c720b41728ff1107d0766537848510cd0726175823b101d061e41f817d8a3e098c2d6817d03b21fa41748239104105f62728839048e13742d6851f04c614f471c818702fa032c71e872d0cd607fc0f1882c82fb091c27184e509ba16b413181f90bee20e441d82031c723b3410581c90e7a1bec16f8a57104205f410884d8848f091c06587451081091e4208745047f04f452b423986262104416851f04c616b43f482df0ad2147c13185ad06461bc43618df71049051620881451f690796172890a81ab0b4c4ab853503ca170c06a42378c621c1c2d1420b907e0a9c4124203859e068630c8e0a822b080c512801d022a082c2d483e903422acc241847f11ba005c42741a1822a007410585a904e60e4c0d084d1046e0fd47448a1909060e5c40c8e81114a098c65341a1822a16a428e839305ee2d9c0af85ab143e14ec271855d0de238cc0d086ac846f0454139801d022a13440b68ce684572aa424188d88417045400e839304161d6c1fa8a23045613446df422b822a09ca105c01b14420e4c00e811507d209cc10584d10829082e5598415087a2aaa08ac1150aaa436c2dd820b043f37c42ef85e304ad082e10590db003a23042438a1484170e4c1fa875b21b63c62101c5d10c3604567f0820308360e4c10f816d003a082c7868115047e1d04257421f94463c3450f84e30305082e0b68cfc84073b1450c4201890e127a0fbc26305b507b600e83f707b907ae0f6838d0a2d042e2dd8f2d21320c547ff83290872042c86641e9996203f427e41e58a1e181471441df80d2188a0ecc53d040506a600084f883470a9c17186590831066e170826109961a24184419785c6130a03dc50f0a12034403d419384e60a4a0bcc5330929005600a852882e700541614171802a094a0b5c0150a29022e00a808a829700541354125802a1ee2090c01517b1041600a81d8801b005400640f9802a1cd206ac01501f1027e00a86c0810700540a54077802a1cea035c0150e09019600a86f280ab00547134025802a0092029c01500d5011646988c700a6232421f83ff0b62010446a801d008a230c86a846707d2233426090e2808b007402a88d3118e014c464843f04e6010446a85331c46077c02288a304c6019426e8c53047205b4653406584c6147c386870f0cd61b1427983e10402020c2b940458082235429985b911a6154c1d28601115a011446090d303d222d202ac8d3118e014c464843f04e616542a988cf09c60944837870f11461b142a188c3074a1804456856305f209846ce83b11a55014e46988c70b2a010446a85531f76007446584d5119e138c2d7825120de1c3c45186e30d8a14d404f8543066a230c44d865507e61be2020c5d10081013e2c8851b0bb61c74361871f0d8a1b8c254853b09c61b4c33885af116242d4027839b0aba04841bd90430a02197c11581790345014623b88c68083235430d8040809f14ec271809f1f421572020c51b1d3620ac78688c90226234c23288cf0b2219c42ed85a70e3e1b8c06a403f8c36005e00b815f05be0bd417b854d0b7201a401f801b0eee24dc337825f12ed00fe00a853505a6064c0f4803f008a414c02086fc808b00541c08e230a4a010674182c2807f2eac4bb8a1504c20794184868b046e11ec514401780d2005c00d804121b609cc00e8a3d148e110c2718045126e0b4c01f8d8c808b41bc2ca8a3a8083005c00d813d008214ec5238977142a24dc27182e120b1010e7fe8b3d09dd010603482d3007e006c523897709c609846658fcd1a4d00fe00084e7035200fc79681970dce1e3c0328076807f139c0d48f4a802f006c521401580aa014400a81eb007e005c22d812504b6007201fc01d0f6e00fc022801503ba07ac0218273009e1fec3f0847f0081013e01f8045002a07740f5804f0fb20f9c092879a809f00fc022801503ba1ce423881eb09b6091c027847f0fbd013e0f58273007e011400a81dd024a0ada020c015008a00fc02083e703ee0f12021c7b7007e011400a81dd03d61ce402187d90fc60d343f04043802a011401f86170975005e0228015007e0774197401580a2013c0b9804309a600540cd816b20fe1afc3a980111f5900560b5817109a6013c02a83fb0702010c29980150c861d1c3a8875300a2014c0828757003a12046a9401582e2005c00a814282e3066c028804f041504160278045007e01540b84043809e01541fd81050d02010c40487cf100e05ac3a98739008a37a4158878a8087013c021819b00a2082e0b9907e8087013c02a83fb020a1a040cd83e102d60144021803f00a61d543ab874b055e146c29e82ed04ca) (q (ReplayFast.packedGroup 6 0x193c32980db009a0ccc32286a50b2612e45fe8053089e0a1c33182a900d2384c6ab4029804230ac0438d8f00da32040428c5f06b20e746c94007804230ac0438d8f00da32040428c5f078200a40158d7f084243b4003402b87820084615801d010e363c0368c81010a317c06f83691b261b8487684970026364432786411c3a085c5fe4029804200740438d8f010a317c0368c810882111401590ed0b25008600e80871b1e364c24d8d8700420d4c1ac8055045900860438d8f003a364c24d8d8701a2125c6c88ccd00da1b84640808518be045c014803900963af41b783a7052e00841168fff061a187c1e088e71afd012e0438d8f003a364c24d8d8701223adc24b8d91199a01b437085ff07820f4c1ea8d7f0862012c19f857b099235f41d3801e8097021c03686e11b1e32040428c5f01be045c01480390d3a1a6c35186450d7a194c07a844f0026012c6ab82a90c3d02460438d8f003a364c24d8d8701a2333403686e11902021462f80df022e00a401c814d0026192c327864500a60a8c0108d7d1d7a0d443b480f280430dbc0104053810e363c0368c81010a317c06f8117088a00ac0794021836a00840978052809733340368c811b2643b40a980cd027235ea015c0871b1e01b4640808518be037c08b804b06c20d741b2802b1b0e35f46ca8ccd02e2355c08386510c9619dc32280911d620c5c22482aa81232f6c3b983a70b01021e66687bf012201b4640808518be021c1b8836b1afe024c36e84231b25024e6be8d8700da32043278695170e364a048c375010f11740988ccc810b4074666406f8936364a036c0e9199901561e98d7e809b3af41d38770808f07e40fb40219aae07040108d08805b0c0c00740219aae06ec0e181c71a2234a40108d9480570d641ae8d7f062235f2005cb6902da05340ff8b6300aa2d6406f806d176e011c009864b005a2ec402684a900160f041038bb31776021c2cc8b50801712ac25681ff16c601545ac80df005600e4005864500da2edc0168bb1009a0dbc0d68b51028a01bc5dc8b53074e19ca036cb69010a01b40514085809a01b45a980d101222ecc0ff8b6300aa2d640168bb106de12b425584a907822eec21183410d421a8c33286530dba05340a98b6910f62eb409882290496014c0d28b8c80db07fc5b1802b00aa2d6406f806d16a202445d98bbb017e0f24042409180da2d440268bbb010e21ac5b4408580720212043c1ff16c601545ac80df0056013401c83c107a62d4c05f808580de0544042406d809a00b45d883a916b900867c9802102f5015680e8b68805700b45d8804d00522d640158b81004e2d440368bb701ae0ea425487b306de07fc5b18599013613147cc8bb300aa08c45de8421173617043fc406d81ae0dbc096809b00a501365b4802d176201345db837100da106c7e7406d83fe2d8c0168bb1009a2edc80e8b5901be00a45da8039095a12ac3df86dd0c96193c005806d010e2ecc7f68fff0a5e02440498b51212e01bc051c5ff16a5024e0168bb1009a2edc80e8b5900520dc45da81ff16c600e40ec8121016606d45a980c3054502460168bb103fe2d8c5da804d176e40745ac87bf010e2ecc7ff839306221b7432586370ca2197425684a700960d8c5de81051f262e3c5c0818d014a07e47748b50810f12ac254817480db04c40368b53019a069a026cb690f7e2ed40268b68808f07fc0238b62809b06840268bba810b12b425585f480db00b45d8806d00de401c5a8404d83fe2d8c06f8361083e126c4b888cb014500b6016804d176e06f45ac808502522da2042c04d176e00b40de8fb116b101360268bb506ea089c5b4404d8956129c016835b064a0e645a88393110100b60168b68808f107c5dd402d8d2e19940438085005a2edc20981a0805b1a5c33280870d1e18e434c8691005a07fc5b1803903b212b4255902f176a011c05e80d9019a034c0268b8f16a62d440dc81c3037e024c0378b8d17362e040fc861d0122037c5ac4047a05e2ed409886970cca021c348869b005a07fc5b1804717662e1c5dd40478d321a5c0ff8b6300720764254836b0b1e06d402680c9171e072c0e88b8d008e2e02043c4a906ba0d6c1af8355176e2ed45de8bb30262036c0e78611171a06dc5c040858d32191c34986b10d221a6c01681ff16c600e425684ab095240745ac80df1f6a0c5c30e828700da01a41018b5100de021c0428b530bfe03341e0833b176602d45dd8bb507de126c8708bb68407407434c864703fe2d8c5ac8fb5005a00e418b828700d207640598ee916a638540978b9b05122e041078b8f0386030402641ff81d22da20dec35d0956129c2098326837306e40de8b8f020a2ef20eccb6901d22d8c08b81a1a03a2d62047c2e51ef901d603a839308fa20cc03a81ff0726023c1fa8284811f0e4c36d801c80eb20c40ff80750012023c00e81a121aa20ca0d0c839003a0df429f85a51fea11941cf867f0d9a1f240d088cb094906864368e010cfa203c09e827921b621240938820811f002403a883106fa14fc0ff851d07260fd400e808f111e3fd4232839f0d9a3804407813d10ee213c6cd887d21b62084130841d0ed62e544e6810b04e1023e00e808f0d52148c43b408f803a1b3443b851d08ce366c2918e0110fa1aac40785bb0dee2d9c19c4009906207fc004889d003a) (ReplayFast.packedGroup 6 0x1a41e08675029d05060a08153026a018446582a704f6173c14380690b2e434c41090db04e620d42d883ff046e2e8c2b78b7082a704d414382ba82830a1c09a806910650186030813d026901860a085ad054e0a1c09a806900c221242d187071bba07244264061850e01a40304141850e050409ac01d00cb019409a815302e205d433a80cd07ea192403a8f19090e214a0bac2a704e604d4143816d055a0fb465a4171a0120a9c0b8846502da05420b8c2a7026a05b443a8cb71196259465a867504e5054e4078135850e0ab409a82a702da054c65e846b03d223f20b4c587042603360668df11d36177c33e4153854e054209ac15302da0a1c232846b08de04d40b08a2b113241147d68adf04e60b44842804882c305b45158899070a199c56f413580ca121c241813508de11ac2328a2b208a068c115413588de11ac2328a2b208a3eb457382c11d19019609a815308d6119430c806482a705b414382a7055a05461218cbc826b210c15381350912377a09ac135054e0a1c407806902da007430c8007197a1db42d48b1b163a0ff407e84ae829f035c03a8826828301a442140d780ea216a030c40d1065014646b806100a2203a030c53d0806234c2c8851b0bb61c7c38b87210d8a377432b86091fe20b7c1898e250f46137427180d7119e22b44078141027e0184464848b118a0e2c32183830a5e228c6ed88c2828b0b54003408b811601a40a1408ba1ba022c27340b382ae0e2c26a8e6907b6154c30c8fcd001e010c7fe814d02b643940d887d1016615142ac8982802b3f2c1a184010276005208ac11512e504e613f8c57031e0a6c0e68742826301a4105412f852223440c2412d80020a342c641298f4615542b14121892a0b2408fc4610a2d045e0bf82a080cf019c7c78682820f11bc2358a2a8013002443241059be2178c0b540f584820072062ca87107a294c545846b07b22912013c1c5004e03140b486ba81e711fc51640e9807e2a9206fc4810cb502062ab808080e711c478386791ed901b653b8a6900e629f40798a7b01d225fc03688cd008a29041f380df107201a400082d301aa287417086290a3a394c51840df80e629f40798a7b01d201b40228a4107ce23344bf8541127e39ec37786a71072380c06f8a3081d303cc53d80e9119a01b6036883881d301cc53e8a7900362d9c86d8a410b722974139844308fe03a2079c07314fa172401e40e994f229d427384e31b9d01ce534883901d2377403988cd01e60b9409e8a1c81e7362452e8f471cbe12147958a7481d317dc074847108de03cc53d40e98e2e17dc3688a7b01d223340bb80f38f6a28c2074c0e90e5204f450e82e51fe229e2074c67b0e2e1b1c343806900021b4453d813d143a053c172893f218214d4169897f1ca6079c51885d312fa2902039c2eb0e9101b60a6816d14d229e40368a5d04e6120c2218cf280db05340b68a7914d203a433a8a77146200f4237806d0e6e271a036ca6914ee00f433a8a310b7610040a6816d000216f4069863300da221c0398fff07ea179c66040e994f229a453e84891cf2271c53c8a7d0b5a29dc0d48783127d037e534847b0cea297406f8a7d0036290453c8a5104e611fc221832081bf01a4299847b0dd628741d68a7681bb31c460d40db81c600bc0e9829c816b01e405a843081b30b6400340cb8196210a06bc18309ca2332069c5bd20360052066cefb00d9032606e805e818312e43b48592817f07d40ce40b38e361e0454340a59ade14846ba40a384362234543409b8c06001a031cee5017621ec03187908127118414a409199a2171466a40899ef20722043c2ad1ad501ee2dc8483011101b674d85530b76115410f406580ca1db45154065872601942e6806d04660072036c06507262d72032c07b00da14d42f685f305a20e4c00280691dd6406c0678331012211d404390171cc62dfc04980650609024e29a879f0e610246002806900f6215484982210b3d021e42a807b800a2262036c00500d205b40028899072637fc3858cf9000a01a40b64005800a00042f685070be20b3c562806d05fa056c6ec807b003901b60008add0bd901561388085001d014e42d8859102605f442f400597560014274805301ce17c456284eb1f622152002c05300aa17c41678ac51756003c03680a710fe3684237800480db00042f685090a06095400e8ac500da09141628232810b208408f818a80a717c45d58ac5059e00042f68055003a01b441e8053002201ba036c06d02d901be122801c80a720f400e806f00a600a41d182bf1d02003c3ac811e80f709143e5823280db2eac00085ed158a015428485070a0617c41678ffd1ce2117c6ec8fe702b201b2037cffd1ce23f9c79f883d001e3dfc13183ba80db0954053831a80ab00042f685030c19014e407866119ad013613681808083006c020404580360112025c1611d51012612d84ae807316f455c402b80a22352014c075105d004e1ea824900f60f3a003cccd000e008461580c11a5202fc5fe80c31b0e012405e80871b1e01b4640808518be037c08b8d930dc243b400986530d4a00a46c8837f041e21a40268eb1097100a624b8282804305640b64007810e363c00e800700de361a003c021185600740438d8f00da32040428c5f01be045c00380291afe364c37090ed092e004c6668d910c96)))) (q (q (ReplayFast.packedGroup 6 0x6403088290cea27641fa843708de0fac6774033803a00bc01280190066120c24389e700c22bc2019c16d005e0094019882500c209cc0a94033805e05b400e8cc900363354018c1df0bce33dc160846f08d60582017c001004a006c00c816d005e00c401984010cea16ec00e888707ea03b40a1803900fe01e42f385e318de047c74c8605012100ce012816d005e00c400d8019006614cc23d838502ee044c2aa8034806705b400e8019006500d617c80bb01b900c60008019059e09f486780d51f5a19f413880bb02260fd460b80ff096500be0b68019005e0b3c13e8fad07ea186400e8117095d00be17e816d00363eaa012c035004a0194017800500ca00bc0b6801d003600640188533070a09bc1398493078e1bac3028176806300bc0b6801d00320fd40c9402f82da006423d83f5006209cc0174065800205b400d8019080219d42dd83f5006200e406985bd199e01fc44386050bc6047a01ac80f02da00d4012801d003222e44e688bd007a0f9c032867507ea22dc23783ea80cb22ec13982a4806b01844694025803a00644078025006a23d448e8065117e00047298c6911ca11941f189011196129436686a903b6148c4899099063e406a01ac16d004a332400e8019090a2312012c16d00360064012803500ce11ec16090450e9a3352033c01d004a203c033846f1185019e0b6801b058215aa01ac025059e22fc030891c804b235c0b6801d0036009424282fd19a9009600c88c48037009400d817a80670fd41398048803705b416f8025003600640198273155e42e4764809d0ac500ce00d801d00323eb41fa8048805f09bc67340258032006c7d683f505be05b4012801d005e09f408b8048805f0ab400e8e6702da00647d683f5005e01245578f2f1f5209d405f402f84e2109a012c01b0c3243ea00dc2df0032007401282cf05a205b4156801b0c321db401983f504d212ba00dc16d05be007400d8fc1005d006e01282cf055a05b416882df003600742f385e5084a17bc139827109fa0c0c057402580360b7c0bd80250bce3a2c09485550a25009600e80190eda3f041fa827302da12ba00dc2df0a1a006c2bc80010bd2178430782ad003a05ec168816d048a09a4019401b8a0e0b7c23085ed08c200740b6850d072e18641498f3904e5006601280350bd2179c2f5801b02da006423d838b00ce2abc1398f2f01fa1354038862b012611740768133085237ac1ef823d006501c6139843b0a72155c5ea8a8714fe12f419a80e1193a1b64126890e80cf009400e80350bce006c0b6801908f612bc2fd80670a9e155c2a483d51bf22144218834880cf009401a838b003617ac288801d0bce05b400c82fd19ae1e8c0d7834680c717ec2574027804e33f200dc13d003500d600380190c31006e01a8307003206a401280190c32006c2f580068037006c03181030036009400c846502d6210c17d80f11041018e012801908f60e2c30c845f1cd2015200dc025003a006423d838b003618640318ffd1f8e117c7388e69001e24bc0a7857f009a056405940638032186400d8025003a11ec03184af19ea0dfc5f7811b199a17ac0b5802280c7006430c802508f60e2c5578bd51cd2008e053868c803700d418381a90033006c00c401f83da005c1a24019819a09cc00e8035078205b400c84c719e60ab465a8169090610ca00cc553019a009423d838b0002006416790cf01aa025c033801f03aa3b34334802300c60d3a00cc025019a00740b6802f0bce178c80d80710002154c23d838b019e025c24a801f003100be139803d068a33d200cc0e30502006409280db005e3e3c76e8f4c812f154c01285b91e1a057c07685e3024101c60008553019a009423d838b0a6a206416981eb0a2e01ac0b9840901c6386414e80631f0a3e3c1fe8388804b00d41c58071020a05d480d8463019e1024012870300f2025c40c855702aa05e474082fd070d025e0b682ff012e33540be8bab04e2328c056887f091224ba0bec82511321c620bdc7a305c60c3a0bbc463081212520bac071006a0c1c0b8c6190009041609e816d00e237c430c827300dd01c66f88def1d1a0074139857d003605b4038829305e615d4160827110f6044c0578c6f015901c66f78409105637c4139801d0aa605b4038849481e30ba42b54035806a01845434035850e0e2c01a80f100d200740ba8819027a0b540a281771f5a0414131875f02e220d20bbd0af1bd20da41c5881905aa3eb48158e81194105d601a828701e201a4410813d10860724394867b179220b20b8c81f06ae2052078c03500c2186407888d2820707b40cc40f180c229bc0b682870b8e22643c48c4a806b018414380cd0aa609cc00e803d006a03c40b688d31132054c249804902e20ab408181e882e30074030852d09062aac664862f05a20eba0a9c01d03da07c443e40f180d204f44274035803609ec15a801d007a03341398061050e0e2c0b688d3092622640fd803501e2206441089a90a5a26c2078c28705aa2074078895c829f09c42518619001d04d687f8614810f1674761872108a63804523407d84c614f41f4807d08de13fc2954035806a3aac0cb4061826a04f41538141050e04d4034801d029e20d4139844300c2211c23f808680c304d400d8060829f0504143813500d22134030814f0036211a0a7d0db12e6) (q (ReplayFast.packedGroup 6 0x4d2032c00503e50186002907280bb001411a405b800a3a3a02bc0050445015600284f680a7001431e404f800a218a026c00500ad01260028f368083001430d403f800a185a01cc00505b100de0028af2806b00144204033800a2a42018c005151100be002847c8057001416b4029800a00aa012cdc1018630e200dc01d0032006c7cd871d0d6e116441f401b80323e6c195871c803327044e6801b138600644e889cb138a001421f89cf08d2103c7938671137e1c744e480450aa601ea00dc005139a27044658307003a083445a89cf08d2272c33889c909aa08044df4019937a00144e78307116a27141778824802f001446a4013800a0b72006c93d128600144a3881108e2004c00d85cb0ec21d94006855309aa25040278944802700144a38013000a252401280191266251c00b87171bba38141d94019800a00944998019127610044a48947090a24dc6f784d508ca08144a0402592920094244813d114500960028949128e24e436489448033106c00c401b800a24ec4a18947001a010424189450b2220442388f070cf21bfa00cc949127624e400289470566250a00bc5d91eda2512006c937001a00144088017029a251c28d84050e42114c00c89210f92251200cc005128e04f40cd8932802f00144a3801388e22042006c005126e0f9c4a388a3001a1c8422986b5102100360028947102211c4368400b800a0362004c0130171001600d800b0bee0024034800d03520012006c01b001201a400585f702e1001600c801d002e002400d80050cea01a4012802f07ea002c01485e70022371c677809f1b8212147fe8f3f008628a46b38dc9001a01f42e0894e805f0f9c1f48a288053002c2fb801f8c32001a002c0250052002400b8005003a002c00c801f0a6611ec50c853d075a255424283e7011e11ac4ad401f8052002400580170a7a00740028019145a1f4c237801f0dca1214047894a8053006c00480690016005c29e801d000a00645d5846508f61f4c09e833d011e2862004c005001220d200fc77f1541002600e800b002e17dc00c867507ea192400484850ae1005e00e800b0bee00640624009801617dc00c800910a50016002800b0bee186400e848108360064139821d1ba1001600585f70c320074240841b003600144ab806904e607b46e84005801617dc30c8019002e0fd400e84811c961cbc2298edf002e002c2fb8619003a120420d801b00a601a4002845108ca128200bc00b0bee186400d90f1027a0512006c2e5001a24dc418882302910036242854703ca0f8c49c8467011d002e00e800b108600640068edb001a006c09e801907ea0e5c3f3850b08f63eb423180af0b062d9c410808504c20b4c4268a8702822092006c00d00320134014883c801b00344128061107d003600d800d12ae3f8402a400d9f8e3ff459e801b000200640068e710066005c2f380f920c209fc33e8835069600bc17b815d003d00be73881570bfe1e1400fc08503c1005e80e90e50579003600d800100320b4c72980f502b60b4c0af8043076e028c6c2400b803600640348001005e04f40068ffd1f8e005c005801f006614d41698bab1ca600c44b5875b006a3f3423084b0806b05347ad815702b617fc79f837303560402019cffd003600640198e71006a03fc17b80210f0900d601a84650bce3494050403581ca34f424c8d3e803f006c00c90f112ae3f84738803e802f2cf400c88828017003400d81b3001a006c0058033002e0d1408387ee802f007c00b40339dd215ca00fc1070fde258c3728450801700347fe8b3d003601a4000853505a6394c018896b0066002c6c0801f068a11441be851d0ed63ae42588f5b07220e3c0418f3f029603dc0924033803601a45d5846512ae00041698e53027a0064074803500662ac201ac47f1b7e10f42824033956628b4268811521b227c2006c01b00d2000401982d3006a330c00d806900660b4c29a80011ca625ac5d58465006a07e409e80190eb601241398aaf1e5e100486d867d0b76042c13a863504f203ac006805b02763ea41b981ab065a022c65081511612017405b80c7006e326425b8cd90f4e04740548c18806700cc1f08039009b11ec33a8192807f03fc00740398066006400d810707c20124139826921b603fc3b18613001d00ce00d8069003200cc01c847b070a19d4878846304e604dc842805f0a16160c05780fb16ce128c0268adf088611fc678803f08d62ba201cc01907e900d600c8e5307e900ce00d80690036330c024827301fa100433a90db0b7637fc147827103fa250a018c01b00d2000472985cc805f006401780310cea149c51c8a4b08e6380a018c02f03f2006c0348001003209cc11280311ca633147b98d8b17f602340798aca80630064525822504e600c429380330bce06641398225006200bc0fc80191ee607bc51c808d07c6301a019c01920c233c459e81ef00420d2c0cf4031803643e4034402f803601a40d48948804b04f400dc033003a05b4017802500360184412803519ee4114083401b8032006c018847b01ae2a1a018c01b02da0094019801d19ee411442d846710ed006e017801b02da009466a801d0062332201ac02502da39946644025806600740b680250032121c244803510ce2c1433a8ac9150e0fd421a846f07d600f201ac025003a121c019816d005e) (ReplayFast.packedGroup 6 0x3f34287854f001a101c1a183110b7e3fac09684e700420292006c0051f9a002409d815b00d2186403b806b025e02940218020801305b4002c009000a011c30c8012801304f4002c01d00660104007800519f6120c006804d002a21443808711016a01140048ed514c50056020800f0066007400680151bf2018c763805f07560202006c00d19dd0056002887b0e5611e46fc811306023a6c02f400f8082003c0b2801519ae01940534015801e01047f080b1009a012c020801d095e04242188017147a00d467d400f8082013400a800f19e9005600e8041009a12bc01e8137005600ec0918cd71f82009400a842d1bd2029a007c033003a010402684af007a2d7c2308137001e3f84011400f806600742578057005605340b3801b1e5a31dc5f7802505f608a41d28e090bf60da40a583fd001e0de40138c20807b00cc00e8041009a12bc625803d0092106c0278c7700aa303c1d38058809f01040268033003a12bc01e816319ae00bc1d3809880930104026801d006612bc67a8c4b19f6013c63b810f0bf60124112404f883e298c4658054809b03f46664023807a008a019c01d009a03f4019404d80820912024c4af074e33ec6078481149900fe0ee8a3c806f3ff4313402580be03ea010c031001e0c0c2c2400d805e00341f08041003a12bc66680fd00610036030803f02da056c030901d000e05b40348287001a2cf47e7801d029a0e1423283e1027a002c29b8111004200dc73a83b90c760294012849b191e31ac6d68218804b0f846cf8c8d004a319c6d48b7706b6193c1818fb9001e083c685403799ba3bd400b84bb1542087401b8af51ba2367c26685f90de900d623f848514cd00361f08fc7001a001c0b6806902ae40747c38336801b0e140b6813d02ae407401c8f87086214dc872805d099e013c1dc4007806200d402680471086001c0248618800f003400340338082333200bc01704ce321c20f8db680270184002800700ce004a006c04d030e078c41282cd0019004e003806100da0064019801280db00cc015406785d637ac782406180ca00c202ed01d21ca014a028c61909761ddc0074019827a0144156801900e1014602090fc8093011c02640098062019402882ad008200240a6801b027a0e9417d4009800a0bf4428827d001237ac08b804880b317ec0178b75009101467c78f8507f9012601f806e805701d40b682ad00560064658404586ee034400483fc8037001400d8045027a0bea022c00505e201ea014c6190015006e023807a802f0cd42d38fd504cd001600288c1008e005c0288030800b001402482b5002e22d413d801b02f6235c14584030aed006e15a801b119216ec0208ab88037001445a801700623efc38e86c3003a37944694005802e012402c80290bae1c5c70280010036232433e82790062049c15c804505be001200dc01d002e012400d800d00b200a42eb871d0d6e231c15a841b087a105c18e8f2d00da05bc46185d502da158c17c827319a1016602482b5002e05ec46b8073119216d446d8030805300a44074049802e166c2c888fe803707e415a807a803304c421980590442018400c82df05ce0f0c3c690b90106161a00cc059008e10cc02e80590442018400c82a71446006c13d85870d0a16ec006878d009211a417c80870baa28da02ec0590442018404a804700320a9c511801b05c609ec03e858680b304c421980592101011e023807905e6017403380310ece0fd417a816d0582330a02ec05d027a0074018803d008e0b0430285c300fd011e023804880ff05b41388ca10062098c0064005800a22b2033c041027a0074033808904520214023860b0226200c03f408982563a6c11480471f8204fc163880302da00741df80850dae2144215810d00be12ba042c0310a82005c46988c50b220f9c12e4055829a0302018ca53030616a4018801d08d2166c2eb87171c0a021402a90ad130502162d48a8b00620074234859b0bae1c5c7028ddd05ca0ecc3678e5f090229fc53084d51489020e2418f1e80ff05b4428400987560022031cdf91fa6018a001c003131212044bd40058aaa0012039c073056a17dc02885a880e7007403987290c423e6c4634073803a17dc3d18e5f0d9e231426a88ce80b3016400e40338066162c03982fd02f63c12039c03314b20b34006807308ae060a039c033108611dc5f087210cae1c8c31282cd11ae01fc13e82df0606003c0a380ef210613a40eb807280ff00341858263030501f62008def08ca21ba03ac0690099019e023871280b305b42fb803f0b8d013601a801d107a0134020803c809b146c03d882d0336208403e804d05ca1d14044846d146d013642f804d00ea3d8c1c583830e3a22443618067112e135441a8059113901f6416819b104201f41c2851b1bb21194044884280fb20b403d803f074a20d403e80df0196368a03ec9a70f420e1401f80070a360b7c055800f10860acc22588730796218203dc041001501e602380410e2501ce6fc8194800b01e430680051192005c039801c80f3183400e8005119211fc4624047803a04f403c804702da010467a4047808e110c21e8a5480f316ec1394073901e01cc46940478b76011c2c382ad106a01a4038c16d008232f2023c5bb00e20034020805d008e2982038ce6d059a026a033c4df0a8639140c44005800a))) (q (ReplayFast.packedGroup 3 0x140ab800100d2186412c845f21ca2cf481788831f0e10c41c08337053e0f44104813d001500060048069000200140ac800d003209f40078fe71fc608bc1da801113760142007c01d0012003400c800502b618642ad90e51ffa0294738802c801b00140078b3d0019003e004800502b2056c0ab8069029a18647f390e51fc600440058ffd1f922fa40c88139017a029c0d58118801b0024002815902ae186400f800d097610c400b803e801b00240028157001a186418c8fa7062241841c7801d21ca02940ad806900723ff479684f1004200bc02d82150771003600e8009000a0564384815b00d2000430c90af0596) (q (ReplayFast.packedGroup 1 0xe5c00180c901cd000e002800b00120564006901d027a00740ad8157029a186400f90e500a600dc001400d801204f40144003849e1514001400b8012) (ReplayFast.packedGroup 0 0xe00c403280050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22368 : (runProg 6 (evenMask 217) (s22368,get4 s22368 0) p22368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s22368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4674,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1100 u30 30),Z5388,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6855 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4884 u78 78) u112 112),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u121 Z1271 121),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2407,(R (R Z7256 u30 30) u64 64),Z2407,Z2407⟩,Z3595⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5020 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1605 u91 91),(R (R Z5747 u120 120) u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2736 53),(R Z7512 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3839⟩,⟨⟨(R u65 Z849 65),(R (R Z5217 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R Z6361 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2936 121),(R Z7754 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4209⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1125,Z1125⟩,⟨Z2198,(R (R Z6945 u16 16) u64 64),Z2198,Z2198⟩,Z3331⟩,⟨⟨Z301,Z4904,Z301,Z301⟩,⟨Z1339,Z5533,Z1339,Z1339⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7424 u16 16) u30 30),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3649⟩,⟨⟨(R u4 Z566 4),(R (R Z5058 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1726,(R (R Z5785 u106 106) u120 120),Z1726,Z1726⟩,⟨(R u53 Z2758 53),(R Z7643 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3878⟩,⟨⟨Z917,(R Z5264 u120 120),Z917,Z917⟩,⟨Z1948,Z6510,Z1948,Z1948⟩,⟨(R u57 Z2955 57),(R Z7793 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1162,(R (R Z5458 u27 27) u91 91),Z1162,Z1162⟩,⟨Z2247,(R Z7071 u16 16),Z2247,Z2247⟩,Z3386⟩,⟨⟨(R u4 Z340 4),(R (R Z4952 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u77 Z1476 77),(R Z5653 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2607,(R (R Z7445 u16 16) u30 30),Z2607,Z2607⟩,Z3754⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R Z5097 u27 27) u91 91),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1791,(R Z5852 u112 112),Z1791,Z1791⟩,⟨(R u53 Z2810 53),(R Z7681 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4034 u78 78) u120 120)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R (R Z6566 u30 30) u64 64),Z1977,Z1977⟩,⟨Z3072,(R Z7836 u64 64),Z3072,Z3072⟩,(R (R Z4368 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4849 u78 78) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u109 (R u77 Z2330 77) 109),Z7141,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,Z3501⟩,⟨⟨(R u65 Z415 65),(R Z4995 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1555 32),(R Z5692 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2668,(R Z7468 u16 16),Z2668,Z2668⟩,Z3787⟩,⟨⟨(R u77 Z742 77),(R Z5161 u120 120),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1836 4),(R Z6166 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2883 u64 64),Z7718,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4129 u27 27) u91 91)⟩,⟨⟨(R u53 Z1027 53),(R Z5359 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2030,Z6760,Z2030,Z2030⟩,Z3197,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4720 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R (R Z5399 u112 112) u120 120),Z1107,Z1107⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6873 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z3259 u125 125)⟩,⟨⟨Z238,(R (R Z4888 u78 78) u112 112),Z238,Z238⟩,⟨Z1302,(R (R (R Z5504 u27 27) u91 91) u120 120),Z1302,Z1302⟩,⟨Z2411,(R Z7280 u111 111),Z2411,Z2411⟩,Z3615⟩,⟨⟨Z523,(R (R Z5038 u112 112) u120 120),Z523,Z523⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5755 u106 106),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2741 117),(R (R Z7530 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3859⟩,⟨⟨Z882,(R (R Z5221 u27 27) u91 91),Z882,Z882⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2943 121),(R Z7759 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4788 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R (R Z5443 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2223,(R Z6992 u30 30),Z2223,Z2223⟩,Z3351⟩,⟨⟨Z306,(R Z4917 u120 120),Z306,Z306⟩,⟨Z1409,(R Z5542 u106 106),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7430 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3675⟩,⟨⟨(R u68 Z583 68),(R Z5066 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1741,(R Z5808 u124 124),Z1741,Z1741⟩,⟨(R u53 Z2762 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3882⟩,⟨⟨Z956,(R (R Z5274 u106 106) u124 124),Z956,Z956⟩,⟨Z1963,Z6526,Z1963,Z1963⟩,⟨(R u121 Z2981 121),(R Z7811 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4326 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4816 u78 78) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,(R (R Z5462 u27 27) u91 91),Z1169,Z1169⟩,⟨Z2256,(R (R Z7079 u16 16) u111 111),Z2256,Z2256⟩,Z3422⟩,⟨⟨(R u4 Z353 4),(R (R Z4957 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u77 Z1487 77),(R Z5660 u124 124),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2613,(R (R (R Z7450 u16 16) u30 30) u111 111),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R (R (R Z676 u13 13) u16 16) u30 30),(R (R Z5101 u27 27) u91 91),(R (R (R Z676 u13 13) u16 16) u30 30),(R (R (R Z676 u13 13) u16 16) u30 30)⟩,⟨Z1808,(R Z5864 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2821 53),(R Z7687 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u68 Z999 68),(R (R Z5322 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,Z6654,Z1995,Z1995⟩,⟨(R Z3078 u64 64),(R Z7842 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4857 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1205,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1205,Z1205⟩,⟨Z2360,(R Z7169 u64 64),Z2360,Z2360⟩,Z3530⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5003,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u32 Z1562 32),(R (R Z5713 u106 106) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7475 u16 16),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3806⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5177 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1851 68),(R (R Z6309 u16 16) u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),Z7723,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4142⟩,⟨⟨(R u117 Z1056 117),(R Z5366 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2044,(R Z6784 u16 16),Z2044,Z2044⟩,Z3203,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5416 u124 124),Z1115,Z1115⟩,⟨Z2149,(R Z6880 u64 64),Z2149,Z2149⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨Z250,(R Z4893 u78 78),Z250,Z250⟩,⟨Z1325,(R (R Z5508 u27 27) u91 91),Z1325,Z1325⟩,⟨Z2421,(R Z7400 u16 16),Z2421,Z2421⟩,Z3632⟩,⟨⟨(R Z544 u91 91),(R Z5044 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5760 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2747 117),(R (R Z7596 u30 30) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3863⟩,⟨⟨Z899,Z5249,Z899,Z899⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6454 u30 30),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2947 57),(R (R Z7765 u30 30) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z5448 u27 27) u91 91),Z1135,Z1135⟩,⟨(R Z2237 u111 111),(R Z7021 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3357⟩,⟨⟨Z327,(R Z4933 u120 120),Z327,Z327⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5555 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7434 u16 16) u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3690⟩,⟨⟨(R u68 Z590 68),Z5079,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1763 u106 106),(R Z5813 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2786 117),Z7667,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3886⟩,⟨⟨(R Z968 u91 91),(R Z5282 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1968,(R Z6537 u30 30),Z1968,Z1968⟩,⟨(R u57 Z3002 57),(R Z7820 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4825 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1177,Z1177⟩,⟨Z2267,(R Z7118 u30 30),Z2267,Z2267⟩,Z3428⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4962 u27 27) u91 91) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1535,(R Z5666 u106 106),Z1535,Z1535⟩,⟨Z2645,(R Z7456 u16 16),Z2645,Z2645⟩,Z3763⟩,⟨⟨Z723,(R Z5131 u112 112),Z723,Z723⟩,⟨Z1816,(R Z5989 u30 30),Z1816,Z1816⟩,⟨(R u117 Z2845 117),(R Z7692 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4088⟩,⟨⟨(R u68 Z1008 68),(R (R Z5326 u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2009,(R Z6671 u64 64),Z2009,Z2009⟩,⟨Z3158,(R (R Z7847 u64 64) u111 111),Z3158,Z3158⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4862 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5492 u27 27) u91 91) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2364,(R Z7193 u16 16),Z2364,Z2364⟩,Z3550⟩,⟨⟨Z459,(R Z5009 u124 124),Z459,Z459⟩,⟨Z1593,(R Z5722 u124 124),Z1593,Z1593⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7479 u16 16),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3828⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5201 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1859 68),(R Z6329 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2922 57),(R Z7727 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4166⟩,⟨⟨(R u117 Z1064 117),(R Z5376 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2057,Z6795,Z2057,Z2057⟩,(R Z3207 u125 125),(R Z4584 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4761 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,(R (R Z5422 u27 27) u91 91),Z1119,Z1119⟩,⟨Z2159,(R (R Z6936 u16 16) u30 30),Z2159,Z2159⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4898 u78 78) u120 120) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1335,(R Z5529 u124 124),Z1335,Z1335⟩,⟨Z2456,(R (R Z7413 u16 16) u30 30),Z2456,Z2456⟩,Z3641⟩,⟨⟨(R u4 Z554 4),Z5050,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1700 65),(R Z5774 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2754 53),(R Z7633 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3874⟩,⟨⟨Z911,(R Z5258 u106 106),Z911,Z911⟩,⟨Z1937,(R Z6490 u64 64),Z1937,Z1937⟩,⟨(R u57 Z2951 57),(R Z7786 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4266⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1156,(R (R Z5453 u27 27) u91 91),Z1156,Z1156⟩,⟨(R Z2241 u111 111),(R Z7030 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3375⟩,⟨⟨Z332,Z4941,Z332,Z332⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z5566 u112 112),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2581,(R (R Z7441 u16 16) u111 111),Z2581,Z2581⟩,Z3713⟩,⟨⟨(R u77 Z639 77),(R (R (R Z5092 u27 27) u91 91) u106 106),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1787,(R Z5838 u112 112),Z1787,Z1787⟩,⟨Z2806,(R Z7675 u111 111),Z2806,Z2806⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R Z5294 u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R Z6553 u30 30),Z1973,Z1973⟩,⟨(R u121 Z3036 121),(R Z7827 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R (R Z4358 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4845 u78 78) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1181,Z1181⟩,⟨(R (R Z2292 u106 106) u124 124),Z7126,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3489⟩,⟨⟨(R u68 Z377 68),(R Z4969 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5677 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2662,(R Z7462 u16 16),Z2662,Z2662⟩,Z3780⟩,⟨⟨(R u77 Z733 77),(R Z5144 u120 120),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u4 Z1827 4),(R Z6129 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2857 u120 120),(R Z7704 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4120⟩,⟨⟨(R u68 Z1015 68),Z5352,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2025 u111 111),(R Z6686 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R Z3182 u30 30) u64 64),Z4520⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4867 u78 78) u106 106),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1235,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1235,Z1235⟩,⟨Z2368,Z7232,Z2368,Z2368⟩,Z3589⟩,⟨⟨(R Z487 u78 78),(R (R Z5014 u106 106) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5735 u112 112) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z7485 u16 16) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3832⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R Z6342 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2930 121),(R Z7736 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4186⟩,⟨⟨Z1076,(R Z5381 u106 106),Z1076,Z1076⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6838 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3231,(R Z4609 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4682 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,Z5389,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6859,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3244⟩,⟨⟨Z228,(R (R (R Z4885 u78 78) u112 112) u120 120),Z228,Z228⟩,⟨(R u121 Z1279 121),(R (R Z5501 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2408,(R Z7264 u64 64),Z2408,Z2408⟩,Z3596⟩,⟨⟨(R Z514 u27 27),(R Z5022 u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1611 32),(R Z5748 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2737 117),Z7514,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3841⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),(R Z6362 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2937 121),(R (R Z7756 u30 30) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4777 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1126,Z1126⟩,⟨Z2207,(R Z6970 u64 64),Z2207,Z2207⟩,Z3337⟩,⟨⟨Z302,(R (R Z4906 u27 27) u91 91),Z302,Z302⟩,⟨Z1340,(R Z5535 u112 112),Z1340,Z1340⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7425 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3651⟩,⟨⟨(R u68 Z574 68),Z5061,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,(R (R Z5787 u106 106) u124 124),Z1729,Z1729⟩,⟨(R u53 Z2759 53),(R Z7647 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3879⟩,⟨⟨(R Z938 u27 27),Z5266,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1954,Z6513,Z1954,Z1954⟩,⟨(R u57 Z2956 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R (R Z5459 u27 27) u91 91),Z1163,Z1163⟩,⟨Z2248,(R (R Z7072 u16 16) u30 30),Z2248,Z2248⟩,Z3412⟩,⟨⟨(R u4 Z341 4),(R (R Z4954 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u77 Z1479 77),Z5654,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2608,(R (R Z7447 u16 16) u30 30),Z2608,Z2608⟩,Z3756⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z5098 u27 27) u91 91) u120 120),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1802,Z5856,Z1802,Z1802⟩,⟨(R u53 Z2817 53),(R Z7682 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R u4 Z987 4),(R (R Z5318 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,Z6594,Z1982,Z1982⟩,⟨(R Z3073 u64 64),(R Z7837 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4852 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7159,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3503⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4998 u120 120),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u32 Z1556 32),(R Z5703 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2671,(R (R Z7471 u16 16) u111 111),Z2671,Z2671⟩,Z3789⟩,⟨⟨(R u77 Z743 77),(R Z5162 u124 124),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u4 Z1837 4),(R Z6193 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2884 u64 64),Z7719,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨(R u53 Z1032 53),(R Z5360 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2032,(R Z6781 u16 16),Z2032,Z2032⟩,Z3198,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4726 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R Z5401 u112 112),Z1110,Z1110⟩,⟨Z2138,Z6874,Z2138,Z2138⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z244,(R Z4889 u78 78),Z244,Z244⟩,⟨(R Z1311 u30 30),(R (R (R Z5505 u27 27) u91 91) u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2418,(R Z7282 u64 64),Z2418,Z2418⟩,Z3617⟩,⟨⟨Z526,(R Z5041 u112 112),Z526,Z526⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5756 u106 106),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2742 117),(R Z7560 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3860⟩,⟨⟨Z885,(R Z5225 u106 106),Z885,Z885⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6398 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u121 Z2944 121),(R (R Z7760 u30 30) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4792 u78 78) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1130,Z1130⟩,⟨Z2224,(R (R Z7000 u30 30) u64 64),Z2224,Z2224⟩,Z3352⟩,⟨⟨Z310,Z4920,Z310,Z310⟩,⟨(R Z1418 u27 27),(R (R Z5548 u106 106) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7431 u16 16) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3677⟩,⟨⟨(R u68 Z586 68),Z5068,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1760 u106 106),Z5809,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2763 53),Z7655,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3883⟩,⟨⟨(R Z964 u91 91),(R Z5276 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1964,(R Z6530 u64 64),Z1964,Z1964⟩,⟨Z2999,(R Z7814 u64 64),Z2999,Z2999⟩,(R (R Z4328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4819 u78 78) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1172,(R (R Z5463 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2258,(R (R Z7081 u16 16) u64 64),Z2258,Z2258⟩,Z3424⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4959 u27 27) u91 91) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1495 u125 125),Z5662,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2623,(R (R Z7451 u16 16) u30 30),Z2623,Z2623⟩,Z3760⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z5106,(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨Z1813,(R Z5865 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2822 53),(R Z7688 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4068⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,Z6666,Z1998,Z1998⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7843 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4858 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1209,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1209,Z1209⟩,⟨Z2361,(R (R Z7171 u64 64) u111 111),Z2361,Z2361⟩,Z3531⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5005 u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u32 Z1563 32),(R (R Z5714 u106 106) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2715 u120 120),(R (R Z7476 u16 16) u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3823⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5189 u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1853 68),(R (R Z6310 u16 16) u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),(R Z7724 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4150 u106 106)⟩,⟨⟨(R u117 Z1058 117),(R Z5369 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2047,(R Z6787 u16 16),Z2047,Z2047⟩,Z3204,(R (R Z4574 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4756 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R (R Z5419 u27 27) u91 91),Z1116,Z1116⟩,⟨Z2151,(R Z6914 u111 111),Z2151,Z2151⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z251,(R (R Z4894 u78 78) u120 120),Z251,Z251⟩,⟨Z1326,Z5521,Z1326,Z1326⟩,⟨(R Z2423 u45 45),(R Z7405 u16 16),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3633⟩,⟨⟨(R Z545 u91 91),Z5046,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5768 u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2748 117),(R Z7604 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3866⟩,⟨⟨Z901,(R Z5251 u112 112),Z901,Z901⟩,⟨Z1924,Z6458,Z1924,Z1924⟩,⟨(R u57 Z2948 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R Z5449 u27 27) u91 91),Z1137,Z1137⟩,⟨(R Z2238 u111 111),Z7023,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3359⟩,⟨⟨Z328,(R Z4934 u124 124),Z328,Z328⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5556 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7436 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩,⟨⟨(R u68 Z592 68),(R (R Z5088 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1764 u106 106),(R Z5814 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2787 117),(R Z7672 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3978 u78 78)⟩,⟨⟨(R Z969 u91 91),Z5283,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1970,(R Z6541 u30 30),Z1970,Z1970⟩,⟨(R u57 Z3010 57),(R Z7822 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4349 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4838 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u120 120),Z1178,Z1178⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7120,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3430⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4963 u27 27) u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1544,(R (R Z5669 u106 106) u124 124),Z1544,Z1544⟩,⟨Z2646,(R Z7457 u16 16),Z2646,Z2646⟩,Z3775⟩,⟨⟨Z724,(R Z5134 u120 120),Z724,Z724⟩,⟨Z1818,(R Z6061 u30 30),Z1818,Z1818⟩,⟨(R u117 Z2846 117),(R Z7693 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4108 u120 120)⟩,⟨⟨(R u68 Z1010 68),Z5331,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,Z6674,Z2010,Z2010⟩,⟨(R Z3179 u64 64),(R Z7848 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4414⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4863 u78 78) u106 106),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5493 u27 27) u91 91) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2365,(R Z7196 u16 16),Z2365,Z2365⟩,Z3563⟩,⟨⟨Z462,Z5010,Z462,Z462⟩,⟨Z1594,Z5723,Z1594,Z1594⟩,⟨(R u53 Z2721 53),(R (R Z7480 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3829⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5208 u27 27) u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1860 68),(R Z6330 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2927 57),(R Z7729 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5378 u106 106) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2060,Z6824,Z2060,Z2060⟩,(R Z3208 u125 125),(R Z4588 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4764 u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1120,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1120,Z1120⟩,⟨Z2189,(R Z6937 u16 16),Z2189,Z2189⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨Z277,(R (R Z4899 u78 78) u120 120),Z277,Z277⟩,⟨Z1336,Z5530,Z1336,Z1336⟩,⟨Z2459,(R Z7421 u16 16),Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u4 Z555 4),(R Z5052 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,(R (R Z5776 u106 106) u124 124),Z1706,Z1706⟩,⟨(R u53 Z2755 53),Z7638,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3875⟩,⟨⟨Z913,Z5259,Z913,Z913⟩,⟨Z1939,(R Z6493 u30 30),Z1939,Z1939⟩,⟨(R u57 Z2952 57),Z7787,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1157,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1157,Z1157⟩,⟨Z2242,(R Z7031 u111 111),Z2242,Z2242⟩,Z3382⟩,⟨⟨Z333,Z4943,Z333,Z333⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R Z5568 u112 112) u120 120),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2582,(R Z7442 u16 16),Z2582,Z2582⟩,Z3719⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R (R Z5093 u27 27) u91 91),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1788,(R (R Z5839 u112 112) u120 120),Z1788,Z1788⟩,⟨(R u53 Z2807 53),(R Z7677 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z5309 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R (R Z6557 u30 30) u111 111),Z1974,Z1974⟩,⟨(R u121 Z3037 121),(R (R Z7831 u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4846 u78 78) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R (R (R Z5474 u27 27) u91 91) u112 112),Z1182,Z1182⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7127 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3491⟩,⟨⟨(R u68 Z378 68),(R Z4972 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1551 u78 78),(R Z5687 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2665,(R Z7464 u16 16),Z2665,Z2665⟩,Z3782⟩,⟨⟨(R u77 Z734 77),(R Z5148 u106 106),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u4 Z1831 4),Z6134,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2878,Z7707,Z2878,Z2878⟩,Z4122⟩,⟨⟨(R u68 Z1016 68),(R Z5353 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2027 u111 111),Z6694,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3183 u30 30),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4869 u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R Z5497 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2382 109),(R Z7237 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3591⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5016 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5737 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5213 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z6346 u16 16) u64 64),Z1871,Z1871⟩,⟨(R u121 Z2932 121),(R (R Z7740 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4194 u27 27) u91 91)⟩,⟨⟨Z1079,Z5385,Z1079,Z1079⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6843 u30 30),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R Z3232 u64 64),Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4694 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1104,(R Z5397 u112 112),Z1104,Z1104⟩,⟨(R u121 Z2125 121),(R Z6862 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3246⟩,⟨⟨Z230,(R (R (R Z4886 u78 78) u112 112) u124 124),Z230,Z230⟩,⟨(R Z1282 u91 91),(R (R Z5502 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2409,(R Z7275 u111 111),Z2409,Z2409⟩,Z3613⟩,⟨⟨Z515,Z5024,Z515,Z515⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5751 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2738 117),Z7518,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3854⟩,⟨⟨Z859,(R (R (R Z5219 u27 27) u91 91) u124 124),Z859,Z859⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6366,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u121 Z2938 121),(R Z7757 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z5429 u27 27) u91 91),Z1127,Z1127⟩,⟨Z2210,(R Z6981 u64 64),Z2210,Z2210⟩,Z3339⟩,⟨⟨Z303,Z4907,Z303,Z303⟩,⟨Z1394,(R Z5538 u120 120),Z1394,Z1394⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7428 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3663⟩,⟨⟨(R u68 Z577 68),Z5062,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,(R Z5788 u106 106),Z1735,Z1735⟩,⟨(R u53 Z2760 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3880⟩,⟨⟨Z940,(R Z5268 u106 106),Z940,Z940⟩,⟨Z1959,Z6514,Z1959,Z1959⟩,⟨(R u121 Z2977 121),(R Z7796 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4814 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1164,Z1164⟩,⟨Z2253,(R Z7073 u16 16),Z2253,Z2253⟩,Z3413⟩,⟨⟨(R u4 Z346 4),(R (R Z4955 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u77 Z1481 77),(R Z5656 u112 112),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2609,(R (R Z7448 u16 16) u30 30),Z2609,Z2609⟩,Z3757⟩,⟨⟨Z670,(R (R (R Z5099 u27 27) u91 91) u124 124),Z670,Z670⟩,⟨Z1803,(R Z5859 u120 120),Z1803,Z1803⟩,⟨(R u53 Z2818 53),(R Z7684 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z6610,Z1984,Z1984⟩,⟨(R Z3074 u64 64),(R Z7839 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4855 u78 78) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1200 32),(R (R Z5479 u27 27) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2348,(R Z7162 u64 64),Z2348,Z2348⟩,Z3505⟩,⟨⟨(R u65 Z421 65),Z5001,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1557 32),(R Z5706 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2677,(R (R Z7473 u16 16) u64 64),Z2677,Z2677⟩,Z3801⟩,⟨⟨(R u77 Z745 77),(R (R Z5174 u112 112) u120 120),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u4 Z1838 4),(R Z6294 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2885 u64 64),(R Z7720 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4131 u27 27) u91 91)⟩,⟨⟨(R u53 Z1038 53),Z5362,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,(R Z6782 u16 16),Z2033,Z2033⟩,Z3199,(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,Z5407,Z1113,Z1113⟩,⟨Z2140,(R Z6877 u64 64),Z2140,Z2140⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z248,(R (R Z4890 u78 78) u120 120),Z248,Z248⟩,⟨Z1315,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1315,Z1315⟩,⟨Z2419,(R Z7286 u64 64),Z2419,Z2419⟩,Z3619⟩,⟨⟨(R Z540 u91 91),Z5042,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1659,(R (R Z5757 u106 106) u120 120),Z1659,Z1659⟩,⟨(R u117 Z2744 117),(R Z7577 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3861⟩,⟨⟨Z887,Z5234,Z887,Z887⟩,⟨(R u117 Z1913 117),(R Z6409 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7761 u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R (R Z5445 u27 27) u91 91),Z1132,Z1132⟩,⟨Z2235,(R Z7008 u64 64),Z2235,Z2235⟩,Z3353⟩,⟨⟨Z316,(R (R Z4922 u27 27) u91 91),Z316,Z316⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5550 u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7432 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3683⟩,⟨⟨(R u68 Z587 68),(R Z5070 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,(R (R Z5811 u120 120) u124 124),Z1761,Z1761⟩,⟨(R u117 Z2784 117),(R Z7659 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3884⟩,⟨⟨Z966,(R Z5278 u112 112),Z966,Z966⟩,⟨Z1965,(R Z6533 u30 30),Z1965,Z1965⟩,⟨(R u57 Z3000 57),(R (R Z7816 u64 64) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R (R Z4330 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4822 u78 78) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1175,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1175,Z1175⟩,⟨Z2264,Z7084,Z2264,Z2264⟩,Z3425⟩,⟨⟨(R u68 Z365 68),(R (R Z4960 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1531,(R Z5663 u106 106),Z1531,Z1531⟩,⟨Z2634,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2634,Z2634⟩,Z3761⟩,⟨⟨Z705,(R Z5108 u112 112),Z705,Z705⟩,⟨Z1814,(R Z5867 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2843 117),(R Z7689 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4080⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2001,(R Z6669 u64 64),Z2001,Z2001⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7845 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨Z175,(R (R Z4859 u78 78) u106 106),Z175,Z175⟩,⟨Z1211,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),Z1211,Z1211⟩,⟨Z2362,(R Z7190 u16 16),Z2362,Z2362⟩,Z3534⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5007,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1568,(R Z5718 u112 112),Z1568,Z1568⟩,⟨(R Z2716 u124 124),(R Z7477 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3826⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5193 u27 27) u91 91),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1854 68),(R Z6318 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2920 57),Z7725,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4162 u112 112)⟩,⟨⟨(R u117 Z1059 117),(R Z5373 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2050,(R (R Z6790 u16 16) u111 111),Z2050,Z2050⟩,(R Z3205 u125 125),(R (R Z4576 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4758 u78 78) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1117,(R (R Z5420 u27 27) u91 91),Z1117,Z1117⟩,⟨Z2154,(R Z6933 u16 16),Z2154,Z2154⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z264,(R (R Z4895 u78 78) u124 124),Z264,Z264⟩,⟨Z1328,(R Z5525 u112 112),Z1328,Z1328⟩,⟨(R Z2424 u45 45),(R (R Z7410 u16 16) u64 64),(R Z2424 u45 45),(R Z2424 u45 45)⟩,Z3635⟩,⟨⟨Z546,(R Z5047 u120 120),Z546,Z546⟩,⟨(R u65 Z1694 65),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2751 117),(R Z7622 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩,⟨⟨Z903,(R Z5254 u120 120),Z903,Z903⟩,⟨Z1928,Z6469,Z1928,Z1928⟩,⟨(R u57 Z2949 57),(R (R Z7768 u30 30) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1146,Z1146⟩,⟨Z2239,(R Z7026 u64 64),Z2239,Z2239⟩,Z3372⟩,⟨⟨Z329,(R (R Z4937 u27 27) u91 91),Z329,Z329⟩,⟨Z1447,Z5557,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7439 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨(R u77 Z637 77),(R (R Z5090 u27 27) u91 91),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1765,(R Z5815 u124 124),Z1765,Z1765⟩,⟨(R u117 Z2788 117),Z7673,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z3982 u78 78)⟩,⟨⟨Z970,Z5284,Z970,Z970⟩,⟨Z1971,(R Z6545 u30 30),Z1971,Z1971⟩,⟨(R u57 Z3011 57),(R Z7824 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R (R Z4354 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4839 u78 78) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1179,Z1179⟩,⟨(R (R Z2290 u106 106) u112 112),Z7123,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3455⟩,⟨⟨(R u68 Z372 68),(R (R Z4964 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5671 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2660,(R (R Z7458 u16 16) u111 111),Z2660,Z2660⟩,Z3776⟩,⟨⟨Z725,Z5139,Z725,Z725⟩,⟨(R u4 Z1822 4),(R Z6110 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2847 117),(R (R Z7694 u30 30) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4116⟩,⟨⟨(R u68 Z1012 68),(R Z5333 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2013,Z6682,Z2013,Z2013⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7852 u64 64) u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5494 u27 27) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2366,(R (R Z7199 u16 16) u111 111),Z2366,Z2366⟩,Z3566⟩,⟨⟨Z464,Z5011,Z464,Z464⟩,⟨Z1595,Z5724,Z1595,Z1595⟩,⟨(R u53 Z2722 53),(R (R Z7482 u16 16) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5210 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z6334 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2928 57),(R (R Z7731 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5379 u106 106) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6828 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R Z3209 u125 125),(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4765 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R (R Z5425 u27 27) u91 91),Z1123,Z1123⟩,⟨Z2194,(R Z6940 u16 16),Z2194,Z2194⟩,Z3317⟩,⟨⟨(R Z279 u78 78),(R (R Z4902 u78 78) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨Z2465,(R (R Z7422 u16 16) u64 64),Z2465,Z2465⟩,Z3644⟩,⟨⟨(R u4 Z560 4),(R Z5055 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1712,(R (R Z5780 u106 106) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2756 53),Z7641,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3876⟩,⟨⟨Z914,(R Z5261 u112 112),Z914,Z914⟩,⟨Z1942,Z6498,Z1942,Z1942⟩,⟨(R u57 Z2953 57),Z7789,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4280⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R (R Z5455 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2243,(R (R Z7035 u64 64) u111 111),Z2243,Z2243⟩,Z3384⟩,⟨⟨Z334,(R Z4948 u120 120),Z334,Z334⟩,⟨(R Z1473 u13 13),(R Z5571 u112 112),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2600,(R (R Z7443 u16 16) u64 64),Z2600,Z2600⟩,Z3725⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R (R Z5095 u27 27) u91 91) u112 112),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1789,(R (R Z5843 u112 112) u120 120),Z1789,Z1789⟩,⟨(R u53 Z2808 53),Z7678,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u4 Z980 4),(R (R Z5313 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,(R Z6561 u30 30),Z1975,Z1975⟩,⟨(R u121 Z3039 121),Z7833,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4366 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4847 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1184 32),(R (R Z5475 u27 27) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7131 u30 30),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3495⟩,⟨⟨(R u68 Z379 68),(R Z4976 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5689 u112 112) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2666,(R Z7466 u16 16),Z2666,Z2666⟩,Z3784⟩,⟨⟨Z737,(R (R Z5154 u106 106) u124 124),Z737,Z737⟩,⟨(R u4 Z1833 4),Z6150,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2880 u64 64),Z7708,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4124⟩,⟨⟨Z1018,Z5354,Z1018,Z1018⟩,⟨(R Z2028 u111 111),(R Z6710 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3184 u30 30) u64 64),Z4536⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4873 u78 78) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R Z5498 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z7247 u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3593⟩,⟨⟨(R Z490 u106 106),(R (R Z5017 u106 106) u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5745,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7488 u16 16) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5215 u27 27) u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),Z6354,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2933 121),(R (R Z7747 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4196 u27 27) u91 91)⟩,⟨⟨Z1088,(R Z5386 u120 120),Z1088,Z1088⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6847 u30 30) u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R Z3233 u64 64),Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4716 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R Z5398 u112 112),Z1105,Z1105⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6869,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z237,(R (R Z4887 u78 78) u112 112),Z237,Z237⟩,⟨Z1288,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1288,Z1288⟩,⟨Z2410,(R Z7277 u64 64),Z2410,Z2410⟩,Z3614⟩,⟨⟨(R Z517 u27 27),(R Z5026 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5752,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2740 117),(R Z7521 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3858⟩,⟨⟨Z864,(R (R Z5220 u27 27) u91 91),Z864,Z864⟩,⟨(R u117 Z1907 117),Z6382,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2942 121),(R (R Z7758 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4787 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,(R (R Z5430 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2217,(R Z6991 u64 64),Z2217,Z2217⟩,Z3341⟩,⟨⟨Z304,Z4912,Z304,Z304⟩,⟨(R u32 Z1407 32),Z5540,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7429 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3672⟩,⟨⟨(R u68 Z581 68),Z5064,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1736,(R Z5800 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2761 53),(R Z7650 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3881⟩,⟨⟨(R Z941 u27 27),(R Z5271 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1961,Z6518,Z1961,Z1961⟩,⟨(R u121 Z2979 121),(R Z7807 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4815 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1165,Z1165⟩,⟨Z2254,(R Z7078 u16 16),Z2254,Z2254⟩,Z3420⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u77 Z1485 77),Z5657,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2611,(R (R Z7449 u16 16) u30 30),Z2611,Z2611⟩,Z3758⟩,⟨⟨(R (R (R Z675 u13 13) u16 16) u30 30),(R (R Z5100 u27 27) u91 91),(R (R (R Z675 u13 13) u16 16) u30 30),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,⟨Z1805,(R Z5861 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2820 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4056⟩,⟨⟨(R u4 Z990 4),(R (R Z5321 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,(R Z6626 u64 64),Z1986,Z1986⟩,⟨(R Z3075 u64 64),(R (R Z7841 u64 64) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩,Z4388⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4856 u78 78) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),(R (R Z5480 u27 27) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2359,(R Z7166 u64 64),Z2359,Z2359⟩,Z3527⟩,⟨⟨(R u65 Z422 65),(R Z5002 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1561 32),(R Z5708 u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7474 u16 16),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3803⟩,⟨⟨(R Z756 u111 111),(R Z5176 u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1848 68),(R Z6306 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7722 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4134⟩,⟨⟨(R u117 Z1053 117),Z5364,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2038,(R (R Z6783 u16 16) u30 30),Z2038,Z2038⟩,Z3200,(R (R Z4562 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5414 u120 120),Z1114,Z1114⟩,⟨Z2147,(R Z6878 u111 111),Z2147,Z2147⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z249,(R (R Z4891 u78 78) u124 124),Z249,Z249⟩,⟨Z1319,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1319,Z1319⟩,⟨Z2420,(R (R Z7291 u64 64) u111 111),Z2420,Z2420⟩,Z3620⟩,⟨⟨(R Z543 u91 91),(R Z5043 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1663 1),(R Z5759 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),(R Z7588 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3862⟩,⟨⟨Z895,Z5247,Z895,Z895⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6453 u30 30),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2946,(R (R Z7762 u30 30) u64 64),Z2946,Z2946⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1134,Z1134⟩,⟨(R Z2236 u111 111),Z7018,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3355⟩,⟨⟨Z322,(R Z4927 u106 106),Z322,Z322⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5552 u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7433 u16 16) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3684⟩,⟨⟨(R u68 Z589 68),Z5072,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1762 u106 106),(R Z5812 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2785 117),(R Z7666 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3885⟩,⟨⟨(R Z967 u91 91),(R Z5281 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,(R Z6534 u30 30),Z1966,Z1966⟩,⟨(R u57 Z3001 57),Z7819,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4823 u78 78) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,(R (R (R (R Z5466 u27 27) u91 91) u106 106) u112 112),Z1176,Z1176⟩,⟨Z2266,(R Z7117 u64 64),Z2266,Z2266⟩,Z3427⟩,⟨⟨(R u68 Z366 68),(R (R Z4961 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1533,(R (R Z5665 u106 106) u112 112),Z1533,Z1533⟩,⟨Z2635,(R Z7455 u16 16),Z2635,Z2635⟩,Z3762⟩,⟨⟨Z722,(R Z5112 u124 124),Z722,Z722⟩,⟨Z1815,(R Z5871 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2844 117),(R Z7691 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5325 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2007,(R Z6670 u64 64),Z2007,Z2007⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7846 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1229 u96 96),(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2363,(R (R Z7192 u16 16) u30 30),Z2363,Z2363⟩,Z3540⟩,⟨⟨Z440,(R Z5008 u120 120),Z440,Z440⟩,⟨Z1569,(R Z5721 u120 120),Z1569,Z1569⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7478 u16 16) u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3827⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5199,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1857 68),(R Z6326 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2921 57),(R Z7726 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4164 u112 112)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5375 u106 106) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2052,(R (R Z6792 u16 16) u64 64),Z2052,Z2052⟩,(R Z3206 u125 125),(R (R Z4578 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4759 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1118,Z1118⟩,⟨Z2157,(R Z6934 u16 16),Z2157,Z2157⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z275 u78 78),(R Z4897 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1330,(R Z5528 u120 120),Z1330,Z1330⟩,⟨Z2455,(R Z7412 u16 16),Z2455,Z2455⟩,Z3639⟩,⟨⟨(R u4 Z548 4),(R Z5048 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R (R Z5773 u106 106) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7631 u64 64) u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3873⟩,⟨⟨Z908,(R Z5255 u124 124),Z908,Z908⟩,⟨Z1935,Z6486,Z1935,Z1935⟩,⟨(R u57 Z2950 57),Z7782,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1151,Z1151⟩,⟨(R Z2240 u111 111),(R Z7028 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3373⟩,⟨⟨Z330,Z4940,Z330,Z330⟩,⟨(R Z1469 u30 30),Z5558,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,(R Z7440 u16 16),Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z5091 u27 27) u91 91),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1782,Z5816,Z1782,Z1782⟩,⟨(R u117 Z2789 117),Z7674,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z5293 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R Z6549 u30 30),Z1972,Z1972⟩,⟨(R u57 Z3013 57),(R Z7826 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R (R Z4356 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4842 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1180,Z1180⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7124,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3456⟩,⟨⟨(R u68 Z373 68),(R (R Z4965 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5676 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2661,(R (R Z7460 u16 16) u64 64),Z2661,Z2661⟩,Z3778⟩,⟨⟨(R u77 Z732 77),(R Z5141 u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u4 Z1825 4),Z6126,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2848 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4118⟩,⟨⟨(R u68 Z1013 68),(R Z5336 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2024 u111 111),(R Z6685 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R Z3181 u30 30) u64 64),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5495 u27 27) u91 91) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2367,(R (R Z7201 u16 16) u64 64),Z2367,Z2367⟩,Z3586⟩,⟨⟨Z469,(R Z5012 u106 106),Z469,Z469⟩,⟨Z1599,(R Z5732 u112 112),Z1599,Z1599⟩,⟨(R u53 Z2725 53),(R (R Z7483 u16 16) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3831⟩,⟨⟨(R u1 Z817 1),(R (R Z5211 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1863 68),(R (R Z6338 u16 16) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2929 57),(R Z7732 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4182⟩,⟨⟨Z1070,(R Z5380 u106 106),Z1070,Z1070⟩,⟨(R Z2078 u112 112),Z6835,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3211,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4767 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R (R Z5426 u27 27) u91 91),Z1124,Z1124⟩,⟨Z2196,(R (R Z6943 u16 16) u111 111),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R Z280 u78 78),(R Z4903 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1338,(R Z5532 u106 106),Z1338,Z1338⟩,⟨(R Z2475 u64 64),(R Z7423 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3647⟩,⟨⟨(R u4 Z561 4),Z5056,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1720,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1720,Z1720⟩,⟨(R u53 Z2757 53),(R Z7642 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3877⟩,⟨⟨Z915,Z5263,Z915,Z915⟩,⟨Z1945,Z6502,Z1945,Z1945⟩,⟨(R u57 Z2954 57),(R Z7790 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R (R (R Z5457 u27 27) u91 91) u112 112),Z1160,Z1160⟩,⟨Z2245,(R Z7070 u16 16),Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u4 Z335 4),Z4951,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1474,(R Z5583 u120 120),Z1474,Z1474⟩,⟨Z2602,(R (R Z7444 u16 16) u30 30),Z2602,Z2602⟩,Z3732⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R (R Z5096 u27 27) u91 91),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1790,(R (R Z5851 u112 112) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2809 53),(R Z7679 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z5316 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R Z6562 u30 30),Z1976,Z1976⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7834 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R (R Z4367 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4848 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R (R Z5476 u27 27) u91 91),Z1186,Z1186⟩,⟨(R u109 (R u77 Z2328 77) 109),(R (R Z7136 u30 30) u64 64),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,Z3498⟩,⟨⟨(R u1 Z389 1),Z4991,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5691 u112 112),Z1553,Z1553⟩,⟨Z2667,(R (R Z7467 u16 16) u64 64),Z2667,Z2667⟩,Z3786⟩,⟨⟨Z739,(R Z5158 u112 112),Z739,Z739⟩,⟨(R u4 Z1834 4),Z6162,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),(R Z7711 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4126⟩,⟨⟨Z1023,(R Z5356 u112 112),Z1023,Z1023⟩,⟨(R Z2029 u111 111),(R Z6733 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3196,(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4883 u78 78) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1270 121),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2406,(R Z7248 u30 30),Z2406,Z2406⟩,Z3594⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5018 u106 106) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1603 u96 96),Z5746,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2735 53),(R Z7502 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R (R Z5216 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u45 45),Z6358,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2934 121),(R (R Z7753 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4198⟩,⟨⟨(R Z1098 u30 30),(R Z5387 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),Z6852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3234 u64 64),(R Z4672 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22368 ok22368)
