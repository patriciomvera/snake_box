import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 108864268189756) (lf 90117)) (node (lf 3288670247) (lf 1144026463994478620) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 126457662455886) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 5682263784414951669772) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1138699) (lf 8926461980) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 927837185984872494) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1035951066443448416) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 6493974567954688507918) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 12483354682) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 8855401024664405458996) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 1130488178931875862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 8560172037099036901396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 8926462052) (lf 33537051025429) (lf 33537051025429)) (node (lf 139650796044462) (lf 8265069188806141919290) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523620431) (lf 15235072038) (lf 8523620431) (lf 8523620431)) (node (lf 3309861) (lf 14765211674) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3408241) (lf 8560262135479863541828) (lf 1335431)) (node (lf 12416589993) (lf 1080980466318344220) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 14227898452) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 8559982881516640485388) (lf 1958115) (lf 1958115))) (node (node (lf 81000833945388945089052676) (lf 95666438078510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 927837187461464110) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573265) (lf 1144052852273938552) (lf 123709085573265) (lf 123709085573265)) (node (lf 811091) (lf 7305739393590442262542) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 963883579015348302) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 8855473082258443518004) (lf 101716906541208) (lf 101716906541208)) (node (lf 118211661586583) (lf 1022418280818081818) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 6936696430122569564182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128783) (lf 1144046255673950320) (lf 4228128783) (lf 4228128783)) (node (lf 103366442483872) (lf 12483231802) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709622460577) (lf 1022435875017654328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522869) (lf 107762877497376) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3539321) (lf 122887) (lf 122887)) (node (lf 11879669925) (lf 1035951066443415580) (lf 11879669925) (lf 11879669925)) (node (lf 130306960662733) (lf 14362116182) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 104463000387596) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 98962757812231) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 95665565499438) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 16845471756) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 14765113358) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 1035944471588290644) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 1144027563506122806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426865689) (lf 1022413883174158368) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 8560145016600784257046) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164750401552) (lf 1080962874132037660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 117111747322053) (lf 8265096220299510841420) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277117) (lf 127554355527716) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605869320014184452) (lf 8926461959) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877562298508) (lf 138546787581980) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5302214727) (lf 139653010145376) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 6124994650483552600078) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 9060515894) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 8264979113515059462196) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237843) (lf 1022399588717477908) (lf 121510599237843) (lf 121510599237843)) (node (lf 138554908508340) (lf 7010501419716539875348) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14564139161) (lf 1089656) (lf 14564139161) (lf 14564139161)) (node (lf 2072765) (lf 131948912345142) (lf 2072765) (lf 2072765)) (node (lf 977398781112287384) (lf 1022418281489170468) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178773) (lf 7010555466210603302938) (lf 3178773) (lf 3178773))) (node (node (lf 10773348927599102173188) (lf 954865381221548060) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7896134315035445444742) (lf 9298194953222417596492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 120960775381080) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 114361021104176) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3424613) (lf 14765490236) (lf 548871)) (node (lf 3825541157) (lf 1008919572671741980) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 139651802185806) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 7231790286609372577804) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 95666437537838) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1135002771930923054) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 1135033558256894052) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 7674566188674247294990) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46731190509587) (lf 102263507845178) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 131953475846196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1022420479572934678) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496542763149099064) (lf 118757188632596) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477261) (lf 139646903238756) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819308721) (lf 9371873833230728282170) (lf 12819308721) (lf 12819308721)) (node (lf 712783) (lf 1022424879364341808) (lf 712783) (lf 712783)) (node (lf 3408175) (lf 8560036935707285307424) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3539313) (lf 114362497499206) (lf 1335443)) (node (lf 3959808043) (lf 14362001436) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 138552693194836) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 7969714092754625363980) (lf 1859787) (lf 1859787))) (node (node (lf 13758505101) (lf 1144009971790233646) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 117659421818926) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556881) (lf 1022401787203895308) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 7010609502809062080526) (lf 2056437) (lf 2056437))) (node (node (lf 3691175955) (lf 113258624122958) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 9298239976024551850036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068054) (lf 1022425977399590938) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1139548160517701820) (lf 87970996813846) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4228079639) (lf 1144052852743716988) (lf 4228079639) (lf 4228079639)) (node (lf 13356277955) (lf 1080966172667314234) (lf 13356277955) (lf 13356277955)) (node (lf 123709823778976) (lf 1022421581634715708) (lf 123709823778976) (lf 123709823778976)) (node (lf 3211577) (lf 8560226086891635212320) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 12685025445) (lf 126450683117596) (lf 12685025445) (lf 12685025445)) (node (lf 121509793800333) (lf 138552827412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 118756651761676) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 98964972961844) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579221) (lf 1035923579860729902) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134467) (lf 1130488178395004942) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 82473304375316) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 14362386518) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1035945568885194806) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048106303450790821912) (lf 1022424878290599968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211529) (lf 14765178902) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 112155286749212) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 13691027532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 101166210285606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 98959536390151) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 6862999539014284247086) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 16912449636) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 7010438366023221690382) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 9060679734) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 112162266251316) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237829) (lf 1022408384810631188) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 7010555462912068419604) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397643) (lf 16912539772) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216705591) (lf 1135039055815114806) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218709) (lf 972867686110003236) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293461) (lf 101165404979226) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1080966172666970140) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 7896161339924160348238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 15235481688) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 990895284463042616) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 114361960628286) (lf 286739)) (node (lf 7046897705) (lf 113257751363612) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1035941172046774350) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 7969669056758351577100) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 954858787440328750) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 8264979110216524578862) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 138546787582052) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 90169483231246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83418980732527781374738436) (lf 927853682350473292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136297) (lf 1008905279289163828) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106488855) (lf 124809334931478) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 5903651740395191353366) (lf 2072827) (lf 2072827))) (node (node (lf 10478020865789331144716) (lf 126451891093509) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685090977) (lf 8855392020763685584954) (lf 12685090977) (lf 12685090977)) (node (lf 6510288977) (lf 1044959919931719728) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 101165807632416) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106501) (lf 3506547) (lf 14765654096) (lf 106501)) (node (lf 1400995) (lf 15033171996) (lf 1400995) (lf 1400995)) (node (lf 12249124496039062568972) (lf 1080980466318475348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1663147) (lf 91268860657676) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 918833288956182580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686377) (lf 126455514972206) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 1022413881831981068) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056439) (lf 104463134605326) (lf 2056439) (lf 2056439))) (node (node (lf 83573018345606) (lf 1135020364855738446) (lf 83573018345606) (lf 83573018345606)) (node (lf 105016045559963) (lf 102261292744758) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 1130522264061280282) (lf 1777753) (lf 1777753)) (node (lf 140204511772910) (lf 7010555464011580047382) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 516123) (lf 11677319196) (lf 516123) (lf 516123)) (node (lf 1613893) (lf 9372026955618059157562) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 15235252284) (lf 843875) (lf 843875)) (node (lf 3359035) (lf 127554087092256) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3506557) (lf 139271) (lf 139271)) (node (lf 15906250893) (lf 139646433263644) (lf 15906250893) (lf 15906250893)) (node (lf 8707800064226900869260) (lf 1035945570093285462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 5903624714399380570126) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 1144013269854748677) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 1144009971320422446) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 1022420479036063758) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 7674539170375017906196) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1080981567239487574) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 819254) (lf 12685107381) (lf 12685107381)) (node (lf 119311441764553) (lf 124809335013408) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 7010483408616565243930) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 6711328796) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 138552156323916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 15235334214) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342661) (lf 104464745218086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 112159112134684) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 98967723868206) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 138553901154406) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 6051225688587089690638) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 139646903238710) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 8855364995867386429492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 1022421578950361108) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 990893083023835156) (lf 7986798679) (lf 7986798679))) (node (node (lf 12483518610) (lf 123152013983749) (lf 12483518610) (lf 12483518610)) (node (lf 4228309039) (lf 1144052852273938486) (lf 4228309039) (lf 4228309039)) (node (lf 123160135106764) (lf 1022413883576811558) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326231) (lf 7969840201240773361690) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 927853678659469340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 117661569302606) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 1859804) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178841) (lf 118759604551736) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 127556100358206) (lf 1335429)) (node (lf 15637749927) (lf 14227767324) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 963886875201421396) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 6789095450437302304780) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 1035923580733145134) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 9297996778346138517550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 1135033558257041510) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 7674638246268285353998) (lf 958515) (lf 958515))) (node (node (lf 117110136283283) (lf 112156897542149) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511308765289750265880) (lf 1080962874132430900) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441748119) (lf 1130491477735243802) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 7969687076654419230742) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 270363) (lf 1135033558861054054) (lf 270363) (lf 270363)) (node (lf 104466222612656) (lf 123157785346106) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401054597152) (lf 1022421581366280248) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 8560145022098342395936) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155205) (lf 3408249) (lf 127557845188696) (lf 1155205)) (node (lf 12550791339) (lf 983068) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 1080980466855444564) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 101164465455116) (lf 8389533805) (lf 8389533805))) (node (node (lf 927820697673220230) (lf 963869285229969460) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 139649654702126) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 1022431474018287628) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056419) (lf 108861181181966) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 14227767303) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1144026463994478646) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 15234973722) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443678910) (lf 7010609507207108591638) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 516111) (lf 98959670804508) (lf 516111) (lf 516111)) (node (lf 97926681079912863791333380) (lf 113263388508236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 1130522266477199422) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 7010609514903689986084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 846773498378748044) (lf 1144040757645852700) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1695823) (lf 126458870415456) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 8559955861018387841038) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 117656670355510) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 12080037940) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623812) (lf 124809334865934) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 6789122476433113088020) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144031962157006934) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 16912449590) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622493385) (lf 15235022880) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260685) (lf 87971265249306) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 138546787041308) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 1080976068271964236) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 1044959922079203408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 101166881374256) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 1105948) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 810743598491795502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 139654083887216) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 6936669404126758780942) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 954865384510095418) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 954862083760619572) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 124809334915092) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 8560136008302017871892) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 126452763508836) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 9371864826031473524794) (lf 12819325103) (lf 12819325103)) (node (lf 1135030266232471756) (lf 1022425978204897318) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178789) (lf 107762474844186) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583082487942) (lf 112156897542172) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 8855401038958056620110) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 5682236762817187397644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293529) (lf 104466221613116) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 114361826410556) (lf 548869)) (node (lf 3825541159) (lf 954876376337989660) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 131955220676686) (lf 14027399367) (lf 14027399367)) (node (lf 128108541313192) (lf 5903624713299868942348) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1006739467) (lf 8053293063) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 11677384750) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1080987063388242016) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 6789122473134578204686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 102263507681338) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1022405086409916438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164280) (lf 107762072190996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 8053882887) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341497) (lf 8855364999165921312826) (lf 12819341497) (lf 12819341497)) (node (lf 794703) (lf 1022418282294476848) (lf 794703) (lf 794703)) (node (lf 3162407) (lf 127553684439066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3441009) (lf 14765555780) (lf 1204363)) (node (lf 15637815465) (lf 116556286296092) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 126458065109076) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 84671790792716) (lf 2056431) (lf 2056431))) (node (node (lf 9887797105876965343236) (lf 95666572296238) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702673) (lf 9371873826633658515502) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595473) (lf 1022395190134030348) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 7674674275065304383502) (lf 811059) (lf 811059))) (node (node (lf 954862087250813060) (lf 13825531982) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 1035926878395613236) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1022420479841370138) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703836) (lf 7010483406417541988374) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270351) (lf 138547391594616) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 123709823844560) (lf 1044959920468590648) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408183) (lf 7674737335355692335136) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 11879669901) (lf 1080987063388209180) (lf 11879669901) (lf 11879669901)) (node (lf 121510062301325) (lf 126458199326806) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980517101) (lf 8560172032700990390284) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1135002771931299886) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1022398488803180558) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 127552879132686) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 116557159006292) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 14227767350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 1022418281220735008) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 104463671476246) (lf 3547567) (lf 3547567))) (node (node (lf 15100813465) (lf 98964099989532) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 1044942873944719428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 96768163708966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 95666437472284) (lf 1187975) (lf 1187975)) (node (lf 1062952877964951692) (lf 139646433427484) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 43435743043599) (lf 15435874404) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 6493929531958414721038) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 126452897726518) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 8855274923874838855732) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1022401787740766228) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 8560027921910960783380) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 16912449541) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 8053882934) (lf 1564735) (lf 1564735)) (node (lf 1008925627905540248) (lf 1022420480512458788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195157) (lf 96767358402586) (lf 3195157) (lf 3195157))) (node (node (lf 12148056227) (lf 12482723868) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 9371981929517390020684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 124809335472216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 118759067680816) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 127555966140476) (lf 155659)) (node (lf 7046766629) (lf 113256409186332) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 8486511193479468286030) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 990873291277369356) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 837765197128482862) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1144009971319881774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1144040757645852772) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587536) (lf 8560009904213916385294) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190542357) (lf 1135009369605242938) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 12080578612) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1022425977131155478) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 1044956069761974292) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 139647037456484) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819308705) (lf 7896161328929044070458) (lf 12819308705) (lf 12819308705)) (node (lf 1040471) (lf 1022425978875985968) (lf 1040471) (lf 1040471)) (node (lf 3440943) (lf 91270202834976) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3359091) (lf 14765572166) (lf 1597587)) (node (lf 3959775267) (lf 117654455762972) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 87970325725196) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 1144009971924451374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450129) (lf 9371909855430677545006) (lf 1450129) (lf 1450129)) (node (lf 132505178579089) (lf 1022405085738827788) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 8560136005003482988558) (lf 2007267) (lf 2007267))) (node (node (lf 5838921751) (lf 113257751363591) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 9372026952319524274228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 1022431474957811738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 90170020102166) (lf 2089087) (lf 2089087))) (node (node (lf 221207) (lf 1144052852877934716) (lf 221207) (lf 221207)) (node (lf 13624713411) (lf 102262635266106) (lf 13624713411) (lf 13624713411)) (node (lf 123709555343520) (lf 1022431477239513148) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227961) (lf 114359947362336) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 11879620749) (lf 131948912345116) (lf 11879620749) (lf 11879620749)) (node (lf 130306960629901) (lf 139652339056726) (lf 130306960629901) (lf 130306960629901)) (node (lf 2072813) (lf 14765096972) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 98964099989511) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 9371981913024715604014) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1022405085873045518) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 5903651739295679725588) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 14362402902) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860061) (lf 117655797940278) (lf 68723570860061) (lf 68723570860061)) (node (lf 103972048137830297584074776) (lf 1022425977802244128) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 127553416003606) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 113254932594716) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965060) (lf 126457528238156) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 7010609516003201613862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187973) (lf 98965106622492) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 7527082325669036064814) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 17046683748) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 7305586271203111387150) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 138547391594550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 918833286741590068) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 1022413882368851988) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147447) (lf 96766955749396) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 17046741118) (lf 3959644179) (lf 3959644179)) (node (lf 4228341807) (lf 1144046255204073526) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 1022435873675477028) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326229) (lf 7010609509406131847194) (lf 3326229) (lf 3326229))) (node (node (lf 56628540203047) (lf 102262634922012) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 16846094424) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424597) (lf 103366441533496) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 8560262132181328658494) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1135020364117164060) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1135020364117508174) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 990874390789013516) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 954858787574546478) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 837765194913890350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461298454544) (lf 139646433427556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367650955440) (lf 8560036925811680657422) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980840614172431630340) (lf 954875280114745420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 8855446060660679245876) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839052823) (lf 1044959918186889238) (lf 5839052823) (lf 5839052823)) (node (lf 2089211) (lf 6493947550754970746902) (lf 2089211) (lf 2089211))) (node (node (lf 2214813719) (lf 126452763656294) (lf 2214813719) (lf 2214813719)) (node (lf 12685025441) (lf 954865383637680186) (lf 12685025441) (lf 12685025441)) (node (lf 6510288929) (lf 15235153968) (lf 6510288929) (lf 6510288929)) (node (lf 3244337) (lf 7674692299359418548256) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3539315) (lf 127557308317776) (lf 172037)) (node (lf 1532075) (lf 819228) (lf 1532075) (lf 1532075)) (node (lf 121510062301387) (lf 116556286427220) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 7010555458514021908492) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113811198713999) (lf 927840488210939956) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 131953073193006) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 1022418279878557708) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 8560172033800502018062) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 1144027564110495822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648923) (lf 102262634922038) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348821) (lf 124809334964250) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678910) (lf 96767089967126) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 4228046863) (lf 95664222879772) (lf 4228046863) (lf 4228046863)) (node (lf 55531042054213) (lf 1135009369001230394) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 16845865020) (lf 811075) (lf 811075)) (node (lf 3391803) (lf 96768029491236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3539325) (lf 204807) (lf 204807)) (node (lf 12684927117) (lf 1080990361923141660) (lf 12684927117) (lf 12684927117)) (node (lf 8707854109071898132620) (lf 1080981566367072342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 6124985643284297842702) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 9372080992216517935150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 1022425976594284558) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 990876590349172756) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 1080981567373705302) (lf 12416393367) (lf 12416393367)) (node (lf 1548475) (lf 15435874358) (lf 1548475) (lf 1548475)) (node (lf 119311441764505) (lf 138003474546720) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178765) (lf 7674566195271317061658) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 126450682740764) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 16845946950) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 8560172046994641551398) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 113258757996572) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 8264952088618760306734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 139653412798566) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 6125012664882062114830) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 139646432886791) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9298086853637220974644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 1022425976996937748) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 101165002326036) (lf 7986798647) (lf 7986798647))) (node (node (lf 12483518602) (lf 123152013983751) (lf 12483518602) (lf 12483518602)) (node (lf 69823216672815) (lf 112162668904506) (lf 69823216672815) (lf 69823216672815)) (node (lf 138553499295956) (lf 1022418281623388198) (lf 138553499295956) (lf 138553499295956)) (node (lf 3490077) (lf 990895282449776666) (lf 3490077) (lf 3490077))) (node (node (lf 783718705347707014) (lf 954875276826345500) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 8265105228598277226574) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 2056412) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211609) (lf 14765457464) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 108864805060676) (lf 1597573)) (node (lf 11879653541) (lf 1008922871206674460) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 8486466160781729382484) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 6936669403027247153164) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 1080959575597105157) (lf 1155085) (lf 1155085)) (node (lf 1369155862660448272) (lf 9371783754641110941742) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595533) (lf 1144040757646000230) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 8560081961807954444302) (lf 974947) (lf 974947))) (node (node (lf 117110136316053) (lf 1080976069681348684) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511308765289616048152) (lf 98964100382772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415303) (lf 1022407285701640218) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 8559982887014198624278) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214780943) (lf 1135033558995271782) (lf 2214780943) (lf 2214780943)) (node (lf 104466222612640) (lf 12483067962) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961617) (lf 1130507972423172152) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 104464342564896) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3424633) (lf 15571058792) (lf 1220741)) (node (lf 11745452171) (lf 16912449564) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 9298239993616737894484) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 7674692288364302270476) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842263877932630150) (lf 12080685108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 8855446057362144362542) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 1022435872064864268) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 990906276760911886) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 116554944118789) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 13825065014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882073) (lf 16845586458) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 990895282181341206) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 12080021532) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 927853680135880780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 103365099356196) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 1062952877965000868) (lf 131949449314332) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 5436465223) (lf 131956428636256) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 81373390077966) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 442373) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 1144013269854765108) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623764) (lf 1044959917650018318) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549845) (lf 6936696429023057936404) (lf 16980549845) (lf 16980549845))) (node (node (lf 14563877013) (lf 1089636) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 17046683702) (lf 16980091067) (lf 16980091067)) (node (lf 1008925627905638600) (lf 16845635616) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162383) (lf 90170288537626) (lf 3162383) (lf 3162383))) (node (node (lf 55528894308389) (lf 139646432886812) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 112158239916108) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 13959454800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 103365904662576) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646745) (lf 123151744991239) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 9297969756748374245422) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656526) (lf 16912449656) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129454063665) (lf 7010456380421731205134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 963872583764852794) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 954862085102796852) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834406084) (lf 1044959918052671508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 103364025614356) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 131950321729636) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 7822347331036307374138) (lf 17114325179) (lf 17114325179)) (node (lf 6510272591) (lf 1022431475763118118) (lf 6510272591) (lf 6510272591)) (node (lf 3195173) (lf 108861986488346) (lf 3195173) (lf 3195173))) (node (node (lf 1035923583015338118) (lf 1080976068271767580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 6124958620587021942796) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342681) (lf 8560172059089269456956) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 118759872987196) (lf 90119)) (node (lf 7046766631) (lf 963883575726948380) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 13825409102) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 6789068428839538032652) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812045835) (lf 139646903238684) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 95664222945326) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192783) (lf 8855473106447699329120) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 6936696425724523053070) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 1035930177802911802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 12080414772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 1022413882503069718) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13872496543863466033208) (lf 114359142055956) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 9060679780) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341489) (lf 927843785873408058) (lf 12819341489) (lf 12819341489)) (node (lf 1040481) (lf 1022420481317765168) (lf 1040481) (lf 1040481)) (node (lf 3309863) (lf 6493992592248802672672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3457393) (lf 127556503011396) (lf 1335435)) (node (lf 15637881001) (lf 1135023662652096540) (lf 15637881001) (lf 15637881001)) (node (lf 927853687049044106) (lf 131955623329876) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958091) (lf 6789122472035066576908) (lf 1958091) (lf 1958091))) (node (node (lf 9887797112474236461060) (lf 1135002772535476270) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686383) (lf 116559910174766) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556937) (lf 1022398488668962828) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 8560117990604973473806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 1080977169192976462) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 9371981916323250487348) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108004270019068102) (lf 1022421579353014298) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1139548161054703804) (lf 7969714098252183502870) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 516129) (lf 139646903238776) (lf 516129) (lf 516129)) (node (lf 4765294659) (lf 139650460008506) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 15235219512) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424567) (lf 8560181050895361425440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 11476967565) (lf 123153356161052) (lf 11476967565) (lf 11476967565)) (node (lf 130306155323533) (lf 131955757547606) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 107761535320076) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 1080962875541815348) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1144009971320258606) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1022399588314824718) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 6789077440436839301140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 116556286296071) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 14362001462) (lf 1548349) (lf 1548349)) (node (lf 66526963769369) (lf 1022420480244023328) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1144013269854748700) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 117661435084876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 15235317828) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 6936804525309719674918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1144052852273938460) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 16107044964) (lf 5302181903) (lf 5302181903)) (node (lf 17114734831) (lf 6789077437138304417806) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 131950321729590) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 9371783757939645825076) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 1022405086275698708) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 90169885884436) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 139646433263670) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008925627771322520) (lf 1022421580024102948) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227925) (lf 6936804518712649908250) (lf 3227925) (lf 3227925))) (node (node (lf 12148088997) (lf 1008908577555300380) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 1080976068808933452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 1044959922616074328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 14765391920) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 107764890763326) (lf 286731)) (node (lf 3825606697) (lf 1035941170838618140) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 8855446074954330406990) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 8559955859918876213260) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 837765197262700590) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 7600896323561772761134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 1135039055815114852) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587504) (lf 87970459942926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801187861) (lf 1135009369739460666) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 138550545711156) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401671) (lf 1022431474689376278) (lf 5973401671) (lf 5973401671)) (node (lf 1040507) (lf 14765162516) (lf 1040507) (lf 1040507))) (node (node (lf 10478020867438799962132) (lf 1080990363332509798) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819243169) (lf 116560715481146) (lf 12819243169) (lf 12819243169)) (node (lf 1040463) (lf 1022431476434206768) (lf 1040463) (lf 1040463)) (node (lf 3457327) (lf 7674638256163890004000) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8560262142076933308496) (lf 1597603)) (node (lf 3959775243) (lf 1035945568885194780) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 8486511196778003169364) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 98964972421172) (lf 1171471) (lf 1171471)) (node (lf 1974449) (lf 123156980039726) (lf 1974449) (lf 1974449)) (node (lf 132506252353737) (lf 1022407284762116108) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 103363622961166) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 113258758340686) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 9372080995515052818484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108004270018969750) (lf 1130517866014703642) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529086) (lf 6936723451720333836310) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079631) (lf 95661135872028) (lf 4228079631) (lf 4228079631)) (node (lf 13624729795) (lf 1144016568390025274) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 138003474776124) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277113) (lf 118757993938976) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 15906250917) (lf 8053882908) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898132676) (lf 1035945568885309526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 127552744914956) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 98965107179572) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 9372026949020989390894) (lf 33538930286613) (lf 33538930286613)) (node (lf 963886882651390098) (lf 1130491476929937422) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121131093) (lf 6789095454835348815892) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 117654455762951) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810909) (lf 1144031961552699446) (lf 68723570810909) (lf 68723570810909)) (node (lf 103972048137830297449857048) (lf 1022431475360464928) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 6789122479731647971354) (lf 3260681) (lf 3260681))) (node (node (lf 3422855203) (lf 116553870131228) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 124809335324742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 990895283255083046) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253509) (lf 8925921308) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 7822230230848925761582) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 131956831289446) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 82472901722126) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 138547525812278) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 8486421107193269551156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 1022418280415428628) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 6936804515414115024916) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 17046683655) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 138546787582006) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103053717709) (lf 1044959919126413348) (lf 139103053717709) (lf 139103053717709)) (node (lf 3162391) (lf 7231970438291049119770) (lf 3162391) (lf 3162391))) (node (node (lf 88858040197222780681601030) (lf 1135009369000722460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 8265096221399022469198) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 127558584336488) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490133) (lf 104465953177656) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 118760007204926) (lf 1138821)) (node (lf 11879653543) (lf 1144027563506122780) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 117661971955796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133264657432618) (lf 82472767504396) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 11678031918) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 8855274920576303972398) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 9298240003512342544486) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085497268139327664) (lf 91268994875406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83418980840616371656237060) (lf 963882479369502796) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279119913) (lf 9298167918430513791028) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511405016791359471638) (lf 15234940950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 6936669408524805292054) (lf 2056379) (lf 2056379))) (node (node (lf 2214813711) (lf 126451891093511) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 117660227125306) (lf 12416589985) (lf 12416589985)) (node (lf 6510223393) (lf 16845766704) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 7969840204539308245024) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3252619) (lf 1044956074325377112) (lf 303109)) (node (lf 1400971) (lf 15435874332) (lf 1400971) (lf 1400971)) (node (lf 114912724082829) (lf 8855473099850629562452) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 96766418878476) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 954862085975212084) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 11677925422) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 1022420478901846028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023635) (lf 107761669537806) (lf 2023635) (lf 2023635))) (node (node (lf 117657945956486) (lf 14227767301) (lf 117657945956486) (lf 117657945956486)) (node (lf 103916399583387) (lf 1144016568389681206) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882133) (lf 138003474497562) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204511772862) (lf 6936804516513626652694) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 188431) (lf 1135002771930857500) (lf 188431) (lf 188431)) (node (lf 55531042086981) (lf 1144016568390189114) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 1022431477373730878) (lf 811043) (lf 811043)) (node (lf 3440955) (lf 7010591500505180471332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598023) (lf 3359103) (lf 598023) (lf 598023)) (node (lf 15906152589) (lf 126451891093532) (lf 15906152589) (lf 15906152589)) (node (lf 8707854107422429315212) (lf 9372026971011221946454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 6936642382528994508814) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 102263507337270) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 918833285130797108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1022431474152505358) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 8559982885914686996500) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 117655797940229) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 16107044918) (lf 16980091067) (lf 16980091067)) (node (lf 123709622509769) (lf 1044959918857977888) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 7969714100451206758426) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 131948911968284) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1008918473428697164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 14765309990) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 117656670355484) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 810743597149618222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656582) (lf 16107110512) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040714415) (lf 6493947546356924235790) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 139647037456438) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 9371873829932193398836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1022431474555158548) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 7010609506107596963860) (lf 7986667575) (lf 7986667575))) (node (node (lf 102264984453258) (lf 123153356161031) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341879) (lf 8265060181606887161914) (lf 8523341879) (lf 8523341879)) (node (lf 138553499295948) (lf 1022420480646676518) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211553) (lf 103364428267546) (lf 3211553) (lf 3211553))) (node (node (lf 8486285992611741450374) (lf 13690830876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 963883576666538062) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 15571116136) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227993) (lf 127555697705016) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7969930296323065118788) (lf 1138823)) (node (lf 12416524453) (lf 116554944118812) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 963886876543598676) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 7969687071156861091852) (lf 1941707) (lf 1941707))) (node (node (lf 42333143965709) (lf 1080959577006932014) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450159) (lf 113261375242286) (lf 1450159) (lf 1450159)) (node (lf 123709085573321) (lf 9372081023002843512934) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 96766553096206) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 112159112495180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 1135006070466183220) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 84672461881366) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 4228128791) (lf 1144040758250029158) (lf 4228128791) (lf 4228128791)) (node (lf 104466222547104) (lf 126456320278586) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890961569) (lf 1022425979412856888) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473717) (lf 7305793446681575456800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 17046683676) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 9372026969911710318676) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 7969840193544191967244) (lf 8389501029) (lf 8389501029))) (node (node (lf 927837190414786694) (lf 1008905281503756340) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 1035923578652753966) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1044959917515800588) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 114358739402766) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 116557158842452) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 1008919572671742006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769429) (lf 1022407286104293408) (lf 66526963769429) (lf 66526963769429)) (node (lf 3416479) (lf 103364159832086) (lf 3416479) (lf 3416479))) (node (node (lf 6509830173) (lf 1008905279020367900) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115943860034904068) (lf 927853681478058060) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 15235268670) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195197) (lf 104464611000356) (lf 3195197) (lf 3195197)))) (node (node (node (lf 335897) (lf 3473791) (lf 335897) (lf 335897)) (node (lf 1062946280492531852) (lf 1135039055815114780) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 44535523106831) (lf 15033368672) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 5682272792713718054926) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 1089590) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 7600896326860307644468) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 15234875406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 7674566191972782178324) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 1548469) (lf 1135030259721961526) (lf 1548469) (lf 1548469)) (node (lf 8265118743802991411352) (lf 1022408385884373028) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3211535) (lf 7010510430214329516058) (lf 3211535) (lf 3211535))) (node (node (lf 10773132748219717271556) (lf 918836583665713180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393151171) (lf 8855473095452583051340) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 15235416144) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 104465416306736) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646761) (lf 126452763508764) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 9371756733043346669614) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416623758) (lf 17046683768) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992464) (lf 84671925010446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 963872583899070522) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 117659824472116) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 15234924564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654554501334) (lf 104463537258516) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 33537319477275) (lf 131950455947364) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325167) (lf 7896134307331279798330) (lf 17114325167) (lf 17114325167)) (node (lf 8523620439) (lf 1022435873809694758) (lf 8523620439) (lf 8523620439)) (node (lf 3227941) (lf 114359544709146) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 112158239719452) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 123159127523406) (lf 7047094345) (lf 7047094345)) (node (lf 131957033582792) (lf 7010402336126691033100) (lf 131957033582792) (lf 131957033582792)) (node (lf 3318163) (lf 107764756545596) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 1044956072446328892) (lf 155655)) (node (lf 3288670245) (lf 13825064988) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 138552290541646) (lf 15638012103) (lf 15638012103)) (node (lf 131957033337000) (lf 6936642381429482881036) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 9597722763) (lf 810743599364210734) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 95665565122606) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 126451891093604) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 7010483402019495477262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 1080966174076698682) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 126455917625396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1022418280549646358) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 8560262109091584475156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 138547391594596) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819341473) (lf 9298086856935755857978) (lf 12819341473) (lf 12819341473)) (node (lf 8523538511) (lf 1022421580829409328) (lf 8523538511) (lf 8523538511)) (node (lf 3359023) (lf 90170691190816) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3482023) (lf 990906280519008326) (lf 1597579)) (node (lf 1400875) (lf 1144030862041055260) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 14228062292) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 13758472331) (lf 1135002772669693998) (lf 13758472331) (lf 13758472331)) (node (lf 1450153) (lf 954858785225736238) (lf 1450153) (lf 1450153)) (node (lf 132506252353741) (lf 1022399588180606988) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 101164599672846) (lf 2023669) (lf 2023669))) (node (node (lf 3691192343) (lf 1080977169327194190) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 1080962874669400116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 972895731106496662) (lf 1130507970409906202) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548161054572732) (lf 8560009908611962896406) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1812127759) (lf 139646433427463) (lf 1812127759) (lf 1812127759)) (node (lf 5570601027) (lf 9298167921729048674362) (lf 5570601027) (lf 5570601027)) (node (lf 123709823844512) (lf 16845832248) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473719) (lf 108862389141536) (lf 3473719) (lf 3473719)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 12684976269) (lf 1135030259721961500) (lf 12684976269) (lf 12684976269)) (node (lf 130306960629957) (lf 14362280022) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974509) (lf 114358605185036) (lf 1974509) (lf 1974509))) (node (node (lf 3288473615) (lf 1080962875676033076) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 8855473078959908634670) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1022401787338113038) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 7969669061156398088212) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1144030862511161428) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 117654455762998) (lf 33539064504349) (lf 33539064504349)) (node (lf 103971162662587912732344344) (lf 1022421579755667488) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761))) (node (node (lf 123156108083344) (lf 102258474139676) (lf 123156108083344) (lf 123156108083344)) (node (lf 954873085387358340) (lf 8486466156383682871372) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 16845930564) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 7010591501604692099110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384583) (lf 98964972404764) (lf 1384583) (lf 1384583)) (node (lf 26941189349415) (lf 810743594062610478) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 983140) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 6936651389728249266190) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 8926462006) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 7896125296833490157620) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330785941) (lf 1022407285298987028) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 7010510426915794632724) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 16912449543) (lf 3959660571) (lf 3959660571)) (node (lf 4228341815) (lf 1144040757645852726) (lf 4228341815) (lf 4228341815)) (node (lf 123709890928845) (lf 1022431475628900388) (lf 123709890928845) (lf 123709890928845)) (node (lf 3277077) (lf 990893083426488346) (lf 3277077) (lf 3277077))) (node (node (lf 810740302977712260) (lf 102261292744732) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093574) (lf 9372026965513663807564) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 14496325720) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 7010609525898806263864) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 108864402407486) (lf 548875)) (node (lf 7046832169) (lf 1080977167783411740) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 113257751543886) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 81373255860236) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 927837189810274350) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 102266258800686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 1144046255204073572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8892402629997261095088) (lf 8560027918612425900046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83417800140907063963435012) (lf 1144016568860000314) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401623) (lf 1022435872735952918) (lf 5973401623) (lf 5973401623)) (node (lf 1007675) (lf 127553281785876) (lf 1007675) (lf 1007675))) (node (node (lf 10478020867438799962124) (lf 1080990363466727526) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685090993) (lf 954865382295502906) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 1022435874480783408) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 96767761055776) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 118761215164496) (lf 7158066364012550996100)) (node (lf 1433771) (lf 1080981565829988380) (lf 1433771) (lf 1433771)) (node (lf 12249124497688531386380) (lf 1035944469373681748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056363) (lf 7010510422517748121612) (lf 2056363) (lf 2056363))) (node (node (lf 5301985295) (lf 837768495663366196) (lf 5301985295) (lf 5301985295)) (node (lf 16174686353) (lf 11677761582) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 1022408384273760268) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 8560145012202737745934) (lf 2007219) (lf 2007219))) (node (node (lf 118207768879251) (lf 1135020364721520718) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 12482723894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1108003719927611542) (lf 1022435873004388378) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310388927) (lf 91269531746326) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 221199) (lf 927837185984806940) (lf 221199) (lf 221199)) (node (lf 8338874188302428700867) (lf 9298239979323086733370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1044959920737026108) (lf 827491) (lf 827491)) (node (lf 3309881) (lf 14765260832) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 12685025421) (lf 138546787418140) (lf 12685025421) (lf 12685025421)) (node (lf 8117504253868195217548) (lf 117655798054998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 5682263785514463297550) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 1135002771931463726) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1022413881966198798) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 6936669407425293664276) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1035945571099918422) (lf 10268893333) (lf 10268893333)) (node (lf 1423171021246464028) (lf 15033172022) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 123709622509781) (lf 1022435873407041568) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 6936696432321592819738) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 442396) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 13691191372) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 1044959921408114758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293509) (lf 103365233573926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 102263507337244) (lf 1384581) (lf 1384581)) (node (lf 25841409253391) (lf 7896017207143898185774) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 15436021862) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 5903651735997144842254) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 139646432886789) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 113261777895476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 1022420479438716948) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 7010591491709087449108) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403070090) (lf 17046757502) (lf 10403070090) (lf 10403070090)) (node (lf 8523341883) (lf 139646433427510) (lf 8523341883) (lf 8523341883)) (node (lf 1135030266232471756) (lf 15235055652) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227927) (lf 7674692296060883664922) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1144016568389681180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 954876378753957966) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1802339) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424599) (lf 7674737348549831868472) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 14765506622) (lf 1204357)) (node (lf 12416524455) (lf 963886874261880860) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 5903651734897633214476) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 95666437914670) (lf 13624369291) (lf 13624369291)) (node (lf 1369121227842846736) (lf 837765196256067630) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912858317001) (lf 9372026979807314968678) (lf 114912858317001) (lf 114912858317001)) (node (lf 974965) (lf 7010555459613533536270) (lf 974965) (lf 974965))) (node (node (lf 99516071190675) (lf 13691297868) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511025036863824265240) (lf 1035926877187637300) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 1022405086678351898) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 7010456384819777716246) (lf 2072701) (lf 2072701))) (node (node (lf 4228128795) (lf 126452897874022) (lf 4228128795) (lf 4228128795)) (node (lf 855787295642878112) (lf 9371909862027747311674) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332287299617) (lf 1022420481854636088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 103364830920736) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3375481) (lf 14765719640) (lf 565253)) (node (lf 11745452195) (lf 16107044892) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849541) (lf 1035944470581657684) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 6936804511016068513804) (lf 7584194661) (lf 7584194661))) (node (node (lf 783705509597364358) (lf 954862082686615559) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 1022425976460066828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 990900779202691086) (lf 2023603) (lf 2023603))) (node (node (lf 117657878806662) (lf 14228168788) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 13690830902) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 1044959918455324698) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204511707326) (lf 101165136543766) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 516119) (lf 1144009971319816220) (lf 516119) (lf 516119)) (node (lf 97926090784102505085681668) (lf 9372080998813587701818) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 1022435875420307518) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 101166076067876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 15906349197) (lf 1135033558256893980) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898083468) (lf 15033204832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 7010429358823966933006) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 102263641554998) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 954862082686631988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972254741) (lf 1022435872199081998) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 84672327663636) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 117655797940231) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 983094) (lf 12685107381) (lf 12685107381)) (node (lf 123709622509721) (lf 10738229280) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 8560009910810986151962) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 8053506076) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1035940071327170636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 124809335406672) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 127554489745446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 1089564) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 8855247898978539700270) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936862535504150670) (lf 138554572243056) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9372026984762097385646) (lf 6789095451536813932558) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 927843786745823290) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 116560312827956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206549) (lf 1022435872601735188) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783975) (lf 7674692292762348781588) (lf 17114783975) (lf 17114783975))) (node (node (lf 102264984453258) (lf 1144037459580928096) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341871) (lf 918836585276473402) (lf 8523341871) (lf 8523341871)) (node (lf 138553297895628) (lf 1022421580158320678) (lf 138553297895628) (lf 138553297895628)) (node (lf 3244321) (lf 104463939911706) (lf 3244321) (lf 3244321))) (node (node (lf 1035920284480454790) (lf 1008918473160097820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 8486466157483194499150) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 16846225512) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 990896384243122236) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 8560226106682844512324) (lf 1204359)) (node (lf 15637749925) (lf 1035944469373550620) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 123159530176596) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 990876589812301836) (lf 1941675) (lf 1941675))) (node (node (lf 9887580933094851559428) (lf 1080959575597105159) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174686383) (lf 8265069182209072152622) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 1135039055815180400) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 7010591488410552565774) (lf 974899) (lf 974899))) (node (node (lf 954846693886673028) (lf 1144026464464650316) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622745) (lf 1144013269855141940) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 1022413882771505178) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690684) (lf 6789122477532624715798) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 270359) (lf 1135039056419192944) (lf 270359) (lf 270359)) (node (lf 104465954111648) (lf 131953878499386) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 1022431476971077688) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 8560172043696106668064) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 123152013983772) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 123159664394326) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 103363488743436) (lf 7315693645) (lf 7315693645))) (node (node (lf 927837190347636870) (lf 98964972798004) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 1080959575597547566) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 15234859020) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 118756785979406) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 116554944118791) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 113256409186358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865737) (lf 1022408385615937568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777233) (lf 98962757812252) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 116561923440716) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 16845881406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244349) (lf 8560172045895129923620) (lf 3244349) (lf 3244349)))) (node (node (node (lf 598057) (lf 3506559) (lf 598057) (lf 598057)) (node (lf 1062952877965000844) (lf 1144046255204073500) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5436465167) (lf 138553498501216) (lf 5436465167) (lf 5436465167)) (node (lf 8523735087) (lf 5903633721598635327502) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 8926298166) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 16845488142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443416757) (lf 87970862596116) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563942553) (lf 16107217008) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 126450683117622) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905638552) (lf 1022413883442593828) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293455) (lf 91269800181786) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414891845003001860) (lf 927843783054671900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1035940072535146572) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 16846028880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 107763951239216) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7379454317793767374980) (lf 131950321729564) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 837765192095285294) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 139654889193596) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 6125039686479826386958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 963869283015376948) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406036) (lf 1022401787874983958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66527500640313) (lf 7969876226739257507860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 8053882885) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 113262180548666) (lf 140200551866543) (lf 140200551866543)) (node (lf 794711) (lf 1044959919260631078) (lf 794711) (lf 794711)) (node (lf 3260709) (lf 118757591285786) (lf 3260709) (lf 3260709))) (node (node (lf 2751782949) (lf 1135019264605519900) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 13825245262) (lf 7047159881) (lf 7047159881)) (node (lf 131957033582760) (lf 78074720927756) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408225) (lf 990900782289698876) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p29093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf40f343c5807e0f121e1c03f07850f2601f83c8878f00fc1e343cb807e0f2a19dc71506750cf638a833c867f1c5419f43418e2a0d02394c7110e511c8e3888722a2b701248ad51238c8e448a40cc04d10311cee1bd817080271cec009510981aa0fbc8845169816e02440498632a2cf3b0c0ca8f82a2cb07ac2f58fd6a2c714dc7a351618c5608fc11e86c522bf1324265802e9fff18ac314809921393f367ff85c71f99457632c85caa2b703742349156a2b3119c1d683e2a2af024c05c5155809201341475153809e149a8a8ceb104d63f4287ac027084643d28a7c4c30a01387e0bc81851c3d4536333914b883611ea8a4c01d003e05ba8a3c66709361a42390c70b0e41451681e8804a2870db41b288f0909316c432d86f322851ffe2cc87ff1091450e0f585caa2830ab41314e278e16389a89fd09304e544f6368913b8c7a1c6e385871aa2730ab4119825ca26f04ac3d2c83d0f4a0c1a89acfbb1df60b3c7f55133807200fc2538456a26305fc68b512f8cce127c23e471d8e161c72822c229208944b60f4912b852a09ca894cedf1c5605fc7ac51278cce127c34850898cc61a32713c71b0e5b42243964e1b8f62389c0bf8f4e8f6305e40c28e1a8e431c843d845178a2e1b12892c70f04520d941935123807200f414f822f04b944861ae82eca23f189c34850958f1a1eda13bc65b0de607ac84a82768f0f215c3c3511d83fe35fa87fd0ff00c1446e03090ff0149446601f9024a22f199c24f868aa22b00e401e868d2227189c12e51118cca43a2887c6630bb5443633482a50d19202e413880a9983377c6e3842b1981442e32c85c88e9720d43a58060a213124c86ed0dd00c11dee030877b03b9441e404883d109944160a9807ea20709f40fa476d90861db2416c84b105a1a92880c7f30ec721143b150ff8eaa1d2287ec777038143ee5fe8587187d15ee625857b181143e62be858117e143de0aa81308f271eac3c950f587ca11fa879c4af00fd43c641e87a4905f20f441786a48f33212c3cc47f5906a1fd23adc8430eb543be6248587180d43b640a87b68eab21143aa50eb82be039403f50e9855a1a32873c0e700fd439615683a08fd31fa426d477b8ef61d22871d0470f4543862a6874d80c21d343fb50dda1ba1d2a86fc7f521bb20d43f2477d906a1df24c5c989131601fa86dc0dd00fd05ce0b0807e82e305cc011817085670acc158807e8a0b0a7c334829089fb13f435685048e671c4c37b866b0e65434e37a90d2a1171c4484547ef907a1fba3ddc7c50f75436614e828ca11f1e9c40ac827102921563878369211d1cb642a87b10e1a1cb434f8326a1af415442347ff90961ffa86ac0db0171434e0958308a1a3023c0b747258c861c92867c49b08f1433620d844ca197103403f50c98e9a01823d5c8350f55431e10f86048f5f1ff43d750bb8a9e42ea1bfc71506fe1cda862c5d50c05206e33486908c2b206c30a50c38cca1cc2860c669051942fe37c873095f71b4c57d473d8e7a212285ec71504720de419f50bb898614a285cc6af0d8613fa85bc33b0d6e1ce285ac07700f6071a400c6650e6d1d063a088008abf03ec09b455b8ab601ec2af50b3898a131c017452d8e2a1be41bd87348a4f14b435a8526a163197c38686ef06e61cb2857c423084200ba856c70d0e321734855c70d0dda196439650a98b6e19b41ef86fb0bbd20662db85bb03e91d163a288190c29429e20f841d005d4296015816ea1470d6c325825aa143178c2e5509f9026216a84ec5b90b7600ba3efc8270fbd426e2b586490e51426633f88491096208284bd03d103d41ee326907a8f67194c3c7c70d0e591cfe7cd8efd030a39022e6d08910a9118e2d887b30f6e1cf439f87891022206c13c85cd08c618523a1c7430f1d42562e590938f16204e41e8812a12308a4139508f85760c9a846c22905760cba845c5690db61c8a844c857108d1e36413878c8cdf01340f9866f00190c6618c80610f5a1d3640e874c8ba30ea41f14281809a174414081f485ef00f410981cf03cd0bb617686af05ed421e026821504fa07ca07cc0f901ee1b12842c2bd0675420e35b86c30a493ea61ff83fb1f513e8e1f883fb1f45420601d815900fd41fe2ea840720dd3e96176821f0c053e7e10a821304b53e767ce8fa507da3e7a7cec3f307f23e7283ec4010806113283dc715046618ca83cc66d083618ca837c04d20dd3e16107820b1f0941de026821700fd41d607a811ca0e7083418b507181ea056408e506f83ee00b41f2506d809e101c03f506b9f6219ec7d5506981ea0b8c08e50678156193412d477b908a1dea006c21320cd0006006800103b9419e02681cf03ed419613e9063809a08540fc4005801e0014000806107a21d1c3e9c8430fa54186252807e8e431d144238720a0bf19cc1be8732a0bb08cc130825b0682022407080aaa0b7104403f5059a0b21c8442387450f6220ac19386130d494166305860d0d4a0c9c417883d0f69415e0798120a0ab215c3d844b78e1a0aec377832f20921cb2258c4b100ee12da829c71504660d4c19f50518c960d8412f504f8c9215c2826c7110c961b6c1b08724a0970af417a47278e221c9a824c859208f212c3d9504585720c9a821c7110e4941062f08702a07f0aec196503d90ae21522ffc3ad07d117f62fe807d0bfd) (ReplayFast.packedGroup 6 0x43416a526986860b1409b52678d921c72932c33d067e1adc931c6270e71498631f85c2a4bf1d643b3525da1924972266c103099a009c0b7525d8fee15228b0d1610675496e325835b2085496607d8132a4af0adc18352558c4e0d0a929c64b2085494636f86c4a49f192c926c3612085492e0ec85c0a49319b437d83df0bb1491e2098606a48b18f438c5243869220d2920c35323b148fe369871ca47b1b7482151f786f60d548fa91f7208548ee373882ea47303940e352378dba0d7c8215235845e0a42919c22f0c65170e1da85c2a4630af48b0908486670ccc362522f83d6434a916d161068147ce39a87370d6e47ca915c4992453106c8e3c66d238d489e043802ea44b02bc13b521186f248428d5c6d52355488e38c863d18c9488629a84d8a43f053c098521da13e212290dc6fb0bb5486637981eb1092423e8478304a42f0af419e521586ce2ec211fc23f067d484e2f085daa42308e48e2520f869a1b5438e520d815e198413a520b8f7e1d9408752098d921b4c61c52078ea2211a902c1eb1fa1480e318825ea4030aec19451ff82aa04d28fec0df08a12b8e5718b29068e2eba571c34d06962b8a8fdc21703f147e603a8079038d47de30b861f107947d635386af0e7247ce313833aa3e301dc1e251ef898613fa8f6c3bf09f51e4e18b8793053547ae03984baa3d3059c19451e7857a0bc28f2c33102e1478e0a88130a3c31d8c3a451df80e615928eec37b2399476e25f84d8a3b308cc19d50dd857a1b12248d0dd0921475e42c91d58e7a1c628e9c63d23a31b4438c51cf812202fa8e6c2332389472e11f90b2a393078c12d418f8ee6063a8e3c3df08e947161a89084a3871bdc3358730a3270de48c951c18f8a1f928dfc5e10a621c028dec5cd0e3546ee3f68850a3731c6c86b8328a36f059c8ba51b5815e3a9a8c3c56b230d46ce26184faa363064c7a151af843207ca8d6c56d078a14040ac80f905b604728d5c34d0e3546a636991788f870edc3e18060a34f1f6441b51a586160bba8d1c08f016d468639e8838a33f03ec8cec1530261466e36585e50e0546661128604a32f1e543a7519582b204728c9c2390675464604780bea31f03e408e518d8e9e1e5414c518b8bca440e31f9102a31304b43b68746a30f19243915185811e43528c1c08f0171460624c841b08e90a8e15182a100fd45fe1be917d8ce61cda8bdc5710e4545e63208718a2ef1be482f517584520d2c38d90d7065545ce06e80bca2e319c485f456d8c9215b4391516f81ce071a8b6ce8d033a39b218cc20d063145a615582a700fd45761f19141805604c289cc0fb0261446e366853d0e01442e3a78795053544262938525099604c2881c3b50b7d43d6114832ea16f088c302508d8ce21cc2834c0db017911de3128476a0cf0ea41f2505d8a6a1c02231c66108c541660239108a08b00c488d503f8e2a417242bc70b20b1212e0249168908b007487a48438072419a13bc5b104ed20f638990b6896f0da425b483b8b6245723d8c1870f6120d63879044906716c488548318c8e4502413c647227120960269102903b0d94846480f82b241a2195c70f065516fe2d785be821f00cc08745c98b6217220efc03503bd077601a81dc877300dc1dc43b7806e0eda1ddc0370775028e01880a2813f00c404f40a180620282052c031014904b6021812c822700cc08940b1808202c20f7c04503dd07c602281f083db01140f64115806604521dec0370779078601a81e0822300cc08848078e1e40fa1e9c04707a50f5602383d487a3011c1e843d7808e0f5a2e5c5b10b95200e42588068ea3215c3a847d990ae203a3e6c81d0f991dfe40e877e8eb320743ac47d7903a1f623e5c8350f951dbe41a876e8ecb20d43b247c5906a1f5a3d0c7c50f411fb640187ec8fc3200c3f0477390061dca30ac8270c29205e4138824901320f441d479b907a1e6a3f5c83d0fd51f4641e88088f871f0c3e847fb8f861fea3f3c7c30fcd1f763e187dc8ffb1ff440b47958ffa1e523c2c7fd0f091e063fe87808f9321143e447bd908a1ef2009c84300251e0e42187828d4b20cc352482b90621a923a8c82b0d4901863a880608e9f1d3c03047498e9201823a3c74700c1428632885b121410c9e3878326865f1c3c19743298e1e0ca2196c70f06591c6638587188e3f1c2c38f45c18b5e17022e1c5af0b8545660279158a2af01248ab50f7809643da86ac04921a9443e2db910ea29b126c8a651478c8a451a899c645226545ae117850490031c4c40047258e221c92861c71321850dfe339837ea17f1c4c85f4281842a0a02337c2130cdd174602785d0a14708cc851455f8096157a84dc7112135421638a9084a0e300ec838507f843241fa83ac03b20e9417e389905e83e701340f941f5809a07d20fbc04d03ed07ee02681fa87cb013c1f243e9809e0fa21f1c04f07c50f8602783e087cf013c1f345ff809e17fa39ac7130e691cde38987368e631c4c39847398e261ce20fcc04d03f10d0e38a8342815700e405543af8b720eba090c03b0241047e01d811e823b00ec08e40bb809202ea05fc049017d177e2db85dea0af00ec82b4133809604ca09bc04b026d04d60258134817b012405e40b7809202da05cc049017104c60258130824700ec09145dd8b6e17722edc5b70bb517662db85d883cf)) (q (ReplayFast.packedGroup 6 0xb1c267800700a60b6c08d80551cb61fcc3b1811285b70b6c00486df008a3a540238eb919be33749ac40558012133c029805502a205547468ebf0b26153216dc2db008e3ae4202840100f6002436f85010986131c09942db80f6002436f80471d72337c66e80f305ce3a9c16d935485cf00240238eb9080a01f403d80770dbe2182004c0471d720eec004893f1d6900261738e5b008e3ae4299851d1d7e269c0228e9509ae002445b82f71d220b3c3c18ea68013135c2838009000e014c02a82c70dba044c3b3876b0f9a1fec1db8547084e163c2bc8ec085cf0eec0238eb90a66147475f89a7008a3a5482b82eb05ce3a44753893f1d6a251476182192189251637f85bd130524fe1d483c68777011c75c85330a3a3afc28380451d2a01f41ed84070806100400681f71d863af475a8e91005216442de83bb09ae396c96d85ab12e50eee004805300aa151c1dd87cd0fed14ce299807b026914ce9ae8ebf008e3ae40228e9520fe3b0c49f813302a2053c0a98e5b1d4e1bfc4a2895709ae14cc75a8ec112ea0ea41e1843b0b5524fe4d3802b01e6396c9af83c71d6a135c4a2893f0dfe16f475382e51d214d7e0228e950f063a9c37f894509ae0f1c75a535d808e3ae40aa935b880a1582460c2cf0b7a23024d3c0451d2a011c75c8cdf19ba269c0aa851d080a4d66099802b25de175c1f25357a5de04c2430c0451d2a011c75c8cdf19ba21840fb802903ae4d56290813290c33afc0228e95008e3ae40258cdf19ba17542eb8ec325de1bfc099886107b601fa290c5210a461b124d3c0451d2a011c75c8cdf19ba4d5429085230d8a4bbc0eb892b03ee01e4098492b808e3ae466e8cdf0a464bbc75f80451d2a0f7c2ea91c31d8624ac37f919d1d4d24ae4d3858d12554d560228e95008e3ae49aa85d719ba337c9778136a6ab3afc0228e95008e3ae48338eb5001a41fc7488ec30b7a24fc4a68535130541be03d807920dd4d4e10b81f6a6a303cc0a78132a69f053c0a98e5b059e3a9a2b6c6db0ad908f6161823d067546be2ef91af0bb14d363268260a60b1b2c98251fd81ce47f29a5c0d923454d2634386830c654d1e1bd8800a68b1bbc3c751c78836126c8e352318df648c29a1c02903cd4d0631e85e523494cfe2db86fb24a148f6280844909fd0d6632183592479494626192508d2b0acc349c6950c2e1a4a99ec645094e1a2a99dc7192673468438053378df21cd299ac3df24924ca429785df21ee0864999c02903e54cc61bd8732a65f054c09a532d8fb2211a995c84f102e19f2994c3df0df6149287ec74b21f94c9e2f78700a64b1b6c82150798b6e41e2991c35d05dd4c860668297013e1d543c8531fa6061c023ccc79910714c761b0864b0e514c6e3c78611064d134e3cd8809105e0b542698704a6331c0c98bc80910454c5633290be8fc34a043c744318fc210c2216c5bf085a1f863f0880c85930b243a853138c96422a324c649246d425e32986e50bde425a988c6db0e4d425e84b878ea613096c13082ab0155472e36192e123960d02866c4992199474631c91d12611469642e885b101620242e0870303b24692987c6b705dd4c3631c871ea6034c0442e530b857a412c1778159023d4c2631c87190d922b02410c80310414a5e94b885aa60f17bc2e093030e054c162f785be94f31b2436a8a78a607200c41c524b9016492a980c8170cfd4bfe31c8718a5fb1b541a4871aa5f718e436a8718a4631c549185097a12e19f297cc6d30e314bde25884bb01ba11fa84fc0e70b42071a097c029004604bc84f52f581f24b6a979c2cf03b94bc609992ef81fe03f436252ed810e035c05586a3016e106c33a92c4a5d713b496d52ab82aa4aaa974c4d725cf03bc08952e58c2e1894228445788ae187422752e3889610e431952e1858608f41a052df821e0c5c96ec7af0ed14b6e0ab811ea5b3171c0f7478382a6085c19041ed8f0607b413280b6887b10f41e245d38ba6146c1f252d7819600c402180ef0e921d8c96952d5805200940ba52d3830a0442051c75501454b46078817902211dc62cd869088fb1f743b8447788ee11f2967c60500f2158a966c0e909754b2e0398562a593110c25d514b8ce2452a963c6170c4a114a962c64d24654b0e0af8562a583178c62852bf8bc60ee295ec0fb21ed4aee07e8340a13318e484c52b987e61d2a95bc12b24e63d1a222c61d0c62096a21ac435088a18ca277c225248d138e27184ef0d894ad608086c4a56703bc08852b183a6079a957c21303e54ab6087800b8016027a955c51d02654aa6283855ca54f03d408f52a5811202aa951c09502dd4a8604180b0a53f13b408f46a3810e035c05c469b8d361a8c94ec78f20934124193529b8116038c05552998436079a84cd0990e31432e01f90caa52f202438152958dbe42cc28052938d961b94381883f106e202c81e85bf252318243c7528f8ea220da946c2bb10ad4a2e88385be9f1b031c0628f8c9d03034c0648e80a5130fec6ec52879b9635f42e38de4a50b468438e509fa2be14a2419c6ed2156427c41952838d6e1b0c2944275845209d28bac63d22e9419e2009066a503202442d527f8396077293ec37516a949ee0ad8122a4f308cc19f527786aa493c11986af068149d61628340a4e7054409a527181b202f2937c08902dd49b60d38e86a4d7) (ReplayFast.packedGroup 6 0xba957c1cf255d5086333841b283f1914319541da5920b52873c15121cd438e15d830921c60c9a86ec71521b9506e06d884aa83316e42db86bf0d661494a0bc40307c5505662585891811504e38986730e621acc3195411843a0e4412c52cb8c86422a149c07725950a2e14986270515503e2d886510e89075e117829d03ae097aa06c64d0899113e49f844ea81716e41e3540981b2460aa03c0a7046a0262959c13b2565501686487f70a95500e06990fca56b040c95a54018106030c05053ff848a18ca9fec43501554fee202807ea7f303649e253f7808e43f29fac40308da0f829bdc0e326f50f0e21d83c2a7e716740af856484c7104c9f8425984b2187c13152958046007c00b8029252911f6096847d07a94fc60af93b0a7df06143bac1c1255a1dd29f6c16106414fae2ea81f6a7d3101c1f253e781be4f9622480aaa7c705849f0c4130ac14f7e06f80aaa7bb0ea420083c2a7b7021405053ad8df24eb29ecc22500fd4f5e20283e0a7ab1dd40e053d3810e035c05553d1843e41b29e7c0f302654f363388736a797103c2d08562a793022442153c781ea416a95cc04725714f1600b801f00fd4f0e00a801d00fd4f0607c811e85b30b9416c86c4a55b1d5495652dda5ba04529dfc3ab07891f0e02383a50f854ef616c81e6a5a30894301408d82864b42045c08b011a18ca003c03303821dd43bb87630e96001c08853bb881a0f1a9c6c03327194ee64f389bf0692293a9dbc3a50b8e0f4a157c647055d4ed62b49310a767130c29753b18072037c03f446988d211bc31953af87da0e941e883b70f921f529d6c6710e714e2623b841b08ea4b1c33a9388a7571b2438d447388e211cc31953a981e20b3c087529f80f201ec2ea86048e9f10343034317808a1d3c3d7831683e31e140f85101822244042a3505b82b64a7a3ebc7d72192000c1e84e0181d2416a3d8c7b11c0205f470353a78dba079a926c64b0d5649329d2c5111a25200e4018810a747023c84e53a19a5e165c695539d8c564e72677ccef1ac2365c1688ceca73f031466a539d84c24e0412f539b8cf635329ccc4ed164d4e5e67281471a9d4e4e2f58c2e986f0b340a2810e97cb16dc9c98c37076a2f949cac5e317bd4e4e2f785e517ba0ed461a511d8b6e2c6e58b8b1b0bd62c626aecd5d223a35b29c8c2d124fd4e3e0a5814319ed4e36864876702214e2e06b9389810e02da9c3cd97031232ca9c2c03d007209826b1c62b0d8216ec355825f04b6148c6b15383810a027a9c0c5bb25314dfe0ad84ed0ac94b0606a80c719a9358e17881e698a716dc62992c1189d2c9e0a780f3023d2c8e5938b2299df358c67782cb19cd358e16682cf1ac54df606e808726f7110c0554d5d841608146ae4d239a46061c0be8ce29a4733bc0bc8d22948b032c0698cb894832904522536d8e961d243ab92ad8ec64ab260ec4f508920f2260ccc19183932d69b68cb5030a33ba9b6c18726d94de600e806301554dde12d937585c632129b9c6ab20854dc66ec85971bc94dbe7cf81f6a6db0624652536ba62e19fa6c8d36b1b2208046bf536b841e08146b853698b2a164c6ea536799ee165c67a53659a9a05e4695536399e614446705361919637d29afc26b19b5425e31b9096919716dc465535d82ae048a194c329031b06343b987b8986f16dc61c8c339866178c61b505781ea0482465c8cb20ae4d662f585ef14912c9e2f18b26a6ab2c642f28b20a69f41d4032852280ab053c02a4c858b7614ca520c5b71482179451f4c83990632042f78c84990717942f58c82a59341543cb52ab804602aa8e0cd211a360b3c6714d498b7a3522862c0470086342a60dc0ab0046047260cc5b71836179460c507f8d661afc294506f9bea37a437f8da4a0af16dc529ca530bca292a66fc5bb14b7087c0f34a4d9b8a135c6f442af855e1a42435c5b909d20f1a433c86710d601fa432c86310ca01fa4d3cde91bba165c6ac4975887625ce20483c492af0aa4112868c928b0c0468145238076148a495cd6d19f60b3c6d148cb8b6e23065268a5b0bc6295245bc1590245218620480e3087e12ea3e6c859208e0ca23c1c0e325911dae8cb82968e9b0bdc14645d781c612ca299c21d03cd148e07a8089213913e603d80790c01131e276927a8777194c372878e8013010c0048e6c85cf1d342a342dba382123a0ebc6170c3e0a42029c7d70fed002602980451d2a1e0c7538cdd19be011c75c81d70bae002497785d51d860bdc74882db1d7e1bfc465934f059e047472d42db808a3a5466e8cdf008e3ae40eb85d700124bbc9554009808e3ae40228e9503ae175476185d700a6002466f8cdd0d5e1e0c17b8ea71d220b9c75f84e309e63ad44608e5a83af011474a80471d72337c66e82db03ee00a40eb83bb0a4241bc09943bb808e3ae40228e9505b607dc01492ab1d7e0034748805300121e0c75382e71d86101c30142e7928a1bfc75a88cb09f20b3c72d42db808a3a540068e91008e3ae403e807905b63afc28e83e5005604ca16dc0451d2a085c75382191d8601e402986ff11960b3c72d805581e60472029c0471d72337466f800900a61b7c29192ef0262011474a8cdd19be011c75c80090dbe014c29081d70a3a01e449581f680a7011474a80471d72014c16d815302aa41bc7538ebf0baa1bfc76140538012))) (q (q (ReplayFast.packedGroup 6 0x206a94ec36d0cbe08a494e47cd82ce0dbc3e6878e8fd31b3425f85350ea21fa2a8ec5ef0b5e1b9438686cd10ba216c4058809299a20ba2e1c63f0b86440c0ec85e1284a1a32a8dd4bb0e8a2012a8cc6430e511d1633084190e89545e313825ea5234a4438c5515908e544e81e9055263520ee2f2883aa37f49248df9328aa23191c12f4c818bde3202a87c34b0e3954361b590d6aa17036405c550998b6531c62c5507a00a402c37f8feaaa0b1be43625503881211d2a80c03d00760bd28d7c3df0df619b48d751458d6e1ce2218c3bb228a52ea20bc63f076a190c3888669053e48cc1178417088a097c0ec809b0862170aa7fc4cf0ae153f62c58c3e8d4b1c3435254fb8cbe1e3a7a3cfad1e8e064c7bf54f98f6a53e2352c60f0d4a20bc3dd94f990b64c6a307c6130c1d53de6308bfd8b1a2ff2a7ac573202d53ce75681a31f2d53c68028ffd09ae3beaa31c66928c553be2058564899314a429384c907c508de29485270d761afc26584c9009e08daa76c10d1fe622dc78654eb9f5e3c340c28e4aa5934b24a2554e99d5a06d479e514d89364532a73c3350c6508de11b8632a9cb126c20d8450a9c710241e54bd58e32474c3208bd49c2f062c70b54e18cd61762a6fc6e9251e4172919c64b249a48caa6ec6f90a49536e06c884aa6d7195c9b554b1897e52c291dc5b12475536612582eca29b106c333864508ea453449f8451014e02a405b54d7809e457c29081048deb0aec36986f4a9ab0ffca0246f5897e1bd2a69c1671479534603d84b4a99f0434469485787ee501237ac6f510ad533638084d12609532e0bc84daa993013402785dea94f1944a53528d8dd64a32269c6eb056e134aa63c6510bd61b9c2e554c581e2043a26ec033006e1372a61c5eb0dce1c0aa60c6550cfd52fe03992aa846f08ec11b802ea97b1b9c2e4482b89b21fb4415505d8d9a4172a47c6cd291d488625f9220a9770ed4982505d8dd24172a5cc07b00f2181aa5bc4830cf952d632a85ef0c6e0ed42418821a60a208433e547d8bb651f42ef536b8c6e17bc9b59460a4271e3440b82730cfe07a490954b38cd61bdc2ed54b18a6a136a269c6cd09a509d640f878704e952be01e803904b141660b38a3a9e3f07a42ed4177804e05da774c4990836114a0bbc02b02ed38ce7748f6102fe38ca741c45b20b1399e0cf81a31ccd39967328f1f036a3a0a732c19f03463992a56c159254d52ae11982bd29530d5c1a0548183d65202a53c5eb0cfd529611c833e993f327c646cc8d0bca3252a51c5ef193152860448450a60f18dc983549f811602aa984d30901120982a4ec6370bde4c14a4dc8210cfd52663a88804a92f185ca4ac62508990eae1d583c8a927102c1e350a5804e4292a48c0610fce123aa47c6e90a6a1c1281ac53520691f663ec881ea91b0a3414586752305522e2f58c8aa913097c9e9828aa90f46bc31283aea90b420ca41d0f70a5d520637386510bd6172c8d38702a8ff1b74927524b8bde1b2c31b930107760a5442e924b04b551f62038606a8f70ab4a3cc6470d211e9e11482bb03d60c14139878d0f4d44b6331868f225a443a987c6a7261d472611891c8a8ef08e4842547581220d02a39c1951d5951c69978135029e0bc2a37c63d0da21702830c4a920c151b6323946b8466096aa34d45f25c151562f79297a52e0eea89fc1eb227e5152a33c2250c0d4c063298637077617bc980508f83d6423ca32c5e51091518e11786470c65518636c85ef287d4d36326934d2532097aa2fc025005205baa2ed24f28b71a9c8615319a63219faa2cd281077546f68de878ea1e712b487954578c721b5437283bb0bde217442d88591016202439e85c10e060b2c38d50d7a5fa435c92154558bc62122a25c2b9068e47a29c9c5ef272550fe18786eb0e05001e0a18006a45b1c5491651618e2a45828ebc63923ad50d631c944a8f870fb43e14d638c32358a3ebc0470fad4b7e0a292dea5af0ffca1a51db8da6476a097c06d025d4b3e09e92d6a43f03cc90f469b88264b3a307c60f0d354d163299344a8630ffca18542b828a50aa873c04b21cd50461109410a75305149d453b787f24eda9c8c1ff2721255e3238956a5a7050c969509f82ae427a974c14125d14b6610292d8a5e70824979519b8dce466aa03c21f287d10f6208843c88d7101c23553cb82be4f2a20fc41f280d4a5608c9294a77b08749de474f843e1d3aa29c22527d9514620683c4a7d708649f5527f83fe49fa982c63726094e7630c939ca89f03f487b45d38826174a950c0c325413e360648f8c9d030354740483b8dda20ea412c21510492076387881c901f00ec407543d81ae50f2a26c157254d00260208008927f100449f486b881621aa8acc40322b119be0e7866e8ba310042e851d7a3ae4d12a11c2c12845512e8de9344a203051c880483d86f620f2304c6090c1a4a72a24c4430d21511e209856482e708840b954458446181aa21c3fb01aa1d1aa20c40f0ac150fe2068602a87b021c351943b8cea02da029c50d0b2250ec0298546a877143422d83d0a873010c0a0874aa86f187423d5435842250ce0a6874aa863053437f854ca85f036c8d1542d8c4e18c423f542b859e0452a14c0e308864a92a13c2cf1605509630b862704b538061118e008b9f039c25d446b8b9e11ac1f15423857e) (ReplayFast.packedGroup 6 0x2042a9cca332a7227d2a58c6db0e494a6e117825a9023096c94d947a83df16141b081ef068a0c1c1ae8b0c8ff3129ca5846a58a521bec2e846098986153c29385290d4e1bec285c5d10a010c1e37586c90c1107be36781ee85a7130c16942d58c86449a169c54f265107be1a286eb06d20aec35294f9101243c43cd929d10220c3ca1f82d505a61c141838305040a03bc09d83ff0a16072c2a391010ff21e140f786590f99552e1ef852eaa93190c886481186ba0d841a286cd1022183c58655479452161c50348118dd61822308c6cd0576551a304c2bb06d2182438d861110215506117828eaa574c6c0b085a694f70d1c53d5515a7a60a3aa84c07500e60c82a58c64510354c6e2d394410b510f6e37d83db0a490906120824d0c654a4e0c18e2aa4d708bca5786470cd2206c886825b22aa4c6a92bc38107312f5662b8bd5174649ac1ba8adf0dd61b3492b8b9f055a191c8938b7f0cba1e3c42d885910121cf4a1f91790bc243bc5b9526b86ea2e8c9358b9f0dd64a4c5478c3f10b21cf48e98b9aa52723fc4808669054a4a4c1d081c3045e191ca3d825b221a4c6e10f90f2a5270a9447f890106160c7c18e90f310361a4c32285e117362dcc1da9292a52f0e84843839a97ab1bac62b86cd05760da498d8bd5296254544dd50ef894e1a4a5eac36917aa4a5c63b82ad0c8e449c877529787764a044fb4bd5961a0c3c1b482bb0d9a4a5c63b941d156e2f5451d541d854a191c8939302a6371bac62b86cd283a542415d83692a2a4c6c1568647224e281c32e878f10ba216440a873d22f227d4253881b0d2651ec4d885e10cc6212451a550998ee0da4395949912d328ec4b48965038607140b881671eee34e469d838d070219a4a3d864728c608bc24f90f322ae3e7c147549986d21cac51d896912ca059c0b894991eee0c7c18e838121e65336334947aa9330e841cd82a5070150761b486cd2a620da415d953f18d14d362c58c4893ef31244fb8b0ca52f0da436695310d9a2c341879296a637545451b482b8b5e0ed441552978dd60dd494b85e10bd631c492493038b1a301a935c37524af1b34a9851758c5e0a42827d4bb260651827b9c6fb0a51315e38e8b4e94e70c3c92b4a438d9a16bca4c485590121b342d78a42902318248de4611908e184482a88548e3b204438e8a7306f631825fec411162716dc3014a7390221c74630837d099e2c4c5188b7514e62e625bac35f16e929ce15d881106c61b345398b03061e2f560868347283a20d25bac6dd246e413c3934b1390221b341b1871d18c20df45188b99155a317c62b816722e92c4608382ec95771b349354a9184521c82539c81106c61b345488a7305762dd2521d4cd105d28fe0b391b88e3b1c743258a43162220441b18abb147d2c4638e8bd506aa51a42679519246e15c411982ad24ee4d3412d942914b61a4a55dc2b7160528fe588871d17aa0d5451f810d061e20441bc87110dd60d8c3668abb10b61e6c87882d7060e0764119924d214609841c4838d25da3e440cd8ea6948748dc38e4a3f8dd620441b186cd1486550451f83bb056a0adc31b85ef162626f25eac71d0c9648dc5ea4abb8dd62aea5eac81106c61b345cc82bb14622c0c5bac30f068e043496482d493ef0c3ca47471d8e3a317c40883630d9a54c462d471d90221c741bc8bfd0d9a27dc5ea8c5e93ef1bac423903d187e2ab238ecc5f17fa1bac40883630d9a1c74423903d20aa28c45cc952b26351c768bc871d13ee0d2c5ba4bfd98ae20445fe837918be1baca848aac8b9b17348e94bfd90223dcc1c2914717f9550e30495429ee7133c5cc8c5f0ae628c40b8834b02ce3dcaaa3c30f021a0d1c16a554584520aec37586cd097e20bc3da881d064e06043f45543a37a1844390531b86964c6a401d4651006462a8dac30f23695426a8491d2aa6f03f409b551d8c8e1a32390c721064d20862f78820a86b194ca1a4f1f8cd61bdc78f55098b9a30faa58c3490c1d20464088b4ea34b1b34a58481190220d4c8d291f3102153d630b92c708aa102425c54ed844242028d2d1a518c14c2e15e82f501ea4c2a8d2d1a5102254f492082b518b654741ba83baa40f16bc90391d2a4d70c3c15b834d24d5469640884cf0ae628c48e68b03061e53b255dcc3f07762aea809c15d038d30fe1b994fa90232d3c5cc82bb0dd6550ca7a870f0d9a133c8d295450ab6318462b9537187e1ccc2d785ef105a14d42fe88111072404ca8482fd0e0d5516aa1933718c15266a4c94baaa872d3c5cc82bb234a0da41dd951daa3a315a8d2d4f518b52c4e36e91a48c1f0c3c1b482bb0dca1c3ca7c860f09a52c46589953f162155065218a3f2a7f54741dd54f5a9ea54f6321923706c20ab41ce839902ba0c844abc21d284a255aa9dc1eb0f6a43c41825539855a170aa9bc4bf187d48ce33a8711246554d62f586eb10262024a6382fd0e0553d65a794f506ce2e62a65c5b12a69201ea658806aa6b17aca6f5533903a43b4424551586965454a8746f586961bd28ead1d5107154c632991d6aa5f08a43a2552d801a0a32a7ac4cf29e954ae5cc82bb169d533636685ef29994c7e2f7931f2609462e366918aa127424c13c552983d6531aa93c2ad228d537e36684bf29bd54962db85fd1be9548e77d90571ee9548604493deaa3f0ddc3c7481b854a)) (q (ReplayFast.packedGroup 6 0xc1c38e855b0a7a1d4430985b10c1616cc2da8de10e3215e4426884710a2109c3f587ef101241543a084dd09b6136488d870507f21784189831107721f3c3e387c90f021ff40ef85f91ad204248208c8d0e9229240df848d0b310426515894d02111d46366870f240e20bc416884d1072543c38c911b0c6a18e42f0911114950c1e0b487a108c61b3437582bb0b1e0c1c30985b10c161c6442688470fd61fbc404905509ba37bc3a885352082523c82e8de709b20c4c188859d0b360fe46ab8ddb100e500a3a8c6cd02d21e84231875106964a341b1873318851d468e18a2c860f1b343879207105e2134a8787191456537c2f08639060e413c525416982d21e842d885af2386318a20bd47f189105a63d084630d9a1bac15d870f105a20e420b871d0a7a1c14187875113ee1b3441688392236178429e91c302d21e5e332864321d105a658c81688ea3118c20b871d0a7a133c2ad87510ae640da3a8c4cf16e9105e15d86cd0e1e1bac41688390f42105ca6f948f061e1d443cb8b1d0e1e0aec37587a10d9a20b4a6f8839291e0c3c3cb85e1137e1fa4aa48a7506ca55123f4cb1923862c5a3cbc5e10a6a1b3441585e5238605a48278aec8ea30aec366870f0dd6105c4168839291e0c2c3f4810729be1e843a887970e1e293c1b3954522fe2b0a3cbc5e10a6a1b3441585e523862f8482789668ea31b741af923705e2185c35b87308c23086c1d0441785761b3438786eb0ea21e5c2318c4923be105c515861115fd105e23187a10e1e0aec36686eb23be1d443cb8a43145e105c3088afc882f0d8420b4a438e1e1bac15d86cd105a20e441787b508c6290ca308ae72136461c1a286a712d2417c5374a2f9602184451751df8dd60aec38786dd06be461c3928bc5188a290c620504f8cca4cf2646c66b0dee176c82f92ae92cf1b3464694cb12ce322258cc5eb0bca2c620b4cb1712ce2c82084c34b02120cb40b48012900f0d2c4035041808e010c28a432f86ce0cba574c2bb06ce064c1974a7180ee477a420c6370bde4c9c98b92008f3301cc25a44638f424c5426783231082118c3cc857302e2059c7c047999082118c38e853d0f321e842678b7522e2160c577446390821e8437c86cd0646417c39a90bf238645c41b186170c9e05c492b90410dd61c3c91b926b02ce3e042b5904f14e22c1c5778ae9045220740f5863b08c549ae584904fa5921842420ca3710821e8262fc583140d210637c905f22e21cd485f91c31362281c1b1864f18be28d23d0c1ef147a1b34827926b03de1b343219237161e0d1c30887970f4241544208969287e2ae42f09548a09f07bc51e86cd209e49ae63f92578696543c423905523d30aec1b391e8a09f413c26781ef147a1c7429e879916ea2c3a3ccc6cd0dd60c3c30887990e09480632a84850cf9413e0f78c790c9607bc8d38bd3246e2c3c8278c6aa34f0d8484d51478bde2942849c1eb21265192892d1d3265a519284bc6eb0bd654a48d3911aa08331dc6388c07156e317e0579529045207ac8494c3f8e261be4362852f210605549ab4bd58dd60c3c1a489f9a50a1c124b4c2bb2249259e2d7928f264d258e11483269273100c26445458df6552a260c3a907890e9e329867c860f190431e89f883df16140f7422d907220dc39e903d252108ae36f84fb09fe0f04aa641ef86d20c1c49c85451476059c18381ef099e0da41dd8859208e216c404885d1016151437582bb0e1e0cbc309822d0456259c4b18c690d964c04a2a9097260a4c9c41780d506260c441d383f705ce510c260801292731b24a9841ef86d20c1c2a281ef06462f5449c86c9126a50d249cc54518510c1e4b48939060e2ffe1a58a3692d324e44b48307069628c2582c1cf14b525a60f789690cd20a94323822f24d651ec12d825f00f201cc0e184a701560e84012831f03cd25a6183834906961b240f7872b06460ab4a57925712ae0c2c3758879137626c418f8c3f21e6216c3498809208124e649c854518ed24e62a28c5f0a8a07bc1b4872b064624e442c9047147625a4900834729322c3249cc5450dd630fca0e8ab6926b0d2c50c4811855a191c893460f8c4a11522bec6cf287d151682683690a8a0eec42d88090afa183c5ba8b048a8b15f430781ef06d21bac15d8a19126a24e460f8c250c861c9491b86c715ee0c3c1a395511fd64a74a7c8ff90a8615141c5838910123e5c7ed943f037e083c8c6457d8c1e204462b853d0d9a1bac1b483bb10b6202438085eb0bc20aeca9f858118ae318c5ff92490afa3102408c60f03de204462b8a372a320ab42b891470b02281a408c60f16ea315c29e81ef2aa22c2440885712a31204615691470b022bba307c60f102251fc1b483bb10b62024582cc2128c22bda408d47f06d20aeca9f83bb10b61e6c58286111465183e4088c2528fe2c243078347146d20460f7909b0e560c8ca9e82ad1022070c9358380aaa74c1499383b10a6213ea993c6cb264d55461b486eb05760c3c36783470e0a2024a7c4bbb890a12245dd48118c8648dc39282ad10220e844ab9509274e009411880ab20a1553e2058502a92b191425384130816525499e554d823601faa9cc31f21e548061b49059240154be3238810882f16bc39286c70c86426c387953913ea0ab420b88050c7e0b544d8952f140d20461568259284a) (ReplayFast.packedGroup 6 0x2f4a1dcc5150bc20f341dc45cd8dca2f822e1c84f109a2054404883b05fa466a2d8cb3b03de2dfa1eec5c304ce08b436e86ad0d4e0f745ac8ab70b1616348588c49180e2174396881528ca31c21eec2670dca08b42d8863507ba17345574635845a18f42e186c70d5a1a9c2c5858d06ea2d7c5548a9d0e5a42b455845b18b86292c13381ef0b622a0a2e1c2670dba48442e1921104ca292c133822d0d8e18f461c83dd0b0a162c2c6837518ae2e545bf8635215a2e7261cc22d0c7a292c13386e50d8e07bc61c85850b1616341b78c57168a2cec8de86350cb22d4a61cc34b139d16c62d889ce97df0ed48d491bb23b52f86a2c93268b0f2aa42c38a9c97ab52ec5e4d10723512d8681e90b09497099c372822d0dbe292c3c98b432162217c42e885b102a2024a328b3118452d7e11685cd2161292e52586df15492abe32f951e9497099c36f8a4b154307bc5a14a4b8dbe48445c649b38bde52da42fc58d17d518d633a86ad0d4e532499483df249215542ab85df0c6a086400b93c50c0e43cc05984768f27162c60a47418cce11d22fac5f5041251ba2e1cba303de2d6226fc53d18ad0f76597921115050cae1ee847485d707bc4ec429b888a5032133c29b0b0a099a172c36b06550a6e3a08c7d0536317426f84a70d5e1ab435382ad06ba51ec3c986932a4e1a7ca578663038a070c17282eb03ca3e9483684130a4a11866028587188d0a6e62e829b09be1b7c32382ad224e16345f7429b845a11842e1829a8f7b05c4952823304bd1e4e35686ab0d521a9c32382ad295e0e8416c831d063e1a7ca1290f3095a1a34a6486028f2315dc2d145c3979e202c26f822d0d8e170a3a8ca8706d22a5a2e1c647055a0d742e14741a8b6137a231c647055a0d74231469f8c8e509434846358d5a1a9ca4185248b330d2c0b391bd0d3e46e226fc26709be2ad42cc837316ad16662308b5718ea099c363953089bf31d423082670d8e137ca988b5689bf137c9088ba089bf0da45ab426784ce2e8461a8c7c84ef178c13b426789be31f41338ab489bf1184116863d06d61b1c8db8a3888c31b7463d431381d212d214dc84f23a508b663386df045a3082133c6a720bd08b61168b61155d08b65f08b5f0626315c32f86e513661e3c42c873d25f218e431a860d247e1b1c42f874110b61fac42e878d0a7a08b4382911b0422178413382c70d4e0a6c0848751149644b4887848103d21664139814901a21e4a14dc6c708c208442f082c70d4e3194896910f090207a42cc827304f20524068829b00821e4488587bd07f20d3c0c384de93672d7c1b98b5086270c4c423903d16c22d7c55089b321622742598c6c70d5a46fa550cb5f16c20c4c423903d0dca2cc45508363179247345494aa18dca1e3c1dd864f0cba2afca3d849f15412f265b08c3896632f8432f85b121621e3c1b191cd16610c4e5f0826717922f84363864d0e3218e41898c64979346a45e44b619922310a5afc267238631aa424c407043e181a396c66d2669185695781e528f90c4e33182ad062516c632f822906da0d2c396875088c300cc01b84de84cf2d441338bd50cbe1b942d883630f1e217440a8c6303d654a46328be104ce2f5432f86e50b620d8c3c788590e7a46a4323885d102a11841a8826518c651a45e4884903f608cc156825f0bc21a4c2218fd484cf099c63545b1a39a11861338bd517c231ac6318b9b06da323c85542678d4e1cc4332864f0d4e42345ea8be10d8e47745b08b5f0c721c6442788150e1616c437385eb186242640f58267167e185423085c8992304245a84c8d86f6498c8e24c6986a20cf25eacc6917aa2b145428109152630d61bd835123e92f565ea8c69186a1a9c339873897ab31a4908837d17a931a65578c6918862f846468c8f90b21cf43a88a32991b42ac6314c69955e48441b783751661310e9088b9a987304245424c35a4222f525afcb5f02122e72619c6e70c7217ac99d4b61975204245b04c318c72531c996871897c31b746344bd596ca04245d64b1d8caa195c5514b01986230e42f28c3495ff4e4c6194ae793c62b0e08489ce94eb17ac2f18c9094df19c423a4a4f88ea292620283e494870ab4a884a2f88224f62515c3b51e0527de24f85aa92cf057c03f8405081e11da4abc3d908ed253623d842127d120b67f18eeb09ae3f7a415c15720e9201e16283428ffb146c23b47e98836126c22647cf804601cc08e405387e2014a3e3c5e10f4351bc88391d28f33545412f47818c8a0c4a154c2a912ad1d46369950e825f019409746d78dae498238ec64529c91c5e36b91028d43104c8cc46138c8648da0e9c1d32779182e35b91ac8bf31b449a04317806a0c5a0b4c31d02d116d614e929a8b67050c9c644dd8bca323a26cc96921da54a2269c2bb2a7625a2246c617217d118e1d08691063a54e220bc7350e6e1a9c30b904287731bdca704313894e1a42183c40b0ac105a610f82ec821305a408484bf08c61b3492b8a2883bf01ec3cc416982d2042425f84631452042425f86a108c61c3c57e830f068e134c3da91e882d3118c08484bf082d04263d084630d9a133c37582bb02d20424183871d0ab614f45ea8de70d9a1c3c417882d109a20e4a878719223618d431c85e1222227020dfc66528f5042636686eb0e1e0aec0b492070e2e1e8423184cf058e)))) (q (q (q (ReplayFast.packedGroup 6 0x470286dc4132199413e82790d9830a05ec67150cf844a2ff2866c223162542860119194a12b48f41e24a4d949a33f2848c2df04bd20ee41d8702998f33fc663819b1a2d413e8988ce4a09308241068d5ea05316dc2dd9028a0831f4c1e8503f87621402814c2b1054a07d27d2c6210c321a327cfc35d0741389e21f83c49bdf16dc2dc851d07c9379e2788c8c9bc3159c1e24d499a9234f26e0c5b71b81376e32b86511595370658f85e3164936266e48dc1085632da6b4cceb09ae36226abcd6f1b4a0b3c67e4c9384322062648c07700ea1802634c5b718d13236205940a98d331a42f785e3193531a62db948b1925318e33d8d9298ab35549cd8d40988718a435f86190b721aac204840b08a613fc1e44c358bca5492619c5b70bf9300607d93a297f34d7c6bf4bef94e22f9e20784b897c7533c4424be194b2298c2f58a5e9797103c87985649793103c86d4bc398ae31725d7d13d18412e5e7d790370b2e40c25c4c617286d2de665f8cfd030a35625b5c6410d9217ac995917896d31a9c356896c96c3126423b4b4d9d823d240cd8fae96733af4232902896631b246194b1d8cce013c024841b219d2c467238f7d02fe3c12555c66b0dee5322554d1671f612a76202840f08e9292e1a6869c936700f49e8496d8096013c29748558b1616345fc48498d6e521241ec29d04b91fbe32690cc8ef702ac323808a8e3b013c9fd4397aa120e5a384c58518f91b7e15e8c6884e7196c13946978cbe1a5a11fc0b7234608fa36ec40307c91b1e09590e28d531bcc26942e584520b9234ccb61108d1a5e71386970d32412234bc78f0d2e389a1b4c36926891a7631c871a84e70d944b481eb212a09ca1d9c22f076514560e692af03e6085c17744bf8242415c93a43dd8cca20f21dcc64123550ece33990d885f702240174267839a00f401d82f2845b073415e9501246107e62ef88490bb5073634e85c5045a099c1ee81f90a6a1aa45f783b30e16073428a84bf0dd216bc36f86c70d4e0ee442687ef101220bc99382fb20be2d548a68b3a87732f0c35442fb8dd21c1438082fb07711aa636e86a7039a1454384469d8a2a073436e86a70d3a1aa4384d08d180d1aa613381f90dd21b1c1ee8535045a179438088390e7a491234ed08d180114562c481f8876707348e18bca83f30ecc28a826507ba0734133822d0dba1a9c98a8c8d0e62470c30b86270bfa1a742a08b590bde04245ce81eb1fae0d747cf81f88d3b0f74133869d021208b428a863d0d8e2f844e7469d845a099c28a81cd0d4e32348e18b9d224a2cba1d9c3b304ce0f745ca8109168917d60848a8e8a832da40848bae8a2b0f740e682670d4e417c5418109191a2a3a26dc34b0e410f7635381cd20be1b7c55286a7039a423436f8beb039a1a9c1ee83630e690f761d986df171a02bc33081cd045a099c36f82292386308c8498b42876730d40e6c6df07ba073461543178caa26ca0e6c3dd149608b48e98267039a1bac5bc41cd845a18f45cb86c7109e202c2df83b328de099c4268809102e1c2c1ee82c70e021c0c26885f5240e073426d831721321c042a0896d0cfa035401a877a862f136c18b884d10121a7428a44db89b62ce234ec26702122e5c82e83dd0cae1a743548b311552484455546a9973a4844565469d8caa2c749088b888a2b136c5cb86c7062e099c42688090e02137c28a905d07ba1a7432a8b41169a48ac5b3469d87ba2daa18bc4db07ba0c5c3288c78862f1b1c385822d04ce21344048b97109e202c31e86e70b7e1c0426892070a8214c48cd83b320ba205c40a84db07ba1ab435385cb0b920be41e683170cfa149462a431784ce1b9c5cb884f102a172c42688090d8e08b4405919b0bea51bc1ee82c7062e035484c8b6a8a2b08b431e8b970d8e213c40585bf076651bc4268809102e20545e4870b09b60f7413382c717ce14545f186e70ca242848cd870110aa19fc33e82f903fe150406a831689b72a7426d8b9707ba08b48e9884f10161c5c5e9432d82ce0cb226dcb9707ba08b436e86c718fe18f438483dd0dba31fc34e86310c4e19145cb8267045a1b1c1d8871d09b6129c35486908e3b0ec45888c5710ba091c38e4b118c621914253844d18c611423f5c63d0e134a2c8e9469d953a0f741ae86af0d3a0d0451e8ba50696059c7ba469d845a2a7431e86c70dba099c1ee8b9706ba1a74253864523a6213c426880b101251bc2df81d9076225ac3f580f505da0c2c38447eba292517c0b790a729411c265cb83dd04ce1b1c62187028d3b31fc26dc4df18ae18f497c884f109a202c3f5880928de446c38481d90d3a0c2c58884da991f0d440b84c638c4e1914127944897932f2438b4c438dd62d6a5e1d1d304592e5e133822d0bde0f7463c822d04ce17941ee8c7304ce0f745e18b97174a30e60848b5a972f2e5c35385e1221e0f74357835124224abc4b58647207d2f861b591b697870f7436f8c2a972f08b413385ef07ba31e41338b79045a17942f083dd0dbe1aac3538c2b18e60424331910f174a0d4490892af055a111483d4b7987ba2d6a5afc78d21212ce61ee8c788d531aac354863304861142558cb6b02122ec2554cb9702122d3254ec3dd14971b7463f485d8b06302241dd1a1275514561ee91c30dbe2f0c133851516f2042459c463582122cda28ac3dd2662) (ReplayFast.packedGroup 6 0x14942868b7c99a3188430c868a878300fc35f85b900f601e4032807302be502c1e083c497eb02b46e286210c5216dc5fd8bf5188711ec2e84bf597622fd21e0c22b0d7e1aac1e084ff02ae4f1408e4bf59b8a16e45fa8de7183a34cc35f86b30a4a33425facdc50c522fec31080ad08f2310c6f886b30d7e37145fd886b0a4a49346e88de91a7233f4286818117e933460d393511a21310e5fd8ddd0b6e11642e8845d1ba130d631086190b6e17f4866869097f716e42048e2697632ec461a8bfb1906371464581b51a212fee6e286290d7e18642dc86ab17f6310ca0583c509fe114c662c5a11821325e87c90fa97f702b46e286210c5216dc88d847b0ba22d9c6e2886b0b6e174435f86b30a4a2fdc64e911b17e62df23f5c6d10fd52fce6ee85911bd12df66e2911b17e6325c31586c10c322fec5fa834b068a2df419d838d04bd327664e850d0a1e342a64ecdcb0a26343a5fbc15124b12fd631086190b6e2fd45fb8bfb0c7a1b4438d884f101616fc2f08c9b8bc617943458c74986b02b46e286b30c4218a435f85b7186a11ec6a685d108be352c6a8886b1a9e269c292850d0b562fca645c5b9011211248f893e49907012c07d82fa986b446c6a84c1181ce303e0af81c6976f037c0e345e98d7e16e4355840d212a4eea248c5b71822303c2f185e909212ec66e280f5175a13d46f84bada81601ec08f4b6788be11946e44b65880a37ba58fc6b30d7e012c027852a959b01249134acb888615e2562c15b081e158a51fc5b7190526de079909c92c713b42b9483d809220f236ec5b70b721b724a2c0d9038d0bee2dd85b900720bea40cc21504fe2062479c085019a027a216c63f085923be14191a2916f1b04355824905e24e0226ec6210c3240a426e8c930d19137630c910d103608645fe44db8bca178c63a4497916e064c0ca8cc4822f43a46d284db022e0bf42db85bb221e045c1b184dd1bea188431585b7092e0a3415285fc91a30c0c68344db91a2045c1b185b70b76136c0fd90ed1515136e08b83630c4218ac30c828d092e1a3426d4117928a045c310862b0c3223bc26d868d0d222ff410f825a91df16dc08b8b6716ca2dbc2f295251b7a0e1c08b8b6f128a188430c86791f4a1a445fe81fd12c60d145b286cb0b6e2d9c2f288ef11e643a46c98da51ab237a40688149249a2dc431e913d109e202c2df83f72215258e1a285b7022e2d9c3738b650d961794298870110721cf489e924d16e1251608b88d1855a136e2db8b6716ca30d45b74117822e136c1c28dbc915716dc2dd821503ed179e4a28d4284cf099c46944db89b622ac08b84db06f2179c468834506ba2b9458f89c5057618f43688a3e91a3179c926811706ba2cb245bcd03034e332a2f3c4db116e179c1bc8ba4916f136c455c4dd115520f601d85bb0b72023c07a802e8bcf0b1c31584db21d2186419185e7116e337c24b883d11a2534c87148d1a1d201549a794d3159922de7d2952491571884315828d092e36ea2f3c4db09bb18642f0910d09b9136e26d8ab8892f16dc2dd821903ed045e26d8963022e36a487486c10d56179c6848497243e0bc224bc497161d179e24b90e91b2e1b042db85bb0d56010c180813f1aea07dc0fd828720ca00340fe821919a236141778daf018e234458f8dc10bce463224bd0e91b2e0c3c63e4117822e136c36088b7092e464c3e3c799165a2b941a589c48f331e641a68347176d1e66532834913dd125e5698a7d069a26da08bc96309b643a436086ab05de22ac2db86ab21d21b04177800d03b20bc413386210c5618642dd85b9249a0794562825f1ac60d04565828f0f32021c06b80b9005e487c08b93c5092e2b3451e87c702ce2eda566cd1d19fe0c0469047c78c4218641a58bad159a2ec43e3868e959b2eb42f187a095972b4c54d834b136d2b1692685b7052a0a741568ac515a62b34565863d1bb6322a455c5b7001a1884315804911560a741474945928a34fa645d49b28dd258e2db8c72916f18649b944db8b6e16ec13281fb1b02258c26d81eb06a616dc13288b721d218ac36086190d56410c1d08341193a4d2c52c8c8b1b0a09ac6684c8ba1d21b042db86ab069a2c9417781e51ac5258e26d826521d218ac36085b7191622dc0f58963070a0e341a08a59225a440c64d512d9b2e350c0c393870a4633b2881c5b714b21b04315834121d21aac180830f164a479c90f85231a12340c0c48ca6991716dc2dd910e89b7136c2db85bb04ca07ec8818d8092c71b0492044db8b6e09948968c9b03d6322c36582290576186435589632086327431e84db14b1258e2db912d04ca326c0f582bb068a258c3dd8853068a16dc64586cb249a44ec64e512d8b6e16ec132910f83f63602881cb9d03d62a6a876cd81220636f2565c5b715962b342f18ac4a1d343b4874910e9937326c5b781eb15a11e66310862b0c320a743cc50e9a1da186431090e8a21f13746fa4c978c3216e4355908b230e0f22634d10f1a95137663485b718ea137464b5125a24a0ffc1fe8dd4a24b4a246f2511b8b7225d2888cdd90b8e35ea887cd3f0b8e355247ac8f51be935ae2db85bb26a526766b584d719cd23d66c085c71ba122de47a899d03d622aa170c2e1116d441e6fa8dc50b7a35ba6b4cd691b1d440e1348d92a1db16dc2fe822517fa1884a3d50e382e2)) (q (ReplayFast.packedGroup 6 0x437c2a3413d829604f46874b7d8a220b9a5b3c047008a35e2591c14b147f05246d04a0f81a64e7a502c033006a339a4d7cde5274a373a468cd7311a23662465c5b717ba2f7c2f78bd690e716ec8fc81e6904316dc88e887309b617bc590428f88924f4a056c0ad051e35621e0c22521010ba61748cde851f37141e088cb11ea0a3c41048cb9b8a232c1e08df1051e1acc31086290d7e16e466e8a05079224fc22489ae940b18846e286b30c521afc2dc8567078a4f4c20089af8a4a11d46e88ddd1bd2116c5be445398c637d2147ccc510d6379c5d88c8d0c4218a430c85b708a6253c2a7906708ea0a3a4a7c0df181d232e6e288cb11ea10346ba8bfb0c5618642db940704b923d62068c3491970f0405848738b6e2c8c88e48218c3218843458df517e617a651f8c5c892310046f0893e8783371488d8df085330e4c2f4428f8d463372058c6210c320f02056cdc5092202c41478dc5015a502c20485b708b217442dc93bb0ebe0a623cac637104102b62db8dc508b217440568b668ebf33444654753840209ac99042999bb211746e740ad9b8a02b435f911b0d560a6427f45e98d821aac178939c8533039c2d085e8815b37145fd85b708b21744056803f0ea6012c07982991ffd1d4e6e28de70b6e11642e887528ebb23d44a74753993a1afc359852b14510a3e2db84590ba211946a540b189223714058828f1a961d4c2db85d1015a1d6e310862908f51d4e6a58401127e1afc355911b036a340c6f7921f09fd0a3e6e286190b6e16e414784092236039c5fd83c50ea6361477484a71aee283450584db1b9d1d4e2dc8409078a16dc2e8849901ce17a688d8d84851f02b46e286210c5216dc62186290c4202b423c8dc50bd210342db8603015a188431582230432362c6bc828f04d626ba2f4c0ad0c4218a468584791b9e188430c85b7141a283c50543c18d164d82058c4911b8a342469e80b11bba16e4204940b078a133c213875d28021d5c3a987650eb64a841e085e90ebe1e54439838d1b2521ce6c38cf11b3222dca158d648ebf1acc310875e8bd31d742dc8409078a109ca0087530eb64a8435986210bd21d7e1b183770e72045a2f4c3c10bd21d7c3cac3950716361a3afcd83071a36622f4cde707821d742dc8409078a109ca008757018600c41e6803f0bd2439c3af45e9808207f46a68d8f071a36da1e0c75d0b7210241e2842728021d4c3ad92a104ca1d5c3b28755018600c4a0584cf008202b42db85bb04d60f045fc81f5042e084c0fe8da31ada3534a158de51bce33ea1e0c4092816039c88d83cd0d7e1aac1f9820f0e920f0408384ff0b4236121e0cbfb007e16dc2dd85e90782012c7ff80f303f633a21e0c3c11bce1d7e204907f0b720f145fd80e7223618646c28ee9140917a609c85b908120f145fd80e72236186489c83c11bce36147748c54878316dc2dd8ce919c207d410b813f19d90a665fb86b30d7e379c29240b1879a103405880c3018e0f045fd8d75196102c62dc840d078a109c1e680b10eae500414c83c18b7210341e280ad0c4218a423c8cb908920f0443993b1044608642f48d8d04d635ea3aecbfb197d02c62dc840d078a0f340568c931ae202c404185e90533446c0738d771b0902c605683cd1ae2324c2dc840d078a109c02080b10ebe1d743ca8755014217a45fd8cb11b5219e414c84dd040232ba6d4c7650b724eec267840d0b6e18048cc81fd043e32cc6568035285635346528de7197536161e081c69aef16dc25385fc8bd316e420683c50c4218a431584791972112443983c1135e17a49d84d71881a4332649c40d04ca324c6b88d7b04d643346c64d7184ca324c2068bfb1aea35c40188caf04d632c26bac5b71ae935c66c280e704ca324c0208d7104da35dc1c58d73041a35346be85a1181d361607385b9081a0f14020826b04e230cc25386891b0e36141c58d829b0b080c6a68c0f1b1d35361f894329a7b16dc2dc8d4d0812446c5fd940b078a32ac21380310106030c05087570ea61d6c05882651a7a324c69f826b1a8235d634490b69a7b1d943e284cf008235541f98d3d1a9e379c67292b31a0635d46a1814504221d2a6bacd6b1aaa0fcc1e68c6907ae141c9974d3d87e6010435f86ab0a624b5c27f8d4326ea34f41059439243e340a684c629079a1884056848108f212445034c558d661afc2928bf7140b32745024bf59bc614446884bb18d7e16e435583c9078a102c27f4a0f8bc61a2c50745e984320a3a248cdc517622fd468b84911aa22fec6a680c9008216e44358c1d1a9e17a46728fa9028e355401981811a8a094c1278d411f0a315488544919a2e010405686210c5216e46558031209e030c0c18de71aa235146a7911b1aea13d41708fa31a9a11e46a583c92776350c22e84271aaa053437f849097eb2ec40568dc50b722fd46f8886b223635d46848d8509ea4eec6688da91b62060c65f4da985c20e4c6d2d06f18ea365e6fa8c631bb936166e280ad1be235d46848d970c52446c31084791b0a371488d886b1b5205fc65d8da5197136a66e2911b10d633d467b8da588ba2df26cbcd7510d61acc35f85249b0b32dc0bf8cf29aeb446c685c6210c5216dc6214d099b8a37c488d8d2b015a34a422e8d0896fb14342c88b7c9a1334a43148dc52236188423c8d2b10d634bc35986bf0b22) (ReplayFast.packedGroup 6 0x17216fcd6b000d0a3e31586191abe4244642405d80ba01646b58ce9195e357464282c727dd002e0a9800300ba01640038dc51be2446c056937119f6002c64282c705be36bc0c3828f0eea32f21e4c0db11dd0a3e003800303ef002c1258d6b1b21054e001800726ea002e6b58d5c8007001c6e28df1015a000c00584f502b24a9c6978193164e343a005c0030016372c4c880ad1b8a37c488d8dd501a637942dc938f19ee00cc95c877702a6133c1e484490fee32ea0a9c00319ee02b49c78007001607dc6e28df1223637540699125092234bc0a98c8b1975054e00180ad1b8a37c488d9125271e33dc6ea80d3000e002c0fb80330e921d8c96792d31a1e03b48ce400b932202b46e28df12236000c6ea80d3000e0c2c89285b70b721744200893f08b20f1427a8567084e11249c78cf7091e32ec1eb81850fca21ec3a540039322001c6e28df1223644940a981f7001602b40a5830b0b72000c21383c9099e13d4147845d07ae0b9c24a850d19e512560fb814b099e0c2c1eb82e70ebe06142868cb688bb37c46e2911b224a001c0a985b90006109c1e484cf09ea0a3c1e2807b00ee07dc056814b19164f4c055802308ba00cc24882e71a52141c288813319fd1176671819519850a3e6e2911b015a283c9e98a44800737146f8911b015a0a3c6f88dc522364494003800b02a6000c0fb80ad02960c2c24a845d07ae32fc3a487550a9a1f5c6798d2909ea52b23ebd11b0fae13d40ac92a71a711f5e22d8cf488bb371488d85b9183a112467a8cf308ba4f4c66144959be2371488d9125000e002c0a981f7015a052c2dc803300c21d2c3f387770fee32fc22483c9099e0b9c87087d7092a19e42f588ca8fef02b40c281c0800707dc056814b0616371488d803f0b72000c267940b079201a403d8449148a0f5c3a480610eaa1f9c2478dc9197215345f98d2b030a0284a00800519aa14446008d0c8a9b05ec9ed43d7806600d40188bdd194907de6b58b66800702b40a58dc5223607dc1eb87d7091e1f943fa854d1ba21f1495c800307a617944b8893b0ace24623ebcdc5223614346e4449182f2260a1ebcdc5223602b4147c0c1141e291404393e483ef052c2a387f10fa607dc06980d1141e37246c683d7103244420fbc5470fee2ec43eb8dc882a737146f8911b015a16dc2dc85d10802419c49f8459078a141c26784f5084e11242b38991148a052c2a38bb10ff632e467a8031030a21ec030400b815a052c6e28df1223616dc2dc8dd926e2034c00585d10802419c49f8459078a141c26784271761002e0568dc51be2446c6ec80d326e2052c89285b91b9e011c0058cbd006212443a480610eaa1f9c0a9940b079201dc21380a12802123c0408cdb08b202e20a9c0ad029637146f8911b26e2002c65e8dd901a644946e7804700621d243b18007099e13d41738cfb0a0e26bc969815301da04ca005cdcf008e02b46e28df1223637640699371029644942dc8c1d089233ec1e48033099e0a3a003cdc51be2446c89280ad0b722c8c005800703ee37946ec8cbd26e2034c60e844919f60f241e28033099e10046e78047051f0b9c3a489af0ec6320c0468d3683ef37146f8800b000e02b4591911b224a16e40fb84cf09ea0a3c6d08d9f196633b42cb80d3089200cc1e284011b3a011c17387490a221d8c683808d19063482147cdc51be2446c0fb84f512aa002c00380ad164644941478df11b8a13d4267911b015a25fc6ea8cf71976034c64588830e924e843b1808c92ff37c46e284f5099e446c05681bb0dfe25fc2cb93671972112464593d326ca4e84507898381e24e324bfcdf11b8a13d4267911b015a220c62e80d3141e159c9e98cb892ab188430c85b70066281467b88b70dfe1a3c4bf428f9b8a37c400580072236188430c85b700820a3c37f898319362652147ccbb051e335a441cdf1015a37143a480610ec61feca188cf7197602346458d2e83ef37146f8800b000e02b4591911b224a16e41e4893f084e112465b8cbb197232cc02386ff0b2e034c0fb8b27194a00cc5fc41f7996e011c65d86b30d7e14ac653851112aa5012005c62b0c3216dc2dd800b041e084410582051b0635846b9824926dd002e0fe85b70b76368c10181f71afd001e4c880ad01962c8c6e28df12236449400584911106133c27a800719f5220e05680cb0062371449f93f71b9d12460568dc5030a05ec67d88831a6d002e6f880ad1b8a002c248818502f633b4690888389ea03d45d644919b8a37c488d800b132202b406580311646449452093f71b39002e4c880ad019600c45918dc51be2446c89285b90016124467b84f528160f2449f807b084e372c95392b91a5e1d5c0bd8bde892302b406580311b8a16e437f8c5d110605ec2488bfb099e13d4870804719e52fee88d85b928160f2403d842717e62fe402390c5164e33ca5fcc5b700c21f9c24a8c6f0bc6319a5f9ccf5254e34aa441c6ff110602b2005c991015a032c0188b231b8a37c488d9125030a290400586ff1107220c87e400b8016372a520c5b9080224fc1e28567148126460568dc51be2446c9b4400b842202b40c280cb0062371402392b90e921d5c3b18991099e002c96949918b720f24213904492ff264426d897e97bf0284a00808519ae20f46974bdd995a4dd465949b7809626da5d8c3fb091e))) (q (q (ReplayFast.packedGroup 6 0x140e36185028a9b1a9c35a850289f71b0c28044f39ea249b4791413389f604cc279452b9c0e3b6c0bd8ece826713ec0998017002a05b2099c4fb126e2584036807122ee158409981090a5504ce0368017026600ec01c88d511f614d40958ec71c223c640bf886e8a5700ec01c88d90a6a3dfc7848e4902fe21b227dc37f09f5144e47588cf061e268a27dc8f1134a251c90888d3061e01bc036832106f200ec00b813117c63bbc0db8ec489e723c44a389a50212243a260c3e30a5d125614e94ae89230b3c381447d845e192c9c2445d8b161634490444d8b1a248a1a1c3a500c21f0c3ee84cf25520f4216fc35302d90a5e20084c083db09ac14b41cba4f607349e0411589ca13cc36240ed9786286a060c2eb14c101661678ef8802334540f68059039603040f68c0f0021016e28993ae802303b402d805903da004400183b10d7e1b0435584fb20fe1b7408a8de31b9a2fd41a1824b03820bbc6f6935d05be30621a1c1ed022a016c06086190c56096c36086ab015a0bc4439411580b241fc36e80ed00060ec435586bf09f607b46f18dcd17ea305426b8cf902ae0d7409140eda49a016404e801080b701640f68011249a016c2cf809d888615d202dc1ed02ba016400880390182000c1d886bf0c561864355805b0b4213ec04e9375023e0b8412d801f0046088483080aa813b1acc0f6805900b6000c1d886ab0d7e168427d80ed0a561acc3108731022e168408a879280b70304809405983da004402c834300b6027435f862b0d82015c082838b07220f5e19d81708687000c1d886290c3211349e98dd70192336202dc05903da030400183b10d7e1aac02d8501051f057c11bc59d038d043e926857680b701640f6801100060ec436086ab00b6092c179810f0b3a0e4c0f8ccef149a2bda08ac00307622932087c05b03da15cc30c86ab0726410a02dc05903da004401c80c10d7e1b0402d8049010e015c082924d0d4602dc2b986b30c4218a430c85b70b7216740b8823708ea0f9403e83531ac501660f680110d821aac02c811526ba4c8c00881ed00b2043c0608023022a493430c862900060ec4055844d0d66188435f85b7049615cc2ce87810a5217f48378c75188e114c2878dd4822b18643148003076203040878023015611340ab8567038d043e0ab86c10d56015c08e805b04960e4c177405983da004402c8057013b0e5402dd2c1199e03246c64059a6ea07b400880c10c56008c1c883951085015e01c85bb0b722b32008ccbf019a043c147811520fe1b740088d8b1a0a03346c785110002350406080ad019a030c66780c100060ec435f86ab0a0233ac6b48a1702fe027468f93af08b2460a008c115051e41fc36e8cbf018600040608003076216dc0e08343002222ac1ca8d031996353c6aa8d3f18d2352c18185111a8e31341418d4923464dd48278a2c80230d0c65f80c30002004440c8395199500461a1811503820a3c83f86dd0002015c02d805900060f5c1ca8d4f1a7e31a46a583a50a220f5423e87db002207c21ebc34300020e546814343822a0a3c0008343038241fc36e906f193a2d2a1a1c8ab0bce0d0c68a83011b010d0e455838d11a10b7e001899d09ae137c67d93630b7a313a08ac115197d0a3e65f80cf1bba07b40878cbf01860a3c0288cdc851f103c35986bf0a5e4b0a0f6c0011ab1043e65f8001021e04542d0859b1aa104560678ddc821f1acc35f8529197e00040878115051e0b7c0f68d030b3e344216fcd4f0b3e378a147c003076218a430c84550b3e35620f6c58f019a030c000805700b6000c2db81cb199635046a581c110320e942888c6907aa2f1c62687d3076a1fc42a341cb8b3e37c208ac10f197e030c06786210c52343466a8475018206ac8c18d2a821f32fc06180cf00060ec435f85b70b721aac36e93e91a1a33546ea8dd90a1e06ac695883d0a0233d426b8c1881db168483f86dc815b055c0e3400181960004056819f194d02b60658001015a29140e08cbd018a328c40c8caf00a232dc2e3810f00923004076410f800616dc01e89790b7a32b2076c0cb000206646544001815a034c0608001141e093c0248087103236ac6bd80ed021e34ac0fb81971b69043e1258d670a464e4467a40ed81a60004056824b1ace283c40c8d7b0396012401c8087213a03b4127805700b203043bc877f0ece043c68681ed022a0c046da83891b3d043e6d58039190626dc6918cf505a2043a08ac05901820c0c0f64001818a000466e405188da004a000c0012852320c0cf8d10802716dc2dc94168003021c00090d50159000608a80490072021c84e80ed015a20640e0824b00a2015c02c8003006e11b41478dcf1a2635fc69b8d6d074a26dc0e58cfb02f20b7c08787610ece004c3bf800085bf33ec1258d6d05a224ac1c78dae851f02b4125808708b211b406081991032000c35986210c561b042db8d1d1a3634a49db81cb03ee171c3ed8739068634945ce8785022e0db496c41f7850602da0e0c4111ae90456043937b0229054e1d283d0822b064c69940ad81a2364a046c20f0422082c1478d8280073714001886b1be1017606881c08017032c046925f0a99001e08a876327a9000e6e28df1223623d40038003001637941028d6b1af9002e001800703ee000c005820502a6001c6e28df1223602b416f8d7b0b2e) (ReplayFast.packedGroup 6 0x18e49e6836308aa1b54099806d00d601bc03884d50a7a0dec444888b056e0d242ded1b902ce219229ec63906c61b5486b865702660064037837b03e6235418786eb29024c645ce85e1296513561b181331142435c1bd890885930b2400d85128593006c113899f003604cc45286570ce21cdc1b1837b11d6242c16484918de61e9a22ac4550266221c02c88d300d6005400c806f211a02ec45991c303ea230c05788ad03d63a5222ac227118a04cc443805911a6006403780710dee07d446188c90c0a45944564227844e01644b5442980b204cc45485e10bca52cc44c42c9a3862662113c06f00e2191c15691152386180a00dc70d044e01b401d8071003651fc45e88c9209a159421488b4803711541b082c9044e1c44036806b0076006c01e806f00e214f40e6861305da540432486070d821b0c25d86ed0b7a182c2b191710bce124426a847d12f5124601c8e4d0922062c43845bd844e2dd229ec4550e1a089c036806b007201bc03888bd119241342b288b50a7a39240c5886688ab1c341b082c9007600f401f806f00e23eec7fe871705da22fc46491f70b7a22bc80586070e4a1b6c22a4717a8fe01b403783208e1b0d84036803d00de0b1c38687171f760b3c1908fea8e2f0b1c43e470d858e0d84036803b00de218c77d46ed8266006403781f32965179e1138c5d0b0624a2139c22904e511f626a847c88ab22d408488ac885314f478442c9885201644d2822712ee01b401d80710592247c2b689470aca14f45f18f08859301644d2898908aa0b244d04455884e089c035806f00e219e42f785e6885301644d28227131201ac03780710c26192430384bb1342247c2f78490844f089c2149313127910a61138981099e0164037806d00d601c44c591f70f09089e4398227110200ec01f9313128651fc464810d234e28ac48e4227844e192c845893684df185c3984227844e0b2402c8885099e00ec01c803f00de01c430389a10bde09bc3768f011c862f8c0c5835f1ff509be02c803b0c9215ac5f18f0a844f51fc11383b504de1dd443b426f876a18fc213813300d600ec01c8015003200fc03780710c0e11548b880bb096a470c0fa84d50e2e3c046e18e431d66407c7e988050f861f6c214826f281d13562f785e51319115603780710c0e0ed4267806d007600fc2b084550bde1f0c386895088ab0ed488c4227899e01b4037807109aa181c11385610fae1de445888b90ad640d2113c06f00e2181c099806b0076005437c917101761cc422a891b044e24442f780af1cb111563128617007200fc2b584548faf01bc03884d50c0e00ec3eb895110ea24542f7810d0ad63c2a3ebc071099e01b42b0806f09aa181c29a91a70076246c11385ef1e0d135626a89168eeb4b2c49b806d007600fc0389315117615844a4810d0e1b14d477f46ed80b2247c1da894689ab15ac89942c9855a0b22113c7d71225016626a8775107a23241b0864b270a08cc4848059068e220202cc05909aa1dd41b0864b270a08cc484836d13021c3463a86370c4e089ca578295107a232432f8827106a1b8c37687b72426264a3bac4d50eea0d54325886e907b51fc26ac83d10fe0a54a578353121613544d1489182fe3d8a43fc83d134620f4386899f00b2261c43f930091070734825487f86e623aa43ec06d00de218e43e832110c521f601d803d05960b347724863807600f47db82d11de5209e15c929c8e1b00e401e8831107a0d844d1883d007200f426a882712151356372834500b220f494e82b906ba233a02cc059026620f4a3f88a480b320f409988a5110e016444e864309aa1c3443144d58266016444e8887107a229401d84d52962224443e8efa89ab04cc41e836111490166099805909aa2242386c133068a0d1c9c282331115135641e8133209a2292164c361295d01660998887026620f445288970c6e194c33c86d9007600e401e806f00e20d8412c82951142181c16486e50bde4c641658058859304cc44b86370cf21b642d7870d007600f401f806f00e2228430386e50bde4c1c2e08ee31f7e201426a82c890fb0434431469786da1a5a43dc35304b120f643d883d25fe1b444ad487b908e40f4099889521622372439c133112921be11993848d2f08a434b483d907a2372436c03b007a07341a8904a907b00e401e895f12c207bc41388fe907704cc00c892512a246bc4c647fb807644823fbc57308ad1f9e329837523ad1f6e43e810d11851f5e438810d11611f0e462810d10fd1e4e0bd81791c1d1e1649e88df0212240a3bcc8bf0bde231224ac9870bde267a099c961092a04cc3bac8ff03de23723afc0432311179e30384bb092300e401f8e4d204a10ac819447d8bd625e2133c6c905a20b3c41d4133826645fc891847d123e1d7c4d2856d13121b2c03780710c0e26844d289a90eaa00ec01e8f0f1f824bfc42688090922099a23ed17f2246268403780710c0e26943aa847d058e2694036806f11e20c841878ff488fb179c8bf88d306be11f23afd17f0ebe26922f3c5e7026645fc89189a1134a26a4364875522f2213440482670ebf1bac478426791a6073401d803f0e021c0c298830b0a021b0c13345e7a2fe448c4d089a513521b243aa9179109a20242f3475580da01ac03780710bde262a2f3d17f134a15f4478449586a612522e3c1ab1cbd)) (q (ReplayFast.packedGroup 6 0x88410e8258914b0bbc15f81f2914303bc61b424581c6091404593fc913300c406690c8864f0d2419345d78732119e10d82ee888b133c2b944338c86410c0e685b71132198c156947b088a1a34828841108660bdc2eb84670bbd22761aa909a91331c4433186430c65107620e83ae912f3f34803489581c612d2172c34b05c9222e066820121fe23ca00ac0151791222600a8c00910f00545e5471d802a1c7234ac0150d29221600a896688c70054231422b802a08aa440c01529ad21fe00a906090fb0054879487b802a439a43bc015284505ce00a817290eb00547004873802a472a438c015245921be00a916090db00548af42a3802a0a8a433c0151ffd219600a9168856700541594863802a42ba424c015214d20f600a90b29077005483b4835802a41b2017c015005d01fe00a807e905f1c540b8482782822df23a8c03122150d0e1f683428c7b4a8c12f44258ea20dcc1b68b32812f025c21245c38c7a1b2c8e985c32159206e38995048ff74e9c82147dba2da06cc0d08f288faf196c84944d581ea13523e1c371245d09ce0af82728397056c0e547a78d86212218bc637062d1c36368870c80df1aec037478582a2071a3bcc6cd24411dd63648c308d530d94354457d8d9615f222ac0f108a9099e06e826682a70fb40a94039857a00e20fbc0db03ed0ece1be83b28eab07348f34739839a4372177c1cd05dd0bd60e682f485e3073417846e1839a1b82396c1cd14b51c86156835328d917e60e685f88e2f08bca44470d8e16481a383c62529e900b601694868ddb194489f46998de6423a306c1cd28e1182e28392b68c031bec39645e7839a4c2a2dfc6cb263d16f636593068afb1b94a2a451397ca000a272c0150826088c87544d582ae41d4908816c89a7134c7cd81b91d19134e0d281a31d610c9e39e904705724bf4306832689a31a648bc44b3869647a2172c16705c912567a481a71d8112460c98f4888f3185c30e847888fb19a440d82a50c3e45520f6c201232e07b222ac181186d0bce0e682f2885317ec84442c9a2b602f405c84b909660244334941e856b00545174273a16a158a08ac15b022a072a133c46d0171089e05582510115074638a82bd267d04ce36486d3184d02ee36486d515f501c601980311c0501be0ad84e5039501ae3748537264d016640490f10dd60c3c2be83050bc23c7a01ec29d246a0a2c337942480773bec0c28e3e807307341ab82ee8037192c12c825f003307440f34017802a012c8824015802a005c15a81cd06ba540200bc059002a005c478807106ba006a00bc03b002e01ac368863d00b204cc00c88a9228608a4390834b1109006600c8071068a006e00a81cd2a021adc01c803d00360e2439c803f8c2e189c1304019807601ac00b913d108e415401f884d101201c4185806f026600640f986d112d21bac2148702807f04cc450896911cd00ee01d801723a601aa01dc0150176235448486eb0266222c02c890f00e20c2c037801903e6005c03586d10c7a16bc38581cd007600fc427884d10162054404882f28ca12f45ce94b30bc216fc38384d10a62140447c41f5a3862e72038c015007a1fea035c0bb00d6240a036c6c9213101ae00a8059026601b4035803b0072006401e806f00e207d44c5835d003607cc46f82ed10620a541b2830b28ce25eca598657092225e20fac133112d02ee4368014802f005c00dc0bb0029005e00d8017055a267a00bc015002e0a5405dc35d295d005e00d89870cf201bc0388607003604cc452865700b226a400a801900de21b448581f311d608a41b294b3227e266200ac2c908aa006c099803b007a135400b8733044e02ec00a88a5113218e445086e71e1e099c7e04015844e006403781330592005c39981f504e60052113c2c9002e1ccc113806f00e21802139d01904e23f5a05dc2c9002e1ccc26a822708fa264c2f18980802b005c00a806b026609cc05d8eaf003201bc09982c9002e1ccc0fa801500d609cc05d8455007600f47498e8f1cb209a416882cf1d363aac1c78ea4802f0054035813304e602ec113801b00da01bc0388321002e134c49789a30a2602bc24a86071d49134e00b806f00da0b2419085bd06f60054035813304e602ec22a84d311ee46d448444d389aa18e400b85bd09a6115200bc06f00da0b2419084550b7a0adc00b813106f60d8c26a801500d604cc13980bb003622944508a79111618e4187834923723a9c0d38f368b7b0b241bd84d508aa006c09988eb111214f446a44d5844e257a164c05908aa089c4d082c9109a202400d805913521b5447889a5061e1bac3aa87028593016411389a1003626a422a86d514962212139c05912d604cc13984d5114109ce26a82c904e60a5422a801b134618e42de950d1211135626a8273052a16f601c803d10f514f631c950c89ab006c4b282c90c721154367813300da01ac037807109aa0adc29e888b06920d9c2de453d8c72135418786cf2902134c29e890489ab04cc444950d11a9134e1b290d685930b241138c750036267c099889d04e6116422a806d00d6005400c806f016e07cc4728321056e0c3c37584d506f6241c1a4924309a61ed489b883a89ab3a7c1358fc68593089c099889d06e22392139c455044e04cc16493cd09aa22741bd88e5120e0d24139898d0a7b1bdc84644d58592) (q (ReplayFast.packedGroup 6 0x28bc45f8a4102f2292a5bacac509e2115a24bc497198d2d7e0bf81811c7d2d2e76a818b1c412d26326825e966b06147114b239e963ccc33d8f4492a319ec80c460f8c2e183a484c90912a12c6618183011fd92c5e7a18f2f05fa3cda57dc2cd1fd92b369bc8864957312547c04a9f850641a254dcfaf201205f47c04979804e29224adca2f117e064c4ad89790cf63d2a0cec19d1eb23ca40d48f9a951738d4726867b1c8d29fe2768a5a833b29fc7bb819d1e3929fe0cb91b094eb29d477548b19162158a53cc73323320e7a53acf0f0cf63c12533c69b14b740c47f2867b2075171e2e38a5b14cd29be20784ba94cf39f40cd8f1c94b706540c98e6c892312447d74a4b9dd619ec787497992f23d8a248c4911f01291e7d58f0502f23df23d8c7b11f5d29167868faf02f23e02520c8bf145e05e47824a2fa0d63e3a1e3c4570836102c1e383a908e9264e22b8027078d21264608848921705c429548499326242a1dfc849077e0eba516c87705e128ae79381ab1ead286e37486eb0dce2d224c8c671153a264249fc043127d0bce15f82f292c301dc0398560921f104c30280790ac11ec670f8ed302f6382a295c7b10a56243c70b8eca8fff38640c28ecc8e3f26744b086390ffe1c7a4f5d0d9194a05e465449e5a0ce15324dec9bd148e0d244f249c394c227ac1a489c2942f00940f342618c3218ac130427584ea1a02507c6190c56097a502d40d015526de77b81791edd26be30e9202935b185ca8b49a98bde17ac5eb48c18cf24d6446049a5880a0f9a4d1c1bd12c119ce39986732a59268679a8fe706063f1212ac25527fd267e33c8b190bde2c5a1d7c02f107a0eba4ceca752946322234ec6d50d39266620990c6932b00cc01b80311c11261e0f392b1130d24fe023893e932706940cf8f4093230f94537498d8332067c78d498b88ee1014210498982c20874190490b9d163c9c0d98f988be317c42fb85ed190d13ce48584f28a071abc28149838086260a210c67108f611dc21083e492cb11947f7490981a22592279c4f3121239bc0d98f1092a3259406a8950930f16ec3624955859a25524c1c045008239824c0c65716bd25fe4bf8f6103663c4a4bfc1ad034e3cc24bdcf8f1d3a066c79949799f1e064c79947db8fb63ac47cd819b1e8525de0a281471fe1122633c848912c3258462e490b9212242c0d0819d1cb925c61b38a8a92d7079418e82ec92d3086c11082ec92cf3af40cd8f4492cb3e347408e9892c317ac6404489891217bc5dd40078286001a4afc4130ac5256e7be8fab03263d124aac14525ba0c6a4a8c0c71d1125263028aab00fd251e21f94509287013c200807e927f0104735493d81de04b2413c043104d24ee7a5819b1d852496134826d1ca521863c18861081e14023f4c6450fd122ee45d89249257101428e81550ac522ee4958713117524ae6ef87110b1e24ac6f985750ae6109c26785070b2237ac28e84e91ba6371c22d93ae926f16c4602492f872a092c17745d7863a175a495c58f1be61aec35885291252071c316861b0e2215cc2ba84e923f924a635d86b102a2057c29449259bbe16546ad44518c3218a422849219c52060c7aa42dd839a0b74362491f9f9208047ec491d859a0b447da40c1818227b248dc1550e39246610a81f2922f161448acbc3183d244e47289c092230b143d347b18a5606243d8448998ea12242428bbc921f06040c18e028a57386c295490b9e2e3d440cd8e7a921324240d681970352397a484c4f3032a064c73445c7921206bc2e349099cde06d4788490798162e0454f86a9167924168188e4b0856408a481c45f08b63ae2448c8911c6923fe0f78a5e877f0efc01748fb83d61dd247cc73d25fd23de1b389da91eb0dac1b389ac91e7212483d42b582ba039c15a48f1a43a42c2477c4c30aa214023e2c0f524dd0056024801487a70e943e287cb257e0f4a148c3ff04221bfca024095811e025414848eb87fe052c2c982e691cf00cc9b6428188924a92005c3c7078a133c213800a8483073c140804d081a090442493be8abb057c2ae48e596aa0c3c63a48df9efa16547ac48dd9732059c51848d9917653f463048d581b2036c1cf48d38b0a28f2468c04d043201fa196c58316fd06360de8167031a0cb21e5c2972a060f2a467c0dd23460de40b848cb8942127403f48c98c3a185c024804f08fd23162c68a06918750542c6858b17e122fe7b18f7d117b19ec7c1457b88ea15ea45dc5850afe312a45cc1b1116b06dc78e48b38b2a164c817480b86ea0ddc533479f86d60ddc59a479d95360dd453f457b992e15ec630472195be0adc59746d9850a456c31945c986ee29a2167cfb91fce0b3c77a45098dd2204c404923b0b92142438042d7a8fe47dc16b8b0e8b831b2c3e888090b821c0c0ec830b05dd1b5e18786eb0e090b5e8fb8c6b05ae47dc63e42d785ae47dc5ad44338db6496a16bc6eb061e47dc1aa8a3d0866076436b88b318f21c9436d8c2b021a0b5a36bd1f706aa546445a42d7a3ee0b5c31f863717a631e42b5952710ba3182219d1f70e42428c63c8295053a4dac55c42d7861e0adc36c823323ee0d5416b879d0f3e202c3f686d70b8246945e985e50bde312c2b58c7318f21bec21948b58b7a31e2459c30f0dd616f2458c07b23d522be10f822505e522b6aa784fe9153) (ReplayFast.packedGroup 6 0x16065188a070b0228f21e3d2c7078d1a6e1358e2e884b109434d8bb506ca2dba34dc42515a119eeaa38a3c850b26a4142460f8d464e2c9e9841b246511862308c7c8b7f16e42db86290c42293a279c7ef27a5122630b861f0519108e4e781ef13c509ee6d6817d1a6907ee95781fb057e0bba113c02503aa210a005c6792386002c0ad9351044e4f34338827b0ab6258448794410ac2262c54e8423016e0a0c52d93c70b3a256a232c97b1eb206ac794444b81ba468a13dc227001613b49e6837b02e209ec9a8849086273ebc725817b1f010a169ca8bda84f7089c8e1917f09e5089e005935102b6089c142855b04f64c6c9e3831284f7089c1428bf5001651342ad859d04f50a16005828526a2112c3e286a30b8d112e142800b09da13c4113815b279611942ac838d08962b32232c15b176d112ea4b8736850b112c00584ed09e219e4113815b279e0a145f9860f0e6e2fd439d42858896002c27686792386089c1428ac516ea2fd4244444b801613c427693cb099e470c4d2815b279e241402dd0311e9240ac811845b00b510e695592da844f002c0ad82270ab6510433c91c3121e10e498d93c726a2256a21cc00b02b6089c33c91c3121e51045eb855a84df1c9c39486a704dd089e113800b0f8a089c00584ed0d4609ee9a88ab882eb022407a8174844f002c27684f126a245fc113860f08ae1cdc8b9837b02e22ae2113c00b09da056c33c8439044e4d4413d8ab88873470c33c85fd14fe002a13dd07523ba05c2113c40f1415035e2329026801747fc005884901ae089c33d844b087209ec9c585be8cf7089c00591c30cf219ec59a898b22fe4e2a33dc00b01ae0384952884906272fd42e34285882642da113c00b01ae038442491c3044e22c4481908c844f002c06b80e110921c4c11391c30cf22fd41424227a11a1acc338822684f745f413d9412850b0c4c2d4869b091104e60d1819f1cd9035e424800b0cf204e44bc91c30e2619e433d86a3287a035c9c5908d279a0a1435992e3254a22b233dd1c30cf217f433d4139801624fc458908d133222c484686b30ce224fc207800b109204e48e1871325da2112458c00b0d4622c2481c903133310fc24c854d0ab5240e2d48903271125e62218b34927f21248e186790b52299a422c845015512c622184b090932124005827307260e348f9859d02e245fc9c58ab8909319e48e185fd109209ca481c9e50ab522c676081b51e911c1e5d38347162908de4818b388193032406a8e9c82730a4c07185a8801747fc11b91c322fe04e42ad8961001602f405b867112f24602005c00b0272156c2ce85be8bdb0dec1a991f2827308dc005917f0cf2470c2fe87130ace0a4c1398139017a02dc84686710836009c359884b1492110423a4139978e2fe44d188c0801708dc8bf800b0ab6266438391c30b5212644d2893f263604e4a95858f0cf217f4a7588b1178e39945fc85ed04222eb487e499982be4f2c5e48560801745fc11b89f11332002c383c5a9093245ca005c9f129d6266411b8679238617f48bf82930e0e02f405b91a30e62106c013854d153a002a4ccc9f129d619e48e185fd133127c611b8679238617f49e592c70e6e0e3452d47078ce21c1a4ccc8c1178d22c601980311c1d08de8ff917f23861c4c33c8237211a4f3433886b309e622c41c289990792506c295861d153a42dc460898c8bdb17dc2f68a5492f706645e548b1a38645fc11b84f30cf225ec59a88b1094226648d184909333470c8bf823709e61cec9e6497ba38645fc11b84f3279a0dec8e1867902e222b62fe895a89e719c49e5898b01b202dc0138423149d08de279823717ea16fe39d87da846f13cc0af80e5046e13cc1c691c3072647cc0af867906262fd44d285bf0ac2102c0b889f08b7f13cc1c687350726470c8f9867906262fd44d285310a9a0ec40b885be89e7470c8bf867909e6156c4b0890f017a22b44bd8b350cf525ee98d94d10b5122b6279855b0cf2470c4878849a7962f5a279d1c322fe19e44cc84f3192225ec05e873b86f62f8a279c99922fe19e42798b3512b6286c8c8873b23862122279c99922fe13cc1bd88ad22e62f8a5fccf29036a3a32456c95b232219ea279c99922fe19e439a839d073e1a9c35a8161115a158c2d484b522e654241a8817109e526668e18679279609cc2ce8a5b13322fe41c3825897f31cdc30b91128627103c1894bf5953e45f48344bf38b5215641894a2b8db2212a4c6c98d145522c620788b097e303340678fe097772fcc39a403b80763e5a59ac40f0b3622c250dcbbb145d1e4e8948793166a3b5a505c0dd096927c64828bf1120629e44f845bf97e2240c53c8a111416286c2df4bf38e6e1adc92a4bf19e8a06d475e4be59c2a061476449ff8c7218ec4ff4be382e2171a5efc189030e383a258c59b09612f761fc83f3203511962328eba97af167452d4bcb833e3c723ffc7ff02f605e47024a799f023c340bf8e4a92cf08849f6493b9cce3e5a244ca79127612244b34bbd93462ef47264bc98816115a5e3c93b1f612ef60c28f0e97772a2c0c28a7494f33ec42448faa92f71ccc20990b714f119ee517893b12f619ec4b34bad818a032c6ff4b7d9d823f941358fd485870b0c017496792ce3eaa183c4f1060d002e4608e4d1f623c3c0058f82949705e40c38f749483)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22064598fac90d7164c7ac4845881a234241dc2830701099e133802727e920c613482010ed51ff62c88faa835b3d6474681ad1f351c861198a42878f0f1c39047f78daa1f9a383c9bd0e0e26f41a5834d15c1042e1a5810a8a2340dc7a485112055006615686471062097c45480188fb70dd41b789c68d371a6c63a472793620ddc3934777a4fa1dda3e4c347170d1e7e3cc8ae506962cb23cecae3138229741a489e88f07038c9524777a42a2d523a4c3710f3d1cde10d807e8e5325c43ce472786e2276a282c23906f21412391c79913891a2634483a085d727b41758a608e070dbc1bb8a988d971b2c381471f936a29ec54c4231846200ba354cfaf0b2640da34dcab1187913062608a628d2f187431286908bb717a4a9245d998ea27a447f89d489d7029c1df4423884628e221ac4350d210bae1758a6484db13ac2ec826904da37ea2ecc69b1bf913ae275817f0aa31544134826d1ce5154673d826b1eb913ae4928ee704d6395a274c7fd0e4d130651389ef0212276a164c0dd059112ee736826b1e5d125e209840f0d25123618786a888a7007c00e8049009605bc24b44458092013c23b43c785760ae456c43738b06300a19acbe51e510a862468722800b0d8400241438bb61302085c6390d2d034617f8ef2800b00141c78393070a03442a885530216050c02488d50546468c2ba8faf202e065c7c041438aea3ebc80b81a11d81042e00280d10aa61544085804910c903460028385072603442bc90170af206947d740d182860014068824f0ae60f1a0a1c005070a0e4c1c78143049e0dcc46a933721aa461483482a1066a15e4189858086e700141c2839309a50cd62a885532785050e068810b0286102c2a886a30fed050e00280d10216012486a90690d460a8c2a985731325042e068810b0aa2102c002824f0fed042e002838507261f6c002815500962192068c10b01a20d540b840d181a200141c981430aa615cc4f8414382160014207838507264524151942f09a5042e002839308ca034600281550096103c432408d835e3a1a02ec36706e61e72002c05d249a0cd402e810b1b2e103c9bf86790f06114c00185b7068a14c406880051bea32fc04683f90e3e345467e8445259d001633c8d97081e1e0c43586210c52141c5b2888125ee11fc21387371b2637d46ac8cfd1ba2050c00240d18cf201740858d97081e0cd43c184530b6e0d1429880d109da12ec4f5871f2a4912ee2db867911825492085c67918660176085805d0cf22dd2220d15104d209b474a441b9dfa39040bf8f7687ab224477541b387a606cc0d481ad1cd906ce73e81b31e390f4e7588f43034e3dda199c97f127d042e33c805d1076119428f8335021613ac49584c312b60cca1a1cc5d18ae2f02052ca151422277c0f789ca8143106c8ab407180e234640d78ccc80e306640d18cc880bb01c4050855322de02842a9833509d601c433c805d14de03740524333a5de1e9c36240a5814a479426940a58686119202ec335014213a426184eb00e2103c9bf86790f06017405283330a3e04e2052c335014213ac2a980a50687147c4ad9356814b19e4038840f066a1e0c9bf80a109d2171c02ec4270aa6103c33c85070e5211b4924805d177a2ce2050c33500e219e42078a710aca05540b08bef27e6028405291e50fb50296038840f066a4fcc59a85648143103c25d846f088215cc3888a2b073d01c619a807106c215d2038c0a500e2253c05089a880e3029428f892b066a055403892e50bb242fc545939914ea14641a184eb066622fc0bf88d2868729c46078679145e286c07685850b2a2f8481942df82fe22fa085c33506c215ca068c5730669029659180a5181e03641c38a7e814b067c51740a181f6022416f407189d253ba02eca2f002a07f433c872908b23e740388e2b1dbe3ec47c78fa71f42211406683d300ba1d5c08580a480bb011c1a1400597ba083c0688047132a4ae43a387490eee1d5c3e987c907aa3914781818500ba02842c1800487ab0e9495f83d4866b19e419a8b6b16eb47e49234b6b866a19e441d8950966b05542324a6786a605c209cc13917f120ee8f284ef073d0cd641d894f066a20ec5058950941334ec0d88dbe907720ec533855314122cd48b78a5a966b487ca754a09907624ac28f8a670aa62cd41c3916f181e1cd406c8477046e28542c28a08966b296c59a8b398cf21ca48b888d2966b20ec533855322721cea58acc8f20e920ee41d8a5a94ff06d40db8eb090770cd4533855322dd0cd652d8a670aa61544232817123ca0cd41cf84d301ba468c41d948c94cf296c207856502be05841cf815523ca1192505c0fb24dd27c67d7819f1e91279680b8f4903663b024d4ca2f033222fa4d2cc5f1461234e4698a3083f747ec0fd49a382764b9a21cc0df087124f609d893c92d70d744b5488982ae2eda037c6b500dd220602488888dcf00a444041ed808a07b22ccc36f0b3117e637385f8933319445b5497b9f0206c480b49799fba06c47b1495b9ab6066469d49519f5e06647c0493f9d2e398c0d48e74921f0cc41cf49039f163cbc0cd8e9491630ddc1b7879c915b25448084333866605c242ed4f70b0a2172424c07f10ee22ba422cfa7275e3e8239dcf811f5e06547604737881e039c25c472981ba2f9a393c4770eb6145a199c7150665) (ReplayFast.packedGroup 6 0x7c4a3d892f072a092c41041f1822e188430c85b70d2232142fe8d97071649f46de405797b216ac31586c100ae5484291856707ae000c1d886c107160bc464288b703e1015e2d586bf0d6614a45ec841500ad317e31086b30e6219ea20ac15700060ec431085b70b7251ec2fe8be910ca0a7420a938b0eb60fa25f4c62b0c324ddc6424bd98b5604161c883931909015e35f86b30a52188439881170d8216dc2dc810500ae1d6c1f48c9d0b1a235400183b1149a2fa2142c28517b12c064338c8482fb35646d8817d1a710ba62db8b00827b1afc3598529027a004400180370b6e16e417493e918be431464e82e71a9e343c0c98d2e990b188430c85b70d2217f46d24c8191aa15da102cc81042208146b94c819b46080c6bf457988a215e2631c40f0b364b325b3cdb119fa0b446b74867a6ea0976315861904b9206631086bf0d562184127951c8003000487e4041808220645b3405181e61acc35f804b26a2219c028852498c34dd413047038e06000a0ffcd6f03fe360262fcc612092081c6b0413d827a317a51fcc63147e353a020c0470082334a637d38f272d31a610f82ee98ab000c1fb86b30d7e14a40088c550dba327262ac003006e49740a58c54959749345654c63829a052c6a14c61a092360a62fcd4f18ab050468149b5936a348c68b818119c9095604b8254989f007c032811e989b038c221877a84f709ec6a94c4382e24a8c842488189be220261cc6210c3230e43464c3d80d2019c5894c3b9ab233f40c2824f197d0e7e31086190d1a0e7c61cd0cf0d210bce95782f303e530de9a88792986b487c3c9417b9c223c940bd8f18986713b42ad492b804604da48fc83d09fd06b6495891e8343401478481811efd065e0d681a1032e39f221ac665086930c60f3825897eb32d46558d450316339258ccff3206e1bfc81d4a4b9fa22c647a149a99352292c5fa8ede8f3f51ec349866325a105e60bc8e8486db1e7c1b6871e8f9f02fc3e780bc983f180c349470387da0fdc6e545c99d523ce40d38f6a86db0db4381834d0b91307634886930cc6180a60dce3b02f63dba5e5c07500f2306a490c0e5015906265e58921031205f470e4be5871a0e142954ab197ca2ac21e5c6a7079530662b988d525c52f9e06f9012942f09643a68a17016d089e11381f2927f2f9c49f49f9a8220c823f0c4c327661a6e38e85288a831b943f08704811749343259425011502ee63a869b0a821b9405d89f8980300cc01b8f0297f70c0c7e44be597ca4a4c7ac4be582fa06247114bdfa8522eb24d0cbe513423ce41808fca904354946ab88209497292c0c08f58975b00ec5ef8e2b03163b7a492cbad124a38aa477c4c30806102429286a711dd2fe6127879297eb05f476b4bf39efe39240bf8f0897df3c347c0818120112f3e09f8bce888311047ee8fc304e23a724fbcb191fa118262a789f70c112f2630f911e84870384121412f825e2f225f3cbe70306062c7664be79c0a060470c4b4b969606040c18e0c97cb268417f82fd1e59090e121949e95a72f848f74a6194c22b4a438c52917c21b0c4384be388562ec2097c4c3025d2bce4d9852693d71c54a7347c993d61f245794be18d4e1ab42944bdd9fd23bc40c08f6697b70c3c5a14bcf85fe1d7a28bc51b0a2d035e5e780d697af2dac5854bcf88b6117c75b49b78dfe53521fccbd7179e40b41fc901c916722cc2ea8c90830f061c4db4bd787f62f5a5e5cf9517963dc25ebc3f507fa40825e7c3f707fe407a5dec3fb091e437c5de49b7936e3e4a5e5c17b1c79247648e8ee105963bba113c1cf044d2ed69268bb4830f2f2c0be81871da12f2e7a981811db915062a08c3a957b17ac2f78abc8a17130c28594dc97930154263852897830fec17341799caa05e473c412f8246048493d812e977b0fec2a54af393d62bca0f6c0c703d92ed6119864b135a26bc3194ba7a6aa31d2121c24325c510de27f84370a012e4e7798f6902fe38e25c5c157231d173e20185ce96eb01dc0554b6b95ee2b7c0848ad896cb308c0848b528daf1b3c36b4b1d963a2e7a530ca61153129a62b8931c8e3f1c7c1a6834b14d11e0e952878312c216aa59cc4d116750e5e1558396966b30140848b3a965b30e463e4aa19542309a58ec1ef16a92b8ea3f8af68c6b18d45e74ab19f2e38fc0bd8f7494ff2c9c3c94a7b9c9640240c58f0c933b267464f43cb8d6a14021d5c3ab079529c6364870094c32a240f78ace94bb1b94a7d4a2fa0fa0f9a50dc8590e7a47424f5c34d06962b724f4c34b15bd016615b80588a131adc92042f9a9860be428447d98fb219f2262c4c523d9277e802850f1e79275642c873d10a30d2c98647ff8ffe21424dec6c92672499a4dacd231a8926a677d8f9702f23dd24cac6d52869264e3dd8853261925fe58e937890a33b64712817f1e99111633384450c4a2a7434a46258c3a1894345418f90a2026c0c749718db6494a4a7c6230c5a11ea49fce371dda05fc7b248ad915a3f7216fca7505be2a2a0d4d0171e9206a47c0426d84da38ca3a9cf4f03563c82041c0830ea524ae101820d1f8524965d680c31d1923fe156951c91ab1aac35f903f000522ce203929f11a1114600183b108a10b7650782dd04b112e603d8073097122065c9853717151ff63fe88808e9b08bc3a64891841a4c823fec8b30ff9)) (q (ReplayFast.packedGroup 6 0x54c2102c6c925fe2134404884f102e18e459887751332529ca6180450402122c10242858c8231d4364858d1806162c62284c3265231b493e90ac84c328e436487e7139d097636492ff109a202438586510bd60be43ba42498ca616643f38b2e84432cec9948b52841712cc5ad4205829a2f02076d35101d907fe00087150e72463a0f8cad903d62c1a0e0ca3d0b1628a20cbc9cd03de27820bec3692a6a2e720b9c72b116105662f787a08287171c54f819c827b2904097cbf91351045e3a98199033e3c52087c5250a4e1bec27c9138820b4bfc36986c9144502360708105011a3d42082c199034639ea076c0e30f2503a647b89ee81c74f4c2e38135297e04da070c363032d02ee2ff8a2e816354dc306409d881e23ba02bc2bb065d01461a98720808300c4445401187e2209a001c4890e2d00066f886b30d7e00040348003002216744b692c28023000458f8c3d009e013402585b7193a1d72001c453000300440018001124202ec02880410006000430c86ab2086015c04e8c610161015e310861900ad02ee008839300220e3c0288041000202c683780e318b90146020801100021acc31086290d7e07048668731080e14942bd40418006000435986bf18664dfc20293990a5d000e02086190d56410c008839300050106020800300220e5414c404180060044125809d0726010431086190d160142020c01100820004310862b0d72436c60c4041800215d2008d24d0002004435986210c321cc434681171bea16142f44011802207fc5fe821f04b9004631086190b6e02740ff868f1b2e31d46368df50bca3192001c001002202ec0708bf5000602c40748041116e0982074c8d501d1000e00183b10d66188431486bf0b6e436c0e090cd11aa269c228840718ba315c61683430a4a11d46c48c17079e2fb2070c011249a02ec00080e1055a0412074c0ed01c735642c98de881c3436c0e088d50af1015e345805681770004008924d013a0ab402b40118002188435f86190d5602ec00880e10d1a283c071844310c229bc0f840e18b6e17f486786888023038400080bb01d22de400840e990322b2a070d24d000202ec5fe821f04ba0276000809c8177188430c869100af176c6ee85951ab101466fa800307621b042db910705ea2d9c58d404181d2103c0b94013a5a20e82008c6210c321a349b0400180a20ab402b86190d56004c821800100a207042cd859f0d661b042db85bb002241bc1cd8825040a02ec267804120fe5064097814f08ce232a020c1c10dba4d440208c9d18aa314c6f240bb8c421acc398859b164e15dc83f849908c1004602b86190d56004c821800100a203a40e0859b0b3e000c01b937502b20884a76887f1196100c6b78577283201042679351002232746ac8de91bea082c47540138002015c02881c10b36167c2c78249071e28fc837801300aa0e141a8814f0c421acc39893512832127415183d68027070400180370b6e004483f86dd1156010464e8d5d18a2215c943400180ae186435580012086166c02881c10176188499e8c808003014402b81c10c3202ec88b80130082166c381859f0b1e093c1248c6f09ba0002028c0570b3e03840878c390742015c30c862101c2043c34684ad162601e402885690c26048a028c0570b3e0384087839f0286166c30c912700261c0c310868d18721e042c78577099e4794028813c8287038402b8619021e188434684ad1626167c3c084631795043e2cf810f0286219c1d041438b6e17f42cd859f021e219c83786b306ba015409786dd193a311a087c62b0c32043c12d93750741043e9bd808728520d7402a85c681c3015c2cd862111aa02ec3c0810e80032de400040bb8b3623540f840578006188430c85b700ae02ec22880e109da050c86d868b02fa37d20a1c4510c56186412f84ed098e0d7c2bb40e18176188402b859d0c32038486d868b02862fd49b0417d9bba32fc289842b0509050e86d859d0c421864345810598764d82070c0bb0c42015c2ce86190ee22de408240bb8c42015c2ce86290d8202ec0a184ed278e49ec174824b01c20bbca768555153a05f462f42e98c561b041a086190d661884398859d0b6e1dc42fe8d9702fa17620a1c0570c3202ec31086c10286092c86d82f50d16208402b80bb0286092c36082f512cd050e02b80bb0b3a1acc31087310c321dc41d081610b6e17f46cb81170c5616ec12d821d26a60ba417d852327a6050c3ad84148a4716dc31086190ee217f46cb86b30e62045c31480a9278a155454e88548287320c35986210d7e16e49e992a50f061d6c03b814285d318ac3608341136a176205dc05701760d7426340bb849e015c31086190ee202ec17444158a9e2152174c25306ba208205dc05703fe365c31086190ee21acc39881170176153c2df88548177015c359835306ba493418581ff1b2e188430c8771068a1cc429880ba83e3000c1d88a4d03e254920ffc6210c3216dc34885fc83e316dc57f82e88003000c01b8d5903fe0002082c5b70bfa4d8202bc0570b5607c4082841501ea20ac580838d188510562d5805703e218ac08286c106821acc31087310b6e283c130937528f60a741c685fd20de0f5e2128dbc83e3015c2d581050d82283c9ce839505e1015e2d586c117b2015c0f88055125e2fa20f8cbd90b56188435987310d82) (ReplayFast.packedGroup 6 0x258438a91ff08ca04e405c93c70b2a0de419a81c086730d0c00b856709da17b48ff8339038204e49e98bad06620cd21d3c21729190e7e1cd83c907410d0e00b8171067347fc2324329817a0c5e05b80270126264205cc0b908c90ba624b8c1e85c3118c63c42d38e921ca2154c4d116850a16a6685ff22b645aa130cc25173e31d40848b5483232cd45bf417b950617d455a4121a212100ca0b91410991026e3758a7280332a845c64017802e0064169945d0136278c2b480e394322b0c51c409b8ad615a404d8b730c6a2efa04dc5690ad6038c090816702e251fc1e3809b05522daa04dc16718ea2c2c1308b57021a47a41b383290f721dcc0c8809b249e0d843538285211a306c2418b3482432d0c1b38c270dd651fc5b5944b0f6a43c453981250256305437c91710a4e16ac8e1893881c72e7c5c68ba10d9a038c5bf841909062e6c1da812081c72cbc0b8917101c62e5461b812b0a6a05ea154c10d068e0d84a9141218bde10b200cc017024215aca3f8643055a0d841d0952f00320aa43fd802526f62dd43cf42d3802e15ac124c35b28d2192c119927726121fec03a821b0f79048600b85690b5609240908423147904860b88120850b309ca718c67076a3db2130c347041504861b08ab113524deca3f8023024109262d584810ad615a4a3f824904c227d416b8a39146e28645198653076a1e52130c35517be26a2124d05724ed082ea3f8b0a802f005c2d580ed0416127c98a8a070b1228a2105c0ed002e45fc8e18a39136228d451b89cf11f628ea0efc37b1775043e26194dc81db03b42d580170e2645fc8b9810f095e4c543329347094e18840b881de821f45fc8b9810f0ace1294221820b0bda05c4046420ba3860dec0b881df0df229fc26441df986e171a087d17f22e6470c2bb81df04164cdc2f68171021d082e0ef917306f605c408786f9221242ec201915c821f04d42e340ed802e16ac8b8849901d9005e00b85ab04160984087820b002e4c0a087c2490416005c2d58481093e15dc26182d318f62f4463b8c7108a218ec2f583a71046207c409903d297a0eec17483cd03623ec40878f5884c312649814249802e0cba105c01718fd02e68d18138812f0ab47cf40178b56005c24f817d017216ac00b84a70aee127c04b820b04c209242c685b08493025c253849f0492163436486e517722bbc59d846522f20c3c15b8375024a1e944264261893e1634602420b894e31f45e986c90c8209845d2834b0e36211c82a820a84c3127c60484a717a610643208481049210bc58740978986129c24f8171012e12b48cf90710c1108163c982e1156102e62d580b9002d025e04b81708173127c33d8205265e129c24f84af0942098407185c70f26428405c4261a82a1b040b8850508c216342c386c916722ee2102c49f282a08141a990e484930d4443984ac812f1c5485286b9012e1a0c2dc86870d560ce41cd42058b1a24da04ed173051218aa00bc5ab013a126400b817d918a28f200bc5ab013a159c24c801702fa04cc26e884d0f3608146128c7516122aec5aa42058686163459d417d98f22c3c63e8c2b08ce0f5a00bc4a509521264099848102fa04cc00b824882fb31e46048c7d0c72195497f884f102e19f42f78c6a813b09842bb817d0b56114c0ef86bf08ca487c04e88950f2505f622984c3099e0c5c2c7817d050a1164283820506870e7c5ab87f7161505f622982d308b216ac26183170b1e127414c84c3099e141c1a1817d03de08161028b36862f0c5c2bb46bf8d8244e409c431788a616ac2408bd318f231f4364899922f231cc42782d3102e302418b8c6a88a716ac35f85670932114ca0a4261946e098451e46bf838216ac076c0ed2852157c09c808f119e05bc07a833481db03b423243358d7e0cd2360c0dd23051afe0db873e8d73243c1d040018002313221ac0010869095600082548d670004a6d46ab800227aa28bc0010a2d090e00082428d1f00045c5468d8002463a345c001293d1a260008a2a8cb300049784633800223ca315c0010db109060008240848b000412242c980020b22314c001103501be000806e822b000408a41cb8002072a310c0010ef518660008c3e8c1b000437345ff8002518a2f4c0012841176e000873888d3000423445bf80024ad22ddc001278111ce000847285b3000416c45b980024d22290c0010a4116de00092508b330004977459580024bb22bdc00125e915e600092c48a5f000497144e38002138a291c001109503e600080f88a27000431944f980021b1200bd211002e45cc09c4017964e088418e8016895b000425684af09f21ce2217d1ab109e1f7c217809b00a113e627c84a1863a0c7c43e449d8002128424e873909f20c7418f88ca89f30d4411083a1261e046c39b4197832e288a14cc29918e9137697f92228493092414c8342849318e4124448b83d6240a233c84d0f362aec5ad445388a6118e2c58c4488a704cc3f3858b168911463298659192910561b386f487af4bfc97d86d315ed0f3e38c810524110e7e36487e686d31b9437789d6868731d45ab8ba113aa0da2197d34d18fd0a161428bcc84430d443aa420596ae236c5a2820504410bee1ba934485f341645d141798a564f4c0bc42e9834a42aa0b1c11b02c50a6658e8c7882fb1b2497f8847207a21345978ba502fa))) (q (q (ReplayFast.packedGroup 6 0x159c7f24037801e3f7c200848b006e113c9ee4037801e3f7c245858f0b3a3f8c243944d1dd63f846ca85952696502471a867508b22fc401b8427075500de1fd850f01de04ec0198043091e52445de87e50ede04b418881b71fb20e2c7ee400f87621284007882d0b3a3f92007c4a11dd604ec2458fe10856163c6ca84ad001e165471a8bf11fca16741578fe2801f122c7f084a11dd604ec256842b07ea00dc021858f0192123ca4887e50fc607f43b287cb13460ef41db82c703b6003c7d980a303ce38d4014926e895b1164a04845f1d3912862178487836a3a72215c4270856121a245c59f1fc9121ea908e34885f03d486840b5836a06ac74e8f632696502405a84d4837706ec0cf8f328377068c0cc8e9d1ec603ec8ce808f03761ae40b6432982de05c408091d8855f143c5d8429185223a8422d8ea28523117c4b2426f829a0a42128c6570bd61f64a944243838a070c03f41f5895e0aba0d3c04b0b8d065655183711681064e21b8578831304c43f0416b839a154c08d850a82873a541808e6c80db15fc622406b82860e34035819302d60dec1c281a7032a24540368189263901b68b886f90cd619940364195a64a185c0ca416b80d60e141bd871302d6050c0358193034e0e148b886f906f60e3448a871302e2038c0e58167153614ac46f90c30961064e37c8097070a0dec1c68713276a09dc2ab8171039613720b5d311264a13b40b880e30c2e090a036c42f0ff901ae036836306fa069c0358143052a45c415d8ab7180e08a4906816b0f11050e03681a700d60aec1be8143156e312482c881d0f6a43c43e191c318e105ae823905921e9050e98e838d06fa0e1404b814302d60dec0d38671032606540c4c9150e2605c407181f502ce21ac0c441958e264c440fa81711562038a0c9c7130ab64c440fa84ed02e214ac071416ba76a426c18491c304ee09bc4b08c630651050e0b591ff06f60e340b8814282d70df4834838d0272157c90f809704ee0e144d489a480db069c036834b055a28dc1b1838d06f60df41c28389012e069c035806d06920d2c156816b22e20944005819315fa15fc5814193816228e40b88a31091628a20b5c349069626c4114829520d228dc0c98215147218e450380090212195c11480af241a3a9c7468e950f121d0c1888301208e20a4736881d29821a0490f816b0bee121c2d98e5a83272c2c57786c9241a23e43c4406d870a0df41bd838d032645c48348f971d5a06540364193870a0df41c68f9709420f247ba81931e7a036c49580b689433e5ca398f750abe24ea036c1711ee901ae0d38389070a0df403582ad052a2d545418b570cae14f456c821500da17842f594b316a512162cc90f6885f12e4090406b80d60e141848b5886530ca44c5406b96aa069c04b838506fa0e34035825116b24ed484d870f15062d5c5a88b3716862cec11485af0c6e546a128d17104a101ae0358b5d04eb413448a406b96aa069c1be838d06c601ac31b8b5080d72d5414a806b04ea2d648b8800b16c62d1c29b8fad037a038a13acb55167e2a1433080af090a09d2035cb5716aa2a0c2f782950cae19fc411881f10121e1c14a806b045248345a291711675069e1bd81a7165d0c26a2d872484a3002c13b41a7855a069c1c4838506fa0dec1c68295238641941288b9c84ef005c2d3425184a207ac54b8a950d9217ac328909884a33e2c0cc81a31ebe0e7c74a4215842a10ba0d3c2ad06f6069c37b8b9d07120e141c682510bfa09dc26d8309175109de4c6839f178d09460d3872f0df21a9c1c2837b071a1c4c90f855f24a609420d3c37b23862e743988617211a0d8c1c6837d070a025c0d390c3243e0a54250826f264a12b489c8135099214c426e827709a2245226ec385213615540718acd17c909de54b8bab18ea2e14057827689a31bcc2688583151a425c5c144d1971e2e444208b7a8993005c09084a8895b055400b84b909531ff448a44a1973a2a645c3899d24490c262f585e31755090e1c2838d048509464f6824395362f940fac2510485069e1bd81f506fa0dec1c685c506122a5c54985e5218617f40d38bc6891714dc7a343098b8a41941be838d0916069e8469068812f0df41bd838d009601240268aab012e2e74446848b11ad025e1c4838506fa0dec1c6836309522aac04b88e30092012c033806911d2180c47085e5178d025e5558295034e0d241a589b104520c244cb88cd012e31d4376898486130ab403490b704520134184898f12fa07ac2f287d71f120654a994309803e007402488c102da2aa20d3c309034e229c451810912e2224a184c997133604244b88940834f08a415d86f303d6196c250878b0f1243c4823830921ea01340248ae9034e39fa254c04b071a0e14024893a84930d6c84d824885b70fbc21582db02a512961a9946a89430e6c1d0836322551276025915288cf166409b446386fa0a12230c0170b4911461b5837713dd000633180008853470c22840018c26190c3888361263a0ab4a3c84290002006a229c2290de207ac36340e3a09a47dc07189e288a329544e98109143d10be95788a4885b055c0a88ad287af0f5c26d8ac70bde2b2220cca1b05f50f5e5608abd157d08c611a8230878f0f1c72881af1d950f1e0d181991c9d0d0ea698ba486732d84a1d9180866b005c1a183390bda) (ReplayFast.packedGroup 6 0x1502028d4ab239a3084368836302de022402895311849041629884a7095a04140e5852d14c6297c5328b31097229620e5c105262a28f2082c72b020a072c24f817c839728e40e581050aae155402586e5093a1b3429882a10bc21c0441f8839106e205439e903d235227d400786e50ff21e044d8864f0cc642c452e82690b96274a0e5c4ad147504162568a390dca127436684a70e2a153c2988a37020a1c14380830b0bd628d437d81cb044226ec36b89ce820b28ec51b88390e7a041225cc0b302f912c6a2284ef074112b612484a794722b9c24e44a181c628f224ec54f0a62288c24e8a27262a28840718a2523862cc450f449d8a9e288c2508a250d92127437285570aaa14c402684ad1442191c8938a030cba1e3c42d885910121cf438085e10d26129c8bc89f2895b173450e44a1893a153c51185570aaa14c41b0804d263a166c2ce8a1d074217343cf8a20893b153c1ba89cc81670f7c059448b8c4e187c06e8522890f0de49088485853a00f42ca812c86b70d6c11c8379053a4144307803c820301ac348401d803a04021e3c01d078d090e00e824288c300742304277803a09da118c01d04610cd600e833481db00740764017803a005a15ac01d056911f600e891e88e30074438445d803a13aa227c01d1091113600e8a2c875f00741d743bf803a0efa200c01d0c650f0600e88ca866700749f842c3803a1392159c01d07810a8e00e8886845b007411642a1803a1a5214fc01d110908ae00e822a84c7007443f4219803a21f20efc01d10ed069e00e93b0812f0074131407f803a21d2034c01d10e5019e00e90ca80cb00744374063803a21b2027c01d0545013600e8864809700741594049803a218a017c01d1079008600e802e803f01fc00ec04d1192013c024942d0096018c00f801d05860ce4055802102de171c9e6838d070e097a010c04f00960084293894b0b1625ba026c04f00960084293894b0b12248a010c04d004221e40328063009e007c00e80490096019c034816f0b8e071c2d0859d0672025c0ef89010432059c2a793370f4e2524627806b07160e1c45f8bdd05e2113a04bc04f003a013403180650096012400f816f0b8e071c19c844d12dd01360328063034e071c2d0859d009a01240278477089a025a026c01d10f2007c0b78049009e069c0328063038e168423b859d01560084026806700d21c4c555894903be257410c86f90a9e2da499b87a7189e01ac150838b070e045416f879d112d0866010800b12a61624493409781ae24ca010c219034e0e34161829f0b421a4c2f0847d0a62013c024912f06c6025c0108237126624b444786e514e24a0452e429f8432069c0318879070e0b0c010804f003a01240258527053e129c2cf80ab29d20d2c200805111f90a7e02782c3009244bc04b804f0096149c024823708ba24ca10cc29f04320b0c0278049225e117214fc2190586025c027804912b244bc2c4893284330b0c0d3804f0092012c03482190a4e4fcc4f24115822a0bc20b6c6fd0bb5025e40086651556019c03480970c065472010c02102da08cc1a983dd135601444bf858d126105b614f8879003e0074010890d114e0ab40b6816706660e045558665133623fc47685e12a650cce026804900960cca010c613003a0084033924f263a0d8415693a70d3e4dec00d444f91ca231a215c6e52a850a7e117829f0cd24552200c04f00961442051c13f01450f56a3f801a8587019403180490096071c09c42198a9e12720d3d1490092069a0aac379071a4d2c4d689af08f5040608082c302d9036e7cd81991eed02ce37d866d21524924a648219082602cc2ab83d5119601fc897847501b61a5a059d249082642a410c86fb0cda5324200854502aa01fc215847701661802215c4010a8a055492486fb0cda532420990a9043201fc25192468803492426194470a32130c356866d02be100423a92290c3a10aa200c4c30d5a492420091c70d0a10ae8bd856f13e11006a5c924887ab49248548219248d0f1e0e6887709f10ef61be822f053a19cc12d43b78a4e2f8426186a5236506267c881991ed101ee03b807b00fa06220b9c17305a50eb606c80ac8757171c90f83c6866715441994179a0b614a208bc1171e9e487c0bc42afa3c649cc37c859883b7470c8b8850a8377121428f91fe82f3068c0bc40b582a2487c09882c105e1028e10183010ebd003e0dd8f8f001e3ccc05181bb1f1e003c7998d95036a06dc74e8fdd0b2a02d471a8eeb03b6062c15741db83763e3c0078f33036a3a7405a8eeb01de06dc7ee838b1fb24d2c1438fc3060206b41c381db25bd0dfe0e793ea855f0e1c7ed41db859a3f6a007c15101f63d8c00781af128a3a72096c259135a1d32007cfe5001e3f8c2ce812c801f003c799804b0a62005c0a8913903b6003c799804b0a62005c2cf82af243e3d8c71a8bf11dd625e41c3838b1fb63f6422a87670eb24e0a157cf631b2a16540d78e9c83b7003c7998d9503b6165474e8a0b035e3d8a0edc00f1e66012c298801703b60f5407dc0fb23c5076e007921f1e65003e007812d83763e3a064c5310b55003e00780a383563d8a01bc027075a2812007c4871fca003c9a5808f09aa3bac6ca85951c6a04942ce81710a4e0dfc0e0818b036e3f6c1988fdc801f36542ca9409001e3f7c2388037052e)) (q (ReplayFast.packedGroup 6 0x3cf407a92eb200a050426780c2877b011c79e824101ea4bac8028141289a13d47fe84cf085e159c4ef8ead2a42030c71f439f8b3e45ba061c0c30b22117c5f1438383563dd218cc4270ae109060238f3d033f067c7cb414b880a075452440d38296034c5d88c571779018606582411c7d011e0238f9729e606647ba919f073d011e90f80471d5a06bc2194047808e3bec6d9859516be10ca023c0fb1eea36cc0238e3f0b2a06bc756404780c249cc28390050706400c1fd85911df603ec7ba80f1220253c426781470066033c24193db084e4f74800804708b60c640d887e51ff2124c1c586791fd60ef410889b71f761d3c80544838eae0c6603090050706400c1fd92730a0e164477d81470fea152c07d8f750eca5314078910129e200cc0a881b1035e3fe4756838b01b23fac89a9507061e0c6403343c388120f0a18ccfeb200a084c10d821f1f9e003c8059507008a03341ff831887df11b48004383870605448b7406180c203ce2ce900880c305448b791ff0a3a4004801845b07de03ec023851f0a0e36cc87b921f005603f477d803309060e3400780d5090a3ff40a987dd07163fac079814500c11216271949289073dd40d88ff888c7036460740f39fd6080c10682091f9e3f6c0798fba886703ec7ba42119fd608241088fba84ff402400b8a308483034c062900920064df475642119fd636cc101820d04223f3c7ed900b048200ac13f43bd9df600d40ec8feb226a0bb410493a910d247821dcc4890b690ece16082ee84ff2c149dd82410582046417841cf87e20fdc80083a91ff903ce07981cf072a3faa079c21b01e603d4999827f04fa06ca0e7c30b004600ac0e7821b089a079a1c1c59f20110d9618e861105dd0d7e28f85b686ab1be485d4253881e16842ae41d58df615820c2c3a908d610f49f585d503aa4564289416b8446019a083d1f9216a05449fc91e2817f4cdc1bd91710df20d5413290c300d605c408389150986317413a8713030a1c1c0e685b70c320b0403d91c302d60f8c0988027017e171c8fc81a7135a42fa0c2d1c318b2316c5a784d91731041e48a8c5d06aa1be4389834523ca430c8b8837b070e0e0c8e183b3020e16dc0b582c102621192083c35504ca061408387cf0755061651888dd23860d141aa826506be06149c58792830b02bc51883ab1cde06141b282531bf10ece6068c0b167a13645c04365815e509c738435f84ca241c3ff80af271639da0bcc4c309ee487c07c817886b746741d043558df2417c55643098e26118a027c04f045e19345a4825b0152079400f430590121f440e695530d86170217dc10504ed0b960be825194720b9417d917f238626c431d830514ae09444ec4305933228d217dc0e314720bec2c0931d0ad20064a5a8a3285f705f450882e50c7645fc8e189b1141a09444e542e589060bec50a917f1362272c8e18a0d05ca23ec50842fb85ca120c50886c922f2120c423903d05f6272a172c48314260b94395805101490b9624180e314290b565148a3914621ba433288ff0bc214dc4de42a986f2484438a835309090a962cf8016854349ec9ae85aa84d302cc9944051886601441348249178509a62c282d6831b06349ae8016840b161462d41d78e3e26c20e5cb5b234e15b448b418da62649ea099c1711d9d045e114834705720632070c99f1615032606e86888033038400c805106ba0322070cc27012b286400c809506be2bda04ac01900a22e340b88167012a2f6c7b4409587060e447bb80e10c1e081200cc051012a30a45c689350032402204ad31d0033014400c8095249e1a9c82f8aa500a22e3457182b91842309c5a1830f06ca1a6408b40958ae6014404a8019185204cc61340c981922d0a099c133184a4c5419a859f037d04ce3648051171a4bfc4239055143245fc1728aa4822f470c6114095984e308404a8c2b061230942f78a1900a22e340b38051171a45fc8e18aa5168654cc6114095943215ac0288b8d012a184c57b834702e20dbc0b3858d1ed6045c5f5838d05a9025661386e5143201445c68c250ca62b8c1a382b90f99014650c809528fe072c6158c29026601420e5d1dd012b072c04a82d71851025657b834d039630ac1a98c2706f62bdc04a8aa516860c3c1b88fe72a1208fc75480af279a2faa028cc29012a2a9402882a9177d072e04a8aa506ee197c57b8c270dca1e3c42c873d03ae30a41dc81ca83af092448b4095812a45fc615409596860254612826906f242f48c990a5003a022404781d684d30dd41a2835506a230a44ca8af6812b0d4c04a82c5232502563348379217a0a9404a816e839701445df40c9971a032400cc019185503266148af706920d9c0648aa524861eec4298bae81930aec61386eb061e0c9c3d1830503d20eca028c64d1686014448a80c91852072c57b8a190ae60d341348585185509a61a9837b077a3fdc1b88aa48397477448b8c2a81930d4c119864d05ae308461380c9239a184c1b1924b184903266138c2105ae0d4c119864d15ee0adc187835b06ea2a949258699184a00046114051913a0144615852d06f64f3460a858917d5014661482330e2a2d0c0288af70daa28641a68375286a30942f4885e80a301449088aa480a352ac1ab85e703ca30a461086d1168647341b1865f00a203d4110830b07160c7c61382630192) (ReplayFast.packedGroup 6 0xa5403086e100ca1c4c9e693370e660abc83480470f3a02940cf87c9046e0fa40bb81b2814b09fc070901880cb070c026807b02460a741c98395071a05cc13f82cf161501860e181232136105c0b9817104fe090420d938b27be008c8f183d280a7093410d82430092167c0e1804d00f6048c14e839301ca0e34029933700c2478c01480230ff602dc1258957040e13042c680a480c3086c121829d00921674026852707b2079c83492d500c9014e14e92af043601240e1804d00f6048c1c980e5072a0e34939805326964e2c93880b7279a00943fd8207136207f403040538092014c96a927300cb0e340d94053809a4a62024c07b009a0e4c1c6871500a605ac11186af0092086c4c3404987260e342cf823d04460b14032804901ca0a7411f847b0c4e0cfc183803e80cb05ac1c9838d00f6014c2ce8223058a478c2948064860f02241944223871a49020b5c38d0a1101968f988c280a71ab436186b500ca05aa016c59d00f6070c1c980e5071a088c41a802d0d861ad4884805302d7133419e402d844603940e1883502d6013414e8393071a0c1c029823d20a649040f981e70d6e0b142ef803f005a0224010405384460a740728307071a1ccc0e1883502d616742cf804d00f6048c1ca81731fda3bf480a900d201e40440a684d700a50c1e15685fc835306a47a1430382122772167cfed202a1bfc80c407b871a013403d882b03860474072829d004602dc02a81b280f70a741c6807b059e4f3499b906924e605c40d9425184a227d2167c07b07264ed4026829d071a0a5415682ce8593011c3ce830314f654841644303833e4ee44e193010e450b3e0b882cf1362067c2ec82eb048214f44f143018d5e13ea03dc2a7053a0e4c1c680e5047e090c2ac81c323b21abc35b86c3058a42e428091f30b3e250c03d847711850bce13f8b0a85cf0cf416291e2859f00ec164c36d04210a1e0b88bee84ff2474167424193822c2c4e29301137d08467bb81811df9081e01d836d023f39040c58efc80c326c422880471fda3f447bb8e411dfa080c1668060809b01340e18393072a081c120838d0dbe0e541c9804d053a070c0728211016a05cc1e980b70046047c178896904fe1b0c35b869b0f4d09fe0b980b503820f4c05b8023023e106a108c21129b109061c68395072602d4100c29d0401084608f824b0765081e953875502e1067e4d888f506e2271a026c395072601340cf8119053a0e3490f8c430dbe073c0b98201a79a41a40d941cf9e8606ac7bb41a182ce2e820cfc1cd05e21b0c281859d0a0101361c993b5053a070c0728395071a0a541d8816b009a0a9c15691cd0ab2073c17882ed05e61adc160824b23c61cd40b88201127e011c0d08b4b0dfe067a0e7c0e5038605ac1ca804d0ab20e348e682ad07620e4c9da829d052a13d410a921f039e08064d881fd16aa274432b949d13ad07f658b837113ed073e90f8393053a0e5410a838d008e073c0cf93cd20d227920e7c3951631067e0cf8425149506a61808fd0833f2db41a58b3280a70e940294185872600ea0bfc131026a132c07e862882a703e422e857a806f0ea401b40c3818637cc2ca40c39f02030c189411388de18ac24584688223056c18340ef8b42293a061c0ef018629e2079c167173d030e1c3921f0356030a078c6b10d7614a2077ca79243e06a206ec6b5098616ea061c0c31c25032620988d08187060c79d40a382fe5312030c0f102fe4b7a01dc03b008e01847cb4047886636cc2ca803b1c7e03347ed80471e7a0e341de403b8866028c2c780f3200a36cc2c8900300760fac1f883ef059100ee07990050146164480180dd2012164c7cb804713be163c79e80c31df604ec01980431b6600ec26794f1081210ec1e180c905924f741d1874708b24104800403b81e640140518591200640242c98f97008e277c0c2845908da400401d83d102a60e8c4ba8ffc807703cc02389df200a3cf40618efb01de04ec01980430faa1f4c3b187f10222044c2a4803b1fd60c543a34185808e3cf4a048382819310240fe821102ba007a051c0f3008e277c051403b830a00ea051c0a30192011c0c2803b1275061602381851e79028e064819f01e640140238f3d01863bec077813b0066010c7f580a31f9e073c1739405179e137c7fc9009002e53a40d580d9050e468c7ba41cf9fd603cc80280471e7a030c77d813b04223ff4a7885470fe21fcc3b68763127a0c34974419f81e6401406183fb07ee0ffc0e790031ffa402ca288947087629ea0c2c38b0779032607980c90402011c2938a28819303cc80280c30402032480494f1099e011c79e93dd084e10ec22490031c7e0fec0c281ab1eea067c3ab87e52802123c75684592811067e0799005008e3cf40618efb027600cc3b787f5287224f40cf854a830b03cc13f40c981e640140238f3d01863bec077813b1b66440408883fb07ee0ffc1f881cf0ec2400c7fe900b200210f43b6846b127a06147e7830306023fe47f580c9056a24ea100c0f3008e277a0cfc3111fd60e540078201041e081c7e7900b06fe3eea079c24101e6011c79e819f08c610ce02394e88077030c6d9859500750ef60db8ff881870904061900302ae0e7c80440c3808e3cf41c19009048203d4975804713be09040ab83bd038e0364756944d09ea3ff44448e3f008e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cdc7538ff1006205040f6400d8466000c35b834103a603740064069833e2f4a006c03b0466000c35b83412326074c1d0934b2a222d244d789ad001a039c034847f0b9e034453d807b1375003611980030d6e0d040e983a104b20bdc8c9934b001e003401d8083067607f44d6815501c2486c46140e184b20bdc11995111692047c10a82071516062c53a4069846654445a484b500fa01a2041c259043e01a6a348c30801b38e47e480e101063a9a001c00d0006074c119825900d2037641583a080d312fc970834100d2079c357807903fd0036006800303a608cca8889ad04b252ac2ed92110c2a17f41d0944d09ce40ea006c2332a2226b412c800d03f20bdc025d211255d0036119951104220804a5582590bb61c540e685bf057a000c0e98b49023e0454908804b001a0f5c0b78575011e2df2025d4ab04b207940e981fd0e2a0e840ab944d01ba139c02542118466000c0e982c70e2a0e8441583410d5e1a3a0f8c2111fe9000e12c89ad046654440e9875505ee07e42fe80031fea07c4070c03b1c72062c779400384b208cc0e9875505ee2d2400181d30eaa047c1198b492a2207f412c82f7135a07e410380e1042b31d45aa88e516564d5459088f114ed03860e9875504b226b4119951105ee07e408f8215133a0384111c34d007508560e9875504b226b4119951105ee07e42fe803b1c9a062c787421180760b347874207937607c400182071225000e1bc8002840f1c9c4d8820713ae298c4788a54840f0c3c4ec89db28ae27420f8c8c114a631d20e9c23304b2074c19d8341233e0e2c8c981f1040e542405c41f183fa09644d689af023e08cc5a495111152074c19d8341101e084437e86a723260e2c8cf8715175a04e48c8844b08ea145c13b857503e108460e99193255e0e2c0fc82110df608540b092470bba4d6c38e854d066a0a4a10ac27711b108463a782970bb9081e38a81cd0b7e434409c420181c22e9a0fec9ad06f645148ec41f1972e28c207bd071232a03dc19e41e9a4160d3a0ebc75503970b344dd417581ea05d431e405b80b613f485a91f90666072c53d405b80b60e1c533897a8397299c53c405b89fa153c5f78bf7214a168426781cb084e1fbc9eb805a8397548453d41a986c200ea0cfc58b1789046606a80cd1c8d02a608c80a905c104660cf8119065d067e62588d906c201449da909b172a00646238bc506de10c46204119989602a41708c41168a1b443f340a99186204446c402f839a131432681cd239200bc11a8231023211f2017c64d2392096c12f81e5014e02a4017822a81670f7c0598526830b04142d340bd817a199c291416b978a162c50040d38b2e034a067c0cf05b5052e1b8845281bb1ab406e41438a36052a091c15f0859047e38a8bb481cb18bc24540d18b360a92052c399005a0e6a022c04510610106022804080a7008c306404982863a9a023c63108f62172016c04707260e348f98171071a011c01680e5038e05441004047814a0e4c023802d01ca0e340568049053a05cc0b8821080930344072802d015a014c1c9804700920e541c68755053a08fc091811f16e20d3456d41239e8606d4758411f86ee2a241a6880a81a301441c980e5005a02b40238049071a0a740b981cb0422548408f40a58092273a03fc9c713720d244ec407b9e1a0b347f9405da28e298a024c04902ae00b491c404987260e541c6805d009208f40268a4b053a2462026c0fb05cd012614e805d009200b41c980e5072a0e3403d81c7181e054492781cd055a52e4167804d16162bec4d0407b80ba0e541c68fed072600ec03d805d009200b41c98395071a01fc05282cd15c20b342c28ae50e66418c9028b9c80ff0124166807b00ba03941c682bb00fe048c0b581e9255e24647de80290392478c7a180d10ece1dfc979416b859a05147e881a9040607ac07d927323c63ddc0118455016e1da475887af063607bc59290a9015e2bd2091c73320c607c47e840d1859a0a5422a88a121ea0d2c3db82ad13022ca203fc05d07260e541c680a480f701741c98395071a2a3c03d807f030a075c052c215016a06a203fc39300760124166924f039a1b6c585810914d901ee02e8395071a3fb202ec39301ca0e541c6807b053a017401d807f01f6478c01180fd016e0cf47e48f691d4e0c941388a8e80ff0e341ca839300f60a7402e8bfb1e6d017648c9063047a1ccc02e82d280f70a74024807b059a061203dc2fd05fe0e4c1ca838d00ca088411e880b12320dc453e926501f63cba032c36706e22a3a024c04900a700b4072878480930e340248efc809b0bdc17940499d920e54068402d854e070c0168049009a0a741c980e5072a0e34121931d00ca1554939807b00fe08fc029407f853a0e340b9901680f71ccc8f9800b20c62d543ce89a080cb00b4024931d0386013403d812307260e342d18263078201948f9803b0f3a05c45f7825080cb070c01685a304c60a74024931d009a01ec0918393071a0a54032823d05910196121802d0b46100c0e183c100c201341c688c3210649040f3806480c30b0c03f85a280a70394025829f1185012e2d183c11185012601681c3071a012c15882191002168c2aa82c3088a230a016c38d0b3a00b4024805300c22004032406180a60124016859d0b3e070c026807b02460a741c98395071a) (ReplayFast.packedGroup 6 0x4a409d8b2f0276470c8bf8b9d15be2a3c07b830f056e019490c85e10f2e17ac5cf413b8ada03dc099c11f16a104b61a3848c8253038c5bb947f06c22bac1a3803a822f31ac08ac2d7022a2e945b980f70ada51748d3827523862e742fe85e5065a45c4440855b2071045616b811528ba045c071856d01ee470c2fe8171025217bc0b38f8282532d5408fc1090031045ea2e947f01c6470c8bf8117068e06a208bc20115aa29ac57681672a6504565e9856d165a0062081c52b0886061a07bc0f70c9215b4585805106c2426c62e8a39022a040c00c8c7d021a45fc08b817a822b1cac38440f7a09a014407b8ba0820701445d040f794724c7408180f718b9040e191801904160d84a3f8347021a06340d0813281ef163c53440eb93ea0b9451b40e98c4645d204bd237064101ee1ae803a802b005404b80e9055a2f2403d80eb063e058a075c097002a03aa074c015012e03a4075c461095103a615e8015055a1a4c0708097057a00545e483410d261a5c32394790d3e26b48e48663280e02243019295080e0eba070c07d00ea03844574097857a0054156809717920d0407a90d1057a0054156809717920d0495e93c71699038600f82b318d1025e07082ad092e0af400a86930d2e073438a82f1115e058400f80e90526145c04b874110b903a615e8015055a1a4c0708bc90682073438a80e90b52138485285d309f103a600a82ad17920f7407082bd0d2622bc24b82f102c2007c17a83412422153c34b87150b521d042708567232242940b680eb0cc60952070c2ad057a00545e483410d261a5c0e6871501c20bc49f185170e82467c9089191027103860ad9447278e16a2051c31f063a007a00ac0a3002a4d1c46c40a3802a4d1c24f88c2802b005411982bd0682038407384af094612ac1ac80a3227203a42ba83b681d324542b786a881c3028c15e8233068244e400a80e1063a0d943aa944d22de0e7c24f83b681c3028c15e8233068244e400a801f0806149a051c31f0442055c872407b857a0d048cf814f0ea9005620782bd00f60bc40b082f5043a007c073801504321c54151856306be04e203dc40f02b601ec00f821909462b1498a885c80f70af484f8364804300b41c881c5071601ec39380dd01c20e2c1c8802d02ba529411c8021064101ee1c8803b071607140168dbf014603844dd80f71dfa0b447de821d01d201ea070c23d28ee0af44d8823f0a2a1102051c15d005a0e440e2838b01c20c7412183eb058e36fc01d800f0b1e0c2c074804b1c8209642ec80cd05c63bf408192ad0fe6045480a811f02523d0c89c8f772706497c0514129825604a42a3854b021207a208fc9db13ae15f44e841158ab2155420982531159040e0a3813b202a3d0c2aa91fe81d3165401e89b1044e1102070cdbf01c2165401e89b10882085c11340e1825a09644d688a913624abc50b844081bb1f6c07440c7a43e2912053c3e72386230a04bc4c30c51023e0ae8048811700b40074087a38645c42104083805a007203dc23d186101e6145943d0519018e53a8181117d0126190806300ea08748fc8049072200b438889f92136022c0554063872200ec10b91f9043a01d41c8838b115220bc01695212792165484d8233045e018a024c21707220e2c01689f920a601249c5803b00c7110438f404b872226b4a8e82b528f501261c8838b005a087410b83b8804301d41d3401d801a000c06f82330e2a007419f94ab06820dec35786b7058a014434791e3004202ac013804900fa08cc1a086b708e20f14180857717de0702024c00301be00840558027001a08cc00e83410d6e0b148f1847129561c54357868f00a20cfc1bd90bd27164b840f3946b00920c0414b897308f2230a024c577157100860068233003a0d0435b82c523c652ac38a86af0d1e1b0c19f838b25c242f4001864d014e48f420084a50cde079c03c821f27162ae41cf93e70091007600180df04664f24010804b00f2087c10981e5176e20ac00187150b2a548404480fb001a037c11990a5003a0cec1bd8003011205bc08190ef0c9a08cc9e48715014a0de40318499048a19dc7b988c280c7168c140856700930fe4024404b8006037c11993c900421f1411093430095012601d800f035a30040318eb51d4e3afc0248e5b09ae0b3456b40639306031c0da8ec9097625dc3b5404ba4de000a010c15d071608748e68320801b000c06f8233001a0e2c93c91cd13124f22006c00301be08cc00688432792021c1a0944f051e2ae2006c15f0006037c1198715001a0cfca55834106f60a3c60786af0d6e1a345f781050381003605280032a4200340af80df06f60de419b8bb7198a0a3c8778a5b0f8a088406f828f263a33140af8bb70e2a165404482e128d2153c2aa80630dc213e4274851703aa08541488af100f600ea006c21f012d000e0e983a1046654440fe81d300061adc19d8341001a1d5407a808324220964025921f004207940ab934b001e06b404788c311b20f040aa408f858e1bec2fe808f027e037483987ad036a00246ff8ec30be2226206ec1b50091008612c81e3135e26b45aa82e10df617f4010800f009206d4047cf4b09760f5a010c08f2322112c19580208107074c0068755243e09640f2823300061adc1a08b49023e484402583a126963fcc9e3857504860fac0078e391f92)) (q (ReplayFast.packedGroup 6 0x2841a98093006e47741bd8c5d1616414c0fe81bd241e0d340b2818e81432a1c09f8a8f0696264c8f4403786f600da04bc389001d024e568813f08322a1a043c1cd03750216007807d80d601ba03bc2c1057e077c1d483be80df45f401bc801279a00dc601933703e200de99b800b279a01dc99b873500de00dc0b8407781f249c400b403f807e09da037c08d24e606ca027c39d2696110200dc64703ea148c00d40378d6e0dec920402b8056024404990c10e8249c2015c0b72a1643043188740803f007c03b8157038a158a00fc0ad0b3a168400f8111006e115c482802b13f6002c0b5402b803e07040ab802d015a1684349859d00c2007c8e190c310020ba4332813b043e0e1c514930f023a00ac0778589140d00de00f80ad022216742d08037009e1a8c11b8a06806f101401b83e507c21fbc279894f171219b4345404f89e611da013c0851121007e05680ab005a009c2d0859d003e029404782e30146102c14d401f8b3a16840168027003e0444050401f82ae02ac037802d004e16742d0864d001a05d420f804f003e1c7414f85590816104ca4a92db26ba525ca06841d0c5a0f1c03e93330bba1bf4005826080fb45fc461404f82ae02ac01680270c9a16742d0807d010e013c2da935d042613c4a4b9540810f00b4326800d02ea0e2c2ce85a107021c4c00591c30202452c05d80f3010e025c0fc8f64810f19340e691c903ca09649878152804f021ca90843909da009c0564087815633140438bc91485021e0ab8c0f051e03dc2ac801f0156021c10f8258810f0a3c6628a5b181e0a3c07b8559051e331404382e1238645fc18b9270810f029c04382e0814f300c05380d681ef33140ab92a725b600ac6f980c301ee4f840a1869314b6035c23b8c02824745fc9e6927081570a3c05593511f02030c24a40ab82ae2c52050c0a12819009e9e980ab004e2c9c21c8b4c81574f4c9a880ab0872171a055c02726a201367a481ab1f01009e2a785a30b4e039c09180ab004e008c08e81cd12e646ca000c01701a200b40e181c500020d4436f82bd009a175c621852712864a52000c171000203cc3bb8f76800305c40e684c300023ddc45f81b71e3a487c8f185010056008c206844e8003068400083430d9218e438c86e5108e40f40d887b283ff00fc99b41f991ca2c220f8c5891889017e0478020800f017c16689550a86001a0f6c239239d0406332810082c3104c0b0801e83d3056c91e8112813308ec04c400180020be203fc00100fd079e00082ea81db000407641e380021f1a060c0010181075600089fe83a700044b141ad800229820d4c0010f39069600089c2833f00043cc419180021e420c6c00120b1062e0008c12830f00045d94181800228ea0bdc00113b105b60008a2482c7000452b415b800215ca0aac00118f5053e0008ba2828f000464c414180022db209fc001159d04f60008ca0825f000463b412180022c32089c0010ae9036e06d81a503623d62087c0010aea15dc2a7801680cb055c44492392a2100fe0908355238645c4089810f0ba242fc01683870716019405a921f005600a401184fd07c6159c03e93df03ce00fa090c0010226470c8b893150df21c4c016837b03860e1c1c5812101ee04f494185fd05e22f5c01d879d025e23040f8413d8002070c370817e825f00040b8879d069a0be445f4113870e16742a785a10df21c4c1bd810501ee0a1a081cf81035e3b02064c15f019100561a8801481f345cc93885ac81ef0a8496d81cd01f102a639580a8811311dc28e81388027022419880028003004c00040dfa5060bc204ec113013902560818a9a80eb0e040524063870e00ea012c6910ee20a9200dc49f222e25348974013a34e04f498e813f28fe025412481710c96422c1b08013004a242c016801b04b2087c01d82df012d00960098171004a00b4097402580260d8492780f702e2192ca3f871100ea02ac3458025284a1cb43fd853300fa0e849f9950700c6025e5848347173d01d603a807301be025c1d0413f8c9604f4927947b06c20ab4a9789ad0d261cb410f802516ea307209ec0d1263901862d485a30d2e18940af80608153162c054411f823e2e7a09dc22505d21a82099c9c9060627f2096c41101ce007a094c5ef16a1045e8bf8a8e822b153c00540e3864e1e8c04d40958ad20632028c16112bd00060008095169d0006028800101ee07bc5cc80958b0a0002032d1e306b5004e00080510845000625080010cf20194071931d002e03442b482d706c251fc0c68171027a104c258400180ca038c98e8017012a03441b08c79055a1a4c24b80010025019616b80e302e2019498e802d01a204545e49050822b0b5c04a931d06860344032802d012a0d841ea8259043e045a032c065263a00b408a8095084e0b5c388952101be4f7c1b0864b249e1a2c0128971284a245439680d106861a4c08bc8bf18f104562c780e2812b0254071d04d00ca0c6498e4095822a0194071863f0b5e0b5c07b9313165e02548e1917f0e1e2d941da817b231608a4402880d0e8a1fb40c8877922e22d1208ad04d01c6019416b80f7012a04248e1917f151e200c5ce40e3a8fe4c740718b51022a045c8bf91c305ae03dc8268b8f15f230bc0968aa6822f019421394fe822b03dc08a93130265045616b8b9a80cb0b5c08a811728fe) (ReplayFast.packedGroup 6 0xba02bc353090d00e6070812c806b001c052401f93c6078c03f81ef0349001e01c803500d60e1400383c9050607dc8348023012220ec09b8715068209342398910800f00b41c2803b00f6021401c829d00d60e24003921f0702075c76f4007834601ec0168e8d0292002401c8035043602141c2803b053a0aac12589251bfe4abc74a820300ae3ae448d8ebf243e396c16688e7000e4ab429f801e80af01ec01a829d255e3a54101824b1bfe00b449282ad1d1a052404283850076015c72d82cd0012239c1f983ed1d861d3c75a4057a43e00e6016829d055602e201ac08500f60e1401d8389005a0a9c1568093064600e402b800900fa02040a480c5006a027c0e58ee4813f487c0cd8f2a806b00ec01a82cb04120d3c3df87ab0efa1d2c18d80a703c249fc1f585f30392181c94b8fd6810300ec74882cb069e1efc3be80a724fe072494b8e9480fb00ec7c382cb069e1efc3be80a724fe072494b8f8a80af024c1c4803906460aac14e808500f60e1401d806b005a0f2405b807d00ae020404f80a11f0e032c716409f813e3e1c0cc8f5a813f0b2c1a787bf0f821df43ac927f013e38c2053c2cb04120772050c2cb1375024e14e806b070102161c2802d010a2ac44d4807d243e171a042c3c9070a00b40428bad141600b409c4085805a0f2490f813880fb0a0c9c5407b871200b47c8818903460f247534079809a05440e380d902b6040a026c15b0099018e46c80b310b9018645a8f7680bb01741c3921f1172073a02ec03b009316541a28049085e2ac2024c05d0b2a012421781ab1c45012606c83ad001a10bc2c7802d00ba010c2ca80310306030c2cf80491ed23df45f8800f1efe053410683fb0a1e2f043b584cf04ca010496d405fa8ea02da024c157005a0d1402482e304b1017690f8595085e38540c18f1c809703648f18041804602da01ec20518f1007e3d4831a801b00b42d0859d038a003401e854f003e00bc020804b050e0e1c0b88a5b14f20324123807924e64e2c0d94041807a156412185a1005a1a4c10f8041070e1a7a020c00d007a16742d080610a9e00bc01686930ab2090c2fd806f0081012e006803d0a9e007c2ac824300960b84031806e809725ac0d4403d80ba007c2ce85a10b1e00b401e815f0ac24d6c209840b14b6003c8188ff31e1a40ac600820d009501762ce8105001a05c4028c0c30205013e0dc8e7c80970514741400d805a003201ec03d0b3a00b40e2838b072201bc02f80210146155400f800d050d00f6608827300a2073401e839102be48e4025838b00ba013c03d873322e247ec938844080f71d2403d404f845a485c8fd804e80f7057c91c800f0d2636fc8089019115a06ec06a83fd041e2d547a180432472003c0938bb70ea2390202ec00f039a1a4c99b805d1b7e404480c88ad037603541fe820f16aa226c44f8f43024e463202ec1cd02e61c5490b9085057a145c9a5942d046e2a041ba819480a35424607403d82be25141c583910079012e112816101b2104c0af81a70aca0144161838b00961a841c8832103a21ccc37d84c300ba0b6412c405d9b7e03a40b9404b844a057c20982c3034e012a006c3530019016e07685a680b30dec037405784fa421c9708380808316740af801f0ac2016c8338741118500fe037854f007d00be514800b8016162c51e401b814a00841ce400b805e006c4f1857f146201bc1be89b102f6275c29e89bb06ba002c01d402f9472278c00d82bb06ce04ac0c0802f136218e436480e3152226ec1a2800b00f628c2017c37d00de15fc518401b8302141c4f1801b136201041b3812b005e28da020c01b13620c245aa402f86fa01bc4f182d5005e3d0a00dc57f146e199451882650e26141c2c491c30036281a017c345069202c44dd400b80fa002c02b89bb068a00bc5738018805f159c08a802e8017002c33c80ea8017002c0c086c925fe01044ed89ef05761bac423905500b2015c1a2805d13620d0c40e405d8d924bfc426880903aa26ec0e6829d14a201743f5870d0d964c9c0ac85c1060a0ec425e830b0a62076435e86b70a020b741d085b527a622242cf8b888083211c81e86530dca1f6c3c7400b939e015c4dd8345008201bc9d68a311452002c058812b0a6e3cfc1b38371022d010602c805713760d140208a3100f645c4514407b8a0e04ac00580b122c501061be89b100ae26ec1a291c3010a04540b8827703f600fc9398a290256182c25d8f1d1e5e14e429d938b0082385202cc05913c605b4084817a80b3016417281330031016602c807b1452075433c83cf109a202404989cd032e097421484c081270424094905c80f701640ea8679079e211c81e917100f6130202cc9dd13c22f544f3405780ae0d244f140578126058c4f180a106c603040cf837d02f626c402c82290f6a063402b40a18126058c39981e681270604367863901264754a614093858e0c3c03f407b86de0eea01bca39006e05541a98093006e0a541a98003003a4e2c1d094ab233e04e201bc03700f62e84050814102162dba050c1670452195c02b84b70f7604f442988508127088c585407b806e024c5d0834b0a7a01ec5854093806e195c0c3814102ce08a402b87b521e20aec1b580a104d602bc86980930315028611480570f6e1e341b5827903d6470c0a34093a2e2311a01bc13f052a))) (q (q (ReplayFast.packedGroup 6 0x487c01a873b0226056c01f83cb146210ec3fe403f8d6a00940018009039a0054009921f03d230d201ac013006a00940018015000a487c2ca87930d6a1adc00481cd146200bc314838105121aa4089819302b500d600a80da804b000c00481cd002600140dd401f92a2005600991f9216a0544083887b002a17b4028813101fa0d043138046802b004c0a88079000a00240e680150d6a130c32c40158026001403c8151020e47e485a887b002a002200ec38b070e02d200ac015039a487c46c885d010e11dc8f7850102621484089802300ed00560e6817e800b1c5435d8009003e001400a8078800b01c4389885d003e11b400f84810e261aec35888d311b2149400e806d000a09ec0e98094803f1c4c31686230e2a004c45d88dd1a5a236442e850708b2253c23a851d1a62041c68c80d3084e00760898df280270134001800908ca47e400986b10d761c4c00a88bb11ba34040da88d9199224a406c87e0802b07348b78cc50236140400a84fe802711940018009009a0144009916f198a046c0ae82f121720c0400ac43b0225004e23290b5005a47e4009801500fe470c031401388ca0144009838b216a47e40018009003a007c199888901be00ba00fc465005a000c0558093003d00762328051005a0092009c4650366029406c9012800f189c31881ed0472039423a40038e2a015402880070006165401f8233006a004c00e85c68027004c01f8051006a542402a8379233e02e202ac03f00a2004c82982a9072e468c269403781f6201c8f14015917e06ac591401386ae08cc8428007003252ac1198357210a001c00a801302dd00561198357210a0e2c00a9211012e00dca55919f0616073438a80f50b7e220c37181d90b7a28cc5d68595027101461ae8353001100f61c080a506ba002200fc00901660d7403990b523f2007c01e8be705da0bc435e80bd00ea091201ec01f001202cc1ae8073239247e40f990b5014e26b431782350d6600f4073887b0146113417881770d6e02041c081730b9209b40d6834b151d00f6004835d016600964d680a0803f0024059835d02ae01948b780ae803b4aec8ce401986a6007401a400982e2020c01d801900120094045801f048e095c127803d00a2044c02b85950a5e171c02a8a4100b619ac83c885c80af00944ad403d804a022c01e895b0b2900f6012808b0012015c00f80c70b8d00660048025011602cc00c805700b2091c01e93d30e7500f602b803d087e027c42e40578886044a00cc009010a026c03e885c801300940288009002e0344035801928a6015a00cc06b00a2009400b84c701a2007c00c8a4080d700241c7807a80330024028802528a6005a004c02512b6009402880350116093c068859512120eac0c4800f041a051419a8051003e03440128017098e291c00480330b8e163c04580190a3a043c0448237084e1124035949102ce0fd47bc408b803e00943c9802500aa1192034c8bd00ad01660128a9b003d0096041803b004a0e1c022c0451cfa06c47584045835e06e47bb4025808a014401680690c36188c389802500b2044c036885c80d30114041803b01b201cc1c380b701750116041803b070e01145048594808b020c01d838701b2007c02281c7075a054445c841a808b020c01d808b005a0e1c02880d9051e007c047858f0b3e070c091804500aa4d7402e84f50ace03c46608068808b046420d8b9316222fcc16f81b1029a0fec76b8e23006601147af80ad108a3dec7bc845b0a1a033a028c051003d01ee041803a80eb01ec03a4083803e020c4f4812081070d341a3814e80d72b740868b7a803f278c4dd82b9003e020c36a8349147201ac51e408383ce007e00f8083005d01ae1b7842a803f06044dd89e3005e14f44d8801f1462161405f401f80d600bc0ff801e80d701ac060401f93c626ec15c801f01ba079c36a86390d3a46e442394d306d2544a060ca311376278c01781810b0a14f44d880bfa2ee28f2015c0070005002e015800a800319e40004015802a002a032c065001502f660e800a804b009400540bb817a002a05bc285001502ce156800a807b00f400540af9792002a056c679116502ae34b800a814f290c00540a1a8f2002a04fc7e90015026e0df800a812717fc0054085a8f6002a041d31500150206861800a80ff19e4302407d8cce002a03dc665001501ce323800a80db126c005405b8cf217f202cc6910015015e349800a808304d409b8073008100f6389803c807f0d4c041403d8c8a10d200cc54f00b5002e005801918b5002e51b803d173e2d5414c800b188a04bc037837d15660d2c0a591c318d900f6005805905c10066036800b80ae002c00c803d007e0dec9d68373017d00f65aa8c75025e01ec5848a37069a002c00c84c318f20dd401e884d108e43c4404903d01361b5c85581250a623dcc636407b80ae002c00c84c3025e0d442ed81d1057a484437186f918da2acc63c8c75155e17e46324057973e015c5ff812e80af00f44239055146e2e7c09784b316a900f6097913d18c9002e005858f007a002c03d806c801701f402b8c4500fe002c0978b55082a2e7a03fc05918b501f602b82e0806b00d41d0405780f60a6403d8c79025e2d5438a807d06a6015ca3491af18da31d42e18c6480fb01ec63c858d180501ee2678b5518ea14b408f406b85f6) (ReplayFast.packedGroup 4 0x7340098007243e15ec2738f1d02f2176c0da802f009239f2008c38b1ed200b4007820d070e0bb476b81691366007401980671ef63c747bc84d70021005600c8008802734ec50480130e2a00243898007000a0d0c35e86bb0d621c5400681c3038a0e2c1c382ef034237ac6d380a90dfe14944d98df680271c4c35d86b10e2a001c002802f004200340098525079a05f4134801501ba349a00ac7150e2606c41a18db91b3628d451c86ff1065004e38a802f00121c4c010800d070e02d4078400792b6001413b80070b8e021c0018008800f001c90f8464800f1654002801301a21ec4003800501a20612009c0070b2a001423087930209001e2ca80130012001c0ce80510055001e003800523fe1182003c0130012099c0038015002e0de40204017800a03442484015a4d20672009c005002600542d285950f6200bc15e8017033a027430f94a8802f004c2ca87b1005e48440204015802607340dd8490802711940028087002d001600f8003000a004c01a8025002a487c01f8047011a23640ad811300120734261914f0b6e07a421b807701320e02023c01f02b6044c01a8025000600240e68013000a487c46c885d0986453c2db8525088e01dc0488472807f007c0ad8035004a000c0048013000a487c0e681db08cd00d601280150026)) (q (ReplayFast.packedGroup 3 0x2a00ac04b047200da008c007070e0e2c0168005038a070c00680130b1e004435b8f7f1ed2003c00a85a3002e487c78e8043036a143c73e8595004a388c0048031019a00e41378f82802f00ec7b482f11dae2fbc0e54015800e00b41c58005070e004435b86a701a2007c00a86b7000e0e1c1c58005038a070c0068013004a0024178801700ba00ba012c37900bd005e1c3838b261e007457940159efa3da401d8013000e39f40da845f1e3a487c939852105e23b5c23b82cd15dd00467c08007071600b400a8007005a0014068801f001e3df406a8387007600347bf81c50386163c00b8010803f3df4034800e802f) (q (ReplayFast.packedGroup 2 0x1c00081b10356004c00280450b2a3d0c037802d243e106c028801a801b414c003802d07160062005c37b03fe00ba000c01100c20044000804f1eed0006009921f000a00440378007005a071400680150012073402880b1016a478c01080a30052008c07e80ff00a625ec1ed950b067203449a981910002) (ReplayFast.packedGroup 1 0x302e2001c0068009002200740038011070e0e2c006802d000a00040d581af002639b40078f370076165470a81830016009c132803c8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29093 : (runProg 6 (evenMask 217) (s29093,get4 s29093 0) p29093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h64 h78 h79 h86 h91 h96 h109 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R (R Z7753 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4848 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R Z5727 u45 45) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2715 u114 114),Z6732,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z175,(R (R Z4038 u78 78) u124 124),Z175,Z175⟩,⟨Z1162,(R Z5211 u91 91),Z1162,Z1162⟩,⟨Z2030,(R Z5838 u114 114),Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z6934,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4392 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,Z5386,Z1349,Z1349⟩,⟨Z2186,Z6172,Z2186,Z2186⟩,⟨(R Z3073 u64 64),Z7150,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,(R (R Z4682 u114 114) u124 124),Z658,Z658⟩,⟨(R (R Z1605 u79 79) u91 91),Z5535,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u47 Z2409 47),(R (R Z6446 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3495,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,Z7810,(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4864 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5762 u45 45) u109 109) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6777,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z250,(R Z4242 u124 124),Z250,Z250⟩,⟨(R u96 Z1213 96),(R Z5262 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2065,(R Z5872 u124 124),Z2065,Z2065⟩,⟨(R u57 Z2926 57),Z6985,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4520,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5408,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨(R Z3183 u46 46),Z7192,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z713 15),Z4718,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5563 u45 45) u109 109) u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2498,Z6514,Z2498,Z2498⟩,⟨Z3570,(R (R Z7467 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3864,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1103 86),(R Z4884 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1964,(R (R (R Z5790 u45 45) u109 109) u114 114),Z1964,Z1964⟩,⟨(R u53 Z2761 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R Z4291 u114 114),Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5300 u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2943 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4572,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z5463 u91 91),Z1498,Z1498⟩,⟨Z2258,Z6302,Z2258,Z2258⟩,⟨Z3337,Z7263,Z3337,Z3337⟩⟩,⟨⟨(R Z784 u32 32),(R Z4795 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨Z2582,Z6602,Z2582,Z2582⟩,⟨Z3602,(R (R Z7566 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3963 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1127 86),(R (R Z4901 u78 78) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u47 Z1988 47),(R (R Z5822 u45 45) u109 109),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u53 Z2822 53),Z6904,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4348 u91 91) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5333,Z1326,Z1326⟩,⟨Z2163,Z6102,Z2163,Z2163⟩,⟨(R (R Z2998 u114 114) u124 124),Z7086,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4638 u45 45) u109 109) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5495 u91 91) u114 114),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2292 u124 124),Z6358,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3412,Z7334,Z3412,Z3412⟩⟩,⟨⟨(R Z890 u22 22),(R Z4816 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1813,Z5700,Z1813,Z1813⟩,⟨Z2666,(R Z6673 u46 46),Z2666,Z2666⟩,⟨Z3677,(R (R Z7677 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z4852 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R Z5731 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6740,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4194 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z5220 u91 91),Z1175,Z1175⟩,⟨Z2044,(R Z5855 u114 114),Z2044,Z2044⟩,⟨Z2904,Z6940,Z2904,Z2904⟩⟩,⟨⟨Z447,(R Z4410 u124 124),Z447,Z447⟩,⟨Z1367,(R (R Z5393 u45 45) u109 109),Z1367,Z1367⟩,⟨Z2191,Z6194,Z2191,Z2191⟩,⟨(R Z3078 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z666,(R Z4690 u114 114),Z666,Z666⟩,⟨(R u96 Z1637 96),Z5541,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6462,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3538,Z7421,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R (R Z7822 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,(R (R Z5766 u45 45) u109 109),Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z6788,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4250,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1221 86),(R (R Z5277 u45 45) u109 109),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2071,Z5966,Z2071,Z2071⟩,⟨(R u121 Z2931 121),Z6992,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4542 u124 124),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1470,Z5413,Z1470,Z1470⟩,⟨(R Z2238 u111 111),Z6266,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3208 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4730,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1689 65),(R Z5573 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6534,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3582,Z7477,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1113 86),(R (R Z4889 u78 78) u114 114),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1968,(R (R Z5794 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u117 Z2787 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4302 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1291,(R Z5304 u124 124),Z1291,Z1291⟩,⟨(R u121 Z2123 121),Z6040,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4590 u45 45) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z5476 u91 91),Z1507,Z1507⟩,⟨Z2266,Z6318,Z2266,Z2266⟩,⟨Z3352,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z811,(R (R Z4801 u78 78) u91 91),Z811,Z811⟩,⟨(R Z1763 u114 114),(R (R (R Z5681 u45 45) u109 109) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2634,Z6630,Z2634,Z2634⟩,⟨Z3633,(R (R Z7587 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3987 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,Z5194,Z1134,Z1134⟩,⟨Z2007,(R (R (R Z5826 u45 45) u109 109) u114 114),Z2007,Z2007⟩,⟨(R u117 Z2836 117),Z6908,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4360 u91 91) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,(R (R Z5355 u45 45) u109 109),Z1331,Z1331⟩,⟨Z2173,Z6118,Z2173,Z2173⟩,⟨(R u57 Z3002 57),Z7109,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z607,(R (R Z4644 u45 45) u109 109),Z607,Z607⟩,⟨Z1566,(R Z5504 u91 91),Z1566,Z1566⟩,⟨Z2386,Z6381,Z2386,Z2386⟩,⟨Z3418,(R (R Z7352 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z917,(R Z4822 u78 78),Z917,Z917⟩,⟨Z1817,Z5708,Z1817,Z1817⟩,⟨Z2670,(R (R Z6686 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3707,(R Z7693 u46 46),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R (R Z7786 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z4856 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5744 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z6759,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4214,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5228,Z1179,Z1179⟩,⟨Z2053,(R (R Z5860 u114 114) u124 124),Z2053,Z2053⟩,⟨(R Z2909 u128 128),(R (R Z6958 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z462,Z4470,Z462,Z462⟩,⟨Z1403,(R Z5397 u114 114),Z1403,Z1403⟩,⟨Z2198,(R Z6218 u46 46),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7173,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4697 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1644 96),Z5547,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 Z2459 47),Z6486,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3546,(R (R Z7443 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1949 u46 46),(R Z5775 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2751 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,Z4266,Z304,Z304⟩,⟨(R u96 Z1226 96),(R (R Z5287 u45 45) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,Z5982,Z2077,Z2077⟩,⟨(R u121 Z2935 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4548,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1476,(R (R Z5425 u91 91) u114 114),Z1476,Z1476⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R (R Z3258 u111 111) u128 128),Z7229,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1712,Z5583,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6566 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3589,(R (R Z7488 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3878,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1118 86),(R (R Z4893 u78 78) u114 114),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1973,(R Z5808 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z6886,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z5311 u124 124),Z1305,Z1305⟩,⟨Z2138,Z6062,Z2138,Z2138⟩,⟨(R u57 Z2951 57),Z7062,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4606,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),(R (R (R (R Z5482 u45 45) u91 91) u109 109) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2270,(R Z6334 u46 46),Z2270,Z2270⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4807 u78 78) u91 91) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R Z5685 u45 45) u109 109),Z1787,Z1787⟩,⟨Z2646,(R (R Z6650 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3641,(R (R Z7604 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4002 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R (R Z5200 u45 45) u109 109),Z1146,Z1146⟩,⟨Z2016,(R (R Z5830 u45 45) u109 109),Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z6918,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4366 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5369,Z1337,Z1337⟩,⟨Z2177,Z6134,Z2177,Z2177⟩,⟨(R u57 Z3013 57),(R Z7124 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4649 u114 114),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u15 Z1570 15),(R Z5508 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6402,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3430,Z7357,Z3430,Z3430⟩⟩,⟨⟨Z941,(R Z4838 u78 78),Z941,Z941⟩,⟨(R u4 Z1827 4),(R (R Z5717 u45 45) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2678,Z2678⟩,⟨Z3725,(R (R Z7726 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R (R Z7796 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4860 u45 45) u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5755 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6768,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z4234,Z225,Z225⟩,⟨(R Z1207 u32 32),Z5233,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,(R Z5866 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2918 57),Z6976,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z476,(R Z4489 u114 114),Z476,Z476⟩,⟨(R Z1419 u32 32),(R Z5404 u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2219,Z6236,Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),Z7183,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4702,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5559 u45 45) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6498,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,Z7459,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,(R (R Z7848 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4880 u45 45) u78 78) u109 109) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,(R Z5783 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2755 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4278,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5291 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,Z6006,Z2081,Z2081⟩,⟨(R u121 Z2939 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,(R (R Z4559 u45 45) u109 109),Z546,Z546⟩,⟨Z1487,(R Z5453 u91 91),Z1487,Z1487⟩,⟨Z2250,(R (R Z6290 u64 64) u128 128),Z2250,Z2250⟩,⟨(R Z3263 u111 111),Z7248,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z4784 u78 78) u91 91),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1735,(R (R Z5655 u45 45) u109 109),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6584,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7522,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1123 86),(R Z4897 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1977,(R (R Z5818 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6899,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4334 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1316,Z1316⟩,⟨(R Z2157 u46 46),(R Z6086 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4620,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1533,Z1533⟩,⟨Z2279,(R (R Z6346 u64 64) u128 128),Z2279,Z2279⟩,⟨Z3376,(R (R Z7306 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z864,(R (R Z4811 u78 78) u91 91),Z864,Z864⟩,⟨Z1796,(R Z5694 u114 114),Z1796,Z1796⟩,⟨Z2660,Z6666,Z2660,Z2660⟩,⟨Z3647,(R (R Z7642 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R Z5205 u124 124),Z1155,Z1155⟩,⟨Z2026,(R (R Z5834 u45 45) u109 109),Z2026,Z2026⟩,⟨Z2859,Z6922,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,(R Z5376 u114 114),Z1343,Z1343⟩,⟨Z2182,(R Z6154 u46 46),Z2182,Z2182⟩,⟨(R u121 Z3037 121),Z7135,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z653,(R Z4674 u114 114),Z653,Z653⟩,⟨(R u96 Z1581 96),Z5531,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2400 u78 78),Z6422,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3488,(R (R Z7376 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4843 u78 78) u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),Z5721,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,Z6715,Z2689,Z2689⟩,⟨Z3730,(R (R Z7740 u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R (R Z7758 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R Z4849 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R Z5728 u45 45) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6733,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4039 u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1163,Z1163⟩,⟨Z2033,(R Z5839 u114 114),Z2033,Z2033⟩,⟨Z2895,Z6935,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),(R Z4398 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5390 u45 45) u109 109),Z1358,Z1358⟩,⟨Z2187,Z6174,Z2187,Z2187⟩,⟨(R Z3074 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,(R (R Z4683 u114 114) u124 124),Z660,Z660⟩,⟨(R u96 Z1633 96),Z5538,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6450,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3498,(R (R Z7397 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z4865 u78 78) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R (R Z5763 u45 45) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4244 u124 124),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 Z1216 96),Z5267,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2066,Z5954,Z2066,Z2066⟩,⟨(R u57 Z2927 57),Z6986,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4524 u45 45) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1447,(R Z5409 u124 124),Z1447,Z1447⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨(R Z3205 u128 128),Z7193,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4722 u124 124),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1659,(R (R Z5564 u45 45) u109 109),Z1659,Z1659⟩,⟨(R (R Z2501 u111 111) u128 128),Z6526,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3574,Z7468,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1105 86),(R Z4885 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1965,(R (R Z5791 u45 45) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2781 117),Z6861,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5301 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6030,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4578 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1499,Z1499⟩,⟨Z2259,Z6306,Z2259,Z2259⟩,⟨Z3339,(R (R Z7264 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4796 u78 78) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1760,Z5671,Z1760,Z1760⟩,⟨Z2585,Z6623,Z2585,Z2585⟩,⟨Z3613,(R (R Z7577 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3982 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1128 86),(R (R Z4902 u78 78) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1990,(R (R (R Z5823 u45 45) u109 109) u114 114),Z1990,Z1990⟩,⟨(R u117 Z2833 117),Z6905,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4352 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5336,Z1328,Z1328⟩,⟨Z2164,Z6106,Z2164,Z2164⟩,⟨Z2999,Z7093,Z2999,Z2999⟩⟩,⟨⟨Z595,(R (R Z4641 u45 45) u109 109),Z595,Z595⟩,⟨Z1553,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1553,Z1553⟩,⟨(R Z2293 u124 124),Z6362,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3413,(R (R Z7342 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u86 Z895 86),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨Z2667,(R Z6674 u46 46),Z2667,Z2667⟩,⟨Z3690,(R (R Z7681 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R (R Z7768 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z4853 u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5733,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z6744 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4198,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R Z5221 u91 91),Z1176,Z1176⟩,⟨Z2046,(R Z5856 u114 114),Z2046,Z2046⟩,⟨(R Z2906 u128 128),Z6944,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z453,Z4414,Z453,Z453⟩,⟨Z1394,(R (R (R Z5394 u45 45) u109 109) u124 124),Z1394,Z1394⟩,⟨Z2193,Z6206,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z669,(R Z4692 u114 114),Z669,Z669⟩,⟨(R u96 Z1638 96),Z5542,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6466,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3539,(R (R Z7422 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R (R Z4870 u78 78) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R (R Z5767 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2748 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4252,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5284,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2072,Z5970,Z2072,Z2072⟩,⟨(R u121 Z2932 121),Z6999,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4543 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1471,Z5414,Z1471,Z1471⟩,⟨Z2239,Z6270,Z2239,Z2239⟩,⟨Z3211,(R (R Z7214 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4732,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u65 Z1692 65),(R (R Z5574 u114 114) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6546,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3583,(R (R Z7478 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z4890 u78 78) u114 114),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1970,(R (R Z5795 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4303 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z5306,Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z6042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z7053,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4592 u45 45) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1510,(R (R Z5478 u91 91) u124 124),Z1510,Z1510⟩,⟨Z2267,Z6322,Z2267,Z2267⟩,⟨Z3353,(R (R Z7292 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u114 114),(R (R Z5682 u45 45) u109 109),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2635,Z6634,Z2635,Z2635⟩,⟨Z3635,Z7588,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3988 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z5196,Z1135,Z1135⟩,⟨Z2009,(R (R (R Z5827 u45 45) u109 109) u114 114),Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z6910,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,(R Z4362 u91 91),Z384,Z384⟩,⟨Z1334,(R Z5357 u114 114),Z1334,Z1334⟩,⟨Z2174,Z6122,Z2174,Z2174⟩,⟨(R u57 Z3003 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4646 u45 45) u109 109),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u15 Z1567 15),(R Z5505 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2388,Z6382,Z2388,Z2388⟩,⟨Z3420,Z7353,Z3420,Z3420⟩⟩,⟨⟨Z935,(R (R Z4823 u78 78) u124 124),Z935,Z935⟩,⟨Z1818,(R (R Z5709 u45 45) u109 109),Z1818,Z1818⟩,⟨Z2671,(R (R Z6688 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3710,(R (R Z7696 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7789,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4857 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z5750 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R Z6760 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4216,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R Z5229 u114 114),Z1180,Z1180⟩,⟨Z2055,(R (R Z5861 u114 114) u124 124),Z2055,Z2055⟩,⟨(R Z2910 u128 128),Z6969,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z464,Z4474,Z464,Z464⟩,⟨Z1404,Z5399,Z1404,Z1404⟩,⟨(R u47 Z2207 47),Z6226,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7176,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4698 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1646 96),(R Z5548 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2461 47),(R (R Z6490 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3547,Z7447,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R (R Z4877 u45 45) u78 78) u109 109) u114 114),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1952,(R (R Z5776 u114 114) u124 124),Z1952,Z1952⟩,⟨(R u117 Z2752 117),Z6820,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z317,Z4270,Z317,Z317⟩,⟨(R u96 Z1228 96),(R (R Z5288 u45 45) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,Z5986,Z2078,Z2078⟩,⟨(R u121 Z2936 121),Z7014,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4552,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1479,(R (R Z5428 u91 91) u124 124),Z1479,Z1479⟩,⟨Z2243,(R Z6278 u46 46),Z2243,Z2243⟩,⟨(R Z3259 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4778 u78 78) u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1726,(R Z5584 u124 124),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6568 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3591,(R (R Z7511 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3879,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1119 86),(R Z4894 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1974,(R Z5811 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z6888,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,Z5312,Z1310,Z1310⟩,⟨Z2140,Z6074,Z2140,Z2140⟩,⟨(R u57 Z2952 57),(R Z7064 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4608,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R Z5483 u45 45) u91 91) u109 109),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2272,(R Z6336 u46 46),Z2272,Z2272⟩,⟨Z3372,Z7301,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4808 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5686 u45 45) u109 109),Z1788,Z1788⟩,⟨Z2647,(R (R Z6652 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3642,Z7610,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4008 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,Z5201,Z1151,Z1151⟩,⟨Z2022,(R (R Z5831 u45 45) u109 109),Z2022,Z2022⟩,⟨(R u117 Z2847 117),Z6919,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4367 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z5371,Z1338,Z1338⟩,⟨Z2178,Z6142,Z2178,Z2178⟩,⟨(R u57 Z3014 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4651 u114 114),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1571,(R (R Z5524 u45 45) u109 109),Z1571,Z1571⟩,⟨(R (R Z2397 u78 78) u109 109),Z6406,(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3456,(R Z7358 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R Z964 u91 91),(R Z4839 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),Z5718,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2680,Z2680⟩,⟨Z3726,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R (R Z7802 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z4861 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),Z5756,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),Z6769,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z4237,Z228,Z228⟩,⟨(R (R Z1208 u22 22) u32 32),Z5234,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2059,(R Z5867 u124 124),Z2059,Z2059⟩,⟨(R u57 Z2920 57),Z6980,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z482,Z4498,Z482,Z482⟩,⟨(R Z1420 u32 32),(R (R Z5405 u114 114) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2223,Z6238,Z2223,Z2223⟩,⟨(R Z3180 u64 64),Z7186,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4704,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z5560 u45 45) u109 109) u114 114),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2491,Z6500,Z2491,Z2491⟩,⟨Z3566,(R (R Z7460 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3860,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,Z5784,Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z6842,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z330,(R (R Z4282 u45 45) u109 109),Z330,Z330⟩,⟨(R u57 Z1248 57),Z5294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,Z6010,Z2082,Z2082⟩,⟨(R u121 Z2940 121),(R Z7023 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4565 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1495,Z1495⟩,⟨Z2252,(R (R Z6292 u64 64) u128 128),Z2252,Z2252⟩,⟨Z3317,(R Z7253 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R (R Z4791 u45 45) u78 78) u109 109),Z758,Z758⟩,⟨Z1736,(R Z5657 u114 114),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R (R Z7530 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1124 86),(R (R Z4898 u78 78) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u47 Z1982 47),(R (R Z5819 u45 45) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2819 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4337 u45 45) u91 91) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R Z5326 u91 91),Z1317,Z1317⟩,⟨(R Z2159 u46 46),Z6094,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2978 121),Z7072,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4626 u45 45) u109 109) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1535 86),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2289 u124 124),(R (R Z6348 u64 64) u128 128),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3382,(R (R Z7319 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z879,(R (R Z4812 u78 78) u91 91),Z879,Z879⟩,⟨Z1799,(R (R Z5695 u114 114) u124 124),Z1799,Z1799⟩,⟨Z2661,(R (R Z6669 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3649,(R (R Z7651 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4023 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,Z5206,Z1157,Z1157⟩,⟨(R Z2027 u111 111),(R (R (R Z5835 u45 45) u109 109) u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2878,Z6923,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4386,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1344,(R Z5379 u124 124),Z1344,Z1344⟩,⟨Z2183,Z6162,Z2183,Z2183⟩,⟨(R u121 Z3039 121),(R (R Z7136 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z654,(R Z4678 u114 114),Z654,Z654⟩,⟨(R u96 Z1583 96),Z5532,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u47 Z2406 47),Z6426,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3489,(R (R Z7382 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z969 u91 91),(R Z4845 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z6718,Z2699,Z2699⟩,⟨Z3732,Z7746,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,(R (R Z7762 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4850 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5729 u45 45) u109 109) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),Z6737,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4046 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,(R (R Z5216 u91 91) u114 114),Z1169,Z1169⟩,⟨Z2038,Z5843,Z2038,Z2038⟩,⟨Z2897,Z6936,Z2897,Z2897⟩⟩,⟨⟨Z436,Z4402,Z436,Z436⟩,⟨Z1363,(R (R (R Z5391 u45 45) u109 109) u114 114),Z1363,Z1363⟩,⟨Z2188,Z6186,Z2188,Z2188⟩,⟨(R Z3075 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,(R (R Z4684 u114 114) u124 124),Z663,Z663⟩,⟨(R u96 Z1634 96),(R Z5539 u124 124),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6454,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3505,Z7399,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7817 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z4866 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1919 u109 109),(R (R Z5764 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2744 117),Z6782,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4246,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1217 96),(R (R Z5269 u45 45) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2067,Z5958,Z2067,Z2067⟩,⟨(R u57 Z2929 57),Z6990,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,Z4538,Z493,Z493⟩,⟨Z1450,Z5411,Z1450,Z1450⟩,⟨(R Z2236 u111 111),Z6258,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3206 u128 128),Z7197,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4726 u124 124),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u1 Z1663 1),(R (R Z5565 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u111 111),(R (R Z6530 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3575,Z7472,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1108 86),(R (R Z4886 u78 78) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1966,(R (R Z5792 u45 45) u109 109),Z1966,Z1966⟩,⟨(R u117 Z2782 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4298,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5302 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6034,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2945 121),Z7042,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4579 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1500,Z1500⟩,⟨Z2261,Z6310,Z2261,Z2261⟩,⟨Z3341,(R (R Z7282 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z804 96),(R Z4798 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1761 u114 114),(R (R Z5672 u45 45) u109 109),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2613,(R (R Z6626 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z4903 u78 78),Z1129,Z1129⟩,⟨(R u47 Z1995 47),(R (R (R Z5824 u45 45) u109 109) u114 114),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2834 117),Z6906,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4354 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,Z5339,Z1329,Z1329⟩,⟨Z2166,Z6110,Z2166,Z2166⟩,⟨(R u57 Z3000 57),(R (R Z7094 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,(R (R Z4642 u45 45) u109 109),Z599,Z599⟩,⟨Z1564,(R (R Z5498 u91 91) u114 114),Z1564,Z1564⟩,⟨(R Z2294 u124 124),Z6366,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3415,Z7343,Z3415,Z3415⟩⟩,⟨⟨(R u86 Z901 86),(R Z4819 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1815,(R Z5702 u124 124),Z1815,Z1815⟩,⟨Z2668,Z6682,Z2668,Z2668⟩,⟨Z3691,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R (R Z7775 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4854 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5734,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6746,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4200,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨Z2050,(R Z5858 u114 114),Z2050,Z2050⟩,⟨(R Z2907 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨Z1396,(R (R Z5395 u45 45) u109 109),Z1396,Z1396⟩,⟨(R u47 Z2194 47),Z6210,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4694,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1640 96),(R (R Z5543 u45 45) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6470,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3540,Z7428,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7835,(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z4871 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),Z5769,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,(R Z4254 u91 91),Z281,Z281⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5285 u45 45) u109 109),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2073,Z5974,Z2073,Z2073⟩,⟨(R u121 Z2933 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,(R Z4544 u124 124),Z517,Z517⟩,⟨Z1472,Z5417,Z1472,Z1472⟩,⟨(R Z2240 u111 111),Z6272,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3233 u64 64),Z7217,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4769 u78 78) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),(R Z5576 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R Z6556 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3585,(R (R Z7482 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1971,(R Z5802 u114 114),Z1971,Z1971⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6883 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4304 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5309,Z1300,Z1300⟩,⟨(R Z2131 u109 109),Z6044,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2949 57),Z7057,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4599 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1519,(R Z5480 u91 91),Z1519,Z1519⟩,⟨Z2268,Z6326,Z2268,Z2268⟩,⟨Z3355,Z7296,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4803 u78 78) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,(R (R Z5683 u45 45) u109 109),Z1765,Z1765⟩,⟨Z2639,(R Z6638 u46 46),Z2639,Z2639⟩,⟨Z3637,(R Z7593 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3990 u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z5198,Z1137,Z1137⟩,⟨Z2010,(R (R Z5828 u45 45) u109 109),Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R Z4364 u91 91),Z387,Z387⟩,⟨Z1335,Z5358,Z1335,Z1335⟩,⟨Z2175,Z6126,Z2175,Z2175⟩,⟨(R u57 Z3010 57),Z7118,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4647 u45 45) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1568,(R (R Z5506 u91 91) u124 124),Z1568,Z1568⟩,⟨Z2391,Z6394,Z2391,Z2391⟩,⟨Z3422,Z7354,Z3422,Z3422⟩⟩,⟨⟨Z938,(R Z4824 u78 78),Z938,Z938⟩,⟨(R u4 Z1822 4),Z5710,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,(R Z6694 u46 46),Z2672,Z2672⟩,⟨Z3713,(R (R Z7704 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R (R Z7790 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4858 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R (R Z5753 u45 45) u109 109),Z1865,Z1865⟩,⟨(R u53 Z2736 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4222 u45 45) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,Z5231,Z1182,Z1182⟩,⟨Z2056,Z5864,Z2056,Z2056⟩,⟨(R Z2911 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z466,Z4478,Z466,Z466⟩,⟨Z1409,Z5401,Z1409,Z1409⟩,⟨Z2213,(R (R Z6230 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7178,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4699 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),(R (R Z5551 u45 45) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 Z2463 47),(R (R Z6492 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3550,Z7448,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R Z7844 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1954,Z5779,Z1954,Z1954⟩,⟨Z2753,(R (R Z6828 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z323,Z4274,Z323,Z323⟩,⟨Z1235,(R (R (R Z5289 u45 45) u109 109) u124 124),Z1235,Z1235⟩,⟨Z2079,Z5990,Z2079,Z2079⟩,⟨(R u121 Z2937 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4557 u45 45) u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1481,(R Z5430 u91 91),Z1481,Z1481⟩,⟨Z2245,(R Z6280 u46 46),Z2245,Z2245⟩,⟨(R (R Z3260 u111 111) u128 128),Z7238,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4782 u78 78),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1729,(R Z5585 u124 124),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6578,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3593,Z7513,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1121 86),(R (R Z4895 u78 78) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,⟨(R u53 Z2809 53),Z6891,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4314 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,(R Z5315 u91 91),Z1311,Z1311⟩,⟨Z2145,Z6078,Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7066,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4609 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2273,Z6342,Z2273,Z2273⟩,⟨Z3373,Z7302,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4809 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5687 u114 114),Z1789,Z1789⟩,⟨Z2649,Z6654,Z2649,Z2649⟩,⟨Z3644,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4014 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R Z5202 u114 114),Z1153,Z1153⟩,⟨(R Z2024 u111 111),(R (R (R Z5832 u45 45) u109 109) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2848 117),Z6920,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4368 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z5372,Z1339,Z1339⟩,⟨Z2180,Z6146,Z2180,Z2180⟩,⟨(R u57 Z3015 57),Z7128,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4663 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u15 Z1572 15),Z5525,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6410,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3470,(R (R Z7361 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z966,(R (R (R Z4841 u45 45) u78 78) u109 109),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5719 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R (R Z6710 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3727,(R (R Z7732 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7803,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z4862 u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),(R Z5758 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6774,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z243,Z4238,Z243,Z243⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5260 u45 45) u109 109),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2061,Z5868,Z2061,Z2061⟩,⟨(R u57 Z2921 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4502 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1431 96),(R Z5406 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4708,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5561 u45 45) u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2493,Z6506,Z2493,Z2493⟩,⟨Z3568,Z7461,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,Z5785,Z1962,Z1962⟩,⟨(R u53 Z2758 53),Z6843,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4286,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5298 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4566 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R Z5457 u91 91),Z1496,Z1496⟩,⟨Z2254,Z6294,Z2254,Z2254⟩,⟨Z3331,(R (R Z7256 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z762 15),(R Z4792 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1738,(R Z5660 u124 124),Z1738,Z1738⟩,⟨Z2576,(R (R Z6598 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3599,(R (R Z7538 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1125 86),(R Z4899 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1984,(R (R (R Z5820 u45 45) u109 109) u124 124),Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z6901,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,Z5329,Z1322,Z1322⟩,⟨(R Z2161 u46 46),(R (R Z6098 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2979 121),Z7076,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4632 u45 45) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5492 u91 91),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2290,Z6350,Z2290,Z2290⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨(R Z885 u22 22),(R Z4814 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1802,Z5698,Z1802,Z1802⟩,⟨Z2662,(R (R Z6670 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3651,(R (R Z7659 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4030 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,Z5207,Z1160,Z1160⟩,⟨(R Z2028 u111 111),(R (R (R Z5836 u45 45) u109 109) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2880 u64 64),(R (R Z6931 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4388,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R (R Z5382 u45 45) u109 109),Z1346,Z1346⟩,⟨Z2184,(R (R Z6166 u64 64) u128 128),Z2184,Z2184⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7144 u64 64) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z655,(R Z4680 u114 114),Z655,Z655⟩,⟨(R u96 Z1588 96),Z5533,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 Z2407 47),Z6430,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3491,(R (R Z7387 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z970,(R (R Z4846 u78 78) u124 124),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z5725 u45 45) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6722,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3756,(R (R Z7747 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R Z7764 u46 46),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R Z5730 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6738,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z4190,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R (R Z5219 u91 91) u124 124),Z1172,Z1172⟩,⟨Z2040,(R (R Z5854 u114 114) u124 124),Z2040,Z2040⟩,⟨Z2901,Z6937,Z2901,Z2901⟩⟩,⟨⟨Z440,Z4406,Z440,Z440⟩,⟨Z1364,(R (R Z5392 u45 45) u109 109),Z1364,Z1364⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨Z3076,Z7165,Z3076,Z3076⟩⟩,⟨⟨Z664,(R Z4686 u114 114),Z664,Z664⟩,⟨(R u96 Z1635 96),Z5540,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u47 Z2418 47),Z6458,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3536,(R (R Z7410 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7819 u46 46),(R u65 Z30 65)⟩,⟨Z1023,(R Z4867 u78 78),Z1023,Z1023⟩,⟨Z1924,(R (R (R Z5765 u45 45) u109 109) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4248,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5271 u114 114),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2070,Z5962,Z2070,Z2070⟩,⟨(R u121 Z2930 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4540,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1469,(R Z5412 u124 124),Z1469,Z1469⟩,⟨(R Z2237 u111 111),Z6260,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3207 u128 128),Z7200,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4727 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1668 1),Z5570,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6532 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3577,(R (R Z7473 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1110 86),(R Z4887 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1967,(R (R (R Z5793 u45 45) u109 109) u124 124),Z1967,Z1967⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6873 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4300,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,Z5303,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2946,Z7048,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),Z4586,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R (R Z5475 u91 91) u114 114),Z1506,Z1506⟩,⟨Z2264,Z6314,Z2264,Z2264⟩,⟨Z3351,(R (R Z7286 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4799 u78 78) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1762 u114 114),Z5675,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,(R (R Z6628 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3632,Z7579,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3986 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1130,(R Z5193 u91 91),Z1130,Z1130⟩,⟨Z2004,(R (R (R (R Z5825 u45 45) u109 109) u114 114) u124 124),Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z6907,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4358 u91 91) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨Z2169,Z6114,Z2169,Z2169⟩,⟨(R u57 Z3001 57),Z7098,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4643 u45 45) u109 109),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u15 Z1565 15),(R Z5502 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2385,Z6378,Z2385,Z2385⟩,⟨Z3417,(R Z7349 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4820 u78 78) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1816,Z5704,Z1816,Z1816⟩,⟨Z2669,(R (R Z6685 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3696,Z7688,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R (R Z7781 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4855 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R Z5740 u114 114) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4212,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z5227 u45 45) u109 109),Z1178,Z1178⟩,⟨Z2052,(R Z5859 u114 114),Z2052,Z2052⟩,⟨Z2908,Z6957,Z2908,Z2908⟩⟩,⟨⟨Z461,Z4418,Z461,Z461⟩,⟨Z1398,(R (R Z5396 u45 45) u109 109),Z1398,Z1398⟩,⟨(R u47 Z2196 47),Z6214,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4696,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1643 96),(R Z5545 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,⟨Z3543,(R (R Z7433 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R (R Z7836 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4872 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1948 u46 46),(R Z5774 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2750 117),Z6809,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4258,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u86 Z1224 86),(R (R (R Z5286 u45 45) u109 109) u114 114),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2076,Z5978,Z2076,Z2076⟩,⟨(R u121 Z2934 121),Z7007,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z523,Z4546,Z523,Z523⟩,⟨Z1473,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1473,Z1473⟩,⟨(R Z2241 u111 111),Z6274,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3255,(R (R Z7226 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4773 u78 78),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1706,Z5582,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6562,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3586,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1116 86),(R (R Z4892 u78 78) u114 114),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1972,(R (R Z5804 u114 114) u124 124),Z1972,Z1972⟩,⟨Z2806,Z6885,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),Z4306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5310 u124 124),Z1302,Z1302⟩,⟨Z2136,Z6054,Z2136,Z2136⟩,⟨(R u57 Z2950 57),Z7058,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4604,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R (R Z5481 u45 45) u91 91) u109 109),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2269,Z6330,Z2269,Z2269⟩,⟨Z3357,Z7297,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R (R Z5684 u45 45) u109 109) u124 124),Z1782,Z1782⟩,⟨Z2645,Z6646,Z2645,Z2645⟩,⟨Z3639,(R (R Z7596 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3994 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1141,Z5199,Z1141,Z1141⟩,⟨Z2013,(R (R (R Z5829 u45 45) u109 109) u124 124),Z2013,Z2013⟩,⟨(R u117 Z2845 117),Z6917,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4365 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R (R Z5365 u45 45) u109 109),Z1336,Z1336⟩,⟨Z2176,Z6130,Z2176,Z2176⟩,⟨(R u57 Z3012 57),Z7119,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4648 u45 45) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u15 Z1569 15),(R (R Z5507 u91 91) u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2395 u109 109),(R (R Z6398 u64 64) u128 128),(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3425,Z7356,Z3425,Z3425⟩⟩,⟨⟨Z940,(R Z4825 u78 78),Z940,Z940⟩,⟨(R u4 Z1825 4),(R Z5714 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3719,Z7712,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4859 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6764,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4230 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5232 u124 124),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2057,Z5865,Z2057,Z2057⟩,⟨(R u57 Z2914 57),Z6973,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z469,(R (R Z4482 u45 45) u109 109),Z469,Z469⟩,⟨(R Z1415 u32 32),(R Z5403 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2217,Z6234,Z2217,Z2217⟩,⟨Z3158,Z7179,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z708 15),(R Z4700 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1653 96),Z5558,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2472,Z6494,Z2472,Z2472⟩,⟨Z3563,(R (R Z7452 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1955,(R Z5780 u124 124),Z1955,Z1955⟩,⟨(R u53 Z2754 53),Z6829,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4275,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),(R (R Z5290 u45 45) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2080,Z6002,Z2080,Z2080⟩,⟨(R u121 Z2938 121),(R Z7018 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4558 u45 45) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1485,Z1485⟩,⟨Z2248,Z6286,Z2248,Z2248⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4783 u78 78),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1734,Z5586,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6582,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,(R (R Z7521 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1122 86),(R Z4896 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1976,(R (R (R Z5817 u45 45) u109 109) u114 114),Z1976,Z1976⟩,⟨(R u53 Z2810 53),Z6892,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4316 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1312,(R Z5317 u91 91),Z1312,Z1312⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨(R u57 Z2954 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4611 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 Z1531 86),(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2275,(R (R Z6345 u64 64) u128 128),Z2275,Z2275⟩,⟨Z3375,Z7305,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z5693 u114 114),Z1790,Z1790⟩,⟨Z2659,(R Z6658 u46 46),Z2659,Z2659⟩,⟨Z3645,(R (R Z7632 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4018 u45 45) u78 78) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1154,Z5204,Z1154,Z1154⟩,⟨(R Z2025 u111 111),(R (R Z5833 u45 45) u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2857,Z6921,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),Z4378,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5374 u45 45) u109 109),Z1340,Z1340⟩,⟨Z2181,Z6150,Z2181,Z2181⟩,⟨(R u121 Z3036 121),Z7131,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4670,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u15 Z1573 15),(R Z5526 u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6414,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3471,(R (R Z7369 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z967 u91 91),(R Z4842 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z5720,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,(R (R Z6712 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3729,(R Z7737 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,Z7806,(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4863 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R (R Z5761 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6775 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4239,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u86 Z1212 86),Z5261,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2064,(R Z5869 u124 124),Z2064,Z2064⟩,⟨(R u57 Z2922 57),Z6983,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4510,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1432 96),(R Z5407 u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨(R (R Z3182 u46 46) u64 64),Z7191,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4714,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5562 u45 45) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2495,Z6510,Z2495,Z2495⟩,⟨Z3569,Z7466,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3862,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4883 u78 78) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R (R Z5789 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u53 Z2759 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4290 u114 114),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5299 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4567 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R (R Z5458 u91 91) u114 114),Z1497,Z1497⟩,⟨Z2256,Z6298,Z2256,Z2256⟩,⟨Z3335,Z7260,Z3335,Z3335⟩⟩,⟨⟨Z773,(R (R Z4793 u78 78) u114 114),Z773,Z773⟩,⟨Z1743,(R (R Z5664 u45 45) u109 109),Z1743,Z1743⟩,⟨Z2581,(R (R Z6600 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3601,Z7544,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1126 86),(R Z4900 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u47 Z1986 47),(R (R Z5821 u45 45) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2821 53),Z6902,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4346 u91 91) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R (R Z5332 u45 45) u109 109),Z1325,Z1325⟩,⟨(R Z2162 u46 46),(R (R Z6100 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2982 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4634 u45 45) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1539 96),(R (R Z5494 u91 91) u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2291 u124 124),Z6354,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3388,(R (R Z7331 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z888,(R Z4815 u78 78),Z888,Z888⟩,⟨Z1808,(R Z5699 u124 124),Z1808,Z1808⟩,⟨Z2665,(R (R Z6672 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3675,(R (R Z7666 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4034 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R Z5208 u91 91),Z1161,Z1161⟩,⟨(R Z2029 u111 111),(R (R Z5837 u45 45) u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2881 u64 64),Z6933,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4390 u45 45) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R Z5384 u114 114),Z1347,Z1347⟩,⟨Z2185,Z6170,Z2185,Z2185⟩,⟨Z3072,Z7147,Z3072,Z3072⟩⟩,⟨⟨Z657,(R (R Z4681 u114 114) u124 124),Z657,Z657⟩,⟨Z1594,(R (R Z5534 u45 45) u109 109),Z1594,Z1594⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6442,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3493,(R (R Z7391 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z973 4),(R Z4847 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5726 u45 45) u109 109) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2714 u114 114) u124 124),(R (R Z6730 u64 64) u128 128),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3759,(R Z7750 u46 46),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29093 ok29093)
