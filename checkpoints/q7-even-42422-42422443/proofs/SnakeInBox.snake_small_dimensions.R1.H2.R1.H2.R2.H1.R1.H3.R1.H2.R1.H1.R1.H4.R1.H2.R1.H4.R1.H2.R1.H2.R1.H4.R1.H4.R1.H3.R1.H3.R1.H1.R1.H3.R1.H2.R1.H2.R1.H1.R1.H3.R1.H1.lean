import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s28951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 123154228576340) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 9371954907919625748556) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 7231952420594004721684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3277145) (lf 1812045835) (lf 1812045835)) (node (lf 7583703087) (lf 13825065006) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 1135043453861691482) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389533805) (lf 104463939911706) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 1089582) (lf 12013707411) (lf 12013707411)) (node (lf 16577454247) (lf 17046683732) (lf 16577454247) (lf 16577454247)) (node (lf 122610110881943) (lf 15235252284) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228079639) (lf 131950321729582) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 139646433132590) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 8191029986742780477454) (lf 8523604059) (lf 8523604059)) (lf 136905641107641))) (node (node (node (lf 1204363) (lf 3522861) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 123154228576346) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 8265105228598277226574) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 7010456384819777716246) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 12080332852) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461164236816) (lf 1022405085873045518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484269) (lf 7969822190140798730272) (lf 16980484269) (lf 16980484269))) (node (node (lf 98966046916740) (lf 1106004) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622837) (lf 125359358771296) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 1044959922616074328) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056518695862450) (lf 107764756545596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123156108083344) (lf 1116991672560844852) (lf 123156108083344) (lf 123156108083344)) (node (lf 3825606689) (lf 1135039055815114798) (lf 3825606689) (lf 3825606689)) (node (lf 6510338129) (lf 7010483402019495477262) (lf 6510338129) (lf 6510338129)) (lf 2072701))) (node (node (node (lf 122887) (lf 3506491) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 1080989263820882020) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 123151745499220) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 8191147084731138834454) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79174434898054) (lf 3482023) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 131953878499386) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 1044959918186889238) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 127554087092256) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 16107044871) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 138554572243056) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117012018962432152) (lf 87970325725196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549813) (lf 122058944790596) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274378863047984037892) (lf 1135009369739460666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 927843783457488954) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 6936804512115580141582) (lf 123709555343520) (lf 123709555343520)) (lf 140204310257855))) (node (node (node (lf 1253511) (lf 3359055) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 1008923970718351446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941731) (lf 7231844337501482516506) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 13825163342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385237) (lf 15235055652) (lf 5973385237) (lf 5973385237)) (node (lf 132506789224625) (lf 8560081975002093977638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403070090) (lf 1035922481221517356) (lf 10403070090) (lf 10403070090)) (node (lf 68723570810925) (lf 1008900880974168108) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 118756651761676) (lf 1826911) (lf 1826911)) (lf 2089207)) (node (node (lf 10846892702916925472774) (lf 113258623828046) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 112156226519116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 127552879132686) (lf 128108474179749) (lf 128108474179749)) (lf 3326217)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 131950321729620) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 8855473095452583051340) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 103364025614356) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3440987) (lf 5033385995) (lf 5033385995)) (node (lf 7583703057) (lf 15033172014) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 9298240002412830916708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693613) (lf 118757591285786) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 12080021511) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270054) (lf 126458199326806) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122609976631447) (lf 15235268670) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 122057602613296) (lf 2007251) (lf 2007251))) (node (node (lf 6375858203) (lf 837768495663366196) (lf 6375858203) (lf 6375858203)) (node (lf 8523341883) (lf 1144031961552699438) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 6493947546356924235790) (lf 8523604047) (lf 8523604047)) (lf 1121531563521802424))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 126452763508826) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1008919572671840334) (lf 13893198019) (lf 13893198019)) (node (lf 128108608659625) (lf 8191048005539336503318) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 112711552835723) (lf 3506535) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595529) (lf 16845488142) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523751535) (lf 8191210140623480274976) (lf 8523751535) (lf 8523751535))) (node (node (lf 14429659287) (lf 14362402902) (lf 14429659287) (lf 14429659287)) (node (lf 1116994424494424216) (lf 138553498501216) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297584074776) (lf 15571116136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131093) (lf 122058407919676) (lf 8121131093) (lf 8121131093))) (node (node (lf 123156108083344) (lf 1144013270325116980) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969377509408) (lf 8412553066105004310580) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 6510288929) (lf 8560009904213916385294) (lf 6510288929) (lf 6510288929)) (lf 139104664527037))) (node (node (node (lf 1171591) (lf 3375425) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 1135032459483644004) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 138546787336276) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 8191201127926667378710) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 113263388508236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1130507970409906202) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7010555471708161441828) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 16912449543) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 139654889193596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 6789194529629104635916) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817079) (lf 122059079008326) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517413499043) (lf 112159246417996) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 1080966172667183162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 103363622961166) (lf 1892579) (lf 1892579)) (lf 1148555360443547838))) (node (node (node (lf 1253509) (lf 3211601) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 11543412780) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 1144031961552732246) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958115) (lf 6936714446720102334490) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 12819308723) (lf 131955220676686) (lf 12819308723) (lf 12819308723)) (node (lf 52232775721031) (lf 1022420481317765168) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 104464745218086) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102264984453258) (lf 1135001673158066220) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 9298185928430976794668) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338139) (lf 5682263785514463297550) (lf 6510338139) (lf 6510338139)) (lf 2039929)) (node (node (lf 1035920284480454790) (lf 113258758094926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 1117004865827668044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 6789077440436839301140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 138547525812308) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 9372026965513663807564) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 8560262109091584475156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3342685) (lf 13624254603) (lf 13624254603)) (node (lf 97318323159184) (lf 16643981358) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 9298276037806919712880) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 6936714450018637217824) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182836929063844724740) (lf 13691297868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989973884518550) (lf 139652339056726) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061571270) (lf 1022435875957178438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 7969876246530466807864) (lf 2023635) (lf 2023635))) (node (node (lf 6375858191) (lf 98964972666932) (lf 6375858191) (lf 6375858191)) (node (lf 4228358193) (lf 138546787336238) (lf 4228358193) (lf 4228358193)) (node (lf 140202699579599) (lf 7231817309306648477710) (lf 140202699579599) (lf 140202699579599)) (lf 2056315))) (node (node (node (lf 106501) (lf 3391797) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 138547525812314) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 1144027563506221134) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 7010483406417541988374) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466515) (lf 112162668904506) (lf 1466515) (lf 1466515)) (node (lf 123709085556937) (lf 16845537300) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 108862389141536) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677910037) (lf 15033491552) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 136354743648356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 78074720927756) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566517) (lf 118760007204926) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476967587) (lf 102263507599418) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1026919677798547508) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 90169483231246) (lf 123710025179297) (lf 123710025179297)) (lf 139105000063164))) (node (node (node (lf 335879) (lf 3522881) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 1144037459110920276) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909411) (lf 8191291199919214952470) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 3408249) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 123158993305676) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 16845586458) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 101166076067876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877013) (lf 94566925844524) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 1008900880973807660) (lf 4094124077) (lf 4094124077)) (node (lf 6107603021) (lf 101164465455116) (lf 6107603021) (lf 6107603021)) (node (lf 8523800663) (lf 127557308317776) (lf 8523800663) (lf 8523800663))) (node (node (lf 125905692598437) (lf 1008918475777507404) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 1008908577555562554) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 8191210130727875624974) (lf 57731139018789) (lf 57731139018789)) (lf 3514795))) (node (node (node (lf 1384593) (lf 3342673) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 125355869110316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 1026943867054456922) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859787) (lf 7010555466210603302938) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 16577454265) (lf 14362001492) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215151174) (lf 16845766704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958563) (lf 101166881374256) (lf 958563) (lf 958563))) (node (node (lf 6375612443) (lf 112159112134702) (lf 6375612443) (lf 6375612443)) (node (lf 138551150198964) (lf 1135009369000722478) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701903) (lf 5682272792713718054926) (lf 69825498701903) (lf 69825498701903)) (lf 13872496543863466033208)) (node (node (lf 3825541159) (lf 1026933973798649934) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1026932871938129996) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 84672327663636) (lf 1892455) (lf 1892455)) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1597573) (lf 1597573)) (node (lf 3020251171) (lf 1008923973335646294) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 1080977167783460942) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 5903651740395191353366) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3391845) (lf 11476885643) (lf 11476885643)) (node (lf 131953274978448) (lf 112162266251316) (lf 131953274978448) (lf 131953274978448)) (node (lf 62127843418185) (lf 15234859020) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484325) (lf 7010555469509138186272) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516071190675) (lf 13825531982) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 16107044954) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 1044959922079203408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056371) (lf 118759604551736) (lf 2056371) (lf 2056371))) (node (node (lf 270361) (lf 1008905281503756340) (lf 270361) (lf 270361)) (node (lf 4228259873) (lf 1117018059967332398) (lf 4228259873) (lf 4228259873)) (node (lf 139653010940110) (lf 8559982882616152113166) (lf 139653010940110) (lf 139653010940110)) (lf 1007675))) (node (node (node (lf 1155205) (lf 3359035) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 1080987064797626464) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448837) (lf 9298239990318203011150) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803273) (lf 8560009908611962896406) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3154255887) (lf 3375473) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 12482986042) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353737) (lf 1022425977131155478) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 8191327234213792120864) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797333) (lf 15436128358) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 136354877866086) (lf 105016045559979) (lf 105016045559979)) (node (lf 136904298930329) (lf 6493929530858903093260) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980582645) (lf 8560226106682844512324) (lf 16980582645) (lf 16980582645))) (node (node (lf 1351717) (lf 1035930177937129530) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 9150611980239078457396) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 7010555459613533536270) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544902529086))) (node (node (node (lf 598057) (lf 3260741) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 1135039056419192944) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 1135033558256894036) (lf 52232238784583) (lf 52232238784583)) (node (lf 811051) (lf 127553416003606) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 138552156323916) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 15235022880) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 107763145932836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161576596) (lf 918828890909671468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 927836087278747692) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402709) (lf 107761535320076) (lf 8389402709) (lf 8389402709)) (lf 16712130775)) (node (node (lf 8412526037914533249156) (lf 1117004866700378188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 114358739402766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211529))) (node (node (node (lf 1646761) (lf 3490135) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1080990361923141722) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 101165404979226) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 8925855751) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 15435874388) (lf 12819259559) (lf 12819259559)) (node (lf 119311441748167) (lf 1022424880169648188) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 8560145030894435418160) (lf 974931) (lf 974931))) (node (node (lf 4228128783) (lf 8926216238) (lf 4228128783) (lf 4228128783)) (node (lf 4228341807) (lf 1135020364117164078) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 6936651389728249266190) (lf 69825364451415) (lf 69825364451415)) (lf 136905775456441)) (node (node (lf 7046766629) (lf 1144027563976278094) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 1144026463994593356) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 90169885884436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227925))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 123154362794068) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 8486529206778466173004) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 7969822183543728963604) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2885787659) (lf 3342681) (lf 2885787659) (lf 2885787659)) (node (lf 3288703017) (lf 688174) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 8486529217773582450784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 107762474844186) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 1105966) (lf 14161191059) (lf 14161191059)) (node (lf 16577454231) (lf 14362034262) (lf 16577454231) (lf 16577454231)) (node (lf 135804250415303) (lf 16845865020) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 114361021104176) (lf 2023669) (lf 2023669))) (node (node (lf 6375563287) (lf 136348368306222) (lf 6375563287) (lf 6375563287)) (node (lf 1040447) (lf 117653784674350) (lf 1040447) (lf 1040447)) (node (lf 69825364418639) (lf 8559964868217642598414) (lf 69825364418639) (lf 69825364418639)) (lf 136904835801273))) (node (node (node (lf 1335435) (lf 3359023) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 123154362794074) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 8855401038958056620110) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 7231817313704694988822) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887797105876965343236) (lf 3408231) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 123157382692916) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573325) (lf 1130507969604599822) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 8191183119025716002848) (lf 15906480301) (lf 15906480301))) (node (node (lf 98966248267908) (lf 14362001413) (lf 98966248267908) (lf 98966248267908)) (node (lf 16711622825) (lf 126458870415456) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 15235481688) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 108864268189756) (lf 2007157) (lf 2007157))) (node (node (lf 15033704600) (lf 1116991671687872519) (lf 15033704600) (lf 15033704600)) (node (lf 1441185969646010416) (lf 1144046255204073518) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6510338081) (lf 7231844330904412749838) (lf 6510338081) (lf 6510338081)) (lf 8389566525))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 1117018060839911524) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 125351037190228) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 96767089967126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927820697673220230) (lf 3539313) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661720085) (lf 136351925076026) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906966672) (lf 15234940950) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 7674593222366639472676) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 16644087928) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 139654083887216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150593986187843141784) (lf 6493992581253686394892) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 127556503011396) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414891845003001860) (lf 1144016568860000314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 9298086856935755857978) (lf 55531042021443) (lf 55531042021443)) (node (lf 827491) (lf 8191183109130111352846) (lf 827491) (lf 827491)) (lf 140203773386943))) (node (node (node (lf 1384583) (lf 3440975) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 102266124582956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364581849158054887438) (lf 1035945568885227606) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056429) (lf 7674566195271317061658) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 123159127523406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 16845668388) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 96768163708966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12483518610) (lf 1080958477495304236) (lf 12483518610) (lf 12483518610)) (node (lf 11658900734477227950124) (lf 1035922479141044268) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332690034775) (lf 122055186694156) (lf 53332690034775) (lf 53332690034775)) (lf 16577781975)) (node (node (lf 10847144904496058220550) (lf 963883578881130574) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211393151171) (lf 1008918473160163404) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307497435301) (lf 5682272796012252938260) (lf 130307497435301) (lf 130307497435301)) (lf 3178765)))) (node (node (node (node (lf 286731) (lf 3195173) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 136348368306260) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9150621000632472748108) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 8560172037099036901396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 91882494582086001678942224) (lf 15301640238) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125265038) (lf 9298276031209849946212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 122056126218266) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 12080701492) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 131955757547606) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 118211661586583) (lf 16845881406) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 127555160834096) (lf 2007219) (lf 2007219))) (node (node (lf 4228046863) (lf 837768495797583924) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 125351037190190) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162959) (lf 6789095451536813932558) (lf 123710025162959) (lf 123710025162959)) (lf 9187586568371679461560))) (node (node (node (lf 1597603) (lf 3522863) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 131950321729626) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 1035941170838716494) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 84672461881366) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 1022405086275698708) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 104464342564896) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 1089626) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 16846225512) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131061) (lf 127555966140476) (lf 8121131061) (lf 8121131061))) (node (node (lf 1335331) (lf 918836587491065914) (lf 1335331) (lf 1335331)) (node (lf 1441184869865881632) (lf 8265060178308352278580) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 6510223393) (lf 87970459942926) (lf 6510223393) (lf 6510223393)) (lf 139105000128748))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 1144039658604183652) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697860) (lf 1026943867054456916) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893027) (lf 103364159832086) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3539315) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 13690896460) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 1130525562596212762) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 8560081973902582349860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 16912539772) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 927836086473179180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510305365) (lf 7231916387398939181068) (lf 6510305365) (lf 6510305365)) (node (lf 8121147495) (lf 127556637229126) (lf 8121147495) (lf 8121147495))) (node (node (lf 125905692565667) (lf 963882479369502796) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 1116994970223018042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 7231979438893234110478) (lf 1859779) (lf 1859779)) (lf 9408965512754617893054))) (node (node (node (lf 1384581) (lf 3244369) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 9371954913417183887446) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056431) (lf 90170288537626) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 12416606359) (lf 136353267253326) (lf 12416606359) (lf 12416606359)) (node (lf 52232775720983) (lf 11811971120) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367650955440) (lf 127554489745446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214813719) (lf 1144008872278605868) (lf 2214813719) (lf 2214813719)) (node (lf 139100905971885) (lf 9372026947921477763116) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690001999) (lf 5903624714399380570126) (lf 53332690001999) (lf 53332690001999)) (lf 66527500640313)) (node (node (lf 1384489) (lf 1008919575154917454) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1135019264605585484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 82473304375316) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 139646903238740) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 9298276018015710412876) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 118757188632596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 131953275011240) (lf 16912449582) (lf 131953275011240) (lf 131953275011240)) (node (lf 62127843434573) (lf 1022405085738827788) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980517101) (lf 8191093047033168429088) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182981044251920580612) (lf 13690830855) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 15033172058) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1022439174492110918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023603) (lf 107764488110136) (lf 2023603) (lf 2023603))) (node (node (lf 10551960982613844508686) (lf 98961684070407) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228358177) (lf 139646433181742) (lf 4228358177) (lf 4228358177)) (node (lf 1144037465621446862) (lf 7305604285601620901902) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 1024123))) (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 1026943869269082208) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 8412724217184495861838) (lf 5167996997) (lf 5167996997)) (node (lf 132506789388489) (lf 7231844335302459260950) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891447050372) (lf 3457387) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 113262180548666) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 1130488178931875862) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927727) (lf 7969930276531855818784) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797335) (lf 15301640197) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 138553766936676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043081) (lf 7231790286609372577804) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564565) (lf 122058542137406) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013838499) (lf 1008908580038639674) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1116991671688134708) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7305658328797149446158) (lf 123710025113761) (lf 123710025113761)) (lf 1139548161054703804))) (node (node (node (lf 335889) (lf 3547567) (lf 335889) (lf 335889)) (node (lf 130304812916909) (lf 1135033558995271782) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 1117018059967332436) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909387) (lf 114359276273686) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 125358016593996) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 103365099356196) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416458905) (lf 810742499852582956) (lf 12416458905) (lf 12416458905)) (node (lf 8389107771) (lf 1144008871808188460) (lf 8389107771) (lf 8389107771)) (node (lf 8389353557) (lf 103363488743436) (lf 8389353557) (lf 8389353557)) (node (lf 7986798679) (lf 122060286967896) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229502117) (lf 1026932874152804428) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 1080966172667232314) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 104463134605326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567))) (node (node (node (lf 1646737) (lf 3359063) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 131952938975276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 1080987063388209242) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859755) (lf 7231916395095520575514) (lf 1859755) (lf 1859755))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 737364) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151126) (lf 1022420481854636088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958547) (lf 103365904662576) (lf 958547) (lf 958547))) (node (node (lf 2214780943) (lf 113258623778862) (lf 2214780943) (lf 2214780943)) (node (lf 138551150198956) (lf 112155823800366) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338127) (lf 5903633721598635327502) (lf 6510338127) (lf 6510338127)) (lf 13872496543862660726840)) (node (node (lf 7046766631) (lf 1080977169192976462) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1035940071327088716) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 6493974571253223391252) (lf 57731273252903) (lf 57731273252903)) (lf 3244303)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 1117010364258517078) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1117005965339295822) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 6493947550754970746902) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 3424613) (lf 13624369291) (lf 13624369291)) (node (lf 1080961228892078224) (lf 113261777895476) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192781) (lf 16845471756) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 8191147090228696973344) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 688133) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639513) (lf 16643981402) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 15235416144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 122058139484216) (lf 1859795) (lf 1859795))) (node (node (lf 270353) (lf 1026919680013271092) (lf 270353) (lf 270353)) (node (lf 4094107697) (lf 1080990361923141678) (lf 4094107697) (lf 4094107697)) (node (lf 139652943757518) (lf 84671925010446) (lf 139652943757518) (lf 139652943757518)) (lf 2072827))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1117015861816655968) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1008923970718318676) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 87970996813846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301985295) (lf 3408241) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353681) (lf 1022435872735952918) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 118757993938976) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 15435874311) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 138553901154406) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570696) (lf 82472767504396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114405) (lf 114362363281476) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894308389) (lf 1080966174076698682) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 9298185932829023305780) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062240) (lf 8191147080333092323342) (lf 123709958062240) (lf 123709958062240)) (lf 14093884496544902398014))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 1135043454465704056) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 1117024657037197396) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 6493974574551758274586) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 16845635616) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 114360215797796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 94566926155820) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1008900880974118956) (lf 4094074925) (lf 4094074925)) (node (lf 8389402701) (lf 108861046964236) (lf 8389402701) (lf 8389402701)) (lf 2040055)) (node (node (lf 8412526040113556504708) (lf 1135019265209892940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9372080998813587701818) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132933) (lf 118756785979406) (lf 130307766132933) (lf 130307766132933)) (lf 3227913))) (node (node (node (lf 7379454317793767374980) (lf 3178841) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 12080021550) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 1135033558256894042) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224444023323630321834) (lf 103364428267546) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 98964972404743) (lf 1812127763) (lf 1812127763)) (node (lf 12819259543) (lf 16107044948) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 1130512370738184252) (lf 119311441748119) (lf 119311441748119)) (node (lf 974899) (lf 104465416306736) (lf 974899) (lf 974899))) (node (node (lf 6375612431) (lf 123154228576302) (lf 6375612431) (lf 6375612431)) (node (lf 516155) (lf 6040485934) (lf 516155) (lf 516155)) (node (lf 6376087639) (lf 7010438366023221690382) (lf 6376087639) (lf 6376087639)) (lf 136905775325369)) (node (node (lf 3825606697) (lf 117656670355540) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 8412724216084984234060) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 6789194534027151147028) (lf 131407277777095) (lf 131407277777095)) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 125353251864660) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 9150611993433217990732) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 101165002326036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5033271307) (lf 3359067) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 14362001454) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 8855464099248444571744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194605) (lf 8191246166121964421146) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 12080021509) (lf 10403111059) (lf 10403111059)) (node (lf 16577257623) (lf 123159664394326) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 1022424880303865918) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 8191327243009885143088) (lf 2056437) (lf 2056437))) (node (node (lf 4228079631) (lf 138547391594542) (lf 4228079631) (lf 4228079631)) (node (lf 4228341807) (lf 1080981565829988398) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 82472901722126) (lf 6376054863) (lf 6376054863)) (lf 1121531563521933528))) (node (node (node (lf 1597579) (lf 3408175) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 125353251864666) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 9298122896727891165262) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 7305604289999667413014) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482931) (lf 125356405981236) (lf 1482931) (lf 1482931)) (node (lf 132505178595533) (lf 1130525561790906382) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 101165807632416) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769429) (lf 16846094424) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 114361826410556) (lf 8389599349) (lf 8389599349))) (node (node (lf 15033704592) (lf 1135006071070359604) (lf 15033704592) (lf 15033704592)) (node (lf 1441185969646010400) (lf 1144052852273938478) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332690018385) (lf 7674566188674247294990) (lf 53332690018385) (lf 53332690018385)) (lf 8389500989))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1117018059967332359) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 131948912263252) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 8191183113528157863958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113259362508934) (lf 3391859) (lf 113259362508934) (lf 113259362508934)) (node (lf 93091568025198314593337380) (lf 138550948364346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906933904) (lf 16845553686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 6789194542823244169252) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 16912449541) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 138555109113976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867454455960) (lf 7674584201973245181964) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1135043461982748852) (lf 8560226107782356140102) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88255274414894044026257412) (lf 927853682350473292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 102260621869114) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 101164599672846) (lf 843875) (lf 843875)) (lf 1148555360443678942))) (node (node (node (lf 1646727) (lf 3457359) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1080981565830021206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 8191075029336124031002) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 125358150811726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704818709) (lf 1130506871703568422) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587504) (lf 101166210285606) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12483518602) (lf 1116987274514333740) (lf 12483518602) (lf 12483518602)) (node (lf 103916399665325) (lf 1080958476085837868) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034767) (lf 127552744914956) (lf 53332690034767) (lf 53332690034767)) (lf 2023655)) (node (node (lf 15503532199) (lf 963883579015348302) (lf 15503532199) (lf 15503532199)) (node (lf 127008023109831) (lf 1026932871938080844) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705543946405) (lf 5903633724897170210836) (lf 134705543946405) (lf 134705543946405)) (lf 3195149)))) (node (node (node (node (lf 548875) (lf 3227941) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 136347495596039) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 9150666036628746534988) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 107762072190996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 15435874350) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092016033906830) (lf 9298240003512342544486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 127553684439066) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161240211) (lf 12483338298) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675349635222) (lf 136353804124246) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122609976533143) (lf 15235317828) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 103366441533496) (lf 2056439) (lf 2056439))) (node (node (lf 6375530511) (lf 918833288956182580) (lf 6375530511) (lf 6375530511)) (node (lf 17114325179) (lf 126450683035694) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 6936669404126758780942) (lf 140202833862871) (lf 140202833862871)) (lf 1121531562716496056))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 136348368306266) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 1080977167783510094) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789404873) (lf 6493974572352735019030) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3309929) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1532083) (lf 138550545711156) (lf 1532083) (lf 1532083)) (node (lf 123709085573265) (lf 1022420479438716948) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584210991) (lf 107762877497376) (lf 7584210991) (lf 7584210991))) (node (node (lf 963853893275631750) (lf 737287) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 126459138850916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509769) (lf 5903597691702104670220) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566565) (lf 107764890763326) (lf 8389566565) (lf 8389566565))) (node (node (lf 2617548835) (lf 927843786745823290) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8412634130898297126964) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 6493992582353198022670) (lf 53332287299617) (lf 53332287299617)) (lf 1139548161054703804))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1144039658738401380) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1080987063388209236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 893003) (lf 104463671476246) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 3252619) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 1044959918455324698) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992464) (lf 96768029491236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780629) (lf 17046741118) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 94563637510188) (lf 1548349) (lf 1548349)) (node (lf 6510305357) (lf 7674638245168773726220) (lf 6510305357) (lf 6510305357)) (node (lf 8121147479) (lf 118761215164496) (lf 8121147479) (lf 8121147479))) (node (node (lf 125906229436579) (lf 112159112249420) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 963872580879171642) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 7305766415188206534670) (lf 1859747) (lf 1859747)) (lf 3162371))) (node (node (node (lf 1646725) (lf 3260753) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 11543461932) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 9298239994716249522262) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 8560036932408750424090) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 12819308711) (lf 138552290541646) (lf 12819308711) (lf 12819308711)) (node (lf 48934106488855) (lf 15235153968) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 7231952435987167510576) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214813711) (lf 98964972404782) (lf 2214813711) (lf 2214813711)) (node (lf 103916332548268) (lf 102260219002926) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825498701911) (lf 6936642382528994508814) (lf 69825498701911) (lf 69825498701911)) (lf 13872496543863466164312)) (node (node (lf 2751782949) (lf 1008919575289135182) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 963882476483821644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 5903651739295679725588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 117656670388310) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 963883575726997582) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 122055723565076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 1080961228892078224) (lf 17046683694) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177933) (lf 90170691190816) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840614172431630340) (lf 13691314252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 15301640282) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 1044959921408114758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 108863999754296) (lf 2056419) (lf 2056419))) (node (node (lf 10551960982613441822734) (lf 963869285229969460) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4228325425) (lf 1035953265466703918) (lf 4228325425) (lf 4228325425)) (node (lf 123160269340878) (lf 7674539167076483022862) (lf 123160269340878) (lf 123160269340878)) (lf 1040507))) (node (node (node (lf 303109) (lf 3473717) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 1026943869403299936) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 9371954909019137376334) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 7674566193072293806102) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891648401540) (lf 3539307) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 12482936890) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1022405086409916438) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 8191291205416773091360) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 139653278580836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043033) (lf 7674512144379207122956) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564533) (lf 127556100358206) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476983971) (lf 1026922978548154426) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8486529193584326639668) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 91268994875406) (lf 123709622460577) (lf 123709622460577)) (lf 2089087))) (node (node (node (lf 598033) (lf 3195205) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 1144040758115811430) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 1080990361923141716) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909355) (lf 8560289131788860375062) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 131955086458956) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 104464611000356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942553) (lf 837764097616855084) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 8412553061706957799468) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389353549) (lf 104463000387596) (lf 8389353549) (lf 8389353549)) (node (lf 17114800375) (lf 127558247841886) (lf 17114800375) (lf 17114800375))) (node (node (lf 6641602578041397330052) (lf 1035940073407561804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 1135009369000984634) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 107761669537806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3383707))) (node (node (node (lf 1384601) (lf 3424599) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 136350985551916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1135030259721961562) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056395) (lf 8560081968405024210970) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 15033172052) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038389123694614) (lf 15235219512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958515) (lf 7969849220534656024624) (lf 958515) (lf 958515))) (node (node (lf 4228128791) (lf 8926167086) (lf 4228128791) (lf 4228128791)) (node (lf 138551150149804) (lf 113255335444526) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523620447) (lf 6493929531958414721038) (lf 8523620447) (lf 8523620447)) (lf 13872496542763149099064)) (node (node (lf 3288670245) (lf 1117005966212005966) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 1080976068271882316) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 87970862596116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 1204359) (lf 1204359)) (node (lf 3020251147) (lf 1135024762768031830) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 1135020364117213262) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 6789095455934860443670) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 12080283700) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1022399588314824718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 96767761055776) (lf 15906676909) (lf 15906676909))) (node (node (lf 83572884127876) (lf 1089620) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416622761) (lf 16912449626) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 16846028880) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 127555697705016) (lf 1859763) (lf 1859763))) (node (node (lf 794657) (lf 1026919677798285319) (lf 794657) (lf 794657)) (node (lf 4094107681) (lf 1117019159478976558) (lf 4094107681) (lf 4094107681)) (node (lf 1843297) (lf 6493974567954688507918) (lf 1843297) (lf 1843297)) (lf 2089211))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 1135030260326170720) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448781) (lf 1117010363385823316) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579048063176) (lf 7010555464011580047382) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 125356808634426) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966728) (lf 1022439171270885398) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114734831) (lf 8560289137286418513952) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893717) (lf 15436144742) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 139653412798566) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 84671790792716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712114357) (lf 8560262135479863541828) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894341157) (lf 1116994971095728186) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 8855473082258443518004) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 8560081961807954444302) (lf 123709957996704) (lf 123709957996704)) (lf 14093884496544365527102))) (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 1144052852743716988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 1135039055815114836) (lf 52232238784527) (lf 52232238784527)) (node (lf 109412288176133264657432618) (lf 6789122479731647971354) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 13825114190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 1022420480512458788) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856689) (lf 122056797306916) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107389979) (lf 94566926204972) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 963864884297777196) (lf 8389107765) (lf 8389107765)) (node (lf 8389304397) (lf 8191291194421656813580) (lf 8389304397) (lf 8389304397)) (lf 17114783975)) (node (node (lf 8412526040113757855876) (lf 1135019265344110668) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 8412643151291691417676) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644037) (lf 8560289127390813863950) (lf 134705812644037) (lf 134705812644037)) (lf 3260681))) (node (node (node (lf 1138699) (lf 3211609) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 12482723886) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491847) (lf 1135039055815114842) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941613) (lf 7674701303260138422298) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 117656670355463) (lf 10134659219) (lf 10134659219)) (node (lf 12013854871) (lf 16643981396) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881991) (lf 1022435875286089788) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 7674728336952530599984) (lf 811059) (lf 811059))) (node (node (lf 6375858209) (lf 125353251864622) (lf 6375858209) (lf 6375858209)) (node (lf 8523341883) (lf 123151745450030) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 7231799294908138962958) (lf 69825364451407) (lf 69825364451407)) (lf 136905641238745)) (node (node (lf 7046832169) (lf 8926216276) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 8855446073854818779212) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777063) (lf 8560081965106489327636) (lf 131407277777063) (lf 131407277777063)) (lf 3293461))))) (node (node (node (node (node (lf 548871) (lf 3522847) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 126452763508820) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 9371972922318135263308) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 7969840197942238478356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 7583703081) (lf 737326) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 9298194966416557129828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501029) (lf 114359544709146) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 12080685108) (lf 12013723795) (lf 12013723795)) (node (lf 855785096216887446) (lf 125358687682646) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 1130525565012131902) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 118759067680816) (lf 2007267) (lf 2007267))) (node (node (lf 6375563279) (lf 139646903238702) (lf 6375563279) (lf 6375563279)) (node (lf 69823216705583) (lf 1135024762163740718) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 5903651735997144842254) (lf 8523604055) (lf 8523604055)) (lf 1121531563521933496))) (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 125353386082394) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 9371909873022863589454) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 7674539171474529533974) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 15234875406) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211047) (lf 103364830920736) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777027746147745798) (lf 14362001415) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614280857) (lf 136354475212896) (lf 136901614280857) (lf 136901614280857)) (node (lf 103971162662587912732344344) (lf 16846143582) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131109) (lf 118759872987196) (lf 8121131109) (lf 8121131109))) (node (node (lf 123156108083344) (lf 1135006071204577332) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969645944864) (lf 837768492375031860) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 6510288977) (lf 8191075022739054264334) (lf 6510288977) (lf 6510288977)) (lf 14020088513050675347516))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1135032459349426276) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 136347495645268) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 101165136543766) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113259295359110) (lf 3424627) (lf 113259295359110) (lf 113259295359110)) (node (lf 93091568025198314593337364) (lf 139650460008506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609772716176) (lf 1022405086678351898) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1144046262788341966) (lf 6936768495413189017636) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10805780631) (lf 16912523388) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 139654620758136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 90169349013516) (lf 6376087579) (lf 6376087579)) (node (lf 2023543) (lf 114362497499206) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044227608580) (lf 112159112200268) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 1008908577555513402) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 8191201123528620867598) (lf 1876195) (lf 1876195)) (lf 1148555360443678910))) (node (node (node (lf 1187973) (lf 3490127) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 113261241024556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 1135024762163773526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941675) (lf 87971265249306) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 126457662455886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 16845684774) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 103365233573926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102264984453258) (lf 1135001673023848492) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 9298167914032467279916) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 5534689832924518449166) (lf 69825498701915) (lf 69825498701915)) (lf 2023639)) (node (node (lf 15503515811) (lf 113258623877198) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1080976068271833164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 6493929535256949604372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3260709) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 138547391594580) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 9298239989218691383372) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 114359142055956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 16107044910) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 9298276032309361573990) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 6493992592248802672672) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122323) (lf 13690830853) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974287171734) (lf 138552827412566) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804116066455) (lf 16845930564) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 104465953177656) (lf 2023651) (lf 2023651))) (node (node (lf 6375858199) (lf 927840488210939956) (lf 6375858199) (lf 6375858199)) (node (lf 17047216314) (lf 131948912263214) (lf 17047216314) (lf 17047216314)) (node (lf 140202833862863) (lf 7010456380421731205134) (lf 140202833862863) (lf 140202833862863)) (lf 1121530463204868280))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 138547391594586) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 1135020364117262414) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 6789122477532624715798) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918813498284261508) (lf 3359083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466531) (lf 139650057355316) (lf 1466531) (lf 1466531)) (node (lf 132505178595473) (lf 15234924564) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735143) (lf 8191246169420499304480) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 15033475168) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 131956697071716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930391) (lf 7674485122781442850828) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566549) (lf 8191291221909447508030) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 102263507550266) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1008905279020630068) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 6936714440123032567822) (lf 123710025179345) (lf 123710025179345)) (lf 139105000128700))) (node (node (node (lf 1630343) (lf 3473729) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 1117019160351539302) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1135030259721961556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 8191246163922941165590) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3375481) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 13690945612) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 15234973722) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 8560118002699601379364) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393365) (lf 17046757502) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 94564040163372) (lf 4094124085) (lf 4094124085)) (node (lf 8389402715) (lf 96766418878476) (lf 8389402715) (lf 8389402715)) (node (lf 8523800679) (lf 122059750096976) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413531813) (lf 1008918475643289676) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 9298122885732774887482) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 7674701296663068655630) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 1253521) (lf 3293521) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 123156845821996) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 9372026971011221946454) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 91269800181786) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 12819308695) (lf 139651802185806) (lf 12819308695) (lf 12819308695)) (node (lf 52232641372183) (lf 11812167728) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 8191183127821809025072) (lf 974965) (lf 974965))) (node (node (lf 4228128795) (lf 102263507337262) (lf 4228128795) (lf 4228128795)) (node (lf 1135011022429913260) (lf 102260621656110) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338135) (lf 81373390077966) (lf 6510338135) (lf 6510338135)) (lf 13872496543863466164280)) (node (node (lf 3288670247) (lf 1026933973664432206) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1008918473160212556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 6493947549655459119124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1008923973201428566) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 113255738146894) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 127553281785876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3375461) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011216) (lf 102266661453876) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843434513) (lf 1044959917515800588) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177901) (lf 91270202834976) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981059645284720644) (lf 13825515598) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639541) (lf 15435874394) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056403) (lf 114361557975096) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 98964972716084) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 1080989262411497518) (lf 4228325409) (lf 4228325409)) (node (lf 139653010940118) (lf 8191048001141289992206) (lf 139653010940118) (lf 139653010940118)) (lf 1007707))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 1035951068658057312) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996941) (lf 9298194954321929224270) (lf 5167996941) (lf 5167996941)) (node (lf 136904835899561) (lf 8191075027137100775446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1130507970141470742) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735087) (lf 114359947362336) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 15301927012) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 131956831289446) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930377) (lf 81373255860236) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852433461) (lf 8191291225207982391364) (lf 7852433461) (lf 7852433461))) (node (node (lf 8338730055520019054755) (lf 1026922978682372154) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8855464075059188760628) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 6789194530728616263694) (lf 123709958062288) (lf 123709958062288)) (lf 14093884496544902529118))) (node (node (node (lf 598041) (lf 3227973) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 1144040758250029158) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1117019159478976596) (lf 1695823) (lf 1695823)) (node (lf 811083) (lf 122055857782806) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 136353133035596) (lf 101716973625493) (lf 101716973625493)) (node (lf 117661905731730) (lf 1022435873407041568) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507192074417) (lf 7969876235535350530084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139161) (lf 837764097751072812) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 8265060173910305767468) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510256205) (lf 8191237151226128269324) (lf 6510256205) (lf 6510256205)) (lf 16712130791)) (node (node (lf 8412490009117514285188) (lf 1080976069681348684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 9298185936127558189114) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678058756990325784612) (lf 108861181181966) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178761))) (node (node (node (lf 1646745) (lf 3473751) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 138550008840236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439695047) (lf 1144037459110920282) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056363) (lf 96767358402586) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 15301640276) (lf 16577405079) (lf 16577405079)) (node (lf 122610110882003) (lf 16845832248) (lf 122610110882003) (lf 122610110882003)) (node (lf 974947) (lf 8191210149419573297200) (lf 974947) (lf 974947))) (node (node (lf 6375612439) (lf 117656804573230) (lf 6375612439) (lf 6375612439)) (node (lf 1564735) (lf 113255738097710) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 6789077437138304417806) (lf 52232909938767) (lf 52232909938767)) (lf 136905775456473)) (node (node (lf 3825541157) (lf 1135020364721520718) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1135019264605634636) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 6493992585651732906004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 3154468899) (lf 1144031962022789206) (lf 3154468899) (lf 3154468899)) (node (lf 6107537483) (lf 963883575995449422) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642281) (lf 6936669408524805292054) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 1130488178395004942) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484301) (lf 7010591498306157215776) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 688135) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 17046683738) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1022439175700070488) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 104466221613116) (lf 1728691) (lf 1728691))) (node (node (lf 10805772432) (lf 1035926879268028468) (lf 10805772432) (lf 10805772432)) (node (lf 4094042145) (lf 1135033558256893998) (lf 4094042145) (lf 4094042145)) (node (lf 6510338137) (lf 6789122473134578204686) (lf 6510338137) (lf 6510338137)) (lf 2056379))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 1035953267547095140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167947789) (lf 1135024762163740756) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579048063144) (lf 7231916392896497319958) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431691) (lf 3457393) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538930286613) (lf 126456320278586) (lf 33538930286613) (lf 33538930286613)) (node (lf 8265082710607389065360) (lf 1130525562327777302) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194319) (lf 122056528871456) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825475609) (lf 16107217008) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570648) (lf 7674566187574735667212) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980549861) (lf 118760409858116) (lf 16980549861) (lf 16980549861))) (node (node (lf 88253503491431971867082756) (lf 1135009369605242938) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 8412634134196832010298) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 96766553096206) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 115457101795695841518534718))) (node (node (node (lf 1187975) (lf 3227975) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 11543101484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 1135043453861691476) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958125) (lf 7010483408616565243930) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 117661569302606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385285) (lf 1022421580024102948) (lf 5973385285) (lf 5973385285)) (node (lf 132507057660081) (lf 127554355527716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102264984453258) (lf 1026915281966759980) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 1567305452923551820) (lf 114358605185036) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 17114783959)) (node (node (lf 1368103) (lf 1144026464464650316) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8855365009061525962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 122055320911886) (lf 134705812644005) (lf 134705812644005)) (lf 3293449))) (node (node (node (lf 1006739467) (lf 3227993) (lf 1006739467) (lf 1006739467)) (node (lf 3288719377) (lf 13690830894) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1144046255204073562) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194661) (lf 8191210137324945391642) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 11543814188) (lf 10403094675) (lf 10403094675)) (node (lf 12819161239) (lf 16912449620) (lf 12819161239) (lf 12819161239)) (node (lf 135804653084887) (lf 1130531062436134972) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 107763951239216) (lf 679987) (lf 679987))) (node (node (lf 1812127759) (lf 126452763508782) (lf 1812127759) (lf 1812127759)) (node (lf 516143) (lf 136347495596078) (lf 516143) (lf 516143)) (node (lf 6376087631) (lf 7305586271203111387150) (lf 6376087631) (lf 6376087631)) (lf 136905641238713)) (node (node (lf 7046897705) (lf 9060434004) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 9298167931624653324364) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 96766955749396) (lf 128108608413863) (lf 128108608413863)) (lf 3326229))))))
set_option maxRecDepth 524288 in
private def p28951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a40e989a68c4733fc67285f319f507e64db866b03f2188c107863b0dc926de386866b0e0a18e437184150f09188e4f881c10cee19ac3cf86230dd226dc5eb8a47149201ec0758263144d26de3cf8d0319e20d4c1cf89b7136a336c526c0ef00f5188e4f881c10f3e2934681835f06a62d544db89b50c4529364f881c10f3e2f5c5238a4900f60a3c513cb6906a2340a0fcc9f103821c3438287870c7618e46818cf7073a0e6c66d8cf10dc207e24f8c1c10e1a1e7c38283ff1a0627c43c48cf702aa0e7466d49f18c620c9c4f88bd7069e2eea4f8c3270c620d741a98ba887ff1c34382878502ae1e1a0e0c70d0e0a07043c48c4307fe055466d43ff98861c1438681c10f0e18e431d904f1666336c1ff81f98cea19ac3748d1d03f203b403d8fab0092345c2438ca908b627c21ffc3ff0aa615645268a26988707043ce879f19ee0e5c603c38f1a15289e5138a2500f52f967cc87d8949b12dc25d8bfb0aaa31c20e0d04f166619ac0e086e9149a0ffe621854f07fd29362a98b14915714ac3eec05b0fba22021ffcc43189615542598be483831e7c828904f03821b840fc82790c5618e4189834d0cea0ffc22883d6901721fc466886a8c470a3c03d43ff993634743ce86750f3e113c687843b18062efc603837d20a640320fccd1d0cea00fc01c844f1a1e326c21d89d28383413c3ce870d0cd61c1436487690dca1b8c3c2820f01e210540ab8a4d1a56415c11682510496326c671803103f20ffc31188ab11b6202c0e081ad19ce0bb47d88d0b070225f21ffc3f907fe345c687804f007e01ea82bc79f06e52036466880c949b292c526807aa09f1c54335879f0e0a18c482786e50bd2092c1b7505581ca01ea829cf59074505960ab807a82c705940108162a0a309441b9504f8e2a1c3439e86310f0e0b4c2f4504d84360d641985049866241242a4504b86220c240828149025941264218853111d3fa63ce875d0d821f1a43ac8d510e922be32e86cd1fd222ba433c89510cd411e0ab820f208b03c403d504390a6210a453c8c1114d3f6e32e8fdb107d410613d8272a07f0f9430148eb91d620e43dcc7950f721bec196503d9f0e237281dc079053540e61bd8f5ca06f1e7c1b487b090c323b4430503587ba17d2819c60b0d9d40c631f902f841e0ca2816c4a5090d40ae13d83a6a053108c2255027882601ea812c7dd00b5408e26784f2a04317fc32147d58faa206280fc6950dc5407635487b6916722cc32e501b8d7a1f1280cc75f0f891f3e3e788dea02f124c368488591da22123dec7950f7940560398077034114fe35a87bc8a77237c470884a852f14ec03b853e85270a5c03882928a331e7c1c68f568a2714643888512a0271afc33d5011885610a4016500f905640363ca874f0d5e1ee22fcc5c50bf1402e2e486c307ca1d8c303500988463f9a803c72f1765401610382010bd1400e2e485cd03d140063ea88af0cb9223632e88dd11da22ba3e8c7d111193ffe47088869ffb109c212802c8987130c4434ffb805205821dec09b077a04340164ff986d21a8412f4ff7850a1b3a7fac8a511e13fce2e585cd00593fc634f87b09fdf237c47088ba9fdb069445c4feb90463fa647688b89fcf1a8c7da4fe58f2a1ee27f1c5c70e7e1a642f4482b9fa623aa3e9c7d310553f3e3ca8fce914b23544524fe1844209c2458c8b10cb93f7e45388c110ed3f7607482989f9f085c1c0827b0f7e3f3c1384fdb918222ca7ecc6690cbe3f623dbc7950f6d3f6639f85e89faf055c1944fd584420a041384fd391da23727e8c7950f7e3f3c13a4829918220a27e7c829118223ca7e6c0c7018a0084037812c8fbb22dc3ee4fcb85621c84084830a9f930ecc1f445fd809a17f40f442e7807a08040d781d885bb0b7438582e69f8f03b40d440ad807209440564101820604043904fc5854e0d0a7e1c76702593f06152830a9f7f00ec39e81229f7b13dc27f87208c031724300867a9f7706bc0eb4fb9809e0ee421183e688ef11dc1dc83e687df0fbc7db83ed07d611ac1d9844a9f6f101c204844a87df11dc1f74fb58f3e088c33d4fb38d86108c33d4001801a000427283c89f630134102807a823703fc08d4faf81fe053c08d4fad82a6067a7d5c04f081a01ea7d4cec10d963ada7d3c25105353e962e4879d0eba1c827d1c2571f353e8607f82d702353e7e7cd80af0d46097a0afc33b02bd3e76073819e9f3700e40564f9991b6202a7cbc153034d217646c885c9f2b12c403d4f93870a02ec0c94f9181d202ba3d6c79b0d321cfc3d64f8f882e01ea7c6c8c711aa20f27c5c0fd02413e26037853c9f0f23b441c44c38f9e23ba25ec4bd00e6130a7c2c795070e1adc11087bd1ee20cc27b5c5c30e6a1a247b54f83854e0b927c0c5c70bcd3dfe3b387209efb23dc1d388518fa621427bdc4110f093de60ae83349eef0ab43904f758e621a341b087a69ee71e7c15683429ecf0cbc37a8f669ee323bc7b7c8e110753db614f832c8f671e6c3d94f6b837a17627b4c19d062e0e927b3c3310c9e1e9a7b2c4130c893d8e3ca86b7042e1ee432e88ef116323844584f618e560c5c3b84f5f8766101c39d83d29ebb1e5c0ae83309eb709ec35b838107461ee47acc849034b23b447541a3834601bc0d243ef87720fba7abc7610f9518fe0378075053518f631e80790c7d) (q (ReplayFast.packedGroup 6 0x310c01f8791127224d24b5c1df04f209c249cc75b128e1cc415b806700d606ac343893905223a444c3836f1daa1a1c2e1803d12d60d840de8ed292d7005c009822b0f2625ac4aa895112c21af41a98221053e0de4359867b065a106c7ed498780ce01ac14886870e6234944c38ed59daa0d840de8fdea09f1afc25586e89fbf00f474a8ecd04f60e64687897e9dab1cc44a8896106ba0e046874e918c5639a635d86e4930f019c0358291007a261c4b5827b037a3b32692c38d180d24e60d589471272349415b8067002a004c02e803d06ba03040b083711cd23a440b68dae9a4b1d6c01c803d04460994692904f007a3b541c089009a4b019c009805d0676030401e8e951b6205b47354939928e06ac6928fdf12713f4e11088eb8f4e3f4c47549398eb624e401f904f07063cd42e88f2ca09f301c4a64865918221927efc35d0eb6301c3988fdea01f0e041be896e9fbf1a1c4a68f8d8706343a695c5790f6d34966928d2b127318ac49c4d2b9a4a0ddc4a386870e620adc1ae8d0f1a560dc401c803d007e099c13286e10cf2113c7c64f91833a3a9a7c6c91119ff155449544338d0e170c3988793007200fc4e18cff130e088414f832d083620e447688970ba610cc22989de9a570e344a64d25928e34ac2e88be304f20ddc343803b06ba1cc43c98d251c2d34ae5f1827906ee1a1c01d803f06ba1cc43c98e0d1a4b1e9c1608d1d91d2345e42883a29a1f1e4c80787a69a1713e43904cff9386261c110829f065a1acc7ed481d837a207244ec29f058920d6162889d118220d240ec7350b861a2413d821706b6175411d889b11aa207267dc9a5198b1cf4662497784f625da67bc66f0dd1339e414883e99cb3e343804ce3817627da662c03b007a0a94662482391da208a662c32105c52fae5f5805a9963016c5f580a6989f1afc25586e2988701a4033819e9843019c0358290980f1af43e34be3807200f437289fd8cde09824f2c6bb0c09270678e8ed10ba23c4a4dbcf87109125de10b82708f23171c3c847db855a0c223c8c73b0c62179a0d5c1ab007200fc33a84530fb61e445178551141d1e462ae879090ff230444e47db93b627342a98791938e19ae2aa89fc83f31abc2fa41c1919a1f6c02d41ab97c61c1438689b703f218ec33589770dd207044e089e517b618ac30485cf0f221c643648d1d19b621fc3c18c0700f614d40a581511962313c68b83f519ca00cc662804319ee04fc68e80db188608b461081ab19ce338c0fb82c117cb016c5f281be99cf1c6438682e70619339639686870b860b8c17081b9069a17543d38c9b913623544714c438f3e310a627c3eb00563082621c36f073a340a610c7190e1a07a41864c0781c632a43ce879f02f2301a43fcd1d0e0a1c345ed8cdb01b61da43c48d25080205042d6849f10d6233443f852b0a52139c61083eb00520ecc68784e31962053c08e4c2189ce1e7433a866b1a2e13b42748cc51a4e052403d80e3090e166a5f1c7050e1a26dc0fc863b0cd625dc37489e517b618ac364876908ae347466d80db18861e2469281410b5a313c1f68be301c63082627cd1d1a4a100422b87170e1a139c294887f119a21ac2508c4f17c6145c0718c71829201ea627c42f07d23f240128d0f08763e4464d4c439a3a310c29a807b01c632a45f1845d09fa349a621cd1d08ae1e741f68be31a2e038c22c807b1a4e14e42c94bdb8a760ffc3c4487b90f6200646c8800975314e403d43ff82a60ffa4f2c66b0cea0124027848717521e0c5ed8be313c9231647088c50e012f8e68e8d1708b632a24f2c7170096013c386851713ca34942768d1697b7012c662497783f226dc5f1870d0e0a2f6c3c486e10c7625dc610c32500f525de6928cf10e2e1c340258049009a013c6628ca919ce345c28b826b09da25da5ffc87d0fef236c3fb4be3936e07040fc8bdb01d603bc25d84b717c52fbe1fe852a97c7173c6928cdb17c6326a5f5c7150fb12f8e1eb8d0f09be10fc2d48be297b71b843c18beb01de33dc5ed8cf09777153c5dd4beb8f061b8431d8cf719e22ea403d815517b70e8466d4bd7988215745f74bbb8aaa154c5f14ba9809a012c386871906192da65b485630aca159c6134b6996d230d42bb8c6a96d315e42be8c2096ab30a42c18c608ad731a42b58c3094af15b42b88c1e9493292452b8bff0aa2313a52bc54b0a9a2faa4e0c9c114a71e743cf838e949331d45fb85571891289e1f5848c93e312ec03d49c19a161e743cf89c117b60e045b849c186fa0de45d249b98096013418849a78e6a231e46a88c70e0120c647088309317233443f47ef91b21fba4b4c74f0d5e145c28a856107b21efc7fa85f492af1d4c2788fdf0be91f96434871591b61f92311c38f061114ee0aa83ff81da01ea0fcc1c1136e1c54386866b0e0a1b94371878707fe083c078853b0c4601ec7d8804f0c0a07e4529453b8a76188e01e803f1a56338c2e88d0e8a7703c4382870d0f0e083c13c83ff00f63ec433587150e1a1814027872d0d0e1c143c383130f3a1e443cf81f91372295c1a9837d074614ec3d341f99a56339c2f98d16838326dc38a870d0cd61c140e089f103f218c437286e30bce1e1c2f4820f01e200fc03d8fb10c461e7c681835f06ba0d4c4ab81d31315188e33587150e1a1814027879f14a627043118351069e) (ReplayFast.packedGroup 6 0x3d9a46ac7951eb5179e2e385e691a71d4c81a48cd8d6e3f3a1f7c04f07dd232e3cc8f789193171482c47118e222652460c799188507e62e281f887ff083c1ff48bf8eb2341245bc799209922d60258fcc824700e409148a1829e3e8244cc0e91f4d0cc63cc83308ba7170c2e94111806604422fac5c50be9071601a81c4838700d40e141bf806a06fa1e4c03707910f2e01b83ca814b00c405240a180620282051c0310145029e01880a6824f010c09341158066045205ec0410179078e02281e283c301140f041178066045a1e6c0370799071e01a81c6822700cc08943df808e0f7a1f0c04707c11eee3ca87ba8bef17142fb481b91c2206a44ac8e1113121ce47688a090db23b44394859916e2162407c8b7101d1fa645b87e890bf22dc4364857919a215a40ac8cd10291fe646687f890a7233442f483790a620da410c8531041201e429880690f3225443c4805912a2012459c8c1116522b646088be91372354469483391aa20ca448c8d51135211e423889090b7211c42d4883908e220a438c84710e1224e44988ac905b224c41648179126205a408c8931021215646d885480232364008481391b2204a380c8cb0e011f8646487008cbb22d432e405b8fc2016a3efc7df00b51f663ec805a8faf1f5c02d48439086214c47b87bea0d316041c4815d065e1bfc3ca83310cb61bec32a87bf110f23bc47088870a9114fe3ca853e865b1e6419643358f320cd2197c799065d0cce3cc83328f7f1e543df45498f2e15222eac5c30ba9175e2e185d68bb3170c2ec5057809e415a46fc79d11bd301e3ce8c0693cb17244f24cfd894a33f2525c695149510ce34a843283571e6c0d5501b8f3a406a80cc79d20313f0e0258fc2a0cf080c2fe40ad81d202b2802c5c720093f260278fc89ff3088c7fc4ff18f363fc27e2c79f1f8911de02784769f7708047dd4faf80763eba08dc03b023507a602681e887d7013c1f543e9809e0fa21f3c04f07cd0fb602783ec8f931e743e447c78f3a1f1a3e2c79d0f891f2e3ce87ca9eaf1e747ab41d7807a075a1a5c79f06951ebe3cd87ae816700e405940af807202ba0dbc5cd036d0efe2e583be824300ec090411d80760472063c049018d181e2e486069f1700ec7c5412d809604b2062c0490189030602480c08187012406140b1807202c205ac0390169047e01d811ea0cb00ec09145e98b8e17a22f6c5c70bd918162e486048c07172430141d5807a07520eec03d03b9076601e81d883b700f40ed43d1807e0f421e7c03f079d0f5601f83d487a700fc1e943d7807e0f5a1a1c79f06850d163cf8344868f1e7c1a343498f3e0d227bac7931ee917ae2e385ea8bdf171c2f747b18f361ec23d5c79b0f5540fe024903e9fbf1e4c7ef47918d221e42801c04d20053d7e01f8f5e846308d41188d468f9b067474e40118f9a0042831c0c1012a025c33d4e979cde3a5c0b68db4a0c337840b68e8ca0bf3c2c783876b1de10eee1f585cb07761c82114c6730452089c390905d89a61354016505b9d4e3c341d08ef2a0b31abc2fb503f81ca11a481f505787720fa2828c7070e1e1e1281fc09701853f7e3cb879917a93f4e39d86310f093ba634481bd047539862ba858118e938ce3ac86bf0b9218ac81f4da3809e144a6c9cf1b07423afa66fcdd304d63ba2192c32519bd179e39d8f7b0bcd33e60948cf8944f1d6428a87090f111e3e012842b144d1e363c687030f1d34965d485c09a1f05540d44ba98a6e2ea2656ccad15b134260a581490f11341629a851699fb1afc211848899f314d42894ce99372009c08281e90621337e191807a99bb1d6c31d83230f0d333e6d18e3302fe3982656caff0aa22c7252ac19d1651292e35f84a50dd1270e0d2889693531cb411088eb870e1adc41cc79311d51f563ea8838932b1c2427d8788930f1cb434387a78f261e9a49cc5c9130d237e3aa8c06903f230440f483b9da638241608f0c886700e401f84b308a90dbe4a3803f0f2206ac49c8ccf06de1c3c2e4806900ce004c02e8cc5133625b44c48fd30d0e1cb41bc89a9203603046c98995034d0dbe4a3836f12ea154c4bc436f928e0d7466789390e1e172401f8791007a06ac1b78c07107629544e1837919be341452585d1086520ee1c08d0886df24e4339803d0072333c15b894706ba32b41b7826104f21cc43c9803f0f2200ec1bb8caf19c20b041d1884b11c2237c41d87a718861a1c4da4cad8cd219cc033803b007200f401f806b19f232b41328cdd05221b94674878304f633f4271895a999f24e438786730b92251c0d58ccf007e1e4401c803d198a34944cd896d133e26a4343872d0702343c1a6835f04ca254a679c5b1034d337601d803d195a33741608cf2999f251c1ae873112721c3c2e4803f0f2206ac692894d199e0e044be897f0d0e3e32667c03d19c200ec65782c119ea0d74680806700260174684833b05de03046678cc302fe329a7b6c3dd1a2524e649c8f6c9fa7403c3c9899b12da2624343872d0d6e0d4c7e94fdb817609d27b6ccc5120d364e4c483530026019c02e80c112da1e4c00b806b03d226544cc819d0f4e36ac46f88e110963a5c13583a6932b267c4c480150026017400c806d0b1a163c4cb816907d626544c7815d01760f746c94ed59eb20e92621c2211ed9261e315875713c9090e121867a9273))) (q (q (ReplayFast.packedGroup 6 0x21fc44d85d50ede06e484351f98e260b7a8f5d1eb11e547de1538f8305be053c08e4895912a22ea8b1d16311e147d630b91f38baa47bc3b751f18c2e174a8f7c89511a1443643f910ca3db055482551eb915a1b3a8f4c73106ae1e9a8f3cfed0f6d439634e90e4a3cb3fb436651e1a3c2052c09684fb05f647728f1c4bd098e039424651e1820e04248ee51df81de16d40d051dd8efa1ddc3905139858206fa7dcc3eb07ce3ee489c51db8212041c39051d98116037c06051d781c2067a8eac0f70229474e32f866d089d439e32090e70c8d115622a86650899474615982270691473e1f983af022646ac1e451cd829a04728e5c69d0bd1472600180a28bb7176c22283d0a38f034c018804301ee47163ec87f70225470e333867908a1470620b84c70db61b5433d48558e2a215405283cd045a173c0ee51bf85ae047a8dec6910c85122e3a185ee890b1214245482d8d821f2a145c7df105a0a2a8ddc5ad1ea5216e1e4885b0fd946e603a8542a36f01bc2a151b581d613128d9c07900ea14f2894c075225146c614c820f04221e328d7c65f0cda11428d6c7611ef146ae42d87fea35316740d151a79f0e469642483a4a3471b2c7aa51a18f0619128cfc0fd02394676340873106ba1e9a8cdc7610f91213e456884ea3331a8487d44498882112433d430f83ee00d4021813520490c1e1878713060d0cf610984190f06191a085c10b011a0cf40b347e1914e1f828cbc10b0e41465607b8112a3270a9439051918bbe07628c7c5e10c8d463608880090141462e07f811ca3130bdc1758720a30f0bf43905185a25a044a8c1c5e107a5460607c8112a2ff11ac28683e6a2fb0234057481383c6204c40447fd90221ff28bdc2b1005902f603f80bc88c70fcc1fd8462a2f3022c06f80c28f7306947c387b8a2ef1c74387830ca2eb1e6437b88b3107e23cc3dc46f78dee1bf48b9cfe522e33dc4196516f841207628b6c20b03ad45ae3ad8308a2d303b47cb5167835a070c0f185cf0be2190a813c03f204d45962f083d6a2c7226c3b74bb38e661cd43938bb299cb33944604c9b9936174a8b0c6fb0659457e3b2860691271adc110883890df224c437515d89c2044a8adc0e314a626e28acd05d0a2907e63a7900d1fea07e28abc22104e5455604580c0a2a7226c4785151835a06fa8a7c24d03ad45361a7835b14c5452e0718290a29300fc01c844ea28b088c8a291209eff1e7c1568f7ea28f0544832434784460d1a8a2c70b0691450e1c1853ea2830e6c752513f81ce02d289ec0e1018944ee36181e70c0d44e6361867aa26f02340b0513581260582899c0df016944c60bf8da0a25f1d041b382a70f66199c1a45111855a0e348889114a25b1fa43fd512b853e0d3c197512980de0a6243dc87b024d449e3a487baa24b043426b802502c1448e39c8784a2431a841b487b2a1e71d6c879511f820a04b24cac99503d2008c0b0511d86fe085c86f5079864241e288dc15d06f6236288cc2212071445e0d181631ccd44563b09113871a1f1a888c66f069523661a988d8a21f1a843d950f38e7a43ca881c88f0fa2410c47a9102a21b06e42ea510b8d861d8c1f28602a21310643235107837a1cd42ea510587161eea881c3890f7a1eec32a86fb066944061c590fca1ff0d5c46050fd8d6e1ef283cc2a520f143ee3a087b2a1f31ce43c450f7855e07a287ac3850442232a879c3210f1143c60e982e4a1df108435c84668fa70cf4390465d8fa6197283dc74320f543b61148348a1d7128c21190b78d8642da874c7550f91439e3ab8606a1cb074c2f44d058d723412871c6090c094386210841f17bd437e05d86b904e5437633c8262a1b7108405d86b908c943660aa854500e6069a86bc65b0a91435603784c6a1a70a9c17050d18676058a12cc2590cf542262659088a19f1fdc3ec50cd83a6432e34e85eea1931a6c1e950c786a2086c19850c5913620f2861c223068543061538720a17f0e0c3dd50bd812a031a85dc2231f8942e60478f9aa16f0f9424150b5876e0f3a859c75d0d821f12858c68d06be1e9a857c85310d542b60d18eaaa1570f6427850a98c120f6430150a79e2a13b472350a58c12428e28e876ca14320ac3d3509f87660f9a84ec317213702ec6e250998d821d7420584190c05425e360875d212b181c30182070c8d424e0b58e4ca1230d343d9508f820a3f0a846c4e31c29422e1e4885b00b5422629084f090e71a6439f87aa8c6b21cc46745e78c6a179a843c31305bd421604980c0a1071ce47e784190f1142063e788d0a0ff055c2a048a982ae1512451c2130c8121e6393860d0edd219e21084cf114622a47ff886710f21524233817f09e9210e1c4884320d141f604980c6a0f7074c16f50798e7a0b8283bc12710021f5a83ac41d08cd41ce34f87aaa0e3024c061506f8946108c241506d8eaa1f12835c0e50189418e432888aa0b31a7c3d9504d8d8a4062825c0ef03414126362858f0f8940d66d581751b093f4610481dc9f9f1ce43c34fcd842219027d3c22106693e8610886449f3f1d547bcc6c50f893d9e431887509e13d6e07180c49a0b085c45944858cda1212674c5210ed925a63ca8968996300c46584c438f3241224dcc04920c51e3e00d878e932b0ac467449578b8a255a476c9b92095238635b8fd091b700e47cf48d98f26) (ReplayFast.packedGroup 6 0x54408e528388fe0f9a7c4c0731f114a060f480230181070e0f681ad038549fe109820b0bd149f626284bf0d2a114a93dc40708fe427a7c7c0f11f1d49e601b83fd204949de16c8db0a4eb1d0439f81d8a4e7097c13280e9015d33062768cc0a4e30c846d84c5b869e2ac262ac1a50f75303615f813b022130262e48c0918b60f1c6068c0b8c16302a604c6170c1a30241e38c54a4df00f401c8264a4db0204050526b8b8e17348b75269823a0b828cfc145233d499e07381a8a4cb0d241c74be5835a2f92931c14f231549860e087d90fce46363fb918ca4bf008408e4cbd81c60a6216bc2d7197948f6205923ca4bb01c40378328a4b701dc03c8328a3cb19fc8f250e58b8e17248725259828e067a925c14d20c9316e2e385c918b6314c3058c56a1cb43949258b2d8c1e185c59652578e0e1eaa5decbb70c1a2ef292ac0ff0241494e2079240997b171c2e68cbc905f3e1c4175251862e458c806524f804202ba926c70f0e3617242e585170a2a11ac1f4524b8b8e1724924cb370c1a2cba923cd0d09c6348a922c47322f1490e14786e8a483171c2e583d2a47f171c2e488a31f9a32a291ec5c90b9613f41f5490b920e242c03d49039202240c03d523b8e0e48e635087aa941b00ec50650e58b8e1724810cb31167e182c59c4db1829e419268fc5c70b922bec57c860b15ed344e2e385cb146f10441e949a38e1e19a4338871b0b92012c024804f146e146c2468a19134627b265ec20b03b12d563da8b6916a932a666c8cf5074233b2522cd131a3e13b465e4a0d81fe02347f949b78b8e172403b80750c81268e2c18f6c932726dc1d347dd8d521d247f2450b8e86439216dc04305b6361217ec7dd0a4d0b6e0228db5008e375c17e82f31b8a142c39e87430bba376c4c9840d080e378416d8dd493271d0c39e80451b6a011c6eb899d1baa29146f082db8ed6268c5068db109c60b6c6b745dd82961414287c40b0a81142e0228db505e6371417e80471bae3e2c6b7850f1bb6052c282840b0a823d7c39d877d1baa0b9c2858de08a1f3e2c6b780451b6a0bcc6e282fd008e375c2ee84e31baa101c28745dd808a36d44c982c11b620b9c2ef873b1bc21dac506450f9f1635bc17e80471bae3d7c1d9899d0bba143c6f04a45840e40824d1c76b0ba229124cec3b307a5179642c88808a1f0bf40228db505e637143b58a0d1346138c1608dd51b6217941e9450b9b620b042e8899c85fb143c6d58147008a36d40238dd71952329c17f830505fa0bcc7e5850b0259143e0228db505fe0bcc6e983971b89142e285850f0e41461e7e19186a46f06bc0ea523581d23e6a7c0c5ef041a3e02919c6a304c947c639391f0a46303a4078844ea45f0384842522d8dbe1b6433d4d0f81da343a915c4cf0a91450e2c49142a45316243db52278e721eaa912c20b03b9482e49c8e912442080c90552238e724482910c6bb0c561b8a90fc1a5243b0e0c893521b8d0e183484352198d26485e1b390fa8ddb42843db46eb8dda197c37551fd8d2a12cc37148d38b8a234a8f9c6bd222942360a3812ca09b164482650838f9e46727d9d0b11fde3fda7bbc75f0f9134ae3628f5695230f943b18510951f1d446954a8d8eb6297a545c69d04c52a1630b876c94fb17247d94a7b9e8242347a94a5f8f3e3dda418c8f111361db23d4ca8309ba2a1a31ac1e9061117d63448317037a47ca26ec5530a962a240f28a92886f1f9c05042c98eda18d42fa41e583ca0b243d886a10d262a3c52f8293050a3bca164c43703ca1d0453d87b10d420d6c52f41e5886e1ce45488a850f520d3439f8a8b0e8229ec5418703062e137453e836914be1a248418a8f1516297c0de868923fa079446b88d110fe20c42ec84e5059107968fe876f10f2182454689e50d76079437286e3241703c414844dd950a47f414f9217107a23c426e8a8f24162a541be88c59fca195419644dd853e1e6418b85c30c2e19fc3b788d711a221fc41888c50ba61374163520b980e0ddc9058a86a42f0a7c3cc8317150a170c8fe84db9066226c46382c709b61dc290ac76f2427226c45e5211850a08ea44ec31711393fde3428ff6886f10dc547920f8d261eaa540c62514ff1aec37148378ec2406a40dc6bd203110de3d7907314fe1a0c41b834d0f561a8434c8a5f1516420c53e879904362a4454586170b86297c34186c9241e0a1431e8a810d9e22ec40d88b1086e08f2542c74b150a2a32841ca910c2e47f41b3908314f622f40de88910ba92a163a68749150a2a542c690b2a41f297c3648293050a3c2a904d1531fc92a063548a80a16b163c8594a81952a1aac54090b2a1070a1436786a50d52445454a4f7b8b1e3e7a76bd0b5079e0ecc288489f87ae104c7bd4837a0e61eac3d7867d0d421a64349834d14be2a3c41b8293050a2a0c53f8a8b078e1d6c190908307ae3bfa41bca8314fe2a2c1e38a8f14be47f453d81bd0bb2227c41b875b1dae14dc1eb8293050a3bfa900c20d03b93b5e3c28ed708260f5a76bc7850f120c4c10982c903ba138476b51fda40247f4549869924112a062c78a80a41b1aa41be9174a417057489552098e461eaa903c15d1ccd48164db83a2a4071e743b09192a4032a2c3998a82a3ff086c19651fd8e5e2a0a8fdc7650e41479635487490c2e47947f25029894640a2843c8f311e2)) (q (ReplayFast.packedGroup 6 0x4df61ad827b042e3ba29bdc35b14d14de688a866f26b94d5e3aa87c68cab237432a9356a6ef088c7b953758b0205743de87bb0caa194c37c8c42a6e710341f35033850240ca0c9c6b70b1202ec0c987bea6e30ab41a4516f8d4648cc8b78262a6df008c0138160a6db197c38187c6a42b4854367531fa2a61f72410c361042e09f47ba8ee9104223a298ec78d0b6a1baa850d0a11fc927c625c89f0a3ff47a481e90fe86ab0a7c1aa91fea2cf07b48b350ed8f3e43b24b4c5c512d1214e06b885285b30fcc16c41e383e6078a167c14f059d17d639a85f490cf15fc43342298f3e08a21ddc04f077548161a79204a38f1a0498f50038d024c725ebc35117ad0ac680182b08ddb1d2437646f78266471a328c6510ded210e2c08842a65f10149974a4d80962932949c13b252517f610385fca6d704e408951df829a477a89cc1f72271468610991a090f31d2c43c536988221502974c20d25d14d9e239906a8bb7105c2ed446d881a11b2222c40f088946461069190859b082c16652c9828a4b22952c5af2549463e106918ea2a307b48a851f18cfe47c28dfc14f237d234e35888d295031a44540517f881245fa8a2c369228944ee3b2913a817b032c05e514f8412453a464c74f11914d9610181e88247053409148a18076228244cc20f11314a76045929ca6c705348c542db80820b6a4cec407133920b63ae882ca19b1d0c866509f880e427a0d5c66303553f262038fc89f7700f47dd5361869e0a049024dc382e605dc6e1535f86ba0a0468e919ca6bb0e347b945e38556178a44ec72b11392ffe09e8bfea40b0de4902929aa6b7077c18450db8afe436a9acc75520354d5e7c3832ca6ab1e849a9cb2918814d461bb934f8ec21f1a324c6490c9e45ca9a6c0bb0d720e2c2c487bf11e620a443282770cb6119a9a5c4190a8905961078164a6930f4401280b0a68f105c37093458422191a93bc14f24ed17962d385e4a5ef0f3c97b83d2a68703ac05a5341882a150299fc40908d60fb2974c41325d149de93b92baa67b01e40398298a677010c09b81c0a67301e40398290a66f1cec2f453358d7e0a62838c0e508e641c2999c52f0a2545962099164a2bb03e409e915ca6631a5c373532f82861dac2954007806e215c0e0800707914cb6074930ca657038c84252a38e2a4be28c6d0970c790fc600f83d280af08342f08057045a075c015918280af1c5410685e100ae01541f8918d014e0adc21781d900564a8a994cb2916262bcc7c7c559163917ee1088f8e8133026c04c867a88db17ec23683e88bc70aa40164445888a178c1e844bf88e6039425f53278d7e108c34a867a949b051c52645e587f6137c21c85e507914c963af8c06a1831e7c860532386ba0c5c4c3908110f14c8607189b8a63f0a148588fef0da14c7614086cea6371ce483947118a261d643888510986310241f44c279862309c2bf8c68986316142bd8c30a63305340cf51b780e646da98bc8f70f794c26984844aa62702ec6dc50c9a1921142226c44d08a21a6c4ce4193a626064a98ac0e120e14c4e40288f4a6231c2c185530f81ce4c360468f9a96532ca42a5854f15fd4c2e34091e88ddb1c9437653098d463e6c22a53078d76180a4abc3dd0c16255a982c6bb0dcd4c0e0de8ec6a6030f74306895696532ca42a98af4a32b04c48ca52b98a1a04b2429d2b908b2214a97fd025110214a297ec6910bd14aae1f392ab07d5465e0869196a5f710f497cc07f0196028a97bc69b0bd107860d681e0834316cc0d052f5881211bc1f352f388fe45e2978c47301ca030a977c40b02aa13f42d8853c97d7020406b8beb25b14bb636d864684cf11bc061425d84ba199c13352eb8052460a8fdc15508e90ac601381e9056247ea974c5e10c8517962f28526a5cf055c96252e588260f4a971c1570f0610642a052e181ce02ba96fc0e71f350f7e01483ad025a139c1ef52dd8766101c1e752db882214f296cc0d70876028a961c0810145214e435886910a61c5496183f507bd4b5e109807aa5ab0554969c0e1034d4b4631886910dc94b3e8ed812ca59b102c1f352cb8116037c05752c981fa04b2963c2f105d21c82962c21306514b0e00680a2a583023446d528581fe4a1295fc015003a01ea95ec013003601ea7dfcfbf02394aee080811ca5730fd422c849ca31b1c548c6400f801e002421f885b01454ade21f80a2a56b01bc0398544a567476c94752b1876a0f42957c11f1f7f3efc08042d9808e0ebc84542cd859a0762167c11f059e0b6439052ad895a2ea2955c6c30c094aa625182969f5f0b547d7408f811e024433d52a78a024a7a952c4150296140429e52a38bc20f428c1c413230548de1009236a38b00cc8e252a1806604f420091c4a4871a5c921529f8296447a94ec0df1f3511d601c80e700f511a623484750cf51f2e36287caa5370d3c1bc88c0a3331c943d34bd786fa086c3dc4bbb86d64662524cbbb14922f5c2ac855b17c12eee5dd8a48995b32b494b92990aba2b3a94ccaf3252f154c2aa8acaa52b03e427291cea52703e41608110a52301d403b85ff0c89463e209918e8bbf177c173528f829614040964f99835a01143ec87df1f32205c0df827b03c1078e02283f90be61f7c40b81e2a51b03e4945c13d09c22ffe0898bff0a4d4a26284810902594a1e01280c2a50b) (ReplayFast.packedGroup 6 0x21cc5dd8a6f0d3e0a0459094410da54c9618b935e95134c9454494550d2a0caca1094570ec2406c2ca8a4b0d2a1ec49e7825106d9515e3a087aa95132a24992d1f315752a2699283770d7a40642b0904d28ae2c4c266815d15c62a24551842104420d3c6215457a09a515434a94210e821ecc1a68b13099a2b8c5448221289551563d0945396522c4aa28c7a12651513e7948dc9031a392aa15c4a5285550865948c74a4fb50841a5433f867e19ea8a4c06d007e00e4033927d22914f3e34a84a5279d513625288258846113a403c15d277e15fca258825111e0e7c4038f92a89710840ae837b0afe310a7e0c1251f8150de20783d6a4272a8c18b936115112d46142828116a117f63ce8769125e24c45518abb160a1d7c156838d1dea29bc2f48b210e7e08a41a58f810bf93bd61b4937696471e74394876915462aeca238a6f050a17a49098b211646171c39f86c1055a0e3428c943715120a4c1bf8ef49f830c4c7e0544985be49dc1725447855a0e341b490c2a88b2c4ca21c55115a14e561b387ad272951061a88a6ea72b2eec3a08367054e1ecc33393948bd30c5c2f451f5a69610648fa543f8d82180a9d5c281275550f620883d6a8770de41a78317234e4a6a909c6a70c1e1d2c9095435850250d2a1cc31726c150de7de8296a86b1ab43684835807e00f42f745e986b620d20e6c1cd0bd150ce2098ed69153496c45454318eda137c2e9542b88461afc34a848319fa2674a15844ea85f1d9c114542da53a121aa15c0a901560302a14c7f910d5509e0a4902ea7ab11449ea8452a84b3e1c37e5423880a4bfaa10c22306e91bf632c86fd0659507e304878a8fc700443f1478b8eb61cf4190878aa83b100c0e0541b8aa62c7aa0cc045008209d2a0bc48f238d505620e88b2a8271ae445944d98eda13648f85411809a013c303540fa7fe25f2a06c2810d5a0cc48ab816d074d2d965b2827b171d502e2a98b18a8131d0c860540786fe437a3f2c7e5093950160d781e8a8071a9c307874b0bed50061c690baa7ff1a742f553fd81f204429fdc60f0e961dba9fcc69b0bd54fde1bf935ea7eb183c8014f57871a3d5a9f9c22326b94fc60ae93be86630de41108330a7df1d944b553ed8d12174a674c72919d1484e9098ff696d71ca45b553eb878e47c29f4c74d0edd22761a7889ca2c302340b346d38c2e170c10d86850f321ca41bc86ad276644347fb84df083622ec3698f6f22c133a63a68ce8a7cf01dc8fac0750c8d1b4e30b876d11ae21fc45691f10da60f04247844a906b1a140de861723ea175437d8834a7cb0bc493b53e389261b329f0c6ab0c2e19fc1e3849323e2225644a86cc8caf195c46350e3905222b413886cf03be438a75ec1df06260c22724c6c10eba181219ac7991112223c46390430cb20cd226dc72909b538e620883ce90cf0f7443388d29c03392470047cb8b1e1f2a6d4cebd1b52063471c53df8cca19e413253bb88464eea9eec15d0842310a9edc285074d4f6601e803904b94f4e0ae8b1c886310c436845e989164f4c2f453d786a229da9e6c02527994f5625883d2a7a7104c1e753d189464f3e2118450a79b00a40b453cba32e05a2878c74321e14f263b189e4a78f49747d653c580ea01bc14840b181d202c2412d0df277e3ffc41253c38d1e22ca6e3c39f1b8d0ed61da842c9c9313842728f109c8b0e746e3cdc71c9205ec6bc4dc782ee05cc6e34e039b863912700ce0109be380a722cea31c5e06346cf4dc39b8639140bd8d76a783088c1538365069142ee1b290baa77f13342bf84210a91405e3559016a77b05ec6ba53bb89461222648cc91191332243068c8c991f185c64753b982f636e29dbd12924fd47d633f91f4a76b023c0575273a4e6023413253b38cfe185c8f888950d9d4ec607480b4a75f197c336844aa72b4e541a453ad8782112a9d5c6ad0d9d07360e6802c9ff700947fd53a9883619ea02dc05b10e212729d3c073174701dc0cf4b6b8e9a14843b84b5397462d4c5b5530386b64c0a102c20503d14e96075930ca747052c096527f81da067a5d1c28504f62e8a7ecc09b011a11425a9c28116a53e06159936f069517f634c873f1f0200fc2e38721232e0ef41db867b09ae49fc18492370bfa3f6293fc73f0d3249fc0ea83291fb204a42fe8310a74315040a58157060d3d5e7b9866f1ead4e7e342823c90a710f442945f98d620f7443385f8a73b009426b5005a00a17a47b285ee9f431a7412585e90bde104c7d05213a4261db27c0c5ef1f02075261ec7490ea230f29cdc6950d7e108c67e8483253a26742275399870616043dd5397870616043de5395a6de45b2059c08d016544367fb90011171097e30b87270cfe20bc3ee827911e6443412f526986a229a28b6c2a724d203fc7c1916d05c149a615391f703ae01d41059268a7271a5c374496b8d761b9c4b589e4a3f31c0c8fc53918c120c4c3b7538f8c121b3a9c6c281105d4e2e7538e7b02da372232ec6b904f6085c32e53898c2e400a9c3c6870e5a1752801c6ad20054cc611186972702098c0dc85d50c124cc425984bb22f93e5625a8f94a70b19fc30b887f115a47c421c86cca70720bc3a4839b23d51976210865d21bd4e0634b822304bd4dfe9b791d0a3d7185c8b1d1630fb920be354867f0fba185c8f54355869e06f41aa882f1139)))) (q (q (q (ReplayFast.packedGroup 6 0xf94a4d90b7227604ac808542b8442504a9cdc55315f9459ea15939a902f23cc8804811902e20448b354558afa14fa640c73d19022c6a7aac63d1ea9425636187430e7a1c24381858b15220f9429690949e7315f4a2a4c818e7a1d0457e85531689317e35487bc90cf1d4c4334c1398be304c2a88c80988f182c79c4be997d2155462354e5a67a538e07884c0a9c3157456b4ebd86a60cc481e919897cb1d0c5f28af68bef238c44d88e5114e1d2c391870b0e0617dc75e876ea8070d4c7b850a58e461c24852535b881a08343234fc18dba19ea798c1a31d752f963a18b150aa62f9261ac2971e61264e863835104f6264a279c7230e0621d444d84f31f821dc25f2c7410e862cca452c15b277d218647988f110fe226c61a482d8cfe185c36793b3117a137c44d8a84892f2394456900288c72bcc38187cb0e861cf415b872315f62bf448d891f15ee2b74355882d0ac21634578874d1506108435586170b861a043c99389050202ec1bf88bd117248549d9889110c2208c32e831b08c64e1c2328275092e2f92416c6170d021c8c3858703105a2be43a58a8327120a0445e9215114a0c4c9ad94029917183c3058c8aa9bf18c437552d18572407261ac7491869411e3628482a02f102c1f54fd38502405a2f3c6910c624b447e985e70dc6411c3c354dd87063b5489354dba25a465296bc41725ad53666ef81731cad535e18b872b0edd53563a88808a9a71d243db54d190a20a041d354cf834a2022a66c383158d2f960f68be4a65b0944996533581c64c8499a80c4a9973c1c6ff84e31dfd046e0a6811a9e1f0e6478754c98ff60452a63c4a50d7e407aa62c8ad107d196634a8658a98703dc8e2547d883e22ca7b8c3891ee151362e3947c9f03089c7c053d786a64f5a9c6c381271945262199148a813171ca0451a18d2a5132883c689220d0b3620c91a0836706cc166521b8e5a486a843c727210d3e6601a8f98a3df1a24306910723de21e2a60c1392389406632f9018a97f163480c54bd8e06406aa1fc75d287d52ee259845108aa46bc21292e523f9196625986e88667222444788c72086196419954b9891e11428f4ca990aa22a82325c64b23d152ce03b94b2a96f1af48fe50ab8eba42cca1f856121552ede307860d176d1a6634c8834a96b18942f54e0d89be3832a59c06f098152c630b8b349037163440d54af84420cb280bc683202d52b61a98b48a9371d8ca4d54ab880a0bf2a54c6930f61529e1a78a9ca94b0d3c16254a3869e2ab2a50c6a90d9950563459414a93f19b42294a858e4e2a129bac89b0e012f7624a849b17b93dc68348f7126e952763298548a9370f9428d54998d6a15f43df5497a92a055c2dd54958b764d042de424f8482093c33d549389661baaa48c4b30b7943ae2c590eaa91f154c55c4a8b84462a2aa46c0bb21dd522e1118290839b1a443a181cc9e23148478854898c92428261ac729186951ee35d947aa2931a548a451f78d7642a28a4c03f007251348a443e3854e0b9407f91f6877f0f8c1df5487807e00e422954858a8a145aa41c703180d51ee348947aa8f30884a3c548186ce3f143339216a7871e6410d841d278540763a4901ca8ff130c547539b894a4e6aa3ec5c90c7a34a2970cfbb061945ce04692e089b30e1c35b822122e50ae630b867f0e921ca447988f109b221fc44d85d505721dba26cc6170b861d243ca872911e623c443f889b09b2231a19ac15d0f3243d419a883d0cae1522a3dc6250dc951e635c841d2001504e2109412a8ef1d84a3ac7c70f921b142ca54738ec2301aa38c66f04c51bb635b86eca8df0a7c328546d8d2e0982462c1a51f0e2312914c6b5245151ae30688c8a14b442c8528a90a8d31a5c13148eb86b2086c34688ea9907185c64150a98e9a14842658875113613c48548ce8a2f7038406142af855e45eaa33cf271e561dac786546581ca4212a31d34327621ba2a30c75f0e41517e5eb881896432b441e38b20a8b70c5c3a4945aa23b1a3c88e41cd906a0732168c2d10e4151764149406a88b1d2440453eb807a00ec172511d8d6a10748ba49c38d5a4eca404c38128590a8e13d911c85431d043d741bf8fba270c9f5401185460a840088809037d31862c38c608bfb17f4a2254598d7e129437346518f2a194262acc55119d50b635b8fe4a8431294a1693ce986b185c8f884df0ed917f62fe94530d3e516461a921716562a8c5898383062e1d2439491eb16421cfc890945c986b30d459294210e925164a298b1315460c5ca2f836928b9517e156879b273223bc7ff945d044648ec1a4932702b64efc571545d89ba29bca2dc35b11a95086a2c942128a55166a298c351576136c551884d8d3e515a26dc37d0e921e5426d4701907a2132328c6510e02231c821884d91e2231226dc317053e0d3c42684db0ca31964328484d869e0c5c1be883d109a23c489583a502e2449a61ac5fd165530a661a85890b0230a261acc770afe30d2a2ac15d22064fc2a20cdc902f63a9a909cf271e42138c7044c758d1a0d7c85040a580fe032c0524bd1881a144a591c7090a352a2628a851309a60fa2369c203052117f654486d317a22c945898b290e5217f42908b2297a32a24369921316491b4ea2a86d317a22ca434f921715752f4663a8bd128431a7c90b46d395122c4c5928b2909ba) (ReplayFast.packedGroup 6 0x4eac1408fb3117a22e49d9882d1122226c41184df0e9617543ba81f71fb606b4409915096bf320423194eb0bfa17c438180b908c64124403c55315c117c62f880b90cba0e341bb8c8108c653ac2fe8be50e821c0c5c3880718ce02e46408be50e82163440d90b3191a185c5bd48078b86201c2c6881b216632345cf8abf0cfe2d7a5c3d049184a30dc5bac6c1116117c605c865d071a0ddc640846329d617f45f287430e7a1d0438185f10c1a41245ba8b87184a2f0c0ae881b0c7a058c7464b87900e163440d857f1ea9201e2668bcf170e08844034b759902118ca7585fd17ca183405c865d071a0ddc3a08b7518ce2dee05c8be50e82206c63e8b9117aa19fc14093ab04423fac86f4b7581721c0c8248741185d2d7e3cc8f928cbb1c0c05c8c8108c653ac2fe8c070f962f943a1873d0f923fa42c6863d0cba307c5c18c63017618346f08f3520fa0e148888bcc8cbb197445bc55308c5197605c8c8108c653ac2fe87030f9216342b08c070f962f942e18741170e319c6368c250f2e19fc79c8bcf28022d7c1bf865c8fbf1af480f44638fbe118c45b4a83915a4e2245bd4f726a9118e2318a83178a2a0c64087df116e2f9434380b90b860d4c8cc88e511ba20a45ba8b7b188a088468286bd17c2087ca034b7591ca22b45418c810fbe2f949c48b7a9507118c5f28c810fbe22dc5418ab496e7133c0ae85489507170c3c9868706a64664472942b150522de45b80b90e06412460b48b797822dcc0ae88b716e92dce5e0846316d922de5f287df0d0e02e464087070e0a1c0c36287cb06ee22dc1a9919911ba3e1c81c82150aaa2dcc211867b0d462d325e0c46301721c0c75e904917813af65f287df0d0e32040ae8ebc916f0d6445b903d130d3d568598f549f2715fc79c4f858b86341445c896a9e730574210942b107e222c61590f49cc30a0435692148ae70e142b9819d100530ae37f8548900705742108f9310063ffc7b785490dfe3e9a164c74d07ba1ac4164446388c62bec8f980b888c71d0457f86c901721d04994838d08c502e605c8c2b160125ae355896a83c7170c0f14d058f3251e2615c74101722d2405c941a97e7410c1964b59a4622d625b1c54b0bf92d7677f85d11d992d6638387050cf6113c04782451f3528be3a6908892d31b0488a48b18b1a1f12430c7491a0902e605c858101721584640874917ca1d0439187090e0621847308a2f1462161c2c4838318ce30bc5f9896918f5218643086b70d5e2e344588c810172161c2c488610d4a1adc57085750bfa15843819411170625e45f94861990222c405c85750bfa0e0c2c485870e462f9434385610e921d0c7f290a118ea23cc478835310fe226c2ae8ab9286218345ac886116ba2b82430c86117192d7638390a50d8640245f64b5996ba2d6479c8b6297e71c2484a84ab29cd218634385610e92162440488f311e221fc44d855d10c250c43068c2b17e6459c63c4d05a63e2a12164c60d059117de1bb85f687231a1c3a486a90c2e34144c3882d07224e0a682c6a90e92239447188dd115a226c0d286cf0ede0e543ee496b8c2e4f8a4b4c60d03f240341ec88f10a22226c85148e18d7e120a458c0b9114b1604579462f8aae2b62279c5250bf9078e3448d04817318bc5f28c8103c622c43a08b410c5e32040f1874901721edc35b84dd0e821adc5c840b9817218bc3a08b1c817323bc7ff88f1113623cc43f84f30c5e078c640874917ca1d0439184cd01722cec30688e081731d0431781e3129225142798cad11de3ffc478889b11e620a443f8c8129d617f438186bb21521ea458780b921d629dc57688a5278113ce31784f30e822b12470d4310c9a1a242a4815b278229da458c8612039210e43f889b286118be31781e319021d242a98be50d0e1c8c1c187bb11e623c443f889b2862183458b462f8706078c64087490aa62f9434384f329d617f439187070e061eec2ae88f311e223bc430887f11361f3c4c390b1069a2ae4a188609150e2c645678a6d0d7627949e090090c5e077c570827901762382279cc810e922f9427988b112d232043a0874909e6210c9e9896a9e73162c852496b9f0a2e424b4c7410d6e2a4a279cc810e820d4c1be912711e20caca7581e30bfa1d243da838f09e62c3c9e98163163a39fc79c858b15d913ce2798c80919b12ac4b544f38a42132c27941e399021d245f287df03c622c43ef835303c7078c55a48b1930e23740d294f083c7078c3efc74115fd18be9c081b909661a5c998866d275a1762316c741195902e61c18c8117ca1a243a4873d056e1c8c38186b7042e233482081df01722794304862f0c5a1dbc3b693ed0baa20440a1831907fa1f7a10fc2790cb1078e6408be50d0e53ac3a487950b861c8c383870529e623cc47888ef10fe219444d8fff0f9e261c1a6838325324dfc858938314d22bd4579891d1236248457d93c104461a8c259815b1ff64c9c7ec802d15ba041435a8421116215242678af112d22be435d933104f21ea40c980bb043e066c0cc839d21de23840f1876e92d332043a48be50e461c24381860d0eda14744b454f78a9e2bcaa75c59d29d553d61ec934ca9e7487464054f186fa1eeaa77c575220153b63a88b0ca9d71d04994482b90561ef2a74c66f04561b8c01592e4a9c3058c8be822304c52fa6a708be8a9cf)) (q (ReplayFast.packedGroup 6 0x2dc247848715c22e8c2a5867107b219a405b848f090e2b725d1c67107b219a405b848f090e2e8c21e842f193a171c2e583d100ee01cc576923b016a067c6494c9d8aaa2b825d1c3d907ea034424e886b0ff219c433480b7091e121c68986710cc22e8c2288ac897472e8c05b8c9d19ae45748cf8caa9973039c65c4f979a523e5c68d4d118b8e267265dc07724812e8e0738ba3248132e60aa819e96ab171c2e5840f206d295e52b8b54948b171c68685cb202a0f4a274ca45197613a42758cb8997734442778cba9eab051c88f45cd809604142e64cc3a48201947aa85cd020a330a8f6c70f0e36012c02785169fe703f47f9517780424732316d25f1f3517362e685cb007218b28b8c08101aa02828b3c07f0141457e21e80a6a247039c7d6510d81c23eb287ac04503e61f62878c25105253286306860b167d3276650816b02da32727f7c6cf1fde1cf279cc70f0b8e17243838f390f0d42ae03a819e996b038498c4ca1996a05fc6504db185aa36c2854cd291a1a174467050a5a57a3e6a851c66124ad1d0e20c82110e85425618b9204a113491c657507b82a649fa83ac74b2645415610381e8a083051c93f503d8b6a47b281cc70f0e0e1e2281bc44707a140b60ce8b2a9a3b34744c350238b9217349b29176a03f10648734ff59a2634327f5c5c70b923f6e03980710c813e9e2e385cb25c93e5e3658cec9f27171c2e6824b1f1f08240eb4cf59a0233d41ce8cd89eab19c42e386610b96103c7a6c45107a9002609c80d30382409465887e70ff61574050800926d53ce63c484191f993cc620c86409db74ad475ec415098939867308b26911b1d9c1c6888c9d2b2d1c59a860d167916fe2979122859b191416684170b7d39862fe8c509ba310544f885449913105482a4c819dba3c241198d6298fb3a546a082331d3931ee2fe8b2698cf1a348cc4c639e063b6c1198d5e988b49f41a24a018bfa280261bc361121530be2d585a91e99309613d82851301307ea6788ce982f18e431d807a97071c0c3848b82980f483c2604bf7894612125f6cdd908bf117c7a34be59e9e3d2422d8dde97c30194030853c979b1afc0278049084640b25e2c6b529a52f068308ec0973f102c20a848284eb0a0413a9434970f085c8204b838096013c28d438b8ec241220c9c38b03252dee27484ed1cad2de605780b50d2e023a5b8c39f07323c7a5b1c6790cce521a5afc19d1d712d6692e8f9691af052488f47d5a5361f549be488b86f615fc401842104420574a258549073e517444548c98d6e1d0245ec6a1206d22de3b0888d8b1a1f22444c16d1ba121b68068ff511911c0641987008f7f1d442c387be90c7079c8af484f8442437c6738f5c90871a1488648398f321e9c47288dd284a50aa413c5c30d0e22344c34813a53653149d547438b92171c3214335899e0cd23a0c8390e821bd48b847419fca1bbc41c473d8d021e9a37cc08f01591bce72581731b9119560d28885099e15e4a4e8a8e8ca70da43d6464986ca4f0415390f124c641ea316c08d0059161637f86f90de60d4c1be8649291219543d3456ba95a2b1a290c0b9007a00ec17144f196d215aa231c0b928910b26303935b0c0909d642783a6843f40f4a5740b988c60b242a982c91902118c10f852109961d3405c8be50e861d04391870309e209d4304861719121b04302857b0f8e077c85590a906ee21b4413883d1112233c3b8911517422f64110815d1eba15241cd86531fc109d6278874108c6320410f874d0e4614843b688cf10da23447ff88d7115a0b2426580b90e0615ec811858502b606040bf815d04ea152c2fe90490c5909d63a084630592320410f8521099602e45f2865d22222afc5b88bd90d820a0413a462da2222f0a2c2d3bf0a92152c32685fd209230e49d58b7889e318b405c87030e46320410f846305921af480d8b632092158429084cb0e9a1d0c32c91fd09660844304876d11a23ffc278841b084a1524972815b08aa03a414882c908c61d049e08aed27e22b12278c6bd23fa196425986950e06301c38387050cf62d64972802529760e3412294e885930b2464084630bfa1d047c742c9859202e4381904915c10b266408463043e1484265874d01722f94391873d0ab217f41648585102621d444d84f10eda2a141ec8609287e18b4a5b8c789027118c5f287231902087c29082c9162e02e47f4838d0e7a1c8c5f2868711c61e9c1a98ab88e7b204c3a08a55043e3204231873d09ce0a5c2908f30902702e4409872317ca3204231821f0a420b243a0870318f616148fb882710c6301c1bb86bd23e62f545c882210d7202ec86f827704f2077c32c860717ee0f6483a481397ca3204231821f0a421d343a08c7d0c2e19fc54288d7115a4eac5c842758d7220a4432827521de077c1ec915e8cbb1ac498045f18cfe185c730421f88c602e46408be50e4653ac2fe865d071a17c410f88130c2e154c3438b8316de16341a990b3130e2e3447288e30e96210a409c21f190217c423194eb0bfa02e445b8b8f10362e0a10fc5f108c6154c4098c8108c653ac2fe80b9043e206c58c421f902632042f8846329d617f45af80b90cba0e341bb8be50d721e4c2e18bcd18ca08841a986bd0176261c4728829282a455c10f8bec90272d7c35c8c810be2118c5f286870cba0ddc15b87230c2e) (ReplayFast.packedGroup 6 0x242a0e6c98711ca207c24582170d16278c11f81bd13210176449848b085e01744d487a11a41017602e8015002600640e649a993c625d449a8381054e148418980b9007600f47c1834d13c6347413d895a912700ec01e8893017226a41b28f829353224c01f90cd09161a2c4d48e3312de26d435b83810e5a42843a48cc5137938ce245868b13c6403c464897493530d34688489389161a2c4f189a9216245247198353112538ce34b8e33069a49bc111835d131138ce4f1914921621adc4d4848b0d161e9c85088dd0e921d444fd81a51c66250a8a4c731132142c64f189749353278c8a4448b93c642c424593ed138e256c4d49149870225d24d4d3ad007a00fc4d4868713221cc450287910bd64ecc5058609140e1d2492849a9932200e401e873113524c0447787cf0f4e0d349ef914893531e843a493ad06de282a245d0b113c64fb401e803f275a122c4ad8d11069a0d944d48687140926a64ba8a05135226ba464c221119142c64f190b10172271c9aa8a050e5a25d41af827b070223ac68e89af06260a9c29050b18d1a278c9f6897513221adc3988361070242c485088dd27d61d440d28e3313f54fb64f18a08a7d726447ba88dd034a282ca228974a7931a449d95301807200fca168fe512e21ad48d0897293c74c044f1855d0ab231ec219891093c700e401f93c911ba06944f1914312e646842ae8970a7c71a5c1b753c98aba1cbc3d090b1275a0dba4f1c6b70f6a38cc1c088090f7a1d444f1855d139538ce719874f101138ce88085810b1228a471989e6a76700f401f94b4a75b1a5434b8958a71329044eb873b26a94e064b3869912bd4d5601e803f0d3617ba998d0530f794c8e1c18c5ea63f1aa436753018aa628aa95ec6a1244d4a661e38efea4fb1a4c91352639dfe10ec6a74ff3807a00fc7f9525f807e291c3c88a58992f010c64b52578d2217aa929c55312b94936688898ca48f0df41aa52418aa224aa90acf750f4e0d644c44d158626345289cc04320ed44c66b28f4308763d427d3cfa708a5269e2e189a6a19719f43438681106a290271bc18702fe38da840cda7030635ca81bcdab1c7605fc7335001833a3a927fac353294538c672f91311c6124be0ce892e9fe71cec8654fa7884613127a6c03b007e38142728f129c030c5c7004d2186e6344268cc9b50d3226fa68ac2a50a41287e2e1900110323ba250ad0810ee927e601e803f0d3634524f1c039007e468450a89e30af215dc4fc49e393c6287a68ac8350bd61cec32249e38afa278a623c493188d1a6639f869887130e2414f83572911344605c82a527d5335e1a7946e93d316042c489e88fcb4be422d87e488130394204846f250e0fa23fed1390ffa4a4a5bad14701724aea5b5c79b0f3e0dc253fcc7b15e917c655a85f11576152c55c45f181722a5c3918cd715860c5c2f8874916ea15843a28ac50e7e2ad455e8b6b156e162c5598ab9178a154468a82b9156221e43b78ac10d3e12cc55f860914fd2dae3a4831716d6233c0d28d0d90121ea25bacb751a222adc66b8ac30be21d2405c8a97062e1c8c38487030e7e2ad455e8d0d0ee221e43b7851d157e182430b85110a2a2b044ce8f8b27920bcc7004d0d8e92343268ac8cf034a4e62688ccd7158617c43a480b9152e0c5c55a8b6b1a1b233c0d293991571335e39c8b75958a1d16a478ab48be32b1c2f886bd15722dd455a876901721c1c38285510e8a2ac43498cd71fe12dd639f8ac50aa62ad22f8c0b9152e0c5c56387230e062b042f88abd0e7e2b1455a919d11c6226c9fd8b6b157e2dd455b45f1958202e454b87230b9e0c5c3b48ac70e8a34342c68ab70e9a17c43d44d0d81722a5c18b872321662afc3a585f103c9335e32c86f92975334e1288374986311ac61845178e1e1c6c669851699ab19c4330845299a710249264c318b92172c61846e1882e1b82666c3f5204917366868d130b99331e3ec87152585173668692530b992d5610990268b9b34342e385cb0cc217343388f4c8b9b34342e68b55032e17046604cc396762be42a98b169983198438387ab265132ee0258ff29017100424e880b0a4d329e27682fc992734846608d14948b2c3c2a98b028b9b173466c8d0d194e32ec8eb4a0d80be06a22e6cd0d0cd2171c2e485cb0b9a115c7e48a0d24820f549728d13081e324c52291fd20a24392649cd1908b63452506c5c908ae3f24669845b141917362e68d0d24a6171c2e58d0d25ca02dc33486711a22121c68a86690b8e19842e48c928b9b02dc68686690ce2171c33085c907b217347d39253090e3464649cae719262b92655c0ef033d325e09894c29747051c0d346e18b8e17243704a0da4a63352370c6e11f9917361ec83f51a1a2e8c506867107b219a405b848f090e34342e386610b92172c5728ae70b9a11441e88ac9082610f464b8c938c161b8c57445cd9a1a19c41ec8669016e123c24385cd15c2172457385c715ca172c1ea92e515ba33342a9860d15da4c6c57545cd81ce19c41ec8669016e121c686870f0e364c3c2e6917d24762bb47fa8fa70a2e2b7456f855915c6330c8fe84ed20a243946904a0d8ce219a405b848f090e331c6498919141a344c6558cd709c22b72649c0d1091e19c42e386610b96114464983d100fe10f405184110fda335c43885a709392e8e33883d90cd2))) (q (q (ReplayFast.packedGroup 6 0x3bb418b890a843b087418b898d078e264210ec0391a9210fc488408780d601b4323893f0c2e3c2a02ec21d0d3224d448083c30502019c0358087053200f401f862304420e0435b805d27b20d343dc88b90cfe114a02ec9010c460f0c140843500ce01ac043829900ba00f401f8cc509b24e044a9867f16ba204a311c435198a019c03580870532087401e86231ff22432311c4d912020f0c140843500ce01ac0438299043a017401f93812636256c94c895889b3087434c8907126a0f0c480828100ce01ac0438299007a00fc5ae881c891730945ae44358786240421a938d0432087221ac06b010e01b410e86990c8e240459f8a43070210d4527848b1012317c3a88a1b221627d42be8a2c8917021c59f89010502087434c8a4300ce01ac14c803d007e19fc47988ad08a72d749d544358cfe0e0435b90331fda40321e1c087127d0ce61408900857b0c5c7784271807a00fc41a85ed0cfa4e3a11ec43d1df908ee05c8f82847300ec01e82bd057e37e2115c03b007a3b441618e04842b0a7c26c4087842a240402e833904561d2404389a51a220d3468a88d4810f1a6449a833900d2019c035806d010e0d34688890a810f24041c086b7042a08ac3a4880911e620a45c385c30d123d8c043821704f609c447b8851103e1da419c822d18420e9c11e823b019a00f401f806b00da3bfc5ae84351e16028c40887ea8457250c02e890106720e0410a82170d6e09ec115880911e620a413883c328322e1c1168c21007600e4017803d007e0d841a68ecd1bfe3bfc6a78ceb11aa07dc11c80cb00fe04ec7b1843501461f9c3fc880d0382045c1e281c284570ce402e822b078733ec52d422b8e9e0ce410a822d0d2608ac9058cc5133d08ae34986990f360ce44808381042a085c11686b70026005c5218a4f13421a242e486bb1a220d9c1a689bd04564ea48ba4339842a08b4610890104f60e0410b86b700ba1e5401e835b28b60f0c3a784530f361a64349848b1486293c34487d5037a172435d8a1f137a3b1c764841b067219ea245c6930d3208b4610803d24163b340de8a3e88a71b2452d8a5124be24e49be81df1032208c4bb43c392020854a2d86c900ba2024479881f26fa086492f8a5a84331a6449a42159202017410c83c308a61a4c245821524de088c48642158432017448083c308a63444349938112a62594393874918420852245c8ff04324f6413c8901070e1adc02e83c308a6344424589a10e92202447988291fc2077c034902f06561a4c3da87b30e061c2c311448b84f224041c3821900ba0f0c22986990d6e0a7c902834f25360c5c26c883f20861d1c3a8874f105223dc50d8a4f22ae3f843de81df13ca402c9a389f508ba3c92229c96714b64f6434b827924de344411189a5212a26fa1e1c21900ba0d849f1896686c31a4c14ac7390f65086610c821d80ba251a10cc219043a49f414a435780d601a4194803b007e26f44c48e01135d0a561b4834d12020a5413c8357137a26243a483170702414ca1642958d262f8c304829506af241c480829f09b21d244a14295920201744de8d1913121d243938317183e1dba10ec693043a489c4b2421d9202308402e93810432254c39a86930e92085618b880911e2226c10a42198d260d3448086b700ba0dac1b38c212702403c4aa82210f72233c1528cc50a42259418987490e4e08563b788790c1239a44b0410f80ce01ac034806d1205017602e86c90d5219ac464821511260d5c4ba845312da25447ba88e5115a207c43f836111f2019c364806b052a1a0401d8039005e00f41428fb3238e26a4304821d04320e444be81bd1ed6350c6fb83c325b2043c3f144538d92224c4a880b9198a4d544c1897d0c2e3eca1abc215055a017433588c906ae3444290834d06261cf447483810502345a1c8c03d007e4fe21abc66b00ba1aa41ab88c9007200fca0b845486af0174364866b042a224c4a98357210623ba1abc05d0d9219ac10a889312ba16048804215842a0174340839106ae26bc2a989b086b31a8c01c803d007e0d621c8c21509160e26034806700d601b44854359a7be114a1abc357047d08561ac866b11920174354803f12de254410a897d1fe643344c1896d0e920e2210ac9750cd6232402e821512da33141c88982842b25bc02e930b11ba3e1c14f83570cd60d644a886a30d92019c01c803d00d60e0c19682150f410d6602e86810d5223ac4b783590436403c3a049a9807a00fc3678ee90c124fe44be48eb8cd6232402e86810d5200f401f88eb04fa122c4c49215104223944da88ad0d364e3c2f548c98e461cbc39693551409224e0338039007a01ac35182230f430a64130466b8f420e04449866b0aba224e46489a900ba1a0435489d90e921f7485088ef069a224c92649a98e4a1cbc50548c980ba331467f898d112623bc62f85811399224e841805c8f4325c42fbc55d12e9122e02e86810d523314688834d047e26bc4de872f201e1d24850423f870e23220e6c681007600f43668e171dbe22ec16187cf0e7901769f6848b0d16278c01e803f112601748a481cd0f221a442f593b31322282c4ba895b0bde182450383611eea1d2435b85f721410736480889313c6256c02e89e3140a01a4033806b00da30dc10b86b709161e54034806700d601b44c3882711ca21fc0e684351ed6) (ReplayFast.packedGroup 6 0x28f200ac6c50712005c035835d04721d547bd83350d02467447288e9115a21441ab83a3074e0c4c0ce897b23fe400c4d98609005e0054a1f81e886af0e2419a919d11d2214411c8f7b06ba019c0358009053201a401d803d034e0d5c0ce8df31d1e0b041d5435786fe25ea19ac2391ef60e241ae8009130228e41ab837f06690d5e0048a3900ce01ac14c838900d200ec01e81a7033a37cc1608e8e866b34742ad938884730e24033806b00120a64034832904720b1e15e8b3e847301ac03483290712019c004829904720af44c142398712467446e8f8725364fdc3628389062e44544de422b834e1f320b3c37127b10056034801502cd0026483805d001225320b3c38d0a320ab495c830a805f1d841c687da8013059c0358069065208ac004898306ba00bc521898711ba3e1c94d91f3137900be0348015002e00f401f806b0d224f242f78a0b03d21c0c385830d025a206c2ac8b2680130d74398806b00da0c5c11c85cf0d0e261c47288e310fe20cc44d83350c12190c3b79107270e174c3ba86fb0e9a06ec1fe82c709c6261c4748851007200bc6a890b31fd20ddc1d286f70012391c02388fd0a1a3c5219ac239062e00f401f89c0847300f401f823924ae08e418b835d066a28cc4be806900ce069c1bf819d1d3e0e944258f6f25360e344da4335862e1af401c803f23fa3c4c6a8843f13a508e618b8067002601ac036823910360cd44be8643216a030c84d89ee866b00ec702803f1e2601a400a801900da4f242a083eb1e32138c09690a713f508e61ab831700d2019c0d39000845701ac03481670652021c0338015002e00f401f806d14b60c5c1158a470d224f2450785ef03d21c0c385830d025a206c51e81a70a8a13cc0ce8ea08457059c0438a5b062e26140358069065208ac4b3869723e626fc11c8be304f2481211cc167010e296c0358069065226148f989bf069e4a6c41e8609066a08e450e433591361cac18b93e88473021c4c2837900d2019c40d904d147a069c2b9422b807a08b413d81bd18423b120b3c08700ba00fc3c8816714ba261452388df06de1a5c4b387d5071a26fa0b3c08700ba059c509855d13be1a541b74167807e1e440b38a050aa628920b3c1670bee021c1b7869711be08ac929895a84571f542ae838d135d059e043836f0d2a237c01f8791275a274c4b887d5071a26aa043c08700d6059c0338335053234440348361065200ec01e883b047208aa043c79b00ce01ac19a82990d26059c10e8c2124761af44dc808706c20d5c034806d0a8a3444194822d0d3200ec01c802f007e266c4d088fb132214947a68f3f1c2635846ed831906360f140659260866b0cd41e18c2502ce00e401e84359de6353c11b8ecc87870cd40b3808700d2019c03583611a220ca40d3905b06b6241a19ac167007200f412e88fe82cf059c19a4357940228ea19ac33506ce24320d4cc25050225420b3c087066a00541b3801302ce019c03481a9125e399c0ae892a866b005c03585bf03d210d41e1834d010e01a4036854506ae0cd410c821d209a005c03581e90ec201a4194801500261c2c184837702d21364305896d062e114a19ac21d0ec201ac0348329002a0cd43d5870b025a0c3219ac21d0ec20054009865f0d3e1f1c3e2863506ee15840b483348c0f19fc7c245bf843a16fc82686228b7f10d41e180870b7e08747f483772166158400a801302d2165430383350c69181e10e8699007200fc036869f2342108c84b846b089d16fe0348067034e01ac19489b3137a16fc4c4433580d2021c036854300ce069c34c8607147628cc4cc8a21142e1c9c14f874d0669181e03580690652181c516854d13b1181e303854d139605742918e888c6b021c4bd89790a9a25c2311c21d1fd20ddc21a806b00d20f0c194834d002a004c0b484d90c4625b44b78979062e057473c4623802a004c0b480670182182c4c4909d1359182e0348067010e069c00980c10ae6266451089eb062e057405d8d8a8ae7181c88c85731f0e263c4248f688c0f265c2dfc317200113660438983137a2c9c4fa85731459114e036869900d6190c4be898312fe183478e443580d601a41e18329043a005c3b09115055a0e343608634878708741e18969078608741c6801700d607a410e87550e721a643cd806d11be43a43e386410cd21e149598433855a0c421e1c739043348e41b64087810e49f410c808726361ce434c805d00ce0064035806d0786284c4e38a090eaa412421989e10982281c1f486410926182c2df8f4507ba27ea1e1c05d129a021c98d8755209210d41e189710aa225e221ac9c50aa2279a1e1c06b0d3201b404387390eaa10cc3208067263641242608219007e1ae41e189cd145628a41e38c468867412400a801900da1b048598fe90b1a135c1f38fa505f2181a1e1c4cd010e1d5410c931b0e721a6400a801900d601b432087850b7e147426b83c30ac215444eb89cb12ae27521e1c7551f9e1ce43cd87c521d219a496342198d32021c502931b13a61544512410f8172480a043c219021e250c033806b010e0a64219891100d601a40438c2117760ca4033829900ba00fc036894d123a241c40d83c7062e15047888924843b01744a64087923a021c140893f0866490448840878d3201a4033803f00d601b4043869308661eac05c8329043a)) (q (ReplayFast.packedGroup 6 0x114c79981791bbd114e0be817b1ba50fce75383971e190f2e26784f521de219443b43c58d3e29f20b4c049009e05a4242859712620f141e5854f0a9628421e5c9ff0ab228c21e2c1690092013c1e180610096019491387ab0e061c24a4243c38cbe199424343ab89ca03dc09891ce8723050409f8770834f1d24418922882d316644a789e9034e288c4f689a308420eac1c883c30a7e23bc7ff8169009e012c0b98e4f08b639420b4ca23003a006c024804b1b0205ac6cb854902d213242678a1917063dfa1e1c049009605e40ba8d808757018450641a780c2017c0d389e9123206741c8c04f00923ad46d3845b1d5d0e262d38eb486ff531c5258211094a1a5435f8423279e112c07483c10b9a402414841ad835a1ff21b7c48108f619ea171c0b905c50d660a4928923110d5e1fe84df000d08d611a91708673002496b43358062331a196cb3316922d049c68a9286472fa460942c786ba0d7c53042bd875e0fcc1e542ab8062032c3eb427d862e045a13ac151023e02e48df84110a824b8c3bd92f7076e0b3a138c32322d508aea3b8596844b4d0c0578255011d087603980710c89078618390f7061507363928731200d06a60a88b7482cf0c8405c82ad20f20b8c1b28fba810f03bc98c406d8286037417e406b80d63aac1ca8ea480d70e8478740698d460894054826080cf02e415582e480bb097413181b103b100fe004807b02ca08443c3403d801203c42fd81650f0d00ee3488631266d00e69b2830c803300240258c70802f07d422e826b017a1fcc40a81e0802b00dc21d83fb2115004e2c783e68013240400480131219002600b80090072006401f90cd06f2088449a8009054a148418980150e4a1a5c1a989871a3a238c46e827911363e1c19686fb0ede18245f140178072006434b80171285006649f8019001234441a68cc5002a02e4865803b002600fc4aa89bb137a43348cc89b51506239200cc28106f200541a98221001202e48658019130e1e9c37a872f295e20fc4568a09140a1ab4138403b845a00e60098009010e348200cc00911ba23a47c38851065a0e8c14e83130a41004e02e894d0ec20e3401c87cb0026019c0608019001202e401d803d1f060d94610806900d601b4481891706fe4c4a01cc00900ce01a405c803b007a3e0c0cf8365184200e447f892f18f9006600480b9007600f47c1836523e630940d48962802f021c1b74015810e251a004c08700ce004c01e806b00120e2400a80c304ea0a6400b86090032261452c89f713b60e440b38281148e259c0de80bb1b59006600b860900ce01ac004829904ea087400a838900d200f401f806d003225c44eb89c50502467434088e5115a50d424a89cf039a274c2f685eb0e061cec32f88b1065227642a0905e839b09d400c800913ae25c4140801700ce01ac14c822a8033005c304806700d6002414c803d007e0e440b3801912c625444af828116b9006600b86090722019c0358009053200f401f8019091625f200cc0170c120e441c4801904fa085c00a919d11ca2084414940713dd00660b380170c120e44033806b00120a641c48087007a290461283752605005e033806b00120a6413a838900d2006400b89d702ce258c40e8c2527120ca416340178032005c033806b00120a6413a8389010e01a40368281039a276c0b38967103a291c4fc862706520af452d416780ce01ac0048299010e224c0b341cd892e467200bc1cd002e0ddc033806b00120a64009801501860e24043803b007a0a046de8dfd1d960b049af8ce2839b019c0358009053209d41c48039007a275c1c88a41103a258c3518b6304c100660048275002a0e240438985130225cc4b887310d563ecc4a8889306e20d6200bc21d0026019c00a80c307120024043801900da3fa41f48017130a26044b987310d5637840e6845b1e95005e19a801700d608747f481e90672019c0048299002600540618357050236f477c826f1dc10d5e033806b00120a6413a821d071200e401e89d714822cfc40e875512c61f1c35189fc866b005c035821d1fd207a419c801300ce00540618357066a37821abc389010e26144bf907512f90ce601e803f0bda4db42f543359e6a09bc77542758012019c01c803f00d60cd413a829924c509d600a8275001227cc1408972866b005413a800913e625cc1408067001201ac14c80150012019c036842f09823c0a13ac335001226043558389010e2614398849304ea471c4a8427580120cd44c084930d56021c4c2868b083a019c0368015085e130410e8389002e00f403583390ac20eac13a88e510ca22b423086cd07b218241ab943f03d225fc2f98ec2875700fc79d42758d161cc43d3843f04e90d5e01e803f0c121744a07433980120cd44c0849300ce01b400a842f0982087400c90b307d20ce422f8f4e8673004c03380150186376219ac009010e0cd452c855514550cd6033806d0012005421784c109260024033806b05320a047814275807600e401e8d350586351211cc679089d005600a821c845700f401f8b5c802b08ac19c80148457002449f40158012021c00a8a59130a019c03582990d8a0e24034803b0072004c01e803f01820dfc115858f1ef64eec1948a5b13b60c5c3418eef1d8a37ec7768d491b6e0b0c21d817b04e908ae0438067001201ac14c80690456) (ReplayFast.packedGroup 6 0x3674716818d1d3527a62d58f0293cf1a043928fee93c739dc72189e183063c224efcdbf1d3a05b473b49db850a0a045a746759f4e131a331c6630cea11424ecc9870e5a326a4ebc28505022d2a4e9c27913a6416a4eace871d6e05ac72949d3873e45024e7cf1707423ada4e6cd691bda05cc6f149cb809e101c03d49c79b2a05cc71349c5808235fa093c0f7024d20460218810938339640b98de0937f05ec0b98e548e3303ac263470d8e321c3418549bd82aa4b6a4ddc439252926d61fd8bea93670fec1d7885a93631984338844e935f3b940f78ef0857b46ac15e49ad83fe5072449c2ad112526ae392835d062e28548cc49a9a29a2a5c1a88a60934f388472f81731b1d26964d2818502de06046b949a59c6205b40b58d7a9303268c4c0816b02e236024d1c9a3130242024d1cd871c32063473249a1833a2a8a4cfce3f1a72266c6f340a1a9b602824cdc4e5087e2b2a4ccc1a30eaa1ce43d587af0cbe1a849ab87c50b621e241908998932f265c21e84391ab126661c6836c932f3cec21f8d5e932736fc22d8f0093232f9422e84591bad10d60fb81fb1d9908ce1fd8002846310d41188232910b05744428f8721ae3d722f3c73b0bcd24d61428b4c91d702e42e48765232518ae3ab862a86730da47f842d182a603bc19c42bf81720b420e3c0ff226d071609b84ed0a5104d602488ea822b10443bd8781036624d43904053826a03dc15f8114801700543fd87e9101e071c0e2805300160282000c43907f6035c24e886b10d2215c38a8001256d263e3388669090d263601080c093130384941847f250d20760d79067009a104c2f08fbb049e20749584985a3b642324c1c1550a7926060b68e3692ff362472d81731c3525f6200852a92e3038c03d496392c625c4635857b18ed25ee7528f190b5a3c5a4bcc5e1240125de025804d060d25d6026820700f525ce27d830c92c3258451344ad8e721eba253c4ad094e01ea4b0c7590a2625843c283e5114525c62c08c6092df16042c48ae092db15e42be8ade92d746ec7a74491893612445744969964a2b442498ae28e671ccc2ea45d1808603dc83b4237846e174453849679cee3a1c4b2c6cb1d19258e2ba856f0ad231a24b0c75917a21e12278cb6914ae13c463b495f8e92535a154c2a903ad257614b8f0492b7469c8954959899e222a4abc0b906421e1a4aac38d2335254e72b82ef1e35254639c9058929f118c05c807504164aec170460ba6fe182a4a6c2a506420b8a448c7271122226c2ea876f03720c4c16f44318d52086c142837d06a22f5c4819175117210c24a3c07721a9250e106821305c524fe14f89a692732ecc5dc873718a524d61db83d29263083c105825c925f1a4c35e86e29257035c96147b78e92159c3db49258d522a3c9c288f290b74b6421d885a923b171c39d8720922f1a7499b4911854a0b7a486c5012591241e10482de8dff1cec3c3462b8e7218ac748922128223f3c3c2841502ae00f2197c6ff065d240e10d86a9050a517c9cf49018cbe1f1234dc3790d3522c611083530d5a0a0434090e3107e2394a5788398dea1cf238bc22106a6108435c87cc8d370d4c41c442b840250120f3c7650d86504480583e52216079c10385110e2e20d421590b7091a105c072809500f626e48e08cf90d364bb2288d10b2016081c0f383e50eca1b0ca0888b10a22526c095814b104223ac24648e991ca237447488291f0e214431a47978f2e51f247fc6310dc5176601a80370d0e176247ec0eb098123ee69d8d6109da356a47cc75b06420a940e9830d233e0b8a2ecc72d0bb11ac63fd801488c31d4c1ee86b10aee10842678f6708c100260048cba91d7002464448d580123742464c009182d22c600494e68bcf00242f342af80120aba449c009285d21e60048f9490ef00244f84867801229322f1c0090bc505960048164909f002495645fb801217ea425c00921d920f60049158906b002482e4229801208a21dec009077920c60048d24864b0024192482b80122ea2413c00917b514ee004853a87ff00241ff48218012404240ec0091ff920560048fb0902700247d5402d801200b203dc00900f5204609b8ca6847b204421f823c9023353421c8d4a8467354c1198ed2901b0cec1b8442d813610b2401c79d28c11ff6415873c8fe71b040f447eba4ea1eca3f1c009082a41123edd035031605e471d47d5826e13b422d880a802300d4008445f808e117a3e6c793104d1f2e1c2884e8f430e1440147918cfe25aa278c59d09e11d1e1bc89928e83506c5a445eb8d7e17aa317c5590c5d1c1635888668a331c9c28c40158262005237bc0f91819099e07282668d9b0d7c63344d381c603021dfc4d3077d1a6605c90d28cfb02e486042df81720b7a172c0b905c90b8605c82e08cd702e48c842cf8e0a1c1c3848703059d053e0a781510f1918d61c2940c8c4f02e490d46238172421a008c29f0021182e05c916c8bef07d47cc45ef813205822f6c695297517ae21194208bd30a7ca5243e381720f8a2efc7972825174e39585e88b7f1a1490845738e4e4e0a290c74922c514663a491ea85b300dc16c44f598121732271c0090832084429d401581ee0442001c43b000e1f9c0518003001a005226cc3b725c9125e9449186891702e42ef445f81b63332229c4531d563afc0c88daa88a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee42d781cb05f21f043ce8a51035127161db84d685f32ee40e581510b5e16c42c7811d05f227148bc936908a9271696483e685f31e743aa93570cd206a20e5c2f9147a01e45dc858f039645e42d785b10d922a4c947814b257e106499e8bc1169e1b2c4ef497f8d963cea17ccbb90a7214dc08e931b0eaa163c0e591790b5e16c43ce86c912fe4a3c94480290042041c88892cd123a0f4c9d78a4326ae0be408785f106e23fd49c5497f977216c40e5858f22f22a4a0e5c11d177216bc22a84110b1e072c5278a3d018625fa212c4550d3e21cc228842507a525fe2a0814b177216c454941cb823a2ee42d784550782173420881cb251e28a4014873b07a518465228af083972ee408e85af08aa10442c78a4f018e04745dc858f0b6216bc98d8a5b0d92271c4bf89cd03960a4a23bd3d714c60d7c56241cb977216c42d7811d2636163c22a909f0822470c217822d0ee648cc21283d32306072c23b9365198627144fa89f7178240dc74b8611027217cc6588d5a94b711542088a4f018e115420886c9138e25fc1498773084a0f4c36482932222296c1b84bb9852e04745dbd31b26510e5e74e83971de12ed678989b51cf12b8e5718ee29767135c48e4ba98d462e1e913932897071a8c13145dd8cbe527a14dc24d27fd047608e86c9195a1eb43d884ad0d4201e451e829b0bb9274e4e9905b1d3a0e74778403f81d200fa4eaca5d12ce05ac4ea87db0d9639625bacd4f1aca1b2c6af4a8395063a040ba8e2a950705bc8494a0d941a37fa08ec11d15061b24596ca3d00f20a62541ccad023a21cc2eec6c9150601e488482970b6229742c78a3d165a4a3c2ee898d287e1dd48304b2d818a2a4a541c4150b5e251e4a38542941b385c3658e0e85ab05b46e9411d941a1d5408e879d0d922cb43aa879d03523ce416a8a82823b28343aa879d023a16bc5248b2da44e19840d4411d941a2cb42c785b125921d543ce81510d92419408e8fbf16ea00847f580c315252cb650687550f3a2cb25bac0b905aa1e1a596d1b3165a06a25b4c66114af489c5244a0d8d92295c2c785b10b5e32b439c92270cc21a8451482931419269666789a502da05ac6be4b6389ca10e45654a0d8eaa489c350873910e6227c11e499f9bfe139477f423d952645e45b1823d132e0a14532423d847a267c5068acb02d613947394b639a8237d44cd8eac96bb09449d84b4f94ba259c0b68dd89697259c0b68dbe952740dc55f8d9b02e638aa52bc6c923663e2414c86c91f122d2c3aa91b314921ce4913887315261a8452b4b4b882a131a4bfc97f0d9640dc4e08abf0f060e8473c4b2d8d9217242e38f311f2d2a4e947814b14524afc20c8f96938f2a4c55f89c695c7011450a8d4f1dfe3bc473b81f113692afe0b6816b1b0925fe4bf8abf02da05ac6ba4abf9b3a05fc7164aa381c600fa52bca5722220db252bc32114ad2a4e71a8da502fe398a4a1c6c906ea0dcca04867d054e17244a147db8fb639da17cc721258e0be4157878700c6439a4a1cf9712861902541d11106e129767d48e9c94b7074c4a64a3b8b1e34aa4dfc9bf1476360a52cce8502ee389211cc6670471295e4a682a525c129466898a42949f1154012842721912936213809c948f0dd47ab4a438cc219c422542a985520b82163c2c714ee0d6c55642a985520b72520c2a505c128fe2f182e0938b010c4e24a3b82ee377203cc079147528f6039806f0a81191620c8645147701d42a04a3988220edc97b47f3835e1fca33acebd089d094e33a84548487094c1214477a13211da514c14b145128ce1ae8ac4946301e48dc4211842225c24c7d23d131d28667fa8a1906ba2a5a132c6610ce60992516c24504aa19ea515cbdd18662f742498bfa94531e74096876123b5289e98480ae944b199486e4a238cbe51c24b4c6170c1e300a3bac6c90ee912463648969092212545644775965a408212cc40b07d9091e12382588c0344a499e854287731e74724943f077218023b9c6a308a11bbe3b986ef0ee9288615282e2943f1b245db86171769287673e8f2f030e373a50dcc8b191e321a50ccabf179e2f0c2308bd4942f011c02280411b65092e1258292942b00cc01b80311a65271602389c4812f038c06080c5004a025c1f59046934f20842414007887e001a33ac4150ce910a6242840b08510f9e4d383e6942710548da49a59b2205cc71147ef9c5205ec6b844298d8a1224242842907d50f9e71889a51b0e062c70c4007800e0f9c01b81c10fce10fc95b800d21150f9e3f391c887730ee41f342ab85561fbc05e4a0f9c8a370a506cdf31bde05ac6f34a09941239c40c58e1a941736fc73b817f1c8528260c2817f1c79281e88f8e7693f73a746df81731c851f6e74e816b1c8518663ed8dd31d5605cc726400388764b6400187e70c32215c1e649cd93f62732502c0d701b635024f6c9ed164d216e1fd885a940333c4676872093ff1fec3f492c293fb357c8b38dd892e301244b849fb93f605b40b58d6693f737940bf8d6a88ef11dca1f49a7934a269c0bc81751ae127e61c5913c93ef27dc7a883f91e8d27de20183f51e9527d64fa89f701ae034469649f79a7e032c6d249f581a6036c0668d2e8abf151c2af49f3930227324abc75b12ad27c60b981771b7527be6ec81731ca5037e02480df00f527b63078c8293d7) (ReplayFast.packedGroup 6 0x3f3c43992272636197c33086650cce122424691c107ca3f6a1cbc79b1f9e489c33091dc80d701ac1cb8efa8fa719c433484888ae31e7c3e9456598521594577856715c115962b28571163d236e7a1897f1dfd22569948873244e1a7c350943d016a265c5658ad10a962b3a3f7c0d713fd1e3e7a791a31e111bfe4398411084a50f2322ca0d13362dd2300c8950ba91776613896d15c2160c581411d92d204722a1c5431aae10e46ae4543887a10fc79b42a984120aa20e8c1d1122d143e8f386d085530aa40ee41b5804606d446d43ab9b3209ac736429b8536399c71d81831d7d0a6e5dc816b02e2395a033c9f100cd06b66a0843f1d5904766058c0480cf0474033829b250a4b240d68f5b17850be692791cc835b06b4033815126821b2408e90b30c8a0a6c94292c913a90a6e0d68067147a0a6a16cc7af0f621c0c480429b82a2067a131c99713222b220d6c11d20da019c33487550f3a06a204bca5d12ce2d3c5a586cb1769019e08e809702960a6c17c80670d8a108c2878b9f20de150a033c11d012e098c596919b253e052c09682d905fe041c01086c9053642cc17c851d21e23fc491a822d048a09341a4806705de18042de848f03590be614d82d9012e052c131811d21661e7428e86c90eaa43a47cf906d025a4a7c878865f0cde19a401380210212041c3d883490dfe0bfc48e80b90f02453c4f793af091e48d411681ad94323b4c7738f0d1c1206b473d42d9812e052c16c93410536047416c809702961d843e29369275d0b6614d80970296098c08e879d0d921d547cf906d025a197c33480290212041c8ed9227123a1e0451b93af1382255452389d28537098c3648a5b053610544a3838b11f90a6e52d811d13bd025e596811d05f2025c3c786c905f2047485980970c8a10bc13182d9165a09647ad85dd088e0eac4df80e921664c3414d8774875727cc4c089a3134a29641d587ee8bbb2cb417c8970812f0be413182d901d22cb408e879d0d9217747bc86c5012e1c3c4a845dd823a17724a8c2250b79025e4a380968bbb1b2450a895088c305ec0bb8d8485f3098c16c86c9023a2cb47cf82f9265a45e40748299041e283c50b42f99f3e45e45e142d985f2278c16c92a905b2047436289e3082a098c17c8b2d0bba42cc8ec846085b3278c20a811d04c60be459685dd21661b2412c9179098227ac2178645088e26fc50b845303fa036416c90d11b8e285a4f1c11d05f2277e59689508f1f4aa44a844618f1e02ba16cc9f31302268c4d2813914b2139416c42f984c6047459682f920da19a43aa90e90f3a02340b090d1232e1e044e942f9965a047417c85bd1f3e123c836865f244e42cc28e89e30c22330c403828108c22a1a17cc11d1f3e098c3648a13023a41b4334866d1f3e098c3aa9179165a1e7454982f912aa277a596ccb904c5025e8598096932326445f68be495c71c2c1864a4786e60dc412b82e2938310542da91b4900f2b744038aec8ceb034406e8dbe85f30be47c445dda36e0be607585bc84c7047413182f90cea052c3b087c50a8210442ee46758d92098c596811d04c60be433a89c10b7a128ca4b906b13d6380c1d08a16945300941e949bf937e36a250bce3b1d7e06346d544299b7e3c240c88efa812f10a499e8096942b1054a7142f98d92098c59682f913e304748d64947882a251a17cc6c904c60be420a8a3d09810be64e0838b05f2098c51e80c49383098c14b4971823a254217cc67504c6047485986c90852096417c814b253e4da48cd82ef142a0bfc50b864514ba283409c8ae3169d0be608e90b304c61b24322867505f125462de82968ceb098c26bc155147a067a1dbc0d501ae3c0a10cc21906e1098e13190790eaa0474836866904c61e7433a85dd0642253415fc2bf076e135a37fc79d02964b3a33ac2630d9219d4125894c8ceb1d5408e906d04c628a433a86c92166197c33785370dfe489c1b946ff8172098416981cf03a619043c34675823a2552131c263023a1b247cf906d14b617744f784110cea19bc8948293138248cc104897126f2058c5e144d7946e460c37f426394b6047483689f10cde197c4e082630d923e7c2ee86750cd243a43ce8951018e009401089a9146e135c82d873b258d27c64a88a5b023a41b43648f9f0bba27bc33a81631525254652d811d20da19bc32f89c104c6254452349c1823a41b452d85dd13823e7c87489f126360dc24f8c7550f3a0cdc063802500422ecc51b49eb93e227aa4e0c11d13de1b247cf906d14b619d44e08a9293df1d543ce814b025a00a4084810713dd2706836866921d21d543ce833b06e21ce44e093cd179e28da33ac66d0cbe2f447c489bd0ce92f462da91ae93e327c49de8e40979f465c48e939d27952ed60b8816d1bb92b8e57183a1050e2ed46a84bc3934626045dcce2b02ee3a2a52dc11d20da197c52bd227195928a608e906d0cbe295a4e0c34102c51bce3798ea683972704760411d8396058c08e4a279c8605d477d41cb871a072c08e85b10b1e4a9c83e86188397072c14b42f994ba27044fd86cb05f127be48e8a368397047495381cb0b62163c4f7907d0f8618624fbc1570a7927d606680d31a6127be08e81630eaa444a4efd16113be1cec8cb49df811a289c9e68a3685f327bc75b41cb839604741c6816283971d54a3a411d823a)) (q (ReplayFast.packedGroup 6 0x206685c84488f631c0c98847af8eb624720f0c75b03c1020e04280831165196e05c91928cab1c9c3b7460b9a4616a466c4295a65225fc3d8869f13820a5432d87b10d3e199c4cd87ad137e1954305912e8cab1ebc354828526e2056c32a47af98e62ff42a88c4c8cb7266c1b08693164e398463d9217175e2d6ca2d8b7c8cab2c4c5828579099e1954547881911de3ffc2a4865b083e2fec5d5835b1dd10a564d887af052a0d8434f898e938331dc6288551180126fe5b08b5b0aa22d5a4d8d10f17761c8c39c8e6118f630f46208bc718762ebc267837d19ad268e354947f0a91263e4c78aba8f5f1eb43d78b271cc202e42fe8bc7175e312c9238b5a93371a843d8498f96562c94568843114dd26069bd8a9c927f1e6449f497f8b2e168a1cec39d072631543b845a18e5e1cf21c4c5a1071125c67fa85f092db129499393cf0cde09149c9496b985e3aec2d38eb6871325ac1c48eb88b4725b44b845a18b3e168c2d08eb2910f1084443949892e33afc2d48f52823b18e408e496d8b3e168c75d49678d2e404a4a3c9470ab2156c5f34947981e155c62e494395fa152c58d44b7815612dc19b491787023b5440449018b9a10fc21c8c9491b71d241be829f26ea3d8244ac2ad112a0c2a44fc6bd272522560ab925d24b6205421943959e660e5478d48019c3a362c0b98e5c897f105425f47fd8832105437543378d2a0cda3faca03146a0f1c4e847e5990a0f1c5fe47d38f0632a238cd043262d18de29983748a6b06741c18ea88a670a34147807a89ff0df479944f7833a42b224dc6650cda1ba20b4c16924fa4ca21f8c69528b10f0e1bc94ae866f474c3744169805a2c9457d854b1631047631883f1119100b60b4802d0d924394a26402d8c6e05a42e683c1005a3e4c364811d1e7222644d8411d8b8e17243648d1b066e0474a2643379a3617341e0870f0b8e172438386c90a6614d43d08fcd078642a4515416982d2413401686c90fa600b468793290f3614cc3ac85350e721f9427b85011f7a02fc19b87a107cd05a601686c90fa600b438c9329093613fc687850109ee18dc29985350e721e8405f81688e331b2401693290f3618dc34f87190df2131a3f9d0190f55126e9948637005a1b2468787e50c8a0944263849a8fcb4ca40168d0f0c6e2edc5ae849b8dfe126a3e9d129267a151219bc337071d1e860248aa28937265c2d58ad0823b27b424d811c8e3f109c0614719a1e246ba322c63f256a40ec2a245ab8b563adc2d18f4e8b5716842d58ebe8c6f1b240169329225203c438c84150c6e19142a2471980c60a62322c7590a6a00f231bc7390a890c26385830884db061c6d0426999be09a41368db488c3118431b8181030a361231bcd9b031638aa230cdd31c9a05fc74040979412025a129ca1708c25362016c02d04a614040a586370c89198e08291368c8b43649a58a5d0f1e168c53f4637805a094c0a584150a89131e37f845484a7131c12981a3005a05448c5934b13a9131e26386371491049e8ca87f51002049a31bc4c704a6068c01688730d924ad4a1e91f511b619148be89d4898f00b40d1825326521b24439884d23ea22a44a38a5c84a700b4994866310e610540d186c9256a3b6c8fa84c722161a7c31b8ffb02c60f4c77a93a504a5198e43981a30d923b6c8fa910b21a218de3ba829b08e6072a157c2af061518ae3158b2b0b022c4a315c5690aea2c7a119c0d70465189e35487fc84eb344c13a425b87ea096a2fcc0d722bd178e34389d8838b0fdc0e245718afe523227cc6930c5510c63418430892b1d4c2fc44918afe1e82246c13123a90be607382f88787263c3e941278262049a1dfc78325cd074631b81d0872f08043f9403d882a00f2166c21305990cd68398c0685971d2c31342bf82a23efa15ac0d30669096e06b87e482173bec73b81891e1102ce66d8cd102e2349a04bcdb91aea06046c4402da65200b43c0931b21461e6c3c1825b021632e496580b3012e0d64549410b805a096c3ac810b1201096e3ac802d0f024c6c91386650cbe428c3cd85330d92096c39082cb151a086212dc4f709f2478a016c759005a042c994423d9b263c22085c79b214606a2016c02d02162edc059c0b304b6295a085cbb714922edc085802d1972178c3ac86c90f361ce485192271f9e4b2c32f825b091a1f1454984fb151a47844b48a1d092a259a085c4f7005a1d6411e810b072e4ca211ec7590bc600b427e8501265232e498d8739244e21cc965825b113e0f0c11e41698922271a016c2bf005a292205fc57102c500b62f187590d92489c7e788730cca198c01690b71fb62252016d2270cc6178c27e83c30f36428c39c8fbd209a05a437f8665077e1c6415a82b3005a02fc44a4719854a0862331c5e3057e198c913865f0eb21f1448b46638eb2489c350865f0e72178c37f90a30f360afc28085991f7a26643e3833702c608f215fd31b0bc611543318a510eb214cc5d4894306ea1c7c15f82e28bc74ca429986c90f3621cc851931b244e1ce4a1e8719098e12f43328667077e017c072848d1f7a0ab410c8163013a178a4b3c9671ded25a61bd94cc92cf4ee474c4951a636510a480c78326521bfc98d8900928f29fc2d589cf13d1245e24885651e9d240632288da892b2d4424a89d6898b03bc26248fd8e062c8a246c7590f36) (ReplayFast.packedGroup 6 0x171c2e48a111a3e13d42ae855317e102762e6809d007b002401e403f846e00fa132c4ab0b3616ea11bc1350b8100fe2dd85c1186200fc2c68237233e0b5a01fc03f233e145c1328cac85af00242e385c90c7a43944518c93148909962e683c10cc240a42cd42378b8200fc09ac4b3195902c68cf851a809f509c188403f801217341e09089007b347ca264009807a00fc004403d807a47b4027804b001217341e0892909d22dc42d98a430dcd00f6004803d007f40f401f409d89be348a01fc661244e17341e08b56807b4144004803d0e1e1c1c1688788807b414438787070f122d44004c03d001233d201ec67300121c74305803d250a0d2416b86610e0e1ecc3c185cd0782171c68090a9170d00f619080090cc2182c01f820f02ae17341e0867124d600f49188a43082a0274485403d807e49ac004860b0f0600f49d880b0807b00fc93580090cc21c1c30587b3041e055c2e6870f0b8e09940748237082a00f409a801905c6156c3fa42e38b5e094a11bc03f001249ac132860b0f0619a433086e3007e083c7ee40b18b9a171c6808d29193208dc670409d9a0232bc1618ce0807f002466c87070e1e1c6c38e8d01073e2802004c60b0b9a0f043388661078e02c40a8800919aa48c45ba400996d202c4387870716fa182c05881510e1e1c1c1e385370f4200fc94286730ce202740048783204502c61e3860b02d217341e0870f0e0e02c45288cd50dc21e1c20a89f709662262058c3c70c1605a438786610e0e489c0588be10c5e1e1c0ab803d05c518be0588661244e0f1c37082e396422d743178901159502c630583c70a6e14e433092271f261c3c334871d0e0e1b9c01e80b10c6e1b8c3c182e28dcf17342e38914816317342e385c91f9a34a45ad8cae807f14dc29c870f0e0e094401f801b01610f1e30586e7082a0f1c0b4870f0e0e1f4c4fb87868fa71f4c30546e78cc219a44db86e70b9a0f0452183c7244e3e5c4a387e5189926de1e3860b02d219a433084190dd226dc29e43c78c160f1c33485af20da198491385c90b9605a480b85c9195a330c30884a30bba3db44034b5b89ca347a1e3c6610c1614dc2e683c10cd21ba45218b5b0b9a171c57d8b2f078e2b520b4c52f02d11f962e685c70fc9182e3059038970f2ccc1a98abc8c1749c430548a395e2347c649460b9146182c5c34b218b9a171c5908af4970f17341e0908915e9245649b8921078e2452382cc49183a31643828c3e96fb36c43c34b7584a218b25b8c661170d2d8682987ba96b748fc7cb4b57948632b2451c661244e1c3c33485c70b921c1c3c285c10f12105c37088a30cb232b25a8c1530cd2198493f819f0dd23faa5a7c6930f652b2635e8ac896971afc23993210dd127ae36b8fc0866f0cdc35d9392935f27ac4d74b2d85de2a4a4e8c9d102f205bc6cd4b259bd605cc6b7480190022c946cf817f1c5d2c960b6816b1aed0816102830a8137026c0b04b23a906483a571c6970d7a4ed407592428dbb1b5c36e809895a33c9c2d38f2495931bac8de86e8898b11c42624abb80460752551c6e90dd62a3e35d8642950f1d9c1864a6f9f6e0fa252ec22906951dc63a492090ee106d60da81e894b71a7c9e849f59e3a385c1608ede855f1d9c15749e993ea27a46a0426984d23bec771826f1b7d0cde19b8a598cce33da19bc6eb0d2e0cdc9748260888717fc82a43b588860ed252bc5a92955291e7f183d293c7050c09d8e06867f1e7c19f483d8a26013c41e45158e061c2428a45038a06342a437c1332271188643786208ed71daca1148258d96128238fc9e30bfe0872227cfc90e3e113c03990568e3f209438f844e83cf17240f341b5835e06d233dd23b0cf5183e3078617172928d614b8eba8cf7088c3508a23144a19ea515cbbd167d0176351805c922f0c5c3a48916943b1d2418b829f06fa23148d24a1b870214fc7ac942c89f31aec27c4719870e1c64a574a1984320b6247fc56120391a4634888fe8c0319fc30049a3899e268a1cac3951e11285e2e286b30f2d0fae01583ea82cb14dc0b249a7894e269a228c4b30d2a114229fc3812055130e2a484c30a7d285606b805a93cf1ce44f3409fa41a1b4404f841b2971284e17789d29423286c6484a0f8e4a1db239bc799053e1cdc6724a0d8c12255a504c7492859280e41f83c293ff124c3418379286a1bf468288b891630de4458433386661522102c205062127ce30b910693e33c9c72584eb1e5127bea0f93aa86671e6419949e7843212b23f0c60f13cd1cce0dc873289df132c3f043f38122112a159c3f31e3d089e074824d214906de11382b3036d0aae2778f228083010415546658cca19b437149eda2b61a4c35082928def00cc86786f693d707c40fd8ee293d327d40658daa93c710349488974836306c47c749dd8dbe1b6499042359e12358c70a8f291e361bdc89682348ab7156c508855b0aae27724efc75b15c61e224ecc41312e9272609b813d028637a22adc5590ab627224ebc267004a4bd2444c9d702de22224ebce7f02f2365a4eac77f0ef21c824e8ce671b560614755439396e23bcc1c98efa939f3ca41cf8f0893833ccc0ba8e56937f185c31149b180ea447a4c7c4e51c25147e28f8b0c92ff25fc57e42a9849a0aa2459c0f111651496292897f8a462bc240cc0eb10324d0a459c225145a))) (q (q (ReplayFast.packedGroup 6 0x12844d781ff12fa1b2478587690e3d024607b830f05825322047c13101ee325c08981eb0ff61ffc40989cb10b2220c7858eff079a18745f740658b32168a031c4e10161018625d924280bf15ec566404da4fa007c656403b8d2a108c35f8a4b011e245491a403980c2017c0cf401f8072007c31885ec807300e425985c100762f34026804b0eb6007c3188609096618bc98d852f25c60c3414e82ad1fbe252c494893d126e248448c872d09dd00ee00f931b096600e431d88310b8214bc03780e90cb21af431781668073007c31c863b0c6212cc317869501ce00e424d803b105601ec192814713be415401592e5089500ee00f80610072196407384b3023a4eba01cc75b003e18e431d8039104e018493f4039803e1b5c13c80e70eb618e431d8609096618bc98d81ab0e121c2c05c877d0efe334c091803b00f60a440a38915128e0c2c4ef803920ae02441bb81df26fe22fc4b892130e0a02e43d485f1153a2b7435c86128077012c02689de803f12cc34a94930cca1144225803b00ca007c1e980630e764bda01dc4b30cca114498d94930076255c669875b01d21a54371866f0fbe0594385822705224c3c369926504e1089ea4984b30cca1144074803b051a20ac7d6878c82cb1e140b2878680c701840318065044d00eea4984b30cca114434a844b0b8214e429b89d100c6007c51b822700752746a4984b30b8214e429b85330cca114434a844b01d220ac104933707a6009491a49bf8faa1e0483f497389c2149a474c65b054a25ca469d3671525221629780668027163400946139fc2339c87f43db9a12240a1c8c35311d21cf218dc39106360e920fcc3db0c2607e2437d0c529ad205e0258da288cb119443288168de306a417043a788620e9a368c1510856253234dc69328ad0cbe7c3815d06f60cbc44245df86a6088434d86f10dea177c50145a186a616822dfc6a70fc10e9e354868506a2086c19a8285218e16fc1d186d1074e07dc201813f056920e64df87dc8ae30d4446943c39ede1f3c41c83c2892315fc21086b901764464110838502ba1f2c248883f1082310c06c882910ca201426882770ae2436c0ca81ef07ea21ba469c19d27b5190e83984b30cb21cfc2f693af0dd61aec9728413004a190c0388f9a8df31a4c3cd90731fe2196439f86f90bd913be2e2875309de234a457c5c30c2e22ba4dcc4cf0af622124dbcb1916863dc456049b58e561dc618b8770936314d4588874d168d183e33a80d70b9b47646a7451b8a3632845cd86171739146e5cc860f172d13660b1829a876b17342c0858718c907867998eab02ee39320b3c1ab0eb61f4c3758a5929be18ec3be87831192240c0f0838f055a059c28d912509b20d241da837482cf0ab43ad80b90642059c481830c8dc31a5c37048638af615fc60a48218d8642dc54883e510c6135441049a993b62d9249ac281126925b635e896d28c5268e1a690fb13510796a2d81e4930b414c3ee47eb86d24dfc3508223228a49cc3f58071041253824bbc7dd0b122baa004c00913d51b7600486dc92db0024571433f80120cfa281c0090a05259e00489ec92c300244ea494f801227724a3c00912d922ce00488b2922b0024516481980122062485c00912cd196e004865a817f002405f490380124b3a480c0092769090e0048242848f002412348ed8012261208ac00902292076004881c91b700244a744978012125a1acc00906b108960048224857f002415f436f80120dba127c009049d228e00491889007002440141a9801206a244cc00916f11be600486f888c70024231488980124cd204cc0090131209600493e490230024993467d801219f2047c009011d11a600484688feb002495747e58012465a3eac009258d1f4e0048fbe8f43002491647798012476a3a1c009230d1c860048a5e8e3b00247dc410f8012043a38dc00923c1112600484488e3300244dc410180120402387c0091f951c1e0048fe68dcf00247de46e180123ed22f7c0090bdd19ce00487208ce3192457b4669871a3e04156838d0ec222348888fe911da08144d881e88cc30f742b8463781720a9c52e462f8d2a488230ac581162d121e00486bf0cce19e4243460b8cce19bc37144879696121a2e6cc7f0af631ba2e5d14315d50c663a583190c2a1dba2e4c0d71015171e90f88dc8af3002434b85ef278115de2ba8b110af62c7a2bac5810b0e2c0a2adc0090ef249da29ac74929d909b61368535031205f40c88d868a6b09b44448e65030a369a136c5350ab609b472f455b82e205ec6c7453591123aa228dc0091519145ea538ab489eb0ddc4e844e988062092157c977055d13161a78a1c897f15e44d144b78d6e1c621e5c5750a690f1e2d984c4876b0a3c25b439f869e236a01ec6ad00790cd61a88902812302441da43118b5e12fa120c709147106c612081b080070fec00142e38a2a258213ec033136908de2bb83ca826b04e413e40b181a21f5204ec3f7102100fe20a8334807b0de47ea4009998200f400485cd0782290c2da84b3013900f68518cac8013330485182e3007e04d42e683c10ce219842e485cb046e40a453785af0e1e00242e6871b007a1394657815101624d02171c2e30cd2198437185cd0782290c11bc009046e5132171c009007e19a42e485c70c7a19843a186e885af10e425042378012) (ReplayFast.packedGroup 6 0x4721814701ce003403e841710ce25d40f5820d1dc63b3402282c1038649e48a885cf1dfe08b4223934880fb00340008e431de2014c6a784e10b3a1ffc441932f1e161fec0198cf11e0610044b984e7211a476416d9025135e10d417f848b060a1c3a006c0531a9e000472184e10b3a1ffc441884700aa25cc2738f551cee003478191d90ce900362ce85b31e12157c21792cb0019014e02980011c86002c74e81471955014e3ff88830ff61fa428e80011c86167478185c1080210f40a389731256139c50340378002390c7aa8e771e120034011c9f90aed00360c38dbe8007008c000c08501323c0c0008675076e1732000c59d013200040638f070b6e00dc6ff8003001a3bfc7818401029a39dc0298f0100fa022c04780fb1a9e00c4040825b014636fc3f387ed009203844c5933b10e207140f584a10c3e409c78540fb829a039c091862d17762912047c42f087a0be46a7407d826e0494505807d087a173203ec4010a4e21f438a880b08ae45e48bd8d4f00fa028a029c59d013200040638f070b6e00dc6ff8003001a3bfc73b808b026500367818401026e049426f85e50a4e00341d78a0b10fa3c0497987151a9e0edc95b40039e06100409b8e7709ce13b478080531a9e0edc040843d01461fb44388133093a128477f845709be216c00183ad26e63c2a029c4ed1e0204949798a0a806f000473b805309c200dc7834053800239dc09880fb01323c0c2ce81130ff61fa40638f070b6e10045ff84e709da3c040998eff087224ac6a780e725e619d4029808e826749ec0bf8dbe818f000473b80378b622782000c00126c637fa000c0991e0600046df8037026203dc0af4001806e0264781859d01c2476498a8d4f08ae4c641db8dff026203dc0008f0107ea10f424e9429022500068ec931508f2000477f84070132113496e4037a45e4d8c6ff84e11e0e16c4784818d1b7d00061e09363133e4d8c6ff80f702620264781859d02ca00dc8ec80011a9d00de04c8f0326c637fc09880f702ca031c1fd80370086167433a849d00b621ac43481eb0ff2215c24683cd07920adc0dd800d1d9a2154099416588ae4c546df815f822204ce6a780531f3904468c292fa818f10bc21d80a6813316742d980ef0b6a3c2478380991dfe0ff406340a7a2e6353a04cc5b31e1216d4783859d19e204441d981331bfe060c0538e77080a3c2c2ed846d013206341338dbe826716cc7849363030639da088c0ef0b663c242ce85b51e0e3c041fb80c7814e4c646ff40a789d6138407b8bfe8117008c0058e9d26c639dc092818314163c242c5917722f502160058e9c80bb11ac84f4023a33e390a005c19d02be353c0cb80230fb627ec0998e4302ee3c248388f03018e024c0b28043012210f4005805b08ae41f2005c023032e1f6c51390d10046289c0cb89fb011605ec72180910fb6010c0bb8f09012605940ce815f00ba37fc07b8d4f20e23c0c21e80c719de33ac779800b010a1fec9b5405d9a9e41c4781843d018e03fc7d788a11d9a017465891bf046101760f68166801705ec7858ef31bfe03dc6a78cef19d6017408887fb010a10bc21d81ab1dfe3b34118841307ae173c00540858fd2217c053849d0942028c11786ab010a210a0d5c42f0876459477f405d83d60174785817b83e6059e1768ee280bb3bcc6ff82c31d9a0adc1df94cb0bc225e402e916482bf008c0cb91d913f5022e01181970fb6022c513413380621732063c40107ea0fec7838f011dfe02c623f84fd213d008e0118f0902f605c40be8dbf1cee3bec08282ef0265008e0ce80b11e0e008c273850d1e02467c6ff803302be0fdc0238091018e138417e415f81b6034c0668f031a9e49146df40c7804614240638cf102be3bc44d781ff086a3c2c24581290e85057e011850919e205241ac82f305d602e477181f31e162584962402380463c0c9b380c7025a05246df816d02f239dc0458efa8047031c096806f00463bec0b781791cee42146df402381623c1c20080db018e04b40a48ef1259237fc019806f00ea024417f8ee3135e01140e090250fce1fec0118dbf02da39dc045c19721a2274a011cdff01220304011808b0126353c73b926d25264ff41168ecd056e0752063c0b11e0e065c0828e7702da05bc6df8efb018e11cc78185ad05de0c0c2e080fd005233c43bc8af514fe532c39d92e50f19031e0828e7702da36fc01080c6823b139c94640b1812233c40a580b1023a057c77d8ef1254e4a3c28092891cee00a40138021020e03f418182ff0cb605b46ff8ee3135e36fc022816502ce45e406192cd1a9e03947808f0307ea10f415a4167806633c4240847308fe11ec7818f0107ea117c37b87fb1de64a4c766824703aa076c48e807882cb032406d80c308e63c0a0afc0b11df6047478481711cee0414784817b1b7e05c473b81338126065c0af89d2823b02c41778efa816305bc0be8e77254e3c22048ccf1028204fc09981391e0e3bc47218dff00c703f496482f705d60b3c27d867280a7051c7218dbf00a63c0c2d9818d1e11014e03a859d028e390c0aa8f07029a37fc0a9812f01ce36fc0298f01141645cc217806280a73c1c6ff84e1080219d40198ef11c860b6c0488ecd00a602c4217917d1415014e2468053056e3bcc7d18257157502c62008ef10ff61ffc42f90251106)) (q (ReplayFast.packedGroup 6 0x2a645588c5b1ee22b3a242c2ed1221120650f8aaa88fb1b24140851a83772efc26d8bac80db1c9c30b867f0e9223cc478887f115a226c49f91f10baa528498f8a850caa133c1fe81bb00d911e61568721061a06bc16a41cf863a073c48844758ece196a236c14720950e7e49a80fa850b0a1436480fa81332b2c34f86a9073e2bd457e846d1776485c57987b711e623bc47b881f115a3dbc4288a69123e026455a446d95fa11b4579874915ea1aa43db88f11066226c5348a9d29ae182430b8af70e7e3f8c89081b9113a2ad2236cafd0e921b2457a822d0d0a0a14000863f0c8a40c47e38af30ace022c247897b062e2a72228c6c9045a11b21cfcafd159621cc426869f08ea0a1404f839f08a22e9a23acacb08ea0ce453444759596213454e845195960e0c2288bcb069e2dfc10a929b0e9e30f48218c5721d623dc60d945515e511461c187dd11de3dbc15b85170f52230455a439f8d3e485c54e869f062e0e7c1a6835b0f661c2c228851915ed11461bb838121862d321cfc317130a0e043d443558cbe489a145c7270e920df41a7829f062e13141cf8355042a231422881411092233c0dd83a329ae036430d828a88e7500c579446d850a03ea1e1c353078511ae1bd857088cb1d7c114935c88bf26a407d4451853e0df41a787010bd1110e398868b06ba42821f5c3e50b160fac12d8512886b17f49a943eb8b16081a1b3c3671602206c2c6852f15fa0fac55a90b315f22bec3d4828128722a7421a8aff177603ea21ac6a706a61f821f5c367111a2c021b3c52f15fa14743a4838307d610d41b388cf034a3f9480687bb15f2158435a820715b90d9e3a48f61141e2a741b38afe886b2bf43a4851d156a1d9c1cf8a9d15e610d457f879b0352343447888f711361db437786f5062629041a6836b14d2086c5f944358e92283c46888cf1ede1f3c0d288d90a8e1eea1f5c3830a5e2bf43a4851d0c1211347f283eb11e623c447788f715fe207c456889b1ede21447b08a9d01720d9c55a843515f61a4c8398bbb1346313c5658a690dfa4f0c56e4435923e218404c843515ed0d9e90c8afb06ce110a1f5c52f15fa1c94304844d0e9214c4296851d0ee231d454e8a690a162bdc57988610c1a4a5c57d8af90d2a12cc1f59304889b1abc35a8af922162b72221c86115ed10d62858a68840f0f941034429839a1cf2211c66f0cce104e0728718880f123c0d288ff0b6d0d9e1b387ac84730a0400041679022129401d81670471006e00d882087ff006c31b42d180360b421f5c01b0a650f2600d8a3e877b006c2f343b780362d521d7c01b0fc50eb600d91fa8757006c27143a7803623521c4c01b11910d6600d8892866b006c43c4325803621da182c01b08e90bee00d884e85f3006c2fd42f78036212a175c01b106908a600d822885ab006c1de42cf803620aa161c01b0a750af600d83fe80f7006c03d42b588920e2201cc2ad0619006e01c801a851b0eac73a408b8d52143a025cf5316f63d22024c9cf1d7d007610b8a168037007400d80490096022a138c75521f1099e7558e8102e23cca103d10b2016081c3b186c3282244ec28881e709aa14c44d3425ba216402c10388170252129c410424785262d4c000422f946246dc148422784f629ca10fc2810f5107ce266873683db21bc94d41db8d461c720e2c4f30a3d070e7fa8ac506ba0d4c54b41ab8b121ad405d846482f713344454167933a121a0b2c8e72235027e3548685050a086c5eb8351066a22e404f415f8876285209bc6bb0df104ce0ce943a82473aac16a8e8082173a646dc816d1ce103ee1498000818f2bd453f89511625029e18993608147087c3d3409189f2024204cc6a906fa0e9c7fb409181721d543ce88df26b20c84152895721e618e438d86e7061a1b4429e408f857a044a045c161152502161cd800080fb03dca60406388fa427a005c96f163e15fc57740018016000474e405382a24b2407e8f8b1f8613ec32d4037881a110c2ff83ea804f1d643c48f5f0e2100360a392d2800300040d1400381fa4732000c00d00023c1c09e80031bfd000600680271d3a04fc77880011c8604e46ff8cf100c5009e01385b1021600340008e4305f6014c964803680a700340008e4319e2141c27d867301723e2c01bcdff02760bbc7784027801a00047218027006e3a749b18dff027a04ec7838ef1254e14142da82ef00fa4c54214403781220032013c0011c863d54042400d810a003478385b51e0616c478480011c86009c2828f0108b20fd4023859d006e39dc9b18dff006601f498a867508520bbc17f89af00a6016a03ed22f090900de0008e43001a3c1c01385051e02139c2d88f090b6a3c0c2ce81871b7e214c2e64027801a3c1c2d88036801b0004721800d233e37fa006c085001a147401385b7008b03bc7d640278002390c00684e10066167467885b306b23c0c200807d1cee457407c928d0fee139c846802705e63b8c022860f238a43d40f68f0b0cd63b3203ec5b31e060004721800d09c2235c03e858b011d0036270851d0002390c006915d1cee02147aa808b0b66162c03e8f03011f4c5433a408b8b6e03bc00092591c8501f60008e431eaa139c0a381050b3a16cc95c858b1e064c544c9880b00a710bc21e80a6801b021477880531a9e13842ce87ff11064cbc78587fb101e) (ReplayFast.packedGroup 6 0x1ea20b3c7390f561a8409984510aa229a2099c45114d903a664e8aed01d22bac22892bd14cd03a60748167193a2bb45778bbb02662a6a0b3cc9d15da059c1c68ef501d1059e64e8aed01f61a0c55987a9286a50e445d88b911862a6c7b7882310a218d41a88bbb14cd006e00d919c82671d2422880a314ce23c4419889b29ae182430b8ae50e7e472c0dc889d22422aca07dc49315c2154456e40e988a2299a00dc8dd0f9e069400d40a38f52028c074896f2201028e404875107021f7400d87cf08a202245868a6b0146488c54f919d161d03a63549397070240343ee91010ac21ed430a862b01d22c6a00dd3230ac2006c45d84510d521ed49cb87a9286a1a0c3408a6d159e071458e40e9840e0f9412d933280371aa41c19143272e1efc5818ae10d520e0c3de8561201a123c30a8207003500265ae869f015a109c01280e904a242e43d08009148e112a053cd3b1a6205cc6a0409f966a059c58f40898f52029c5878ab706a6027c58880890ec2248c8248adf09222c0a053c09f162204cc36487a90502029c07d413382662c3493e8b0a8267027c588813316161da4228827114d504ce04f8b11156e1ea414b8adf042a2c140ce8133153e2eec535874702ba2c0a10ac09f07162c4204fc23d161a027c58586110d262adc4918927042a1ecc3d680b9160e0a2c54f4215842a184404f8b0b0d360db211ecab7042a29ac04f8b0b0c220dac35f879b09f20d84584836d0d5e2f5c44b875b21e6255c1de82bf0c122c1c4a68af10d121cca10ac09f16162adc308836b066213e41b0823d16120d3454f874f042a1ea2198c45706621ea2044c0891609027e04f8a9f156e0d3c7b88b02874b1cac1be83170a410dae56f836b109a2b341d28bbb14d50e961be821b06a244721b5ca9f06d649f4586436b89b62bc2198cadf0a6a2c34198836b160a1cac35b83810a4a1dc21b5c693189e1824404915329ad029e0538270852f08841bc8297153e4a6c41f882910ca0a8c86f8a6b04f2227c24790db16050a5e1958693177629ac4d1827b0f962c0a053cbbb014e2a7a138cb0d0f521ed414b827106632eec54f42718f6a0a5ca1c9447156d029e033922304e2029c55b4319a25246c493f80f10b810a5e5878b1106622adc18c87cf11761ea49fa829716110cc65879401153e0c5c9fb87a886331a048ce9199153e0d4ca008ab6852f1b043ae87a9287222c454f8bbb161d028e04f90bb06ee028c479857518bd028e051809f0c922c1c33f8365054e1e7c45683210eb61bc44f787a88147027c3248b070cfe42ec1bb8365054e1ed458689b11071027e04f8b0f156e0d4c1be87b515e21cbc2bb8626813f2adc5dd8a6b08622b3434f809e811315645784011930e23747c3833111c6226c472887f0e5a0de434380a304421acc30683190f9a178c9c380890762004211ec36b06c1059e58082970752059c00f854b1655059e0b38ac7155e0ea458084cd052e170c5a3823d07e20d3c09b8b3d0f521d2c1bc8736847b154c5a44167874a2abc3cf83a90b9e0a5c1e5801f244629e40de862b034640b40b38e931fa2489411e43cb87522c0414b83cb07e3152c06343cb955e2d1c18b85cf06721be409b8a790c863a540de8fd1278a40bc36b8ece87532c043a083a926360a5a1d4cb010e822abc14b8b4301322d0c5a385d314f10e963a08b00873f212423542b58af62dca14bcb010aa22b6a141ca9914ca516c56b425fa72a07961cf8afb091a49f4209825f03ca165c14b81a315ea042c5af41e5890e22f493e8a9d15fa0794534425f891a49f424384e7153a247c48d838315fa487418b872b0e9223c447b889b10a2535c7b08609080a113412f859d117a29a44c083a526620c6c0cd828305f9097e93e8afd090e1d2454e848d243a23c444d8f610a3a535c30488f710a20c5c1c1841315e61e6c57a81a3033a53741d4834d26f609e4111867b056a097c56542b5833a0fc42cc83cb1d460ad492d82ef05e21aec54444a1833e01dc0948a88891b2294243cb0108270e7c8f98afa873f22f4364839e82cf059c2cc415f87f6057a1e2c7290e561c9c5d8425f8a9a154457a41cb8d26259c20986e881572db426e8b6e813307145dd931b085e02ac04b809915562c6c2e588ef1ede0ce4561834f20d102662b080970d4240744778fff03960da41118ef5228a194c1bb815b0132097c58a93bf15c9072e2b0901d11ee21444778f6f1ffe25a404c83c525a2121c3d6834d0396087c1d14487962a2b949f88abc878b2a8454d93f1152d07160e28ff0849309248e14267849211220e2c3c506d207144b4838f04cd0f161b48162838b3fc41b4834d032e2eec98d842f0156025c0e28377078a25dc62f43c586ee23bc47b8f6f10a20e940e5c1cb20d22a5c18b8ac283972a8418b8b1a838b10bc0558369012e41cc2f8800b09fd02ae95e8ff106d20dac2464097890e02ac04b8b2b163e152c580410b94fe07144bf40ab890e025c3cd86c901560da411182ad06920f140d1922317761eb49bf863d22de02a48ec8161020a1dd40e540ab890e025c350810b0e7225a43d480c729de42440ce80aa8217025c1c7896909ee29fa04bc0971fe102aea6888f6812f296c05480ad06d202ac1c7816323b225a43d482810216496404b448d952a2b1c5a39439155d121e5dd87eb15b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3b5a02dc59d085e0cd425184b103d64c5416d8dc925f2032c3f3835705fa3c8420283f703b20f4c7958f230c520fa2029c0051e52006479380fd09c20692006cf551cf60014794800d0047061c6e4400d801a00140118f28801b3d5473d80051e52061c0068dc88033001479480191eaa39ec2a38147211a4b240148107021238246818af309ca3c842088a370f5e150200cc1a30b6a3c942ce8147000a3ca4273852d0a0a3c8c1fa845900320af400080dd00b6039c182881504263b9c79586cb0be6127c85783e080333c342828f23034614b427385b51e4a16740a380051e52340c0298e09027604ac02d9137060a006473d405b90a6354a00cc1eb00e2340c0298e090066001479484591376214c7908d53003203448aa8dc880330fd402387d700b6217421783df1c710016002811d1e1a04d473d80190b621404486928f1c1204ec9778f23008e4a9479280a5011e354c0738ba2814b3c340f881fb03fe07dc0078ee71de63cac76980a51e41023e13e89bd1e4100660028019011e354c06b8f250b6611b2047c019000a051c08f91d90b6637240688f2480333c9c00c8d53233e382427081351cf6382407c811d1e1a050c0718f23008e0fdc8e281fb03ee003c7798ed31e420aa42e7808e81c704d473d80f9000a039c08e8f0d0286051c979821505b647140f581ff10263caa00cc11d1e1a3c9c0a181351cf600140a380191e46143410a92b9259200a407a8e0922fe3c9409f81c508763c84071800f238904fe0188f0d1e4e050c90980e324f6003c96e8dc90fb210bc9514019826a39ec018811d1e1a3c9c0a18005028e4a24681804707ee006481287fb027e4574704413f84624b2207ed19f1c11006609a8e7b010204747868005028e07ec0ff80fd001e3bcc795801905f23c9209ac005028e3d5408291371aa64d8c2868f231c12047478692a713c63c9c27384e1023e16742d98f25087a081c2e4411f818e412c568411d823a37241778f1f05e63b9c13787a8823b0014028c14723ad00667909213136500167c88ea7000a047c00c8f23000a3a9c1268f0d027e04d4793821502de11fc93d89d722f24b2479092131e4a354c08e8051046505be00c8f23026a3c9c10a8ea7000a093416d92c9023904d600c8f23254e39ec20580051d4e05b494781731b9100667538135254e39ec00c8f0d02da4a3c6e4802109a60e840004019826a4a9c00c4135800a4b2479383f71d4e011c002824d023a047e46b8e7b02de0952007cf0d03ee003a08ecf271c12138475380331e1a050408e902511561fec09a411d9e1a07c477382ff0565003e08f8ed2800b003c12085011e4e14347918ea7049a16a47868e091e4e0fdc753814109ce0012007c00f023a198c73d411d84b6090470485011e4e143479183f70239096e2808f270b523a9a00cc01904ab0bbc78f400f9d4e093427385010a1a3c8c0238f2707ee090400740199d4e05bc73d400f9aa638240198ea71e4e05042d484e117fe0bf4063800f03d617041778f2100320e4a126c0db01a603347928d53248a3722120c5091a0608c623a8f8a81fb051407e8d0303e207fc0fb8ee71e563b4c2458496842b10040ec917f1e490846704859d251504e68998d03048a095409c41f59a06036c06c80cd1e4a3bcc6e492cb253a1a8c122813988d245e208fcf0d1a0607c40fd81ff1dce3bcc79592eb1039038e02382db24f63c8a01ac41101c604e401a40e381c616bc792840307ea3cac79184fd25c5038e0ab853d0a8a13f43c18f2307f23caa01ace4b023e139c0ab8e09006a10441088ea7049a08540f581f500f63bcc07186f2842b392c09885d0842304c407b804302ae06e42d882bd0a8a000493384ad03ea354c12e823101aa32c48e2855d0aae2d9a09cc1b90822340c0a592a70a02150473d82151d4e09341088e090272093c97187810482228a127ce09006a06e4786883b05ba07dc9498909219d084628080fd1f1609d4488411f8372104410a8ea71a06049412781510a8205ac73d80ff04ea047c05c91f90f0e274c10886f2849f104410a8ea703720934681824f25c609040ba89bf1e3d093e70481b91e1a20ec18786b0849b036c06980cd1e4a354c6e48447062108562d88982840f115c22d93151b9107661fb83fd1e460ecc79040a58916340c0ec80a51e1a0bb478f82f50fca1de473d81811c95076624582091a06040c15840a587563c9c0a1831307fa008401481af20ce0f041048d030792484c91b81d9045a093412785cf1aa6081c792843f079a215c3f380a5207e3722103cd531c12122c681843b038a39ec08682b0838b1fbc8c041178eae1d8c2a04005806613844b98bff10fa220400287f7204a0c5408b4019881e03c400c41a58a8e2bca0b9c0292505059e2e386cc818f031ca2940fb8aa629a2074c0e9085e32b2074c0e901f605cc0b387ad038a4f8412f8ab5034a443c5dd8517040d059e0b38214847b114453a417382ce05cc10acafd0aa22c6a0b9c1730e7e0d3407481c5040f02e43c893e1117607947b785f113fe1ea20e2caf70aa22c520d2c799083a1aac34193e1115e086c534417382ce05cc228923914e905ce07481730f5621cc350828514e2181c3d4417381d205cc3d586a1034a0a1453141a58f561a8414287ab0d42197c88a8a7882e7028c47988ad1fa6) (ReplayFast.packedGroup 6 0x2a943d483c100021834a3585d704fe17da04bc0cf01bd00ee3d480ed153a006454d8aa1019e2abc1c0945511de3ffc479857d08421e54266854902b6451453081e301b9006601d8aa900322a5c0718aad08a222f4530401980762aa4550801901ea2ab42288a610a9a033c04b40f59542153c00cc019153200ec5548aa1019e2abc05188ef1ede1f3c07a8aab2636446c55640f5819e2abc05188ef0f9e11445308769012e2ab47fa8428803300ec5548aa1019e2abc07a8aad08a20df453086a1244e006405887ac8033033c5578aab0e922aa405188f710a223c444d8aa1120a242455280190e4e24948f28861037e15cc144828709320c6c17e403b80761e7c54b879b16d6036a07ac555154100ee550803b1532154454e403b80764f3a06fc4510132298206ec8731549033e0678a9c81b73fd400140cf8f6a037455480f5019e2a5c06d8a9f01be2a6c26587a911162a8207ac0dd1552037c0748a99263603b655680e3953a154c55040df8d8a0e2c88a81a313422a5c5508163240d037606e8aa081a7148c06940dd953a03742a98aac81bb1af406d80dd0df247a454e40dd8346268493e810b01a62aaa06dc0d7209a206c55480e9153216348598aa7297e1a943d4828101b62ab498d8a9d10e62aac552874b1059036e40d8aa90f520a048268aa10b1a2a6c3da86810bbe000454b9129019e14bc93f85ba81b31d7c2c8901a81af2a740688aa081a71da451a40d18a96031a067caaf155644549bc838d0f521b041a68aa70d9201f41408ef50b7e2ab2066c2811385032e4ec83b7061900267e89339001102d6439927d0d2602d2064c08f228e170205ad343276202d4a3186eb00e601c454740b1869a3dc2052c819016a039c2e0408f81721eac3498bbb00fb0a4c03e800080ff1144532407d8f52087c113405d818a1afc38c405b8ece23a202cc79d12d900de204803680ab037427440538f3e19ea023c6770845010e1e28938806f45e42274035a9622d1a011c3ab05f216da00ccaa915562abc4178aa4802b1c0c184400f884611a2006c75902d21e22002c0712155000e00a8003000a3a9a001c0150192340c0068dc901a2032c0678f251aa63bcc00185b3001e006480a83c68033206411282450891003e36c8899088222ca001c00d0006513a006d1d9002a354c02a80d71e4a0034793800f0006392c70480f726ce27c410881a2802b006400186f32352005200cc00d1e4e005400c859f1e5100669b38015001a2b4200ac00d1e4e003c704801509c2000c725800f024e382200ac00d1e4e000c725800f1c1203dc098804309ce27c42768f23002a044c3fd8019254249e40118f248033000c725800f1c1203dc098801502261ffc44187fb10be003479384ed1e4627c427380590a56006475380351e1a519c0f880371dcd00d602c81eb02a600d479581fd0c3e3bcc0769169139616cc79082d71e4900d60a980031c96003c70480f702620b442068f2513120c146e481111aa500660cb800d1e4e000c72584ed1e4627c4379816b08fe41f473d4015801a3c9c00784e11c110036023805b1d4e00342ce80031c96003c70481310066010c379816b02ea05dc73d8f1f1e5200649958f250002014c02e83a10382409403e8f0d10d61fec2728157002a3c8415b8411006a0efc7698f2b041613a406f843d1aa5017602d8ea70006392c0b58e7b00323c940bb8f290de60fd41fd8f2301623c8202dc0470006392c2d88f29289e060c9178e7a80a707bc0fd8ee705da3c32023c1a31d4e009e0ce80c680333a9c0018e4b0de605dc8388f28801f00640238019001e3c94077814d0006392c0c181a11e51003e00c80031c96014c73d800f01c2016a007c05d003205346798f2900a639ec2a38027003205340018e4b1a06473492581a915e600a4150800f0556291202ec05d1e4e10046a980d7087a123c56880531cf64b0c3f68871093a115c73d80190006392c8e6802102fe45ec6e4405d80a639ec0018e4b23b2016e0bf8dc880a74d8c00c4047a6c639ea013c0191a06473408184752495008e02e8f208033009c0118f271d4e00642d480c68033000c00c80230b8241c437940279cf63a9c001816b1c95008e75380031c964a140b58e7a8033000c7258ea702ee3ca2007c40b022e405a006c0db001a3c92002c0d303ea354a001c0031d4e0014794944102fa05c478f8e7b2656284a006c0d901a603340068ef31aa637242518138801b034c0668d5322f23722001c003000a3ca402d8e7b001a354c8ec8022801b006400684e71e4e014c7928401000a3ca42d28e0900b639ec07c8bff242604f401980d7011e4b0c21792dd1e46011c22c807f031221ac78f849f05de1b247868027049e003c3b58ed3231e3caa047c7e700ff006479380531e4a100400684e7000a3ca42d28e09027a262c294805b1cf61fe49fe81891e3e0bbc18b8f0c80b7006400280531e4e382409e80331e4a100479485a5001a139c0a38105211e44dc6a980d7245e0b6c6e4805b03221f9c78f898b03820bbc293800f2425016e0298f2501ae0064793813d006610040028f290b4a003427382db1b9201fc0c892f925b23c7c2178f2105de003c97f943328cd014e236800d09ce00647938147000a014c73d9363020a423c7049137006604f42708d5300b62b2c21f8f21081e)) (q (ReplayFast.packedGroup 6 0x41940378121004202bc92a8f9b228a451c3cd8f8b10e603942e090731fe2158425185f1069a099c06187a901e61f0c1f340f3812e0a7c25b809e81cb451c92585ba810f13ec23a407ba4023f4437240778c2e1aa439589f3037a225c203860080e716343f94071959e03a458c406580ca01c403985c100ed01c603887fd054e019452c83491f8a1bac24d80b90f3e4a1417092e30dce140c47080b90f3e1f5408e84d520fa44dc079407380ca01c415386eb0f3e43cc3bb87830de101c60388073054e01943cf807b069219bc30586910362156c16f407b80e201cc3cf80ff2316053c36e816080e701c41538123017201cc942834929160d6451e407380ca25ac2e0921901ed01c68f982a705ca0b8403883452782047c5964071854e0b940918065017201c485d8fc5052219bc0d880730d222a0421583592742170414a407180ca01c42e090f300ef25ac53f4071854e0b84038879f01724cac37382ef04a501c615382e101721e7c89287d480cb0a9c3cf807100ca47cc03d80770db21b7c4a781271f8a0d2404382e105de09942cb8252810f03fc2f7407780f647cc032807113a601dc14a407b81de3eb4043869880bb1e7c072805c80ef12ec25c811c80cb0a9c05c846500ee12bc25d80ef023201c40328a7e80ef0a9c03b811900e21e7c3b388db064a01ec8258a7f09520192095c2a707c60d22093c2a701e2048ca45407781720d640378077054e02e43cf8fc50692049c095811d0ece121434c84790856071c3d0946928f63eea095c2a700ee01bc09781279f8a0bbc0a286988233049c193869902320a9c16f812b029e049c193869902321e7c36a8578825701d43cf814f0db61b5431881d70bde4742093c071024e18ec3c54127824e41e43ac879f0fa5049e0939359064a01c409580ef052904ae03883890f15049e192812700f612a42ca4127895e1652038c07120f20a9c03882e102ae0b9410583a680e3054409383a7054e477c03881510256105408e89d2825f0474543412b82460eba093c75b0f3e06a2091c20f120d047e104914a823b0c7418f807a822f2bec56a855116310456a54899b00f9044e1b984770005041e58f81038aa62c0206dc37101b503f613487a881f313d4091400787fa001a07ac6bd0df102b669b82c11a8d0216042817f030602b46af8d3126ce358a056c1551ac2053405684e11a6d02b60aa80ad010a060c0bf814d1a6234dc8ae87ff1106358c0a38155025e01dc200852709ce262447d40ad8b4e3582042c1471a75017e529914b197a1a5c444405397a232b2025c1690f0203d2022c22326e24fcc022404990c62bca022c79f044600e48b993770346039c0cf8155008a448c9d380050d4649641a091d9011a01241868a870eca058401481db17ee1b1c25985b680931e7c960808d036a06bc1808a7d107a17740294045889216da01cc04500724fcc1119469170628945118a8b04ba012c02f8049010a40f4244805301c224c4167408580720114024805f044609745458b8328d24fcc02585bd05f6082c029404980be088c12e8a8b170651a49f98039008a012c5128a23010a012202fc22304ba2a2c5c1946927e600e4022804b00be18aa042d03d25aa122202fc52f00be50f4042903d132d02162de89d312620bea025c04b0aca14bc2ee404b8096014e001800107363c6a025c79f03661dec19e8781022a0d0c1a4867306ee056c264804b097a14bc892404b8f1e150c5fa8bdf21c2130c60840458096011407c404b834616dc022c03900961e34022804b00721e3401c93f3044651a45c18a8b04ba06cc1a182ef0b7612f41718294809700e49f9822328d22e0c5128a231516097410684170c821d5c0258053097a478c1f2829480a700e4545825d041a105c11194690c821d5c2dd804b85a21e249bf866a807300e404280028073012c0298699044600e438983430606391c4e98f1b263203840c68dc480bf02b402f8bf880a7097454582e7044600e49f994691446014c106863d26b6191c80f8763274e041a029d3f3044651a400080030072012c54580fd07363c6c3b3876508fa0ed201cc04b04ba2a2c081805305ce3e2c01c40538206012c1118b8300a64f04153879f0de229249b185ba8207012c111946900a6288c545825d0d320b9c164863d022628440888102822703f4001411186ba000a085c77524922cfa083c5bb0529012e1118a8b04ba06cc1a194691446012c178822303660d0c17682c880974fcc1119469151609740d98349068624c45128a230f3e18f4178810702a60ca491780b902160bbc9d38fad01de122454483bb0bba2644025878f1845042e1118b83144a288c545903d09124e9c7fd83d107d2098a083ca8b044624c412e81b306860d2417782f1020e3f5c3cf80b90fca44d4129410784a6519407cc5b901f1040e2408a2a81fb00041cd8f1c81f325ac06340f7886a2c9a07ac163224a1c82076c99708aa2a645698a65037a492c002927f03ba318c76c8b631bf1038e89f92df0d3e0fca06fc1bb180903764cb8aca815b161c56640a989c2383204bca9d00332a842a991e9155a4c6c5558729019e2abc5508019153615f406b931b15562f1447b885111e2226c47988a710fe00ec54b874906fa025c55484b3295204dc37c91af069a0db45538873275e02a4056831b03f2) (ReplayFast.packedGroup 6 0x14fa012c769001229fc3b482b700120c5c0ce802b16b222a401f80251d76002401b403f801200fc2798af2807f00ac15b80090ed22d640ce80090ed20adc4548eba806f13cc03b402b833a00240d183171d4900961a7815d06f6256a010c009004d004e1458617074900260048873011e033c009899900421a7c8398ff10e06492c82480250b1a16cc9e393a7000a1094071824904a2095c551864707720542012c0250012008483987032092004c047924b1fe20d343918999019e21cc85985b7203612c425a92590c7a042c544803700560f4c08f804901bd00de0098009011e266401090730e0642cc00293c710e6406c085863d2496033c93a89f4804b008483987030012004c4cc88730b6a16c40aa84c70f8a039c9d79259133a104447e85408043004c00480210b620094a5e920e804b00241c588730012004c4cc80210b6242cc085863d05b250f40aa85b5011e01c49d38cb924fe067c2a080e11eee52fc03987a921a2197c33780ed117a09842f8839702ba0a32010c013011e492c0048873274e00848f9838b004900860098009000a4e9c04789992496033c439879b004216342c785b30112009434986bd241e52a45918aa30be20d341b6837704f2090c14f841b0f5252bc110883f108220a43e890df056a2b82012c3d7016900860098009274e023c2db8a1901de1c0c824901b0981004e02180130b7600dc2de40138026010c02c80090f3616342c780210cbe1a8405280670131008602180090b1e004c02c803f0b1a027c02e92cb10e61e6c913806d120202bc3e186c1004a00841f3863d02160f549d1811e80db03ac0a2405980121a4c02c40438026002404780cf10e64c6c8398ff100861c0c1a6806f2092032403685610b1a476406f80f50b1a158482480cf01ca170428e806700f22c645748b2f16162cfc8848fd7099a197418b8b3700fe2002072c5af088e02a2036c0c9001241cc381904900264c6c43990b3292245e431e806c8193004c83987031fe2002406490d10f91032698d80090b1a058c45e814e802721cc0048013013e1a7c8398ff10e063fec86893d50cda1f1a04fc009019200dc2de858d0b1e058c7fd8067085a027c04c40c9811e495443980090b7617042c78163286e3fec21680b5013f1a4c35e833f2951004e009805d001221cc04f9437006e16ec2c780c90169037e5798add04be2ad45788afd02ba133c210829f0e9a0cca064d20f001216ec2c7858d23e617c404487a901522bcc4ac8adc816b02a401fcafb01d22b2a01bc0090b5e00dc1aa906c806f00241c58009007e206c1b387a929ca01c411c8036807f16bc0049341147a52cca5e803e813f004c02e80090f3617042de86ff0b1a163c03380990d7a49f4591809f0396052c4e389a516c6273204fc00900ce150420c892f013301c457d80378aa22b52009c013098e1702009cff1069a41cc52d88730bda4c6c34f805d0012023c0678099006e004c859810b0c7a41ac5e04013896217b42c685af025a444401487a90be2022400983d327aa0e144609097231a106c420810b0fa2047c15a8af2806f2a4c9b3907326361a7c00490b3292a00dc47e4099896a1c0c04c87c50b7619b40a593d5250e2f0a04cc7030132052446940998b5e17b49f3815900fe4d9c036407f8d823fa417f860480db042c5e0405d811e03940648f8b024200849788a928013027c03f808f00ba01b48398ff1069a025c00480b5067217c41be8099167e04dc0a187a8816b0024047807f00da21cc11e80de8013023c03f809f00da02d404b8ff120e621cc26d85f106d2002403e40df80122cfa036c115013e01fc047805d10e6167409f80df012e2ad457b8afd1236247c145806d0145037e02e8551027e027c03f808f10e6037c00c8ab1121e2b5c4898119051504fe047807f013e0da409f805d0aa2097a04fc873011e027a09fc2830f51046615c80a2815302a44c78f3e80ff04fc98d87390232448403f927d15a904fe05a855100b902d602e808f1602079428b8f7100ef023c0f28ab480bb023c03b845f00ee02d402e8873027e2c7a004c79b0011054e1ad8096827f1a4c550813f14e2516c5c5413f94da0c5c3a4945b0bea47bc30486e30d762e3205ac0b5163500267f88643001217b205ad27d02a5017602e8077917a04fa02ec077016a16cc4398133163252a4a1b805c80ef02d42d7808f10e64c6c2598b1f012e2c5458c8a6d00ee2c6a05ac0b502a704fc45e845e827f023c08c8b1f027e025a05ac08f10e612cc2558af3286e02d42da80e5241e12e400288670a2a177453d40b5a95221cc2599437016a017602e8ace816b12ac45e8163071e41ac13640238b7a16dc24d866502aa008a02ec0b50d26023c0d6836d00ba054c21f8d3102f205b46aa833b1a79054e6ea817902da3cb419d8e8282a3042c4fa414fa74a4c349878145947a17020a1cb3915862bf42e2874f03e504fe58d8af309b62ae2045c7510b06022a09ec3510e923f944778f6f218e23cc414827b22ae05b450d40e3a5be28a40714139a67e170209ac38507ba02ec6e641319eaa081208fc11f1e7a1394708411f89c2047a093c12713823afa093c18f02fa38ea08fc4df1c15046604789e681ff154c60c40f7a6320b82079c15d06a615ec4dc88dd2332193c3268c428187447c03a899480df))) (q (q (ReplayFast.packedGroup 6 0x401402d406180220034017806706a6000c03880b9008642cc3d4883706a6000c1bc8fa100020a0458c84cf01e5010e01780670f520de41108079018e0d4c2b0858f0b1a022403e872500860e4457480ed1631010e0178079018e1634044806706a61ea411083790ac2163c03e874d00421f043e180110f3a003403080430c1218cc0f680970172043c86681d3023a288408089c480fb2bac0768b1a80870044033800d06a6142c0a1401180f2031c017802100ce1ea4006822d06a6010c397807d011201fc2b087c10aa60e4458d892d162a2c644c3801111c647dc58b407f805e1ea4006822d00ce42cc41b810b00fe0f0c45d900280ff0d4c59b8b3f12820044597407d80f2031c017879d00a616342dd811f010e1362021c079018e00bc3d480670716010a03dc5df1635010e57b8add0e2e2bca017c10700ce1ea41bc800d06a6161411f802f0d021a1c467807b0e4a28243a4865100860a7404b807d0aa6502c58a850b03a61824312813f19d21dbc58b919f01120c4c43681df150d01f6239806680f7019c1a98f71163501e62ce805c80ef0fac58b406f809a0172033c7450169018e53680fb019d00be11083870d6e1ee2010d47300c600847f488b71476019c6328b8f18f20f7405d934f233601bc89e85b301ee00ba037c06f04b204e2037cdd71d6222d483e8a8280cf018c0108a3b1859018e0108fe9116e28ec03187610f52019c07f807c80cf2cdc58580bb0ea60f7424a823703be04942194063947622dc7f4802100c603fc51d88b71fd20084031842100ce02ac5c282b5111e1f44821816480cf28ec45b8fe90042018c05d80670aa62f22033c38502ba374c83e8e8080c701f403f807b00ee01e4210866120c60ad2017c65f17a62e3c616802f070a02ec03183ef1b9e372c21c8bf4805f2f4c6328b8f185a04d463c4021916e019c51d802100de03e430c8163116e235c3b08fe9018600ba037c8b700ce03dc3b08a3b00421e740b1846111da02e4038806f000503de3b08fe9116e3e041568131222103b626793dc819b00ac0048002806b023c1ae8097054a0d7c53c80ed069a00d4032828f20f603da01ac08f06ba025c1a682a5024603b41af8a790c921ea45a18035166a2d1c066933d1fba0a641e0934501e244c422a8ada81d703ac580411f823e050e0388002827f02e4510939125f904de7458e5702fe377a096c3eb03cd002600482c681b7002406d412180123fd208fc009038504660048610822b002462241138012203207ac009065903be004832281db00242b540eb80121d02074c00927a503960048b2881c7002452440df801232b206ec00914a90366004894481af00245c840d380122d12068c0091639033e0048a768193002458740b580122b12057c00915fd02a60048b3a814b0024576409f80122b6204cc009168102460048948811f00245a4408d80122e9203fc00918d901f60048c3880f700245d0407980122f6203bc009191901ce0048b3280e300241b8406f8012025c7fa82c7068e28ca036c2ef2592290202ec00926510166004847680a7014c826858d21661d7c2db80ef0941014e00494bf1972014a024c0a901b9010e14f879311e223bc46387cf0c9500fe2dd83af0b7900ae0048374804b00244034021a0d644f42e04019811a0cec01c400d82260026006803f0012031c536854b007e29a4006c019004200fc578825f004a2bf439c84ad06da0c840064025807e006412f8ab524d2086c0218b0115e600845788009018e009406780b900560a9457d880301b21324a258adc8087006401f8af304be2ad49348f708033010c0248b1b004a023c00c4049a4fa0174021c00901a100ae1a88569065e0e7a013cf7d0f750086015802109ce009c1bb8009034608ac021402b801215bc063401d8d1e0072013c027007e0a4a013c02109ce00fc00480270d761afc35e93390f5213c42c983ed070200ac7a44027a4fa009c010896926a20082013c02106ee002406384e7290200ec0128b1b0ac621cc01f94810076009453a869300122cc403d81bd1dba4d3c2cb4021804200242738963004e0122010c02100b2017601f845e80b3009ca394021804200fc03e40218012031c01384e700b200842918c34804301640108027007e29d41a894731ee22d1a010c009018e008402c8ac30a46009c2738c3480b300240638563004e139c46f80498b2e3cca010c009018e158c01384e7009200ec0128b2324fa26c45a387bb11ee21443d4803f0076009493e8a7502a62c8c0108b468093009ca40400f801e41aa013c0490012031c2b684e700121ed40d180270b2e3afa024c0490012031c273805900ba2c6c2918009007e4f140378fc7004e3aea02ec03f24fa0a4a02cc03f14da000413d87a88093002406384e70ac6012402c805d168e148c2cb803f14f21ea413d806d278a01bc0048fc7004e3ae2037c03f001208ba036c00912b90176004804900b2056c06385630e72002401f8a790f5209ec273879b00ba1a4c3ad8cdd0346165c01383db1d3622245e1405d807e091a02cc03f00fa0e3400480c709ce00fc0d1802702ba17c45a7836d0122034c56140498012031c2a5825f0012009c88b40439e663afc1cc8000807f4af4004803f004a2eec06b403f8012250c0634037804e3afa015caef167a0f7458840218042) (ReplayFast.packedGroup 6 0x16740d182ad04460d2c7b9879f0b2e166401a8113005a16744b584710e0e038a01ac09b08f6041430c402f80020a04079402381b6008a00ac703009e005200cc365003200bc83d927f029a1a62017c365003200140d193a70c9201142d980a701ce048200cc36500ca0a9c01a8019024603d402c803f018d006601a822306ca3f149e08019007200bc8ec806d04a500d61b28065039e00d408680a6806b0d940e7806504463f141bb8649045a00d4053c21f000100d62b080650006032c15b879f065609e407f80dd01ea27a407887a9002602d401a86ad108a1ef43f488f313fa22b4367877511d64a242fc80a68273133c32b84be826b259406b4131830e063470f40c59e6606146ef40759526013403a925d018904be22880ce82570c5c419889b058a1bec7b0408984721b2418c407580ea0222093d3ef0111049636493b682432a8c044402380460222032c06501110476a368088809b013404441179592022208ac3370111044e4858088821f1b24878410d8d9232f2085c6c9049504061bf808881ff1b247ee40fb8bd6022207cd31d011103de408808881eb1b2489440f3a09e0222076ccfd011103a6312808881cf1a5c04440dd8d920a6206dc4ab0111035e3758088811b036c046858101ae1604579872f0b021a042b0858916ee04b404c8b8c811b032c5c9808d0aa62e0206dc0cb0aea2e4c2c0857b1711032e334805c81870e341568114816b007c1b140b18afa221a055c2a5025d026600f8f8c805f0d94017408995f6502c04c407f820a043438683070f620ac203ec2c11b5d01ee1d9844480f32c946fa403d8ece16f401e85c080eb12ac2c585bc80c3186495380f880b3168c1d785aa80973ccc6ef818b1cad00360d185b502aa0034025907b274e00141828a250ee6037a025c0590346003403c836500ea088c29785b106264434156804b022615dc030404b8ef6012c1a5407980ea1e04190821880eb00340aa800506520d94008405983460086010838d0021003603a800d00b2082c0aa832905a6068c2da819f274e039c3cf82a5017215043b3807b05ed01660d1815500f214bc296876700b20ba4176800d0f3e06dc4128005221a4f1c18280b90cfa08ec11482eb0676293406f405980f200340d187670a5a14bc2da81550f3e0ab49e38f9d00b202e403dc7e502c2293c06f407989ae01d619080cc80e31b34021406f88a6019e0498161020a049c0f040619bbe3a2c0bf895280b30ffc08a404381f629b201ec501112900ee00f8002805f088c3cf847502560724175401f80220d7c1a68063003e00bc9f98b1e805f007c008835f00c6154c1a693f31601007e017803d0aa62bf41a680110f521adc01e93970b020d7401d835f00c642ec1bb93c102b6088c152879f0e92007c02185730596045c59b86a311d629f4264888715d1010e01e855300220d7401d835f0ce2018a00fc03d0aa600441ae803b06be018c3248af70e920d74008803b06be018c324834d0f521adc01e939711e621fc00f88ef1ffe16042a9937f2782056c3d187a5054a1e7c16586230c3a010c20d82d5245611d44758b0880871d242c082230f3e242c37086bb15ce24ec21081932456066c0cc8a57073900f61a680110f524dfc1ae803b06be018c85d83770c924f04152802f0f3e2c5458d857314122c641658b1711d61aec16a86e0805f0d74008803b054a02e43cf834d0eb60c843788788803f176449940138d0219fc039401180260044033801f014a00f4068802f0112163402985bb0f5205ec1b3402f899e222c3d4401f8022019c009838b005d004e0338011011e007c06980130112010c02c87a90e920df435b8809027a23c447780cf11363dbc94d809700c2142a02dca2f015d0166047837d01a601cc02c80a9201a1834478889b00b50166069808f06fa161c89388f311e220a444d805900c3182402dcce9015d01663b280c7011e1d241be87a901ea088435b89e5260e04f40ef83d9019e4d3434b88cd0149004e008801f01a6023c3a4806706fa1d9c00980d11ee20164090850b054a01cc2b980610132183405486bb2216279430180a503be53d43d440138022007c069808f00ce024406c860900b601cc0098097054a0344030c74906fa3dc49cc858101d20d3447888ef220622447b7864f0c9a30ac465405b801a047c0e98011023e03441528767011e019c02d80b108c5016e008806702c603a46684043802203442a580ae803f007c01ec01100ce00be06e80e9222d007e0088043003e0264017808f014623cc4568829001a019c06d801f0132255c30487a9007a4eac0ef867f11f201ca017c0110086007c04c8067110a00ba021c011013e03440088551015d00be87980da8023004401780ea802300440378079018e016c021806721e6043c44287a90992222c58c405b80e2019c1a980028087010c017c7b5005e019c1a989b71ee2028c57988ef0f9e1682021c02f002201e4063806706a6010c5748aef110a43cc0a140439ef6041a017c06f002301e406380670f5200bc02d80111036413459f8aeb0d0201ea008c02f008642cc008800d0ec2406c03a811e80b701e4063802f00860044006806706a6000c038805b00c2022203ac50b219a02e43ce8f65043a01d43b082a51206032a02dc1d30a1602e4859869d0f3a014c40d85bb059a)) (q (ReplayFast.packedGroup 6 0x8c009800300e5008e39d869d03a224741ed8889003f44945494003803200440658007011e028c47988ad0192007c04b87a9286a005c3ad879f0502000407a87f5024a11441c187510b0e1aa43ca80d90122170c39a8003069a042c087802716c202b45028199010626b421b4003800e006400880cb011e005c06480a311e2007c04b875b0f3e1ea4140800101ea1fd409282ad025e088c3a8879500060d240ad932b223e01e415d813901a1007e00880cb000e023c05188f3115a005c097864900261ea450693aa800f001c008401b818e004406585591601001e065803b000e041a00cc0110036032c58f81030031006e00c801b000e000a00dc01f0033017400b852f01121ea200bc12f002a0042007c0cb0021002657e8071015d001e00884510036025c1b28042800b003c0068009003200149d38017000e060c0c3802300ba00a493f8cab004a16dc2bb80871b0900a60a38d84804b42cc08b400f804a001a006c04d00b9002602e804d002e001c0c181870032002402880288013047c00293c7002a00ac0048d7923a237048cf81d51ada01f404b400780ba00640068007028e32ac28e85b6800f001c00b8e5703023cca003c137002e006401191d901c2067c0428081006200348868cb51392001402f851d00ba16742db8f1b0002385472b800f03f6035427080a1000e02746408f4100f63d22006c02d003200149d3802300ba3d4c81e800d059e14bc16180e1005e1ddc3be88ed026d00be3c780f8805b3d4c00c8155033e03849d38005058600341d680170046031409b802f233e00b400a802b0469005e00b8e8a804b009401b8576804b017400c80e1033e05542db805100a6144c237800a802f00649d38005006a051c182927f10ce01448cf805d0b3a366c16d8e871be200040128d3d032211740198e8105de0bfc73c8e6f135e04ec135801702be02f40208e6b1d06015c3f84035806a006400293a700ba00f407089f90aee002c05583eb250100f601a803701be002c075801101da16049e08132806f25540084035823e00a401a8015006e06347154037803201740268125011a0a046c44035805600240988d8c8053047c15680c30032001402e80e1221a44f40608095069200ac00a875b061a4a041f58576804b3a1c09a80008047294c00c80231a0e332c0c28181194a014465f40238032008c0c48187030632dc0288ca280470064664818f032232cc0288c9e803302cc02e85bb00ba00641368bc3005a047c011801904da2f0c17782ff060600b408f805d12aa16f420a848f055a052c9d193410052042438d891d009a4aac06f8bf7004a17746c9811901d6004c045402d829600b2017c14b023e00b605c80870606240a011c52f002a033200cc01105360174011802d0a5e005400c402d8b76017200cc087055a141401580190691008e01a8023023e275c00c802d0692003c32f903f023e00ac38380de805b0ab408f402380ba16ec0118a3d053626349d1402380224f0402e804d08a2018a00cc66f0cf242f40238482802b032c0118015034616642b28036802b008c00a837701960064016815b06761ea4005802f0076023a017c097008a440447787cf0d6e16743a480490096029401e802f0dda110c4c3864f0c9a00fa025c749220223d440288ef1ffe23c444d80bb032606540a0895f080a012c08880d0809710849df80b12456149c268887a80931adc4da402d8046032c156801904460d241a680970f52002c01691d91eb644f483580010b82087c28e811d022a035c0dc860900924404478804b15d61cac095404b81de1cac0d34049968e023c56d868b135500b60658023001600543d48019012e0ab41118349069a0ddc025859b009202ec0278b47005a0c5c6e2925d1f5a0bbc03a404f819600543d4801906ee008c15682230692002c1a68097009202ec6cd804f008b0114069404f862e245c6e282ef157d012604b8aef15d6029401787490091012e6ef8e8b017605b4577891715d5012687e88ef0f9e1adc04b834d039a42844c384430c9e193401f8045a7362c6a01fd0fd11ee2144478889b0b3a3d8418b94d70746101401281fd21fa23cc43288290d6e02ec0d5846704ee01542f98620807b007c052402f80360292011c05d002a032c00c80230ac2162c01e80df0d46128c1bb80970f5226c4016910111e2226c01f8f610a3a1704092802e807f006c069403d84461e7c01cc0f701bd008e02e82230f3e00e4011811280731ea401c8125047100e602e85bb0a3a00543d486ad01960ddc00c8097005a16f425189b501dd00d62de805c805b2d1c992808e802b00e401680c7006a032c156822306963dcc00c879f002a046c9e385b10b664e9c002803d0d463f6403f8160807b3fec8b983cf0091005630c8061020a170404d80150b36235c238824300d5005630c810502c201842e087670252142405f80df066a00f41018014807b03f41008068807300b40638035055a088c1a580cb0032024c97880390b364c5401e4039806a088c3cf836f0d46037a01ac2ad04460d2c7fd80cb003200d49e3803901260144157932b0aee0e5201cc035000a00649e382ad04460d2c9b780cb007241047aa80fd007e002c1ca403f825a07a201cc30b0ece15dc025403588a60ab41118067069500b606582ad04460d2c2ce81a300de) (ReplayFast.packedGroup 4 0x18001000a003406940058006034400280a5001e023c3a48007019e0024a4c88f310520a8c3d440098006003c1c1808e800b000c007808f0706000c06880e5000200240ad800500060344007808f000e033c06d858b0192002c00a86670f521adca6a88f310520044039801701520074009809e802f000c007808f0f521adc00080e9024d004600080110006001c06785c30d121e5c080809e802b00443cf80010071002e0018007019e085c3d440098012025c001800f011e001c067945b0f51002600180d10012000c0648001001e023c3a48581000e42fc47888ef10ea3ffc915841f013e03ec1ec805a801302e4008879f00020d6401c40078022000c0688015000201340724003a8a20004008800700021ea402680030086002c2ba81670016000c2ba8535220a23bc3e78b1b0aa60022009c3ef01f5002e000800d0022004c00187b5002a018c3468b1b0e4a059c04c862b00ee002a009c0130a9e031a009c0110002013400a8063000616042a9816715f9000e001801a800f013400a40038042041a000c0190022032c003808f014623cc45688290706005c354879f055a1d6c3d482810002049400193ab0c9e004c139873b123a02dc1ed801e8007006400880070f520a040008125002e1d6c156812f0f3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28951 : (runProg 6 (evenMask 217) (s28951,get4 s28951 0) p28951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h87 h91 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4562 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5692,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,Z7120,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3729,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1191 32),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2023,(R Z5835 u109 109),Z2023,Z2023⟩,⟨(R u53 Z2755 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,(R (R Z6566 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4238 u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1562 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u15 Z2417 15),Z6914,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z4622 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z5718,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,Z7179,Z2689,Z2689⟩⟩,⟨⟨(R Z249 u14 14),Z3784,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1253 57),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2056,Z6042,Z2056,Z2056⟩,⟨(R u117 Z2788 117),Z7439,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4012 u14 14) u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1424 91),(R (R Z4883 u14 14) u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2245,Z6682,Z2245,Z2245⟩,⟨(R u121 Z2945 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4302,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1623 32),(R Z5308 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2456 46),Z6937,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3158⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,Z4678,Z1103,Z1103⟩,⟨Z1954,(R (R Z5761 u106 106) u109 109),Z1954,Z1954⟩,⟨Z2715,Z7235,Z2715,Z2715⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3830,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R (R Z4822 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2079,Z6226,Z2079,Z2079⟩,⟨(R u117 Z2843 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4035 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,(R (R Z4899 u14 14) u78 78),Z1485,Z1485⟩,⟨(R Z2292 u106 106),(R (R Z6792 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2979 121),(R (R Z7816 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z887,Z4416,Z887,Z887⟩,⟨Z1712,(R Z5532 u106 106),Z1712,Z1712⟩,⟨(R (R Z2506 u110 110) u128 128),Z6982,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3256⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3680,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R (R Z4752 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1998,(R Z5789 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2738 117),Z7299,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1337,Z1337⟩,⟨(R u46 Z2149 46),(R (R Z6398 u64 64) u128 128),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2904,Z7576,Z2904,Z2904⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4170,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1518,(R Z5165 u109 109),Z1518,Z1518⟩,⟨Z2401,(R (R Z6877 u64 64) u128 128),Z2401,Z2401⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z938 u27 27),(R Z4514 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1790,(R (R Z5664 u106 106) u109 109),Z1790,Z1790⟩,⟨Z2602,(R (R Z7036 u64 64) u128 128),Z2602,Z2602⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z4574 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5698,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,(R (R Z7136 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z193 1),Z3737,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1202 32),(R (R (R Z4777 u14 14) u78 78) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2027,Z5858,Z2027,Z2027⟩,⟨(R u53 Z2760 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3987 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R (R Z4871 u14 14) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2228,(R (R Z6598 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2933 121),(R (R Z7686 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4258,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1569 15),(R Z5284 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2421 15),Z6920,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4630 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),(R Z5725 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2696,Z7185,Z2696,Z2696⟩⟩,⟨⟨Z264,Z3791,Z264,Z264⟩,⟨(R u121 Z1270 121),(R (R Z4795 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2062,(R (R Z6100 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u53 Z2808 53),Z7458,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4016 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1446 u96 96),(R (R Z4887 u14 14) u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2267,(R (R Z6710 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u57 Z2949 57),(R (R Z7767 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4310,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5334,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u46 Z2467 46),Z6944,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3202⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3614,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,Z4688,Z1110,Z1110⟩,⟨Z1966,(R (R Z5766 u106 106) u109 109),Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z7254,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨Z1314,(R (R Z4838 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z2859,Z7503,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4043 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,(R (R Z4903 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2321,Z6818,Z2321,Z2321⟩,⟨(R u57 Z3000 57),(R (R Z7831 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z895,(R Z4476 u106 106),Z895,Z895⟩,⟨Z1734,(R Z5547 u106 106),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1134,Z1134⟩,⟨Z2007,(R Z5795 u109 109),Z2007,Z2007⟩,⟨(R u117 Z2742 117),Z7310,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1368 91),(R (R Z4855 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2194,Z6454,Z2194,Z2194⟩,⟨(R Z2909 u128 128),(R (R Z7604 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4184,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1535,Z5181,Z1535,Z1535⟩,⟨(R u15 Z2405 15),Z6885,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3052⟩,⟨⟨(R Z966 u87 87),(R Z4524 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1814,(R Z5669 u106 106),Z1814,Z1814⟩,⟨Z2608,Z7042,Z2608,Z2608⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z4584 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5704,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,Z7165,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z208 65),Z3749,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z4781 u14 14) u78 78) u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2032,Z5869,Z2032,Z2032⟩,⟨(R u117 Z2780 117),Z7401,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4002 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1393 91),(R (R Z4875 u14 14) u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2236,Z6634,Z2236,Z2236⟩,⟨(R u121 Z2937 121),Z7707,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4274 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1608 32),(R (R Z5290 u87 87) u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2444,Z6924,Z2444,Z2444⟩,Z3105⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3564,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z4644 u109 109),Z1087,Z1087⟩,⟨Z1928,(R Z5731 u109 109),Z1928,Z1928⟩,⟨Z2703,Z7193,Z2703,Z2703⟩⟩,⟨⟨Z277,Z3803,Z277,Z277⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4814 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2067,(R (R Z6168 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u53 Z2818 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4024 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,(R (R Z4891 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2275,(R (R Z6730 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u57 Z2953 57),(R (R Z7790 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4390 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5376 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R (R Z6958 u64 64) u128 128),Z2487,Z2487⟩,(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3619,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨(R Z1974 u110 110),(R Z5773 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2726 53),Z7280,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3859,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1319,(R (R Z4842 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u57 Z2102 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),(R (R Z7521 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4122 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1502 32),(R Z5066 u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2353 46),(R (R Z6838 u64 64) u128 128),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3011 57),(R (R Z7842 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z903,Z4488,Z903,Z903⟩,⟨Z1761,(R Z5559 u109 109),Z1761,Z1761⟩,⟨Z2576,Z7006,Z2576,Z2576⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R (R Z4762 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2011,(R Z5817 u109 109),Z2011,Z2011⟩,⟨(R u117 Z2747 117),Z7334,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1374 91),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2210,(R (R Z6492 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u57 Z2916 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4206 u87 87),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5233 u87 87),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2409,Z6901,Z2409,Z2409⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z978 4),Z4532,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5681 u109 109),Z1818,Z1818⟩,⟨Z2613,(R (R Z7067 u64 64) u128 128),Z2613,Z2613⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),Z4596,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),(R Z5713 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,Z7173,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z218 65),Z3776,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z4787 u14 14) u78 78),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2042,(R (R Z6026 u64 64) u128 128),Z2042,Z2042⟩,⟨(R u117 Z2784 117),Z7425,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z469,(R (R Z4008 u14 14) u78 78),Z469,Z469⟩,⟨(R u32 Z1412 32),(R (R (R Z4879 u14 14) u78 78) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2240,Z6666,Z2240,Z2240⟩,⟨(R u121 Z2941 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4286,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1614 32),(R Z5300 u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6930,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,Z4658,Z1095,Z1095⟩,⟨(R u46 Z1935 46),Z5748,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2709,Z7200,Z2709,Z2709⟩⟩,⟨⟨(R u15 Z289 15),Z3826,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1290,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1290,Z1290⟩,⟨Z2073,Z6206,Z2073,Z2073⟩,⟨(R u53 Z2822 53),Z7480,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4030 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,(R (R Z4895 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2287,Z6752,Z2287,Z2287⟩,⟨(R u121 Z2973 121),Z7806,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z864,Z4404,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u110 110),Z6973,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,Z4714,Z1120,Z1120⟩,⟨Z1982,(R Z5781 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2732 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,(R (R Z4847 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2138,(R (R Z6346 u64 64) u128 128),Z2138,Z2138⟩,⟨Z2895,(R (R Z7545 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z595,Z4142,Z595,Z595⟩,⟨Z1509,(R Z5140 u109 109),Z1509,Z1509⟩,⟨(R u46 Z2360 46),(R (R Z6862 u64 64) u128 128),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u121 Z3028 121)⟩,⟨⟨Z914,Z4502,Z914,Z914⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2585,(R (R Z7026 u64 64) u128 128),Z2585,Z2585⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3722,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R (R Z4767 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2016,(R Z5828 u109 109),Z2016,Z2016⟩,⟨(R u117 Z2751 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3907 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2217,Z6538,Z2217,Z2217⟩,⟨(R u57 Z2921 57),Z7658,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4222 u87 87) u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1555 32),(R Z5266 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z6907,Z2413,Z2413⟩,Z3087⟩,⟨⟨(R u4 Z986 4),Z4550,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5686 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R (R Z7094 u64 64) u128 128),Z2639,Z2639⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z4564 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5693,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z7123,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z181 1),Z3732,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1193 32),(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2024,Z5838,Z2024,Z2024⟩,⟨(R u53 Z2756 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1386 91),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2223,(R (R Z6568 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z2930 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4242 u87 87),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5277 u87 87) u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2418,Z6915,Z2418,Z2418⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z4624 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z5721,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2692,Z7180,Z2692,Z2692⟩⟩,⟨⟨(R Z250 u14 14),Z3786,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),(R (R Z4792 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2058,Z6068,Z2058,Z2058⟩,⟨(R u117 Z2789 117),Z7441,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4013 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1429 91),(R (R Z4884 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2248,(R (R Z6686 u64 64) u128 128),Z2248,Z2248⟩,⟨Z2946,(R (R Z7753 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4303,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5309 u87 87),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u46 Z2458 46),Z6938,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R u46 Z3177 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,Z4682,Z1104,Z1104⟩,⟨Z1957,(R (R Z5762 u106 106) u109 109),Z1957,Z1957⟩,⟨Z2716,(R (R Z7237 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R Z329 u79 79),Z3832,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1305,(R (R Z4823 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2080,(R (R Z6230 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u117 Z2844 117),Z7495,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4038 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R (R Z4900 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2293,Z6794,Z2293,Z2293⟩,⟨(R u121 Z2981 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z888,Z4418,Z888,Z888⟩,⟨Z1720,Z5540,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6989,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3257⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R (R Z4754 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2000,(R Z5791 u109 109),Z2000,Z2000⟩,⟨(R u117 Z2739 117),Z7301,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R (R Z4852 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2151,(R (R Z6400 u64 64) u128 128),Z2151,Z2151⟩,⟨(R Z2906 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4174,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1525 u14 14),(R Z5167 u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2402,(R (R Z6882 u64 64) u128 128),Z2402,Z2402⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z941 u27 27),Z4518,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1802,(R Z5665 u106 106),Z1802,Z1802⟩,⟨Z2605,Z7037,Z2605,Z2605⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z4578 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5699,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,Z7150,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1205,(R (R (R Z4778 u14 14) u78 78) u87 87),Z1205,Z1205⟩,⟨Z2028,Z5860,Z2028,Z2028⟩,⟨(R u53 Z2761 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3988 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R (R Z4872 u14 14) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,(R (R Z6600 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2934 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4260,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),(R (R Z5286 u87 87) u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2432,Z6921,Z2432,Z2432⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u87 87),(R Z4634 u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1913 117),(R Z5727 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2697,(R (R Z7187 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z270,Z3794,Z270,Z270⟩,⟨(R u121 Z1271 121),(R (R Z4796 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,Z6110,Z2064,Z2064⟩,⟨(R u53 Z2809 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1447,(R (R Z4888 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2268,(R (R Z6712 u64 64) u128 128),Z2268,Z2268⟩,⟨(R u57 Z2950 57),(R (R Z7768 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z811,Z4374,Z811,Z811⟩,⟨(R (R u32 Z1632 32) u64 64),Z5356,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u46 Z2469 46),(R (R Z6945 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3615,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,Z4690,Z1113,Z1113⟩,⟨(R Z1971 u110 110),(R Z5768 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2722 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3841,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1315,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1315,Z1315⟩,⟨(R u57 Z2086 57),Z6284,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z7510,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4044 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,(R Z5062 u87 87),Z1499,Z1499⟩,⟨(R u46 Z2349 46),Z6821,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3001 57),(R (R Z7832 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z897,Z4478,Z897,Z897⟩,⟨Z1736,(R Z5548 u106 106),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7001,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z4759 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2008,Z5801,Z2008,Z2008⟩,⟨(R u117 Z2743 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3880,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1370 91),(R (R Z4856 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2196,(R (R Z6489 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z2910 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4186,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1544,Z5189,Z1544,Z1544⟩,⟨Z2406,Z6886,Z2406,Z2406⟩,Z3072⟩,⟨⟨Z970,Z4526,Z970,Z970⟩,⟨Z1815,(R Z5670 u106 106),Z1815,Z1815⟩,⟨Z2609,(R (R Z7052 u64 64) u128 128),Z2609,Z2609⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R Z4586 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5705,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,(R (R Z7166 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R (R Z4782 u14 14) u78 78) u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2033,Z5970,Z2033,Z2033⟩,⟨(R u117 Z2781 117),Z7408,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4003 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1394,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1394,Z1394⟩,⟨Z2237,Z6642,Z2237,Z2237⟩,⟨(R u121 Z2938 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4275 u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1609 32),(R (R Z5291 u87 87) u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2448 u109 109),Z6925,(R Z2448 u109 109),(R Z2448 u109 109)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4650,Z1088,Z1088⟩,⟨(R u46 Z1929 46),Z5732,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2704,Z7194,Z2704,Z2704⟩⟩,⟨⟨(R Z279 u78 78),Z3806,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4815 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z6172,Z2070,Z2070⟩,⟨(R u53 Z2819 53),Z7474,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4025 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,(R (R Z4892 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2276,Z6740,Z2276,Z2276⟩,⟨(R u57 Z2954 57),(R (R Z7795 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4394,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5379 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6964,Z2489,Z2489⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨(R Z1975 u110 110),(R Z5776 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2728 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3860,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,(R (R Z4843 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2885 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4126,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1504 32),(R Z5072 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2354 46),(R (R Z6847 u64 64) u128 128),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3013 57),(R (R Z7847 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z908,Z4490,Z908,Z908⟩,⟨(R Z1762 u106 106),(R Z5562 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,(R (R Z7008 u64 64) u128 128),Z2581,Z2581⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3716,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R (R Z4764 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2012,(R Z5819 u109 109),Z2012,Z2012⟩,⟨(R u117 Z2748 117),Z7335,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨(R u91 Z1375 91),(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2212,Z6494,Z2212,Z2212⟩,⟨(R u57 Z2917 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4210 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5248 u87 87) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2410 15),Z6902,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z980 4),Z4538,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R Z5682 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z7070,Z2623,Z2623⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),Z4610,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5714 u106 106),Z1871,Z1871⟩,⟨Z2680,Z7176,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1234 u96 96),(R (R Z4788 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2044,(R (R Z6028 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u117 Z2785 117),Z7431,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4009 u14 14) u78 78) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1413 32),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2241,(R (R Z6670 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2942 121),(R (R Z7731 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4290,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1617 32),(R Z5303 u87 87),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6931 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z4662,Z1098,Z1098⟩,⟨Z1937,(R Z5754 u106 106),Z1937,Z1937⟩,⟨Z2710,(R (R Z7201 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u15 Z301 15),Z3827,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1294,(R (R Z4819 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2076,Z6214,Z2076,Z2076⟩,⟨(R u117 Z2833 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4031 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R (R Z4896 u14 14) u78 78),Z1476,Z1476⟩,⟨(R Z2289 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z879,Z4406,Z879,Z879⟩,⟨(R u65 Z1700 65),Z5406,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6979,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,Z4722,Z1122,Z1122⟩,⟨Z1984,(R Z5783 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2735 53),Z7295,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1334,(R (R Z4848 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2140,(R (R Z6348 u64 64) u128 128),Z2140,Z2140⟩,⟨Z2897,(R (R Z7556 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z599,(R Z4150 u106 106),Z599,Z599⟩,⟨(R u32 Z1511 32),(R Z5150 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2362 46),(R (R Z6868 u64 64) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z915,Z4506,Z915,Z915⟩,⟨Z1771,Z5586,Z1771,Z1771⟩,⟨Z2598,(R (R Z7030 u64 64) u128 128),Z2598,Z2598⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3725,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2018,(R Z5830 u109 109),Z2018,Z2018⟩,⟨(R u117 Z2752 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3911,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1379 91),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,Z6544,Z2219,Z2219⟩,⟨(R u57 Z2922 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4226 u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R (R Z5269 u87 87) u106 106) u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u15 Z2414 15),Z6908,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3088⟩,⟨⟨(R u4 Z987 4),(R Z4554 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5687,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2645,Z7107,Z2645,Z2645⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4566 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5695,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R (R Z7127 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z182 1),Z3733,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1197 32),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2025,Z5839,Z2025,Z2025⟩,⟨(R u53 Z2757 53),Z7380,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3985 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),(R (R Z4869 u14 14) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2224,Z6570,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z7679,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4246 u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),(R Z5281 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2419 15),(R (R Z6916 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R Z4626 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5723,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,Z7181,Z2693,Z2693⟩⟩,⟨⟨Z251,Z3787,Z251,Z251⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4793 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2059,Z6092,Z2059,Z2059⟩,⟨Z2806,(R (R Z7443 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z493,(R (R Z4014 u14 14) u78 78),Z493,Z493⟩,⟨(R u91 Z1430 91),(R (R Z4885 u14 14) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2254,(R (R Z6688 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u57 Z2947 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4306,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5312 u87 87),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2459,Z6940,Z2459,Z2459⟩,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3602,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z4683,Z1105,Z1105⟩,⟨Z1962,(R (R Z5764 u106 106) u109 109),Z1962,Z1962⟩,⟨Z2717,Z7245,Z2717,Z2717⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3835,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1310,(R (R Z4824 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2081,(R (R Z6232 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u117 Z2846 117),Z7501,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4041 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,(R (R Z4901 u14 14) u78 78),Z1496,Z1496⟩,⟨(R Z2294 u106 106),Z6800,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z2998 u106 106),Z7821,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z889,Z4470,Z889,Z889⟩,⟨Z1726,(R (R Z5543 u106 106) u109 109),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R (R Z4756 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2001,(R Z5792 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2740 117),Z7304,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1339,(R (R Z4853 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u46 Z2154 46),Z6412,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2907 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4178,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1531,(R Z5168 u109 109),Z1531,Z1531⟩,⟨Z2403,(R (R Z6883 u64 64) u128 128),Z2403,Z2403⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z952 91),Z4520,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1808,(R Z5666 u106 106),Z1808,Z1808⟩,⟨Z2606,Z7038,Z2606,Z2606⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z4579 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5702,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,(R (R Z7151 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1221,(R (R (R Z4779 u14 14) u78 78) u87 87),Z1221,Z1221⟩,⟨Z2029,Z5864,Z2029,Z2029⟩,⟨(R u53 Z2762 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3994 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R (R Z4873 u14 14) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2233,(R (R Z6626 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2935 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4266,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u91 Z1592 91),(R (R Z5287 u87 87) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,Z6922,Z2433,Z2433⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z4638 u109 109),Z1076,Z1076⟩,⟨(R Z1919 u109 109),(R Z5728 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2698,Z7190,Z2698,Z2698⟩⟩,⟨⟨(R Z275 u78 78),Z3799,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4797 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2065,Z6130,Z2065,Z2065⟩,⟨(R u53 Z2810 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4019 u14 14) u78 78) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,(R (R Z4889 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2273,Z6716,Z2273,Z2273⟩,⟨(R u57 Z2951 57),(R (R Z7775 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4378,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5357,Z1659,Z1659⟩,⟨Z2472,Z6947,Z2472,Z2472⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3616,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R Z5770 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2724 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,(R (R Z4840 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z6286,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2880 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4046 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,(R (R Z5063 u87 87) u106 106),Z1500,Z1500⟩,⟨(R u46 Z2350 46),Z6823,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3002 57),(R (R Z7836 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z899,(R Z4482 u109 109),Z899,Z899⟩,⟨Z1738,(R Z5551 u109 109),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7002,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1137,Z1137⟩,⟨Z2009,Z5812,Z2009,Z2009⟩,⟨(R u117 Z2744 117),Z7330,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1372 91),(R (R Z4857 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2198,(R (R Z6490 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z2911 u128 128),Z7635,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4190 u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5225 u87 87) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2407,Z6891,Z2407,Z2407⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z973 4),Z4528,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R Z5672 u109 109),Z1816,Z1816⟩,⟨Z2610,Z7053,Z2610,Z2610⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z4590 u109 109),Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R Z5708 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R (R Z7171 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z213 65),Z3763,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1231 u87 87),(R (R (R Z4783 u14 14) u78 78) u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R u117 Z2782 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z464,(R (R Z4004 u14 14) u78 78),Z464,Z464⟩,⟨(R u32 Z1405 32),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2238,Z6646,Z2238,Z2238⟩,⟨(R u121 Z2939 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4278,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1611 32),(R Z5298 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6926,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z4652,Z1090,Z1090⟩,⟨Z1931,Z5737,Z1931,Z1931⟩,⟨Z2706,Z7196,Z2706,Z2706⟩⟩,⟨⟨(R Z280 u78 78),Z3809,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6174,Z2071,Z2071⟩,⟨(R u53 Z2820 53),Z7476,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4026 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,(R (R Z4893 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2278,Z6742,Z2278,Z2278⟩,⟨(R u57 Z2955 57),(R (R Z7796 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4398,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5403,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R (R Z6970 u64 64) u128 128),Z2498,Z2498⟩,Z3211⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,Z4706,Z1118,Z1118⟩,⟨(R Z1976 u110 110),(R Z5779 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2729 53),Z7290,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z4845 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,(R (R Z7538 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z590 68),Z4134,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,Z5109,Z1505,Z1505⟩,⟨(R u46 Z2356 46),(R (R Z6855 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z3026 121),(R (R Z7852 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z911,Z4494,Z911,Z911⟩,⟨(R Z1763 u106 106),(R Z5564 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,(R (R Z7015 u64 64) u128 128),Z2582,Z2582⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R (R Z4765 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2013,(R Z5821 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2749 117),Z7341,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R u91 Z1376 91),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2215,(R (R Z6530 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u57 Z2918 57),Z7655,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4214 u87 87) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5258 u87 87) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u15 Z2411 15),Z6905,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z982 4),Z4542,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R Z5683 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R (R Z7081 u64 64) u128 128),Z2634,Z2634⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),Z4614,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),(R Z5715 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,Z7177,Z2681,Z2681⟩⟩,⟨⟨Z225,Z3780,Z225,Z225⟩,⟨Z1235,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1235,Z1235⟩,⟨Z2052,Z6034,Z2052,Z2052⟩,⟨(R u117 Z2786 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4010 u14 14) u78 78) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1422 91),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2242,(R (R Z6672 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2943 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4291,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1618 32),(R Z5304 u87 87),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,Z4666,Z1100,Z1100⟩,⟨(R u46 Z1939 46),(R Z5758 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2713,Z7229,Z2713,Z2713⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨Z1299,(R (R Z4820 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2077,Z6222,Z2077,Z2077⟩,⟨(R u117 Z2834 117),Z7486,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4032 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R (R Z4897 u14 14) u78 78),Z1479,Z1479⟩,⟨(R Z2290 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2976 121),Z7810,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z882,Z4410,Z882,Z882⟩,⟨(R u65 Z1703 65),Z5408,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6980,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3642,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1123,Z4730,Z1123,Z1123⟩,⟨Z1986,(R Z5784 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2736 53),Z7296,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1335,Z1335⟩,⟨Z2145,Z6362,Z2145,Z2145⟩,⟨Z2898,(R (R Z7565 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z615 15),(R Z4158 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1513 32),(R Z5157 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2365 46),Z6871,(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R u121 Z3036 121)⟩,⟨⟨Z916,Z4508,Z916,Z916⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨Z2600,Z7034,Z2600,Z2600⟩,Z3355⟩⟩,⟨⟨⟨Z175,Z3726,Z175,Z175⟩,⟨Z1186,(R (R (R Z4770 u14 14) u78 78) u87 87),Z1186,Z1186⟩,⟨Z2020,(R Z5833 u109 109),Z2020,Z2020⟩,⟨Z2753,Z7364,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2220,Z6550,Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z7661,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4230 u87 87),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 Z1557 32),(R (R Z5270 u87 87) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,Z6909,Z2415,Z2415⟩,Z3092⟩,⟨⟨(R u4 Z989 4),(R (R Z4558 u106 106) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z5689,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2646,Z7116,Z2646,Z2646⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z4570 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z5697,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z7132,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z188 1),Z3735,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u32 Z1200 32),(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2026,Z5855,Z2026,Z2026⟩,⟨(R u53 Z2758 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3986 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R (R Z4870 u14 14) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,⟨(R u121 Z2932 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4250 u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1568,(R Z5283 u87 87),Z1568,Z1568⟩,⟨(R u15 Z2420 15),Z6917,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4628 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5724,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,Z7182,Z2694,Z2694⟩⟩,⟨⟨(R Z254 u14 14),Z3789,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z4794 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,(R (R Z6098 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u53 Z2807 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4015 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1436,(R (R Z4886 u14 14) u78 78),Z1436,Z1436⟩,⟨Z2264,(R (R Z6708 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u57 Z2948 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4308,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5330 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u46 Z2465 46),Z6943,(R u46 Z2465 46),(R u46 Z2465 46)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,Z4686,Z1107,Z1107⟩,⟨Z1963,(R (R Z5765 u106 106) u109 109),Z1963,Z1963⟩,⟨Z2718,(R (R Z7247 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3837,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1311,(R (R Z4825 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2082,Z6234,Z2082,Z2082⟩,⟨(R Z2857 u87 87),Z7502,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4042 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1497,(R (R Z4902 u14 14) u78 78),Z1497,Z1497⟩,⟨(R u46 Z2299 46),(R (R Z6805 u64 64) u128 128),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z2999,(R (R Z7822 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z890,(R Z4474 u106 106),Z890,Z890⟩,⟨Z1729,(R Z5544 u106 106),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6998,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R (R Z4757 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2003,(R Z5794 u109 109),Z2003,Z2003⟩,⟨(R u117 Z2741 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R (R Z4854 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2189,(R (R Z6448 u64 64) u128 128),Z2189,Z2189⟩,⟨Z2908,(R (R Z7596 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4182,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1533,Z5176,Z1533,Z1533⟩,⟨Z2404,Z6884,Z2404,Z2404⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z958 91),(R Z4522 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,(R Z5668 u106 106),Z1813,Z1813⟩,⟨Z2607,Z7041,Z2607,Z2607⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R Z4582 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z5703,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R (R Z7162 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,(R (R (R Z4780 u14 14) u78 78) u87 87),Z1224,Z1224⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z7399,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z450,(R (R Z4001 u14 14) u78 78),Z450,Z450⟩,⟨(R u91 Z1392 91),(R (R Z4874 u14 14) u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2235,(R (R Z6628 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u121 Z2936 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4270,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5288 u87 87) u109 109),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2435,Z6923,Z2435,Z2435⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z1084,(R Z4642 u109 109),Z1084,Z1084⟩,⟨Z1924,(R Z5730 u109 109),Z1924,Z1924⟩,⟨Z2699,Z7191,Z2699,Z2699⟩⟩,⟨⟨(R Z276 u78 78),Z3801,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4798 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2066,(R (R Z6166 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u53 Z2817 53),Z7471,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z546,(R (R Z4022 u14 14) u78 78),Z546,Z546⟩,⟨Z1470,(R (R Z4890 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2274,Z6725,Z2274,Z2274⟩,⟨(R u57 Z2952 57),Z7784,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4382 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5375 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6949,Z2485,Z2485⟩,(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3617,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,Z4698,Z1115,Z1115⟩,⟨Z1973,(R Z5772 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2725 53),Z7275,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3858,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1317,Z1317⟩,⟨(R u57 Z2095 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),Z7520,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4048 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1501 32),(R (R Z5065 u87 87) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2351 46),(R (R Z6828 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3010 57),(R (R Z7841 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z901,Z4486,Z901,Z901⟩,⟨(R Z1760 u106 106),Z5557,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z7003,Z2560,Z2560⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3694,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R (R Z4761 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2010,Z5813,Z2010,Z2010⟩,⟨(R u117 Z2745 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1373 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2207,(R (R Z6491 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u57 Z2914 57),Z7640,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4198 u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1548 u96 96),(R (R Z5227 u87 87) u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u15 Z2408 15),(R (R Z6900 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z976 4),Z4530,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R Z5680 u109 109),Z1817,Z1817⟩,⟨Z2611,Z7056,Z2611,Z2611⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),Z4594,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R (R Z5709 u106 106) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R (R Z7172 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3775,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z4785 u14 14) u78 78),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2040,Z6022,Z2040,Z2040⟩,⟨(R u117 Z2783 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4006 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1407 32),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2239,(R (R Z6652 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2940 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z758,(R Z4282 u109 109),Z758,Z758⟩,⟨(R u32 Z1612 32),(R Z5299 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6929,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4656,Z1093,Z1093⟩,⟨(R u46 Z1933 46),Z5745,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2707,Z7199,Z2707,Z2707⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1288,(R (R Z4817 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2072,Z6200,Z2072,Z2072⟩,⟨(R u53 Z2821 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4028 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R (R Z4894 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2285,(R (R Z6747 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z2956 57),Z7805,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z859,Z4400,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5404,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6971,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3635,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z4708,Z1119,Z1119⟩,⟨Z1977,(R Z5780 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2731 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3862,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R (R Z4846 u14 14) u78 78),Z1328,Z1328⟩,⟨(R (R Z2131 u106 106) u109 109),Z6330,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z2892,Z7541,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z592 68),Z4136,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z5131,Z1507,Z1507⟩,⟨(R u46 Z2359 46),Z6860,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u121 Z3027 121)⟩,⟨⟨Z913,Z4498,Z913,Z913⟩,⟨(R Z1764 u106 106),Z5575,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2584,(R (R Z7021 u64 64) u128 128),Z2584,Z2584⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3721,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R (R Z4766 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2014,(R Z5822 u109 109),Z2014,Z2014⟩,⟨(R u117 Z2750 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2216,(R (R Z6532 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u57 Z2920 57),Z7657,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4220 u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1553,(R (R Z5260 u87 87) u109 109),Z1553,Z1553⟩,⟨Z2412,Z6906,Z2412,Z2412⟩,Z3086⟩,⟨⟨(R u4 Z984 4),Z4546,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R Z5685 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z7083,Z2635,Z2635⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1036 53),Z4618,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1879 53),(R Z5717 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2684,Z7178,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3783,Z228,Z228⟩,⟨(R u57 Z1242 57),(R (R Z4790 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z6040,Z2055,Z2055⟩,⟨(R u117 Z2787 117),Z7435,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4011 u14 14) u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1423 91),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2243,Z6678,Z2243,Z2243⟩,⟨(R u121 Z2944 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4294,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1620 32),(R Z5305 u87 87),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2455 46),Z6935,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,Z4674,Z1101,Z1101⟩,⟨(R u46 Z1942 46),(R Z5759 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2714,Z7230,Z2714,Z2714⟩⟩,⟨⟨Z311,Z3829,Z311,Z311⟩,⟨Z1300,(R (R Z4821 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2078,Z6224,Z2078,Z2078⟩,⟨(R u117 Z2835 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4034 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,(R (R Z4898 u14 14) u78 78),Z1481,Z1481⟩,⟨(R Z2291 u106 106),Z6787,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2977 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z885,Z4414,Z885,Z885⟩,⟨Z1706,Z5526,Z1706,Z1706⟩,⟨(R Z2505 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3237⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R (R (R Z4751 u14 14) u78 78) u87 87),Z1124,Z1124⟩,⟨Z1995,(R Z5786 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2737 117),Z7298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,(R (R Z4850 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u46 Z2147 46),Z6366,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2901,(R (R Z7566 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4166,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1515 32),Z5163,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z6873 u64 64) u128 128),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,(R u121 Z3037 121)⟩,⟨⟨Z917,Z4510,Z917,Z917⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨Z2601,(R (R Z7035 u64 64) u128 128),Z2601,Z2601⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3727,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1190 32),(R (R (R Z4772 u14 14) u78 78) u87 87),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2021,(R Z5834 u109 109),Z2021,Z2021⟩,⟨(R u53 Z2754 53),Z7367,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3978 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2221,Z6564,Z2221,Z2221⟩,⟨(R u57 Z2928 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4234 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5274 u87 87) u106 106),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u15 Z2416 15),Z6910,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3093⟩,⟨⟨(R u4 Z990 4),(R (R Z4560 u106 106) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z5691,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,(R (R Z7117 u64 64) u128 128),Z2649,Z2649⟩,Z3420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28951 ok28951)
