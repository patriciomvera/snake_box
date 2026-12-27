import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036682245) (lf 972880884343177276) (lf 90117)) (node (lf 10847144904496058220550) (lf 1135020364117164060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 117653784674368) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 1153006176397639692) (lf 958515) (lf 958515))) (node (node (lf 1646761) (lf 963865986829303854) (lf 1153022671488221232) (lf 1646761)) (node (lf 105015240155279) (lf 1134993975837982750) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 138546787385434) (lf 1728659) (lf 1728659)) (node (lf 141304358756543) (lf 6493947546356924235790) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7674638256168252850316) (lf 1026933973664432206) (lf 8560226103384309628990) (lf 7674638256168252850316)) (node (lf 105016045559979) (lf 1144026463994478636) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609909481630) (lf 124805308399638) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375405) (lf 140748226986004) (lf 3375405) (lf 3375405))) (node (node (lf 837756402512576650) (lf 1035914782559158300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953940561512800755716) (lf 1144009971320176686) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958115) (lf 1130522266342981692) (lf 1958115) (lf 1958115)) (node (lf 3457381) (lf 140748227035162) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 783713205641134110) (lf 140750643003460) (lf 1335431)) (node (lf 3825606697) (lf 126450683084828) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 1144040757645852736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121131109) (lf 7305649320498383061004) (lf 8121131109) (lf 8121131109))) (node (node (lf 1155085) (lf 102263507599418) (lf 999917876343930928) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 86867861782558) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960373522580) (lf 1135033558257041510) (lf 120960373522580) (lf 120960373522580)) (node (lf 3514795) (lf 122056529264654) (lf 3514795) (lf 3514795))) (node (node (lf 1243008891927830532) (lf 6443188231) (lf 1153040265150922822) (lf 1243008891927830532)) (node (lf 35738221912093) (lf 139646433181740) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678076773038304280644) (lf 124807187529788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 7010456384819777716246) (lf 3522875) (lf 3522875))) (node (node (lf 88521357615247) (lf 139646432804892) (lf 88521357615247) (lf 88521357615247)) (node (lf 118211393167559) (lf 1144016568389730362) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315497005) (lf 140754334285892) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 990895282449776666) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1613957) (lf 1035914784774340638) (lf 127558248300648) (lf 1613957)) (node (lf 3020251171) (lf 927828389891768350) (lf 3020251171) (lf 3020251171)) (node (lf 122609573945487) (lf 9371981929517390020684) (lf 122609573945487) (lf 122609573945487)) (node (lf 13872496543863466164280) (lf 7010609501709550452748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81604190059559036492267526) (lf 8926216256) (lf 8560262128882793775160) (lf 81604190059559036492267526)) (node (lf 12617810068) (lf 95661806960684) (lf 12617810068) (lf 12617810068)) (node (lf 118211661586583) (lf 1130506869958737932) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 1153022669206519822) (lf 3260687) (lf 3260687))) (node (node (lf 3825410071) (lf 125353252028516) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705567) (lf 7600896323561772761134) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288199) (lf 1022418281489170468) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 7969741119849947774998) (lf 3457357) (lf 3457357))) (node (node (lf 122608365592727) (lf 963872580610506780) (lf 122608365592727) (lf 122608365592727)) (node (lf 5973286981) (lf 963872581281824826) (lf 5973286981) (lf 5973286981)) (node (lf 1958095) (lf 17181728988) (lf 1958095) (lf 1958095)) (node (lf 3383707) (lf 972867690203643940) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 8926265388) (lf 122060555976740) (lf 598041)) (node (lf 90673421238059478307651620) (lf 7600896314765679738910) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 1135020364117508174) (lf 53331750412365) (lf 53331750412365)) (node (lf 141304224653501) (lf 140752387670028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140973581) (lf 139647037456448) (lf 1153030368875036732) (lf 1140973581)) (node (lf 1515577) (lf 102262634922028) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1022413881966198798) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277083) (lf 6493929535256949604372) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 138547525812344) (lf 1269787) (lf 1269787)) (node (lf 35738222010417) (lf 1135002771931004974) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241449) (lf 1044959919260631078) (lf 15638241449) (lf 15638241449)) (node (lf 3211609) (lf 999907978994302998) (lf 3211609) (lf 3211609))) (node (node (lf 11208532131) (lf 138546787123228) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1035930176930496570) (lf 1663051) (lf 1663051)) (node (lf 17248919761) (lf 6051198665889813790732) (lf 17248919761) (lf 17248919761)) (node (lf 95666571690012) (lf 972874287273410608) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 155659) (lf 126450682527749) (lf 140750106132540) (lf 155659)) (node (lf 11745419427) (lf 1026938369496236060) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301387) (lf 6443188288) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 828750301762093068) (lf 811091) (lf 811091))) (node (node (lf 1812045835) (lf 1026916381478387758) (lf 999902483180912688) (lf 1812045835)) (node (lf 105015105904783) (lf 918821191845249054) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564352197) (lf 125352379449440) (lf 14564352197) (lf 14564352197)) (node (lf 9445881521099734106334) (lf 7969687072256372719630) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1812127763) (lf 1135020364721520718) (lf 1153040264614051902) (lf 1812127763)) (node (lf 1126004373065261226) (lf 1026933971449659436) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 193520556769360) (lf 124809334931478) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178801) (lf 6936804515414115024916) (lf 3178801) (lf 3178801))) (node (node (lf 33537050976269) (lf 95660598984732) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 9371972905825460846638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 140754334220348) (lf 1859787) (lf 1859787)) (node (lf 3457383) (lf 6936768489915630878746) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 918821194328277022) (lf 140750777221190) (lf 1597579)) (node (lf 11879653543) (lf 125352379449372) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 927853681478058060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147479) (lf 7010510422517748121612) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 102262634921989) (lf 140752387964976) (lf 80999653353768227677749252)) (node (lf 11879702673) (lf 1144001175227154462) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 1022395190134030348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211529) (lf 6494001589552452780046) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 138547391594586) (lf 122060556337232) (lf 1237015)) (node (lf 11658900736126696767516) (lf 138546787385388) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 128108474179749) (lf 124807858618438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 846764700942696470) (lf 3408193) (lf 3408193))) (node (node (lf 105014166282391) (lf 927837185984806940) (lf 105014166282391) (lf 105014166282391)) (node (lf 127008023109831) (lf 918836585008037946) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484325) (lf 1044959921408114758) (lf 16980484325) (lf 16980484325)) (node (lf 3473785) (lf 7969849208440028119066) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 1134993976576671774) (lf 7010555471708161441828) (lf 581639)) (node (lf 11745452195) (lf 1026907583170314270) (lf 11745452195) (lf 11745452195)) (node (lf 122609439694991) (lf 963883576398102606) (lf 122609439694991) (lf 122609439694991)) (node (lf 1007707) (lf 1153024868095590412) (lf 1007707) (lf 1007707))) (node (node (lf 81605370723245044522893318) (lf 125353251864640) (lf 140752253812792) (lf 81605370723245044522893318)) (node (lf 12416508055) (lf 95663954444332) (lf 12416508055) (lf 12416508055)) (node (lf 135804116066455) (lf 1022431474018287628) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 1153024868229808142) (lf 3195157) (lf 3195157))) (node (node (lf 5973155865) (lf 1144039658134208519) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 8412553062806469427246) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 1022431475628900388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457359) (lf 990888685111476246) (lf 3457359) (lf 3457359))) (node (node (lf 8191210140627843104918) (lf 1035930175722176540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047159881) (lf 9371909862027747311674) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 140753059471464) (lf 16040911023) (lf 16040911023)) (node (lf 3506559) (lf 828753601639153702) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1253511) (lf 126450682658821) (lf 6936768496512700645414) (lf 1253511)) (node (lf 34637904994343) (lf 8486340030305348829214) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 117655797973078) (lf 114912858316945) (lf 114912858316945)) (node (lf 1153060609606910140) (lf 990873291411587086) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5435957261) (lf 112159112298572) (lf 999917877149237308) (lf 5435957261)) (node (lf 1405189058262794264) (lf 113254932676652) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1558312547387064394) (lf 1022435872199081998) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3490077) (lf 6789095454835348815892) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 1144052852743716988) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187618913452080) (lf 918829989548884014) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 892971) (lf 1022425978875985968) (lf 892971) (lf 892971)) (node (lf 3391835) (lf 140752387751958) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 112156226453532) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1144016568390189114) (lf 6107553867) (lf 6107553867)) (node (lf 17248886961) (lf 6051207673089068548108) (lf 17248886961) (lf 17248886961)) (node (lf 9060220956) (lf 140749300826160) (lf 9060220956) (lf 9060220956))))) (node (node (node (node (lf 548883) (lf 9060679708) (lf 122058542678078) (lf 548883)) (node (lf 1384489) (lf 1144031961552699420) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 139646433181760) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056439) (lf 891800696545394700) (lf 2056439) (lf 2056439))) (node (node (lf 11476770955) (lf 95666438078510) (lf 990896383437815856) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 927828390697353246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 1135033558256894048) (lf 14161584277) (lf 14161584277)) (node (lf 9408965512754617893054) (lf 792721504877281294) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161191059) (lf 1026938371710943318) (lf 140752388079678) (lf 14161191059)) (node (lf 1126004372998013082) (lf 1026938369496236076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827491) (lf 140754333909014) (lf 827491) (lf 827491)) (node (lf 3211577) (lf 990896381558767636) (lf 3211577) (lf 3211577))) (node (node (lf 1279055281468375052) (lf 113254932512796) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1630279) (lf 918836583665762362) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 140752723623998) (lf 1663147) (lf 1663147)) (node (lf 3359083) (lf 990888685379911706) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 963857190602063902) (lf 140751448309840) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1135033558256893980) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551622) (lf 9298122895628379537484) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114783975) (lf 990888684440387596) (lf 17114783975) (lf 17114783975))) (node (node (lf 112709673787531) (lf 1144016568860000314) (lf 7674692312553558081592) (lf 112709673787531)) (node (lf 12685090981) (lf 1134993975838244894) (lf 12685090981) (lf 12685090981)) (node (lf 122610110882003) (lf 124805308317708) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326217) (lf 6936768483318561112078) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044749778950) (lf 8926462048) (lf 1044956074325377112) (lf 10256777031044749778950)) (node (lf 35738356244527) (lf 1135032458745249836) (lf 35738356244527) (lf 35738356244527)) (node (lf 1044961022799544484) (lf 16846127264) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178821) (lf 936836693490270230) (lf 3178821) (lf 3178821))) (node (node (lf 122608365609119) (lf 1026916379263352860) (lf 122608365609119) (lf 122608365609119)) (node (lf 8486466157489772093574) (lf 9371864826031473524794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143)) (node (lf 3375485) (lf 990910675612794906) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1630343) (lf 95666571690028) (lf 1153018272636338212) (lf 1630343)) (node (lf 12550758539) (lf 6862972508620426952734) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491791) (lf 9298122896727891165262) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056379) (lf 1153025967607234572) (lf 2056379) (lf 2056379))) (node (node (lf 113811198697611) (lf 126452897726528) (lf 7969849227131725791292) (lf 113811198697611)) (node (lf 16577454247) (lf 1144009971319816236) (lf 16577454247) (lf 16577454247)) (node (lf 9076770979996205891734) (lf 124809469067276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326229) (lf 990910674807488526) (lf 3326229) (lf 3326229))) (node (node (lf 14563877015) (lf 126452897874022) (lf 14563877015) (lf 14563877015)) (node (lf 12819226783) (lf 9371783754641110941742) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 1044959919126413348) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244369) (lf 1153022669743390742) (lf 3244369) (lf 3244369))) (node (node (lf 88521290481808) (lf 112155286831132) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638012103) (lf 1135009369000984634) (lf 15638012103) (lf 15638012103)) (node (lf 17248936169) (lf 6124958620587021942796) (lf 17248936169) (lf 17248936169)) (node (lf 86863432089607) (lf 120957420437542) (lf 86863432089607) (lf 86863432089607)))) (node (node (node (lf 1253509) (lf 139646903238700) (lf 1153018272770555942) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 918821190502973470) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1135024762163822678) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456911) (lf 1035940073407561804) (lf 140752253845564) (lf 11879456911)) (node (lf 1531963) (lf 8053588012) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 140754333843470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195173) (lf 855771900063236116) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 837756396002066460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 9371873826633658515502) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 124809469362224) (lf 811051) (lf 811051)) (node (lf 3539291) (lf 846764701211131930) (lf 3539291) (lf 3539291))) (node (node (lf 10773348921001831055364) (lf 1135019264605519900) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980291) (lf 112156629106752) (lf 13758980291) (lf 13758980291)) (node (lf 1153052362330144944) (lf 999881590043754508) (lf 1153052362330144944) (lf 1153052362330144944)) (node (lf 113258757996572) (lf 120958628397112) (lf 113258757996572) (lf 113258757996572))))) (node (node (node (node (lf 1335429) (lf 139647037456412) (lf 936856485370658884) (lf 1335429)) (node (lf 7046766631) (lf 8053800988) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 138546787385408) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 122056529248268) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 1135002772669693998) (lf 990900781484392496) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9371873817837565493278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 1144052852273938528) (lf 14832672917) (lf 14832672917)) (node (lf 3227907) (lf 882793497424855054) (lf 3227907) (lf 3227907))) (node (node (lf 945840594210685075) (lf 1135024762768031830) (lf 8560226106682844512324) (lf 945840594210685075)) (node (lf 68723839311931) (lf 6443188268) (lf 68723839311931) (lf 68723839311931)) (node (lf 1859779) (lf 124805576917028) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 990910675210141716) (lf 3359035) (lf 3359035))) (node (node (lf 34636696870927) (lf 125351036813340) (lf 34636696870927) (lf 34636696870927)) (node (lf 56630687948871) (lf 102261024358458) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 124809335308356) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 7231952423892539605018) (lf 3285391) (lf 3285391)))) (node (node (node (lf 565253) (lf 86870344859678) (lf 140751985180760) (lf 565253)) (node (lf 15637881001) (lf 1144052852273938460) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945547) (lf 112158239883340) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023655) (lf 7010591487311040937996) (lf 2023655) (lf 2023655))) (node (node (lf 112159850864772) (lf 113258757996608) (lf 1153024871048380472) (lf 112159850864772)) (node (lf 103366442385556) (lf 1134993975838441502) (lf 103366442385556) (lf 103366442385556)) (node (lf 135804250415303) (lf 1022413881831981068) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 8560081961807954444302) (lf 3260685) (lf 3260685))) (node (node (lf 14429708439) (lf 139646903238752) (lf 17181688028) (lf 14429708439)) (node (lf 69823350956079) (lf 139646433427500) (lf 69823350956079) (lf 69823350956079)) (node (lf 108203214782563847118798918) (lf 17181728928) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 140748227002390) (lf 3260743) (lf 3260743))) (node (node (lf 122606218076303) (lf 1144009971319816220) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436416071) (lf 8486430117691059191866) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 140752723837016) (lf 8523735087) (lf 8523735087)) (node (lf 3473789) (lf 747687708834709540) (lf 3473789) (lf 3473789)))) (node (node (node (lf 204817) (lf 112155286667271) (lf 999902482375606308) (lf 204817)) (node (lf 26941055082509) (lf 9297942726354516951070) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 113257751511118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1711436586065756220) (lf 8560262104693537964044) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7600842263877932630150) (lf 9060679744) (lf 1153025970828460092) (lf 7600842263877932630150)) (node (lf 135252682408102) (lf 102260621656108) (lf 135252682408102) (lf 135252682408102)) (node (lf 53332287348809) (lf 1022399588314824718) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 140752253468686) (lf 3277079) (lf 3277079))) (node (node (lf 12416458905) (lf 1144040757645852677) (lf 12416458905) (lf 12416458905)) (node (lf 1144019321196232862) (lf 95663551938606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13282196222757367775272) (lf 1022424878693253158) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424599) (lf 999902481436082198) (lf 3424599) (lf 3424599))) (node (node (lf 88521290481808) (lf 6442975260) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564335817) (lf 102262635233338) (lf 14564335817) (lf 14564335817)) (node (lf 16040730801) (lf 7231763265011608305676) (lf 16040730801) (lf 16040730801)) (node (lf 9060057116) (lf 846773497706807344) (lf 9060057116) (lf 9060057116)))) (node (node (node (lf 1384593) (lf 918829990421299246) (lf 1153025969352065062) (lf 1384593)) (node (lf 105015240155307) (lf 86867861569566) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586627) (lf 1144031961552978006) (lf 6107586627) (lf 6107586627)) (node (lf 141304358953183) (lf 7969669057857863204878) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14026940557) (lf 963883578881130574) (lf 7969876249829001691198) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 112156226453548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976598687) (lf 1022425976996937748) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227943) (lf 972865490375082004) (lf 3227943) (lf 3227943))) (node (node (lf 86871821664394) (lf 963857187447488540) (lf 86871821664394) (lf 86871821664394)) (node (lf 8338874188302428700867) (lf 9298122879135705120814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 1022421581634715708) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 936836693758705690) (lf 3490145) (lf 3490145))) (node (node (lf 1026913085091496068) (lf 113256140750876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 927853687049044106) (lf 113255738097728) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153051262549885104) (lf 6936669403027247153164) (lf 1153051262549885104) (lf 1153051262549885104)) (node (lf 9060433948) (lf 855787294031331388) (lf 9060433948) (lf 9060433948)))))) (node (node (node (node (node (lf 155653) (lf 125353251864604) (lf 120958896832572) (lf 155653)) (node (lf 10847144907794660253702) (lf 1144027563506122780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124497688531386380) (lf 117654187327552) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 738678309214519308) (lf 974947) (lf 974947))) (node (node (lf 7379454317793767374980) (lf 95666437832750) (lf 7010609521500759752752) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1144001175226941470) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 139646433230938) (lf 14430134467) (lf 14430134467)) (node (lf 140204310388959) (lf 6789095451536813932558) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1204243) (lf 1035941170838618117) (lf 990910678028714046) (lf 1204243)) (node (lf 105016045559963) (lf 963883575726948396) (lf 105016045559963) (lf 105016045559963)) (node (lf 139652943757470) (lf 1022424877619511318) (lf 139652943757470) (lf 139652943757470)) (node (lf 3457325) (lf 7969741118750436147220) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 86869471903772) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 95665565466670) (lf 13758931139) (lf 13758931139)) (node (lf 2056431) (lf 138003474776124) (lf 2056431) (lf 2056431)) (node (lf 3359079) (lf 6125057707475405668378) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597575) (lf 837756401035460638) (lf 936857584882286662) (lf 1597575)) (node (lf 7046832169) (lf 8053850140) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 139646433427520) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566565) (lf 7969732107153134878732) (lf 8389566565) (lf 8389566565))) (node (node (lf 24740957921293) (lf 102263641866298) (lf 1153040263674527792) (lf 24740957921293)) (node (lf 11215908654132681310224) (lf 1026907583170691102) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960776175764) (lf 1144040757646000230) (lf 120960776175764) (lf 120960776175764)) (node (lf 3547567) (lf 1044923084010487822) (lf 3547567) (lf 3547567))) (node (node (lf 10268876947) (lf 126450683035653) (lf 122060556255302) (lf 10268876947)) (node (lf 68723839311917) (lf 125351037239340) (lf 68723839311917) (lf 68723839311917)) (node (lf 107598678076773038304280612) (lf 138001327063100) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195197) (lf 747685509140365334) (lf 3195197) (lf 3195197))) (node (node (lf 105014166282395) (lf 837765192095219740) (lf 105014166282395) (lf 105014166282395)) (node (lf 127008023060679) (lf 7600977394952135344186) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941733) (lf 1022431477910601798) (lf 1941733) (lf 1941733)) (node (lf 3408249) (lf 999902481704517658) (lf 3408249) (lf 3408249)))) (node (node (node (lf 122887) (lf 86870345056286) (lf 17181687968) (lf 122887)) (node (lf 3959791659) (lf 963857187447603230) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 1144026463994839116) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466033208) (lf 7969840193544191967244) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 81605370651179753903570950) (lf 9060433984) (lf 1153040264211398712) (lf 81605370651179753903570950)) (node (lf 12819308711) (lf 918829986595848236) (lf 12819308711) (lf 12819308711)) (node (lf 135804653068487) (lf 1022421578413490188) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 7010609502809062080526) (lf 3293455) (lf 3293455))) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 69823216607263) (lf 7896044228741662457902) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539277) (lf 999890386807996438) (lf 3539277) (lf 3539277))) (node (node (lf 122608365592719) (lf 102260621656092) (lf 122608365592719) (lf 122608365592719)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 1958063) (lf 17181925596) (lf 1958063) (lf 1958063)) (node (lf 3408255) (lf 120957286219812) (lf 3408255) (lf 3408255)))) (node (node (node (lf 598057) (lf 125353251864620) (lf 1044956070835716132) (lf 598057)) (node (lf 90673421238059478307651596) (lf 7896044219945569435678) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396576851988690042896) (lf 1144027563506466894) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304224522429) (lf 5534689832924518449166) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3288473615) (lf 927853682350473292) (lf 7969930291925018607676) (lf 3288473615)) (node (lf 66524816023593) (lf 1135009369000722476) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900403601495359512) (lf 1130506870092955662) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3375389) (lf 990874391325884436) (lf 3375389) (lf 3375389))) (node (node (lf 32437673631771) (lf 139646903238776) (lf 32437673631771) (lf 32437673631771)) (node (lf 11806208975238779568176) (lf 1144009971319963694) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1049465172316979368) (lf 1022418282294476848) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227993) (lf 999913476552523798) (lf 3227993) (lf 3227993))) (node (node (lf 11476967587) (lf 139646432968732) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 9298194943326812946490) (lf 5302231115) (lf 5302231115)) (node (lf 17248919729) (lf 6789068428839538032652) (lf 17248919729) (lf 17248919729)) (node (lf 102258473926661) (lf 120958091526192) (lf 102258473926661) (lf 102258473926661))))) (node (node (node (node (lf 286731) (lf 126452763508764) (lf 882809991307231294) (lf 286731)) (node (lf 15503515811) (lf 1035945568885194780) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 125351037190208) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 846764700271607820) (lf 811059) (lf 811059))) (node (node (lf 1812062219) (lf 1026916381612605486) (lf 1153024870511509552) (lf 1812062219)) (node (lf 105015105872015) (lf 9298077834343338311710) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352149) (lf 1135032458745249888) (lf 14564352149) (lf 14564352149)) (node (lf 9445881521099734106302) (lf 990876589946519566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3422773267) (lf 1144027563976278094) (lf 122060556189758) (lf 3422773267)) (node (lf 1126004373065261210) (lf 113257751363628) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 23623114840) (lf 124809469149206) (lf 23623114840) (lf 23623114840)) (node (lf 3244337) (lf 990895282047123476) (lf 3244337) (lf 3244337))) (node (node (lf 1279055281468424212) (lf 102258474057756) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15369576645) (lf 1035923579860729902) (lf 15369576645) (lf 15369576645)) (node (lf 1859755) (lf 1022424880303865918) (lf 1859755) (lf 1859755)) (node (lf 3506535) (lf 7010555466210603302938) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1335443) (lf 918821194462494750) (lf 972891879459455056) (lf 1335443)) (node (lf 12416524455) (lf 1135032458745249820) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 963882476483821644) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 6789194529629104635916) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 102263507845178) (lf 1153049059767681072) (lf 81000833945388945089052676)) (node (lf 97318457376912) (lf 1026907583170740254) (lf 97318457376912) (lf 97318457376912)) (node (lf 12618104419557713788950) (lf 1022398488668962828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 6936723447322287325198) (lf 3227913) (lf 3227913))) (node (node (lf 10256524826167014998022) (lf 139646903238746) (lf 1044956073788506192) (lf 10256524826167014998022)) (node (lf 16980091067) (lf 139646433230892) (lf 16980091067) (lf 16980091067)) (node (lf 1062977070778040516) (lf 124808529707088) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506497) (lf 855771900197453846) (lf 3506497) (lf 3506497))) (node (node (lf 122606352326807) (lf 963865983540641820) (lf 122606352326807) (lf 122606352326807)) (node (lf 7896134315035445444742) (lf 8486421110491804434490) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676941) (lf 140752723689542) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 990896381961420826) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1171591) (lf 1144001175697211422) (lf 7674638258362913259556) (lf 1171591)) (node (lf 12550791339) (lf 86869472018462) (lf 12550791339) (lf 12550791339)) (node (lf 131406606491847) (lf 8412679181188222074958) (lf 131406606491847) (lf 131406606491847)) (node (lf 1007675) (lf 7674701295563557027852) (lf 1007675) (lf 1007675))) (node (node (lf 96216999387275) (lf 125353386082368) (lf 140752388030520) (lf 96216999387275)) (node (lf 16577405095) (lf 1026916379263352876) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571270) (lf 1022435872064864268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 990896381156114446) (lf 3227925) (lf 3227925))) (node (node (lf 10268893333) (lf 1144039658738401380) (lf 10268893333) (lf 10268893333)) (node (lf 105015911243935) (lf 8486340039101441851438) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870067985174806694) (lf 1022435873675477028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490127) (lf 999895884366217238) (lf 3490127) (lf 3490127))) (node (node (lf 8191210140627843104910) (lf 102262634922012) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512069) (lf 102261024571450) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 5534662810227242549260) (lf 17114718415) (lf 17114718415)) (node (lf 3539327) (lf 846768000148668454) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1384583) (lf 126452763508780) (lf 990888686185218086) (lf 1384583)) (node (lf 26941189316623) (lf 837756400163045406) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448521) (lf 1144031961552732246) (lf 14027448521) (lf 14027448521)) (node (lf 1139548160517701820) (lf 1153002877996924942) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5436219409) (lf 1026932874152804428) (lf 8560262131081817030716) (lf 5436219409)) (node (lf 11511308769138242289688) (lf 6040322092) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1558312547387064346) (lf 124809469083662) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3522845) (lf 747685509006147604) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 1144052852877934716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 9371864819434403758126) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1022431476434206768) (lf 909411) (lf 909411)) (node (lf 3440987) (lf 747685509408800794) (lf 3440987) (lf 3440987))) (node (node (lf 55528357404707) (lf 112156629106716) (lf 55528357404707) (lf 55528357404707)) (node (lf 6107521091) (lf 9372080998813587701818) (lf 6107521091) (lf 6107521091)) (node (lf 15638077617) (lf 6789077436038792790028) (lf 15638077617) (lf 15638077617)) (node (lf 112155286536197) (lf 846777895753318456) (lf 112155286536197) (lf 112155286536197))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547391594524) (lf 1044939577892864062) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 6443188252) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 125351037239360) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 936836692819181580) (lf 2023651) (lf 2023651))) (node (node (lf 13624254603) (lf 95665565057031) (lf 8560145030894435418160) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 927828391100006430) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 1144040757645852768) (lf 14832836805) (lf 14832836805)) (node (lf 17249067261) (lf 828750301896310798) (lf 17249067261) (lf 17249067261))) (node (node (lf 10403111059) (lf 1035945568885194757) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 1548349) (lf 117655797940268) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 124805308432410) (lf 843875) (lf 843875)) (node (lf 3227961) (lf 990899680093700116) (lf 3227961) (lf 3227961))) (node (node (lf 1302559) (lf 117653515894812) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 927843783054721082) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023323630321834) (lf 1022425980218163268) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391851) (lf 1153018271965249562) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106501) (lf 963857190736281630) (lf 120960775880792) (lf 106501)) (node (lf 15637749925) (lf 1144040757645852700) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551566) (lf 9371909871923351961676) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114783959) (lf 999895883695128588) (lf 17114783959) (lf 17114783959))) (node (node (lf 79174300680324) (lf 112159112134720) (lf 7969840217733447778360) (lf 79174300680324)) (node (lf 12685090965) (lf 1144001175227203614) (lf 12685090965) (lf 12685090965)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178765) (lf 7674638246268285353998) (lf 3178765) (lf 3178765))) (node (node (lf 10671562903) (lf 9060679776) (lf 140752388292696) (lf 10671562903)) (node (lf 35738356244511) (lf 1144039658134208556) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062975421309026468) (lf 15235530912) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195205) (lf 972865490509299734) (lf 3195205) (lf 3195205))) (node (node (lf 105014032031895) (lf 1035923578652311580) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466157489704943750) (lf 7896134307331279798330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 124809335472216) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 122060555894810) (lf 3391869) (lf 3391869)))) (node (node (node (lf 139271) (lf 102263507337260) (lf 990893084097576996) (lf 139271)) (node (lf 837765199679471754) (lf 783713200876404766) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125297862) (lf 113256140849230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2072701) (lf 990900779068473356) (lf 2072701) (lf 2072701))) (node (node (lf 113811198828687) (lf 8053587973) (lf 990896384243122236) (lf 113811198828687)) (node (lf 16577454231) (lf 102258876825644) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061472918) (lf 1044959917515800588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162391) (lf 999917874062229518) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 1135033558256893957) (lf 10805780629) (lf 10805780629)) (node (lf 17114325167) (lf 918829986595995694) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 140752723410980) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260753) (lf 7010609507207108591638) (lf 3260753) (lf 3260753))) (node (node (lf 88521290481808) (lf 113254932676636) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399365) (lf 1144016568389943354) (lf 14027399365) (lf 14027399365)) (node (lf 16040927409) (lf 6493893502061884063756) (lf 16040927409) (lf 16040927409)) (node (lf 86870478536732) (lf 1044926383753330726) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1384581) (lf 837765197128482862) (lf 8560118003799113007142) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 927828389891932190) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 941365585509941392) (lf 1144031961552781398) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884832141374) (lf 6493929531958414721038) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14026940559) (lf 112159112495180) (lf 140752388063292) (lf 14026940559)) (node (lf 34638710399003) (lf 138546787123244) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 124805308383252) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 882793497827508244) (lf 3309861) (lf 3309861))) (node (node (lf 102815008776339) (lf 86865713807388) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 963865983809404974) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 1044959919931719728) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 855771900465889306) (lf 3318163) (lf 3318163))) (node (node (lf 11342749859) (lf 1144026463994478620) (lf 11342749859) (lf 11342749859)) (node (lf 13758980235) (lf 112158239719488) (lf 13758980235) (lf 13758980235)) (node (lf 1071986469257216176) (lf 720660612170072076) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 117656670355484) (lf 122058140024888) (lf 117656670355484) (lf 117656670355484))))) (node (node (node (node (lf 1597573) (lf 86870344433694) (lf 972885282389688388) (lf 1597573)) (node (lf 3288670245) (lf 138546787336220) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 139646433230912) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1044923083876270092) (lf 1859795) (lf 1859795))) (node (node (lf 11476885643) (lf 1144009971790233646) (lf 1153030368069730352) (lf 11476885643)) (node (lf 1450033) (lf 963857188119035934) (lf 1450033) (lf 1450033)) (node (lf 120960776290500) (lf 9371981942711529554020) (lf 120960776290500) (lf 120960776290500)) (node (lf 3260675) (lf 936836692953399310) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 1144031962022789206) (lf 8560262135479863541828) (lf 1220629)) (node (lf 33539064438813) (lf 125351037190188) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859747) (lf 124805711134758) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 122060555845652) (lf 3391803) (lf 3391803))) (node (node (lf 34636696838159) (lf 126450682658844) (lf 34636696838159) (lf 34636696838159)) (node (lf 98530627489893313900199942) (lf 1035930175722225722) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 124809469526084) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 7674674281662374150170) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 86870479077406) (lf 14899970208) (lf 1155205)) (node (lf 8560118009301034123428) (lf 837756396002181150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300559) (lf 1135019264605683788) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023639) (lf 7674674273965792755724) (lf 2023639) (lf 2023639))) (node (node (lf 1171471) (lf 117653516058629) (lf 1153030368606601272) (lf 1171471)) (node (lf 12617973924) (lf 1144001175227400222) (lf 12617973924) (lf 12617973924)) (node (lf 119311441649815) (lf 792710508485935116) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 1153018271159943182) (lf 3162383) (lf 3162383))) (node (node (lf 7895918115861830975622) (lf 1035953265466703877) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823350956063) (lf 1144052852273938476) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118798886) (lf 17181925536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 990882088041611286) (lf 3293511) (lf 3293511))) (node (node (lf 122608365592731) (lf 102258876825628) (lf 122608365592731) (lf 122608365592731)) (node (lf 5973286983) (lf 927843785873408058) (lf 5973286983) (lf 5973286983)) (node (lf 7449731119) (lf 140754334449752) (lf 7449731119) (lf 7449731119)) (node (lf 3506557) (lf 792723705108496420) (lf 3506557) (lf 3506557)))) (node (node (node (lf 335889) (lf 113258623778860) (lf 1153024869706203172) (lf 335889)) (node (lf 33538393350157) (lf 9371729702649489375262) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 1135020364117311566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1711436586065690684) (lf 1153040261258608652) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7600842271574581174406) (lf 138547391594560) (lf 7969876248729490063420) (lf 7600842271574581174406)) (node (lf 135252682408086) (lf 102261024309292) (lf 135252682408086) (lf 135252682408086)) (node (lf 66526963769431) (lf 1022401787338113038) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 140752387686414) (lf 3293463) (lf 3293463))) (node (node (lf 14563942553) (lf 1144040758115811430) (lf 14563942553) (lf 14563942553)) (node (lf 35738356260921) (lf 95663954591790) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257893) (lf 1022425978204897318) (lf 15638257893) (lf 15638257893)) (node (lf 3473751) (lf 1153024868766679062) (lf 3473751) (lf 3473751))) (node (node (lf 10805772432) (lf 125351036977180) (lf 10805772432) (lf 10805772432)) (node (lf 15638077641) (lf 1135009369001033786) (lf 15638077641) (lf 15638077641)) (node (lf 17248919785) (lf 990869992742436876) (lf 17248919785) (lf 17248919785)) (node (lf 95660598853637) (lf 855780696961564720) (lf 95660598853637) (lf 95660598853637)))) (node (node (node (lf 1646737) (lf 918829990555516974) (lf 6936804530807277813808) (lf 1646737)) (node (lf 97318524510351) (lf 1026907583170478110) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586579) (lf 125351037239386) (lf 6107586579) (lf 6107586579)) (node (lf 141304358953151) (lf 999881590177972238) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879587985) (lf 963883579015348302) (lf 990899682912272446) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 112156629106732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699579551) (lf 1022431474555158548) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260711) (lf 120957017686036) (lf 3260711) (lf 3260711))) (node (node (lf 102265185853586) (lf 86867458637852) (lf 102265185853586) (lf 102265185853586)) (node (lf 1613893) (lf 95663954804782) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429)) (node (lf 3514795) (lf 972865490777735194) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1026933971449659420) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 113256140750912) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 7010456379322219577356) (lf 974965) (lf 974965)) (node (lf 6442680325) (lf 882808891795603516) (lf 6442680325) (lf 6442680325)))))) (node (node (node (node (node (lf 548869) (lf 125351036682247) (lf 122058408460348) (lf 548869)) (node (lf 11745435815) (lf 117653784674332) (lf 11745435815) (lf 11745435815)) (node (lf 12249124496039062568972) (lf 117655797940288) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 747685508469276684) (lf 974931) (lf 974931))) (node (node (lf 1138699) (lf 95666572050478) (lf 7969840213335401267248) (lf 1138699)) (node (lf 105015105904807) (lf 7896125284738862252062) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 139646433427546) (lf 14430134419) (lf 14430134419)) (node (lf 140204310257855) (lf 6936669404126758780942) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 1035941172919189582) (lf 999917877283455038) (lf 1543675923)) (node (lf 103916399583387) (lf 113255738097708) (lf 103916399583387) (lf 103916399583387)) (node (lf 139652943691934) (lf 1022425977131155478) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522861) (lf 990888684977258516) (lf 3522861) (lf 3522861))) (node (node (lf 33537051025429) (lf 1134993975837704220) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369543875) (lf 1135002771931267118) (lf 15369543875) (lf 15369543875)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091)) (node (lf 3408231) (lf 990882088310046746) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204363) (lf 837756401169678366) (lf 972886381901316166) (lf 1204363)) (node (lf 7046897705) (lf 138546787385372) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 1144052852273938496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523817079) (lf 990882087370522636) (lf 8523817079) (lf 8523817079))) (node (node (lf 42334217707533) (lf 1035930177802911802) (lf 122060556075056) (lf 42334217707533)) (node (lf 11215908654132547092496) (lf 86869472395294) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 140748226936846) (lf 3383707) (lf 3383707))) (node (node (lf 1220755) (lf 126452763508826) (lf 140752388145222) (lf 1220755)) (node (lf 68723839311901) (lf 126450683084844) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598678076771388835266596) (lf 124807321747518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 792721505414152214) (lf 3350935) (lf 3350935))) (node (node (lf 122606352326811) (lf 95661806960668) (lf 122606352326811) (lf 122606352326811)) (node (lf 118211393151171) (lf 7896125300132025040954) (lf 118211393151171) (lf 118211393151171)) (node (lf 2072813) (lf 1022435875957178438) (lf 2072813) (lf 2072813)) (node (lf 3424633) (lf 1153024869035114522) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 86870479274014) (lf 140753058922600) (lf 188423)) (node (lf 3020251147) (lf 86867458752542) (lf 3020251147) (lf 3020251147)) (node (lf 122609439695047) (lf 9372081008709192351820) (lf 122609439695047) (lf 122609439695047)) (node (lf 1024123) (lf 990895281510252556) (lf 1024123) (lf 1024123))) (node (node (lf 81605370723237347941498886) (lf 8926265408) (lf 122060556140600) (lf 81605370723237347941498886)) (node (lf 12819308695) (lf 927837185984806956) (lf 12819308695) (lf 12819308695)) (node (lf 122609976533143) (lf 1022424876948422668) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 7969840194643703595022) (lf 3326223) (lf 3326223))) (node (node (lf 3825410069) (lf 1144039658134208517) (lf 3825410069) (lf 3825410069)) (node (lf 12819325103) (lf 837765194242801710) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1022424878559035428) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408207) (lf 6936768487716607623190) (lf 3408207) (lf 3408207))) (node (node (lf 7010483411371519295630) (lf 102261024309276) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5973352521) (lf 963872582892437562) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 127558584352872) (lf 17114718439) (lf 17114718439)) (node (lf 3441023) (lf 1044925284241702948) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760605869320014184452) (lf 125351036813319) (lf 140752387866660) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 837756398552432670) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632502259728) (lf 117654187360342) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104127525053) (lf 720657313769357326) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5435957263) (lf 963882479369502796) (lf 1153035866433257532) (lf 5435957263)) (node (lf 66524816023577) (lf 1144016568389681196) (lf 66524816023577) (lf 66524816023577)) (node (lf 12691900407449987383320) (lf 1022424877082640398) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3391773) (lf 720660612706942996) (lf 3391773) (lf 3391773))) (node (node (lf 50029859676187) (lf 139646433427463) (lf 50029859676187) (lf 50029859676187)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 909421) (lf 1022420481317765168) (lf 909421) (lf 909421)) (node (lf 3342681) (lf 140752253534230) (lf 3342681) (lf 3342681))) (node (node (lf 11476983971) (lf 927853678659469340) (lf 11476983971) (lf 11476983971)) (node (lf 6107537483) (lf 9371981919621785370682) (lf 6107537483) (lf 6107537483)) (node (lf 15906513073) (lf 7231790286609372577804) (lf 15906513073) (lf 15906513073)) (node (lf 102263641554972) (lf 122057603153968) (lf 102263641554972) (lf 102263641554972))))) (node (node (node (node (lf 548875) (lf 126452897726492) (lf 891817190561988670) (lf 548875)) (node (lf 15503581351) (lf 117655797940252) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 126450683035712) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 855771899526365196) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 1035923578652311557) (lf 7231979457584931782704) (lf 9597722763)) (node (lf 131403384938639) (lf 9371864810638310735902) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832787653) (lf 1144039658134208608) (lf 14832787653) (lf 14832787653)) (node (lf 9445881521099733975230) (lf 738678309348737038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10134659219) (lf 117656670388310) (lf 1044956072580546622) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 117653784674348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23623114832) (lf 138003608682518) (lf 23623114832) (lf 23623114832)) (node (lf 3309873) (lf 999902481301864468) (lf 3309873) (lf 3309873))) (node (node (lf 1279055281468424204) (lf 4295327772) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 15369609413) (lf 1135002771931463726) (lf 15369609413) (lf 15369609413)) (node (lf 2056395) (lf 124809335259198) (lf 2056395) (lf 2056395)) (node (lf 3260777) (lf 7231916395095520575514) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1597587) (lf 927828393583034398) (lf 120960239009872) (lf 1597587)) (node (lf 15637749927) (lf 1144039658134208540) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 963882476886474828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800663) (lf 7010555458514021908492) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000834017446539126980612) (lf 102262634921991) (lf 7010609525898806263864) (lf 81000834017446539126980612)) (node (lf 3959840803) (lf 1035914782559698974) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713690646) (lf 1022399588180606988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3260681) (lf 990883187016384526) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 125353251864672) (lf 140752388227152) (lf 84023517438318590189256710)) (node (lf 16912982202) (lf 1035953265466703916) (lf 16912982202) (lf 16912982202)) (node (lf 1062977070778040484) (lf 124809066578008) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522881) (lf 882793497961725974) (lf 3522881) (lf 3522881))) (node (node (lf 105014166282383) (lf 95663551791132) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 918836586618650682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484301) (lf 1022435876628267088) (lf 16980484301) (lf 16980484301)) (node (lf 3187075) (lf 990900780007997466) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 1144001175831429150) (lf 990888686051000356) (lf 1237127)) (node (lf 11745452171) (lf 1134993975837818910) (lf 11745452171) (lf 11745452171)) (node (lf 122609439662223) (lf 8486466157483194499150) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072827) (lf 7969849200743446724620) (lf 2072827) (lf 2072827))) (node (node (lf 113811198713999) (lf 126450682822661) (lf 7231979464182001549372) (lf 113811198713999)) (node (lf 16577405079) (lf 95665565057068) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 124809334849548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 1153025967741452302) (lf 3277077) (lf 3277077))) (node (node (lf 10805780631) (lf 126451891093509) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866543) (lf 837765196256067630) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 124809335046180) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 1153018271696814102) (lf 3178833) (lf 3178833))) (node (node (lf 8191210140627843072142) (lf 1135009369000722460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399367) (lf 1035930175722438714) (lf 14027399367) (lf 14027399367)) (node (lf 17114718383) (lf 5682236762817187397644) (lf 17114718383) (lf 17114718383)) (node (lf 86863432089605) (lf 936839992696242214) (lf 86863432089605) (lf 86863432089605)))) (node (node (node (lf 1646727) (lf 8926461996) (lf 999895885439959078) (lf 1646727)) (node (lf 34637904994319) (lf 9297996769550045495326) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448465) (lf 1035945568885276758) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 5682272792713718054926) (lf 2089087) (lf 2089087))) (node (node (lf 9731956877) (lf 1026932871938015239) (lf 1153040264479834172) (lf 9731956877)) (node (lf 1515689) (lf 6442975276) (lf 1515689) (lf 1515689)) (node (lf 1558312547386998810) (lf 1044959917650018318) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3359007) (lf 792721505279934484) (lf 3359007) (lf 3359007))) (node (node (lf 50031738707987) (lf 86864371630108) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 927837186790375470) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 1022435874480783408) (lf 909387) (lf 909387)) (node (lf 3473755) (lf 792721505682587674) (lf 3473755) (lf 3473755))) (node (node (lf 55528357437477) (lf 1035940071326973980) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107521035) (lf 963882476215304256) (lf 6107521035) (lf 6107521035)) (node (lf 17248690353) (lf 7010438364923710062604) (lf 17248690353) (lf 17248690353)) (node (lf 112159246352412) (lf 855785095008075832) (lf 112159246352412) (lf 112159246352412))))) (node (node (node (node (lf 1138821) (lf 138547525812252) (lf 140750240350270) (lf 1138821)) (node (lf 3288670247) (lf 125351037190172) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 126450683084864) (lf 130306960662733) (lf 130306960662733)) (node (lf 2023635) (lf 972865489838211084) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 95666572296238) (lf 1153025970023153712) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 927828392710619166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836757) (lf 138546787582048) (lf 14832836757) (lf 14832836757)) (node (lf 17249059068) (lf 846764700405825550) (lf 17249059068) (lf 17249059068))) (node (node (lf 14161207443) (lf 1035945571099918422) (lf 1153030369411907652) (lf 14161207443)) (node (lf 35738222026797) (lf 1135024762163740716) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876195) (lf 1022424877887946778) (lf 1876195) (lf 1876195)) (node (lf 3277113) (lf 990900779605344276) (lf 3277113) (lf 3277113))) (node (node (lf 17044242358287) (lf 6040158236) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834057990211) (lf 963872580610555962) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941613) (lf 1022431477776384068) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 6936804518712649908250) (lf 3457387) (lf 3457387)))) (node (node (node (lf 172037) (lf 86870344810526) (lf 122060287508568) (lf 172037)) (node (lf 12416589993) (lf 138546787581980) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 112156629221452) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2089207) (lf 1153018271025725452) (lf 2089207) (lf 2089207))) (node (node (lf 918813498284261508) (lf 112159246352448) (lf 990895284463042616) (lf 918813498284261508)) (node (lf 12416491669) (lf 9371972897029367824414) (lf 12416491669) (lf 12416491669)) (node (lf 135804653084887) (lf 1022408384273760268) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195149) (lf 7969786151448175050766) (lf 3195149) (lf 3195149))) (node (node (lf 10671546515) (lf 138547391594592) (lf 1153049062452035672) (lf 10671546515)) (node (lf 69823350956091) (lf 1144040757645852716) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 16846143648) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 120957017702422) (lf 3342661) (lf 3342661))) (node (node (lf 122606218076311) (lf 95665565057052) (lf 122606218076311) (lf 122606218076311)) (node (lf 1646665) (lf 927843783860142138) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 124809469689944) (lf 7449927727) (lf 7449927727)) (node (lf 3416479) (lf 140752253567002) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 8926003244) (lf 7010609514903689986084) (lf 204807)) (node (lf 24741897609229) (lf 783713202621235230) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 113257751461966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1711436586065756268) (lf 990906276626694156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6420178585566483398790) (lf 8926462016) (lf 999903583497863228) (lf 6420178585566483398790)) (node (lf 16577257623) (lf 918836583665713196) (lf 16577257623) (lf 16577257623)) (node (lf 9076798001593970114710) (lf 140752723214348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211543) (lf 1153040261392826382) (lf 3211543) (lf 3211543))) (node (node (lf 12416393365) (lf 1135033558861054054) (lf 12416393365) (lf 12416393365)) (node (lf 17114325151) (lf 927837185984954414) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 1022413883576811558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 7969840199041750106134) (lf 3342673) (lf 3342673))) (node (node (lf 10805821592) (lf 117653516058652) (lf 10805821592) (lf 10805821592)) (node (lf 14564270277) (lf 1026922976333529146) (lf 14564270277) (lf 14564270277)) (node (lf 17248936145) (lf 6789041407241773760524) (lf 17248936145) (lf 17248936145)) (node (lf 2953019397) (lf 140748629737510) (lf 2953019397) (lf 2953019397)))) (node (node (node (lf 1646725) (lf 95666437619758) (lf 1153024869840420902) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 963857187447767070) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1035945570093285462) (lf 1728595) (lf 1728595)) (node (lf 1720444884832075838) (lf 6936651389728249266190) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805715085) (lf 1135019265209892940) (lf 1153049060572987452) (lf 10805715085)) (node (lf 32439015923739) (lf 139646432968748) (lf 32439015923739) (lf 32439015923739)) (node (lf 16913244364) (lf 1022408384810631188) (lf 16913244364) (lf 16913244364)) (node (lf 3162407) (lf 891800697082265620) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776331) (lf 918821190502694940) (lf 102815008776331) (lf 102815008776331)) (node (lf 14161600707) (lf 963865984212058158) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 140752723509296) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375457) (lf 882793498230161434) (lf 3375457) (lf 3375457))) (node (node (lf 15369281699) (lf 963883575726948380) (lf 15369281699) (lf 15369281699)) (node (lf 13893198019) (lf 1144026463994478656) (lf 13893198019) (lf 13893198019)) (node (lf 1153052362329948336) (lf 6493947545257412608012) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 117656804573212) (lf 1044936279357980728) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1138823) (lf 86870478651422) (lf 120959433703492) (lf 1138823)) (node (lf 3825541157) (lf 139646433181724) (lf 3825541157) (lf 3825541157)) (node (lf 130305886822541) (lf 1144039658134208576) (lf 130305886822541) (lf 130305886822541)) (node (lf 137455464104146) (lf 140748226920460) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 13624369291) (lf 102263507386426) (lf 1153035865627951152) (lf 13624369291)) (node (lf 26941189365801) (lf 963857189729648670) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960776290452) (lf 1144039658134372452) (lf 120960776290452) (lf 120960776290452)) (node (lf 3326211) (lf 972865489972428814) (lf 3326211) (lf 3326211))) (node (node (lf 10182728842672787832836) (lf 6443188229) (lf 122060556238916) (lf 10182728842672787832836)) (node (lf 68723570860077) (lf 126450683035692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 124806382223408) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 140752387735572) (lf 3473723) (lf 3473723))) (node (node (lf 1288063580368977934) (lf 8053424156) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 98531217785703672605851654) (lf 102262634971194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 1044959921273897028) (lf 8389501005) (lf 8389501005)) (node (lf 3424627) (lf 990893083426488346) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1220741) (lf 1035914782559158277) (lf 127558114082920) (lf 1220741)) (node (lf 1400875) (lf 86865713922078) (lf 1400875) (lf 1400875)) (node (lf 122609573945543) (lf 1144026463994642508) (lf 122609573945543) (lf 122609573945543)) (node (lf 66527500640313) (lf 7969822179145682452492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 43433863553039) (lf 117656670355520) (lf 990906279579484216) (lf 43433863553039)) (node (lf 12617973908) (lf 9372080983420424912926) (lf 12617973908) (lf 12617973908)) (node (lf 122609976631495) (lf 1022418279878557708) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 6936804512115580141582) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 1035953267547095140) (lf 1253401) (lf 1253401)) (node (lf 34638576082975) (lf 837765192497971246) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 1022408385884373028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 999889287296352278) (lf 3342663) (lf 3342663))) (node (node (lf 105014031999119) (lf 918836583665713180) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028807) (lf 9298086856935755857978) (lf 7047028807) (lf 7047028807)) (node (lf 1958119) (lf 15235530972) (lf 1958119) (lf 1958119)) (node (lf 3539325) (lf 828752502127525924) (lf 3539325) (lf 3539325)))) (node (node (node (lf 598033) (lf 117656670355500) (lf 7674701308757696561188) (lf 598033)) (node (lf 33538124849165) (lf 837756396404949022) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 1144027563506270286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 14020088513050675347516) (lf 122060555780108) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7600842271574514024582) (lf 138547525812288) (lf 1153029269363392572) (lf 7600842271574514024582)) (node (lf 135252279607446) (lf 1026922976333217836) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526963769417) (lf 124805308334094) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 1153049057485979662) (lf 3326231) (lf 3326231))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 35738356260913) (lf 1035923578652459054) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257833) (lf 1022431475763118118) (lf 15638257833) (lf 15638257833)) (node (lf 3490135) (lf 990896381692985366) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 126450682822684) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 1144016568389992506) (lf 15638143177) (lf 15638143177)) (node (lf 15906709713) (lf 5534689831825006821388) (lf 15906709713) (lf 15906709713)) (node (lf 95666437472284) (lf 882802294725836848) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1384601) (lf 927837189676056622) (lf 990893084902883376) (lf 1384601)) (node (lf 105015240155303) (lf 1035914782559436830) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 126450683084890) (lf 1761491) (lf 1761491)) (node (lf 141304358887647) (lf 1153003977508569102) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14027071633) (lf 113258623877198) (lf 990900782423916606) (lf 14027071633)) (node (lf 94905178115550791936065562) (lf 1026932871938015276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699514015) (lf 124809469132820) (lf 140202699514015) (lf 140202699514015)) (node (lf 3309863) (lf 122056529313812) (lf 3309863) (lf 3309863))) (node (node (lf 102265185853578) (lf 86867861291036) (lf 102265185853578) (lf 102265185853578)) (node (lf 11953832472922519257092) (lf 1026916379263713326) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941707) (lf 1022431477239513148) (lf 1941707) (lf 1941707)) (node (lf 3375461) (lf 120957017735194) (lf 3375461) (lf 3375461))) (node (node (lf 10846892702916925472774) (lf 1035941170838618140) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 1035941170838618176) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 7969687071156861091852) (lf 958563) (lf 958563)) (node (lf 6442680327) (lf 891816091050360892) (lf 6442680327) (lf 6442680327)))))) (node (node (node (node (node (lf 155655) (lf 125353386082332) (lf 1044938478381236284) (lf 155655)) (node (lf 15503532199) (lf 117654187327516) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082885) (lf 1144031961552699456) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 792721504743063564) (lf 974899) (lf 974899))) (node (node (lf 1006739467) (lf 95666437881902) (lf 990895283926171696) (lf 1006739467)) (node (lf 96218744414351) (lf 918821191442595870) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836819) (lf 1144052852273938522) (lf 14832836819) (lf 14832836819)) (node (lf 140203773386943) (lf 7010456380421731205134) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 113258624122958) (lf 8560262132181328658494) (lf 1812111379)) (node (lf 105015911211163) (lf 113256140750892) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915261587614) (lf 1022431474689376278) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3457327) (lf 1153018271562596372) (lf 3457327) (lf 3457327))) (node (node (lf 33537051025421) (lf 1144001175226662940) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758963909) (lf 1144009971320225838) (lf 13758963909) (lf 13758963909)) (node (lf 1958059) (lf 140752723607612) (lf 1958059) (lf 1958059)) (node (lf 3424615) (lf 6789194537325686030362) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 86870478815262) (lf 120959567921222) (lf 1335435)) (node (lf 11342766245) (lf 139646433230876) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 927853679867445324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 999889286625263628) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 1035930177937129530) (lf 140752253747248) (lf 42334217805837)) (node (lf 11879702697) (lf 1134993975838195742) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 1144052852273938552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 6125057700878335901710) (lf 3178761) (lf 3178761))) (node (node (lf 1253525) (lf 8926462042) (lf 8560262142076933308496) (lf 1253525)) (node (lf 68723570745373) (lf 8053850156) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 124807724400708) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 828750302433181718) (lf 3375425) (lf 3375425))) (node (node (lf 88521357582479) (lf 918829986595848220) (lf 88521357582479) (lf 88521357582479)) (node (lf 127007486173379) (lf 918836584605384762) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941709) (lf 124809469542470) (lf 1941709) (lf 1941709)) (node (lf 3449251) (lf 7674701303260138422298) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 1134993976442454046) (lf 1153012775078117412) (lf 319495)) (node (lf 3959808043) (lf 86867861405726) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 963883575995449422) (lf 113813078204559) (lf 113813078204559)) (node (lf 1040507) (lf 999902480764993548) (lf 1040507) (lf 1040507))) (node (node (lf 81605370723245044590043142) (lf 9060483136) (lf 1044956072177893432) (lf 81605370723245044590043142)) (node (lf 16577454265) (lf 963865983540641836) (lf 16577454265) (lf 16577454265)) (node (lf 135804653068439) (lf 1022425976460066828) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178773) (lf 990895281644470286) (lf 3178773) (lf 3178773))) (node (node (lf 5972893717) (lf 1144039658604183652) (lf 5972893717) (lf 5972893717)) (node (lf 12819325087) (lf 837765194645454894) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 1022425978070679588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440975) (lf 7969786155846221561878) (lf 3440975) (lf 3440975))) (node (node (lf 8191075032088930599054) (lf 1026922976333217820) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 16040911055) (lf 17181687907) (lf 16040911055) (lf 16040911055)) (node (lf 3473791) (lf 140748495519780) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1187975) (lf 125353386082348) (lf 6789194543922755797030) (lf 1187975)) (node (lf 1433647) (lf 8412553054010376405022) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1026938369496268886) (lf 14027448525) (lf 14027448525)) (node (lf 1153060609606910172) (lf 7969660050658608447502) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3288473613) (lf 112159112249420) (lf 990910677894496316) (lf 3288473613)) (node (lf 1405158271937216536) (lf 112155286831148) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 119311374549144) (lf 1022431474152505358) (lf 119311374549144) (lf 119311374549144)) (node (lf 3473693) (lf 6493947549655459119124) (lf 3473693) (lf 3473693))) (node (node (lf 32437539397643) (lf 139647037456504) (lf 32437539397643) (lf 32437539397643)) (node (lf 1441187619047702576) (lf 918829987938271278) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 893003) (lf 1022424879364341808) (lf 893003) (lf 893003)) (node (lf 3359067) (lf 1044957169407819798) (lf 3359067) (lf 3359067))) (node (node (lf 1017906985415508131) (lf 963882476215304220) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5302214723) (lf 1135009369001230394) (lf 5302214723) (lf 5302214723)) (node (lf 17248886993) (lf 720658413146783756) (lf 17248886993) (lf 17248886993)) (node (lf 8926003228) (lf 1044931881311469616) (lf 8926003228) (lf 8926003228))))) (node (node (node (node (lf 286739) (lf 8926461980) (lf 120959031050302) (lf 286739)) (node (lf 8486285992611741450374) (lf 1135024762163740700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849485) (lf 8053801024) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 882793497290637324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403029131) (lf 1035923580867362862) (lf 7969849220534656024624) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 7896134291938117009438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832787605) (lf 126451891093600) (lf 14832787605) (lf 14832787605)) (node (lf 9445881521099197104318) (lf 747685508603494414) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10403094675) (lf 117656670437462) (lf 140752253861950) (lf 10403094675)) (node (lf 1126003273486385306) (lf 117654187327532) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 193520556769360) (lf 1044959918186889238) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178809) (lf 1153024868632461332) (lf 3178809) (lf 3178809))) (node (node (lf 10478020865789331144716) (lf 112155286667292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412634141899923931268) (lf 1144009971320422446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056363) (lf 138003609010238) (lf 2056363) (lf 2056363)) (node (lf 3309929) (lf 7674638252865355120666) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 927828393717252126) (lf 122059750637648) (lf 1597603)) (node (lf 11879653541) (lf 126451891093532) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 963882478497087564) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798679) (lf 7969786150348663422988) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017453136398098436) (lf 1135009369739460666) (lf 7231970454783723536440) (lf 81000834017453136398098436)) (node (lf 3959840787) (lf 86869472444446) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 1022401787203895308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 1153012773601722382) (lf 3293449) (lf 3293449))) (node (node (lf 10256777027746147745798) (lf 126452763508832) (lf 122060556402776) (lf 10256777027746147745798)) (node (lf 1564735) (lf 125352379449388) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 15235514528) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3547567) (lf 891800697216483350) (lf 3547567) (lf 3547567))) (node (node (lf 122606352326799) (lf 95663954444316) (lf 122606352326799) (lf 122606352326799)) (node (lf 8486466154191170060422) (lf 9298077849736501100602) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 124809469624400) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 990906277566218266) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 95666437472300) (lf 999895885305741348) (lf 1368199)) (node (lf 12550758563) (lf 1144001175226777630) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 963883578008715342) (lf 131405532684431) (lf 131405532684431)) (node (lf 2089211) (lf 990896381021896716) (lf 2089211) (lf 2089211))) (node (node (lf 113810124955787) (lf 126452763508800) (lf 7674701321951836094524) (lf 113810124955787)) (node (lf 12819161239) (lf 1135002771930857516) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571222) (lf 138003474382860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293461) (lf 1153030365788028942) (lf 3293461) (lf 3293461))) (node (node (lf 12416393367) (lf 126452763656294) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866527) (lf 9297996778346138517550) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 124809469263908) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 990893083158052886) (lf 3211601) (lf 3211601))) (node (node (lf 8191210140077751713934) (lf 1144016568389681180) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564270279) (lf 102262635184186) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 720654015100207116) (lf 16040714415) (lf 16040714415)) (node (lf 86870344319004) (lf 972868789715271718) (lf 86870344319004) (lf 86870344319004)))) (node (node (node (lf 1187973) (lf 138547391594540) (lf 8560081975002093977638) (lf 1187973)) (node (lf 34637770711055) (lf 9371783745845017919518) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 117655798022230) (lf 14027432137) (lf 14027432137)) (node (lf 1720444884832141422) (lf 720658413281001486) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805715087) (lf 1035940071326973957) (lf 122060556173372) (lf 10805715087)) (node (lf 1515673) (lf 125351036977196) (lf 1515673) (lf 1515673)) (node (lf 12765696388194831515674) (lf 140752723230734) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522847) (lf 846764700808478740) (lf 3522847) (lf 3522847))) (node (node (lf 50031738707979) (lf 783713199668314140) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 927837187193028654) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 124809335144496) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 828750302701617178) (lf 3490139) (lf 3490139))) (node (node (lf 10773096719422698307588) (lf 112158239719452) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893214411) (lf 112156226453568) (lf 13893214411) (lf 13893214411)) (node (lf 1153052362330144976) (lf 990874390789013516) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 113258623778844) (lf 972878685319921720) (lf 113258623778844) (lf 113258623778844))))) (node (node (node (node (lf 1204357) (lf 139646903238684) (lf 891820489096872004) (lf 1204357)) (node (lf 3825541159) (lf 126450683035676) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 8053850176) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 120957017620492) (lf 2056419) (lf 2056419))) (node (node (lf 11476787339) (lf 1135002772535476270) (lf 1153029268558086192) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 9298086841542593069086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564237461) (lf 139646433427552) (lf 14564237461) (lf 14564237461)) (node (lf 3195139) (lf 855771899660582926) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 117656670634070) (lf 7969930296323065118788) (lf 14161240211)) (node (lf 35738222026781) (lf 1144031961552699436) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892579) (lf 1022431474957811738) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 990906277163565076) (lf 3309881) (lf 3309881))) (node (node (lf 34636696870935) (lf 6442811420) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687883331) (lf 102260621705274) (lf 56630687883331) (lf 56630687883331)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029)) (node (lf 3506539) (lf 7010591495007622332442) (lf 3506539) (lf 3506539)))) (node (node (node (lf 303109) (lf 86870479028254) (lf 1044953871544025176) (lf 303109)) (node (lf 15637815465) (lf 139646433427484) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300615) (lf 112158239834188) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 6936804511016068513804) (lf 16577781975) (lf 16577781975))) (node (node (lf 112159649513604) (lf 113258623778880) (lf 999902483717783608) (lf 112159649513604)) (node (lf 12684927125) (lf 9298194927933650157598) (lf 12684927125) (lf 12684927125)) (node (lf 122610110881943) (lf 792710506875322380) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 990888684574605326) (lf 3244301) (lf 3244301))) (node (node (lf 14429642899) (lf 138547525812320) (lf 127558248792168) (lf 14429642899)) (node (lf 35738356146207) (lf 138546787581996) (lf 35738356146207) (lf 35738356146207)) (node (lf 57731273252903) (lf 127558583844968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 122056529330198) (lf 3211591) (lf 3211591))) (node (node (lf 105014032031887) (lf 1135002771930857500) (lf 105014032031887) (lf 105014032031887)) (node (lf 4899528773) (lf 927843784262795322) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 1044959922616074328) (lf 8523735119) (lf 8523735119)) (node (lf 3441021) (lf 140752387784730) (lf 3441021) (lf 3441021)))) (node (node (node (lf 335879) (lf 112159112134700) (lf 990895283120865316) (lf 335879)) (node (lf 33538393350181) (lf 783713203023888414) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 1035941170838765646) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 14020088513050675347516) (lf 990910674673270796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7600770206283894702214) (lf 8053587975) (lf 8560145037491505184828) (lf 7600770206283894702214)) (node (lf 104465954029718) (lf 963872580610506796) (lf 104465954029718) (lf 104465954029718)) (node (lf 1777753) (lf 1022398488803180558) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 122060555796494) (lf 3227927) (lf 3227927))) (node (node (lf 14563877013) (lf 1135033558995271782) (lf 14563877013) (lf 14563877013)) (node (lf 140200551768223) (lf 963865983540789294) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738601) (lf 1022418281623388198) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408215) (lf 990895282181341206) (lf 3408215) (lf 3408215))) (node (node (lf 10805821584) (lf 6040322076) (lf 10805821584) (lf 10805821584)) (node (lf 15638012101) (lf 1035930175722487866) (lf 15638012101) (lf 15638012101)) (node (lf 17248936113) (lf 7010402336126691033100) (lf 17248936113) (lf 17248936113)) (node (lf 8925839388) (lf 828759099197292592) (lf 8925839388) (lf 8925839388)))) (node (node (node (lf 1253521) (lf 95666571837486) (lf 990896382766727206) (lf 1253521)) (node (lf 97318524510375) (lf 86867458916382) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1135024762164019286) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 7305586271203111387150) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 1144026464464650316) (lf 7674728344649111994430) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 963882476215304236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699579599) (lf 1022424877485293588) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211559) (lf 936836693356052500) (lf 3211559) (lf 3211559))) (node (node (lf 837756402512576650) (lf 927828389891653660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 963865985822670894) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 140752723574840) (lf 1958125) (lf 1958125)) (node (lf 3408225) (lf 891800697484918810) (lf 3408225) (lf 3408225))) (node (node (lf 15369314469) (lf 113255738097692) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 963883575726948416) (lf 13893197963) (lf 13893197963)) (node (lf 1153052362061512880) (lf 6789095450437302304780) (lf 1153052362061512880) (lf 1153052362061512880)) (node (lf 8926216220) (lf 140749837697080) (lf 8926216220) (lf 8926216220))))) (node (node (node (node (lf 1204359) (lf 783713205506916382) (lf 122058945331268) (lf 1204359)) (node (lf 7046766629) (lf 125351037239324) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 126451891093568) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389599349) (lf 7231862344203410636812) (lf 8389599349) (lf 8389599349))) (node (node (lf 7453250302387237781643) (lf 927843786745823290) (lf 990910677089189936) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 9298122870339612098590) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761350267028) (lf 9372081021903331885156) (lf 118761350267028) (lf 118761350267028)) (node (lf 3416479) (lf 120957017636878) (lf 3416479) (lf 3416479))) (node (node (lf 1243006692703223812) (lf 8926265434) (lf 999917877820325958) (lf 1243006692703223812)) (node (lf 68723570860061) (lf 8053801004) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 124806919094328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 720660612841160726) (lf 3506491) (lf 3506491))) (node (node (lf 88521357615255) (lf 138546786959388) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821732469624815622) (lf 1135009369000771642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 140752723673156) (lf 8389500973) (lf 8389500973)) (node (lf 3252619) (lf 7010609509406131847194) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1351813) (lf 1035914784640122910) (lf 17181671584) (lf 1351813)) (node (lf 3154485291) (lf 918821190502809630) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 1035940072535146572) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496543863466164312) (lf 990893082486964236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 43433863667727) (lf 117653516058631) (lf 990910677626060856) (lf 43433863667727)) (node (lf 12349374612) (lf 837765192095219756) (lf 12349374612) (lf 12349374612)) (node (lf 122609976631447) (lf 1022420478901846028) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 990893082621181966) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 7527109347266800336942) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 1022413883442593828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375437) (lf 7305658333195195957270) (lf 3375437) (lf 3375437))) (node (node (lf 122606218043535) (lf 927843783054671900) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436416069) (lf 963872580879171642) (lf 5436416069) (lf 5436416069)) (node (lf 2089199) (lf 127558584336488) (lf 2089199) (lf 2089199)) (node (lf 3359103) (lf 855774099891798052) (lf 3359103) (lf 3359103)))) (node (node (node (lf 335897) (lf 8926216236) (lf 7969849213937586257956) (lf 335897)) (node (lf 59926403915789) (lf 7527109338470707314718) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1035941172046774350) (lf 1712209) (lf 1712209)) (node (lf 141304224653533) (lf 140752253452300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1187857) (lf 139646903238720) (lf 990900782289698876) (lf 1187857)) (node (lf 135252682260630) (lf 1035930175722176556) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526963769369) (lf 1022408384407977998) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 720658413683654676) (lf 3195163) (lf 3195163))) (node (node (lf 7969822190145161576596) (lf 138547391594616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356228145) (lf 95665565204526) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241481) (lf 1022435873809694758) (lf 15638241481) (lf 15638241481)) (node (lf 3178841) (lf 999906879482658838) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 8053587996) (lf 2617548835) (lf 2617548835)) (node (lf 8560262142083443769540) (lf 9371972912422530613306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709681) (lf 720657313635139596) (lf 15906709681) (lf 15906709681)) (node (lf 95660598853639) (lf 936845490254381104) (lf 95660598853639) (lf 95660598853639)))) (node (node (node (lf 1646745) (lf 963865986695086126) (lf 8560118009296671146032) (lf 1646745)) (node (lf 97318524477583) (lf 86869472182302) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 8053850202) (lf 1728707) (lf 1728707)) (node (lf 141304358887615) (lf 720660612304289806) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14027202705) (lf 113258623926350) (lf 990906279982137406) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 112158239719468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943757518) (lf 140754333892628) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326247) (lf 1044923084413141012) (lf 3326247) (lf 3326247))) (node (node (lf 102264984453258) (lf 1026907583170199580) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953940559313576148996) (lf 95665565417518) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 1130517868296405052) (lf 1941675) (lf 1941675)) (node (lf 3424613) (lf 122056529362970) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 113257751363612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 113257751363648) (lf 59928820162573) (lf 59928820162573)) (node (lf 958547) (lf 990876589812301836) (lf 958547) (lf 958547)) (node (lf 9060483100) (lf 936852087324147772) (lf 9060483100) (lf 9060483100)))))))
set_option maxRecDepth 524288 in
private def p33121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c328828106b14a3602180c306860312945c5b10a711aae3cf86ab00c949ae935806494a7294c19f8a5ca5130e4422b46f180ca1bc40f7477f8efe1e9c3db5287829e020a13ec27d041d1d7e3af86d38f5a1b4a942c7890ed949ee0ac927a91f710b425388fa8ec31d84364c7af0d914a0e38687730d854a06082812c8e271c4c385479d809a013c16f460f8f4e1e7430747638f3e1d8a35dc7ad0d7546f631784a9237a14e235ac7af0d6949fe0e082dca4fb056c93dc0fb010549e619782d8a4ef013402782dca4eb03f404146f18de21aa2939c15924e303f40ed526ba4d61aaa937c0fb24db05640ed526b8f3e1d42934c6510659499e02582989297251c4a580828edf03cc041467782ba020a0bec62d08ee13ac3b7877b0e3e1f2417d856f0ced05ee0be802502f545b62dc862d22d949762e18294895705040a484aa89e30bec92e84f0a4cb0b7c16c8113029e04ea931c37506de126a930c3252005497e2cf83230cb54976390872f0ee1496e32786310b8a1a2a92cc50d22eb45d43b3525781f607623acc7a70eb11d2e3bd874aa4ab03fc04152538e5e1c823c4c79b0f11494614f82728f7f1efc38c86718c8e19c430382f6a49f45e43d8517f8c960ccc0b5924905f215cc8bf524d88ee13a2925c64b02d613b2924c3332295491e0d281d4a48b1ed43bb51bf8a2646fa921c62b0b6219ba920c0f101ad48fe1cc8538a3a31de48e8523d88ce115a91dc32324730a7c1b3523787de1082356c6ad00c91c4e3cf8712a46b0f7404147178ee61c5a919c477095548c62a18562a45f169c2f7522d8d4a19ba915c5c30be91e563ca85748d1316fc34452298c661a228dcc6450c5a19ca34fc69f0f651a9632487bf0f861a9434f87b10ed246e42b3865aa44f058418551cb8c920f942ce91caa44b092c2c952238ef21eec8ee91d0a4430fbc90fc0d308b148761c68420a3e747cc3ac521b88fa133a90cc7c10ecd474632484ed09d615b48e852178cc6410a33ac6470ce9485603d807f03a5484e1d481d6a42316dc33a468f8b7e1a3a907c6450b3e0c8c14f865b06ce48363d987b50e511de632287bf0f861a9434f87b10ed24832350c6a10ef145663289158a41b13b427585670bfe1952905c325200948261288175240f0d1c18852058b4a164a184c65106110c2e32883470615480e328830aa4030ce48a751e98b3e47a433751ff88fe120401851fd8ca20d3c34851fb846e0aaa8fcc651069244ea8fbc63b02720b7a8fac63b05bd134e09c84cd89a6185426651f38f4e1f128f8c3f707ea00c28f7d1c123db191c31585b10ce114f6289853ca3d7145c2e383a90c6e152a8f4d1c10cb5479e349868aa3cb0d4c34551e38a2e146c10751e1a29a19ba3c8c6a50f2215d28efc5750f621f043c851dd8d421dba8edc59d23b3191c8eb865522cb1ec435287670f7e45928ebc3e90b6e191c2fd85ff0cde45cc27451d58f6a1da28e9c3f307e200c28b9d1730ed10dde04e8377022e00c23c3c7870f894746302866ea39f146428d80308623194418851cd8c5a19ba3a0c79b0e81472e3e1869f0ed21efc35287b10caa17fc27451c98c8e19c28e3c5150b5214b28e2c0d304960d2c14a51c38c7604e416d51c1a3661efa3c3c7a70f0d1e4e3c98574a37f0e6429e51bd8f121e6c3ad51bb8aea1db43cd879486130d1c184516d8c92091c19f816922da19da8dcc64909d217fc32c466f8c8e19ba8dbc4e908061cfe3b387c10e7d46d63b391b38f821ec2383c79b0e0d46c61af82e68d5b1e6435651af86de0eb28d6c0fb03b50446088861ca35718ec09d40b38b8602e405985a7012609342c941d78c72075a8d4c4b1096a18728d3d1a7204a0ee481551a787760f1481151a5807a055404151a38a2e15142c951a183c207e28cfc43908e5405e80b83b9076e406280bd023077e405a8cecd29077234aa8cdc44506e60eaa8ccc1e504a5465e1e583cd084144f6222913ca32b05741ee9190a327171c1f785929f73085410d8fb89f8b464c7e982131f89464e10c821f1f714646027822b0105130e26184bd0c39463e02883d10105463608b8178a317145c32786310c3946261818176a30f03d40e85185807602ca378c7af0de1460e0ac81d89c5703d407d8e2a8cbb1a943d8865ca303191438c871f0d4a1a843d8876f09d613b42ff85670cb945fe30684eea2fb19342d48668a2f70f6c04151798f821c628bbd1630a1145d63e08774a2e71a7c3e141cf8272073a8b8c46107c6100a8b7c4610a19450e14f9142a2db457417d452b8a2a14aa8b5c6d70f3e1afa8b4c63b0c39459e0f4829b04c1459632385b707d219bc30284e88e5b1f2c1b386a38d461cb28b1d1450ee9458628a838d0a65457e3288308a2ab0be43009154a2b7191c0b1915b0d4a1ec432c85fb0c0219cc17c915d8f861c6e3da871aa2b7191c38c87bf05f2181c339515984960c228abc4610a11455617d85690cad454e32387670ed21a9434f87b10f8619542b2866ea2a3118c35d87ad0e99453e32386730f861a7c3b483e50b42453c30484e8a29f191c2dc823f0ce245362ba87c30f271ed43c9514b8c9205ac17d5149853e16e419c83630ce2451e39391458f821efa8a1c32106cd4506190913f814e06320ebc5170b9208342a541d583aa01dc0eb513d86e60eca89dc6350d21) (ReplayFast.packedGroup 6 0x129c7a8533b89ae18fa99cd1c10cad4cde1b783aaa5af4c0c23092d70f754c969928546a66b171431883cf07ba151a065c24d01960a52999d031205210b475253318f761952997d1dd265b1f24921532ba3aa13a2994c0a71c314c9e1be872500c91dce31f87730f414c9639a854d0c7d4c8e81c9029094e3ce21c4c5ab071214aa990c24b05314c7e17082baa63b16a4295531b812a035298cc69f0f451e2e0ae84e68f0b18842a786408e970fa423b87850f1647543a5875d09de10d40ca84aea62f1eec32b531589524c4e3ac876aa623025406e470d8d521c34151530fa36a195a982c16526094c3634b86bca61704bc984c6d30d3948762d5921ca60f025406b530589d645d68ba850aa607167432a53018b560e3429552ffa36a196297ec61f25f7167494591b50ca9493e92782faa5f303cc06d52f78b9648a297ac5ad09e6199a979c0fd03a54bc63bb91d509d54ba625984e6a5af1a84284528b88ee4a061f284e8a4f70fa427442a58d521c34152526581de020a92fc4db0c7d493612382fe8e8f1d1c91fc759095147a611f876488ab161422a51e786de0eba8f2c54f0c7d46f60dd817889e3192c27851b78c9246da8d9c64523d146c602592e8a33f144c8de515b8f3a49920bec64b02f902ce01d80b2a2ab19148aa51498c8e452286bc62f247d1f0611091b08f6b0c7c8ad47af8812467a3d6c51325ad1e9e32791b28f4b193c8f2479f808a4a023cdc513251509f6027827c8f3308d493d47978c8e435a3cac64924991e3e322925e8f1b193c8f34783811e46223bdc08f23190bee32582fa8a43144429045398a2614e20f8c03703e107be01b81ee86fb00e41be437f80720dfa056c033015902a601980a8815700cc05540af806602ba097c045025d04b6022812c82630114098412b808a04aa08fc035023d030602180c0818b010c06240c38086030a064c0430191031e02180c683ff011c0ff4201808e08020fec04703f9048601a8120870300e41c04203808e080a08ec03502390e76024839c873f01241cf439b80920e6a339c6470ce514ee289853a8dcb1ed437247738f821e0a376c7c10dd91a6e3cc869a8df71e6437d46b98f321ae23a9c7990f191b063cc86c08e731e643a9472f8f321ce234cc79f0d311be63cf86f88daf1e7c36b46cb8f3e1b2a382c72f0e091bbe39786ee8dd71cbc375475d8ef61d72374c77b0dd11d963cd87948e6b1e9c3d247258e4a1cd23aac7250ec91cf639287548e671c9439e47238ee61e3a386c7730e191bf63b986fc8de71dcc37946978f5e1a5a37ac7af0e651b7e3d787228d631ebc36f46af8f5a1bd22bac7970ae9019635880648d531abc03246a78d52019234ec6a700c9004e34e80128d371a6c00946998d32004a34bc69700251c86390872f0f964722977c34102d60be4306864705f615cc303856f23921da63e187b50ed213ba908c64724210bde32582f685ff192c17f42f98c960be217ec64b05f9195632286548cb7191432d44ed8c9213b2274c64909d113ae32484ea89df192427745238a22148a292c5110a494b5602892d4886f014421b52998c9e4a62920c04b24814a5e28b9296a587119c96152b78b4e4ada347c64f0d1d1a263278688a453193c91451ab809a46aa976c0f7230946be02891aea38b173c8e252eb8b6e473289ec0512279466e028919aa343089c8d0420f809e083a1d7c051075d0ece02883b2875b01441d643ab80a20eaa1d8c05107611a36327868c8d17193c34546918c9e1a4289dc64f227507e601f81f8816f00ec05b41e78a36079a1bcc51906f1036602580d881bb012c06e454b8a2e152a09dc04d0275036e02580da81ab012c06a40d78096035a05ac03b016902e601d80b88a5b145429645318a2a14c22a4c5170a91151e28b8546871f01041c7430d8ca20c32187c651061d14be28a852e8a671454299466b8c9a19aa334c64d0cd1199e3268666a5a7012c96951e3809e478a974c0d5012e4b9e04c8592a5cb0ebc28c92e386ea1872970cde71dbe060c78f52df8c3a046496c52dd8b160944127861d25b7120c2428030a5b3162c2c4809f239d49fe93f82d8a5af16c429d52d381e610ec9694437886e4b561b983aca5a7026406b52d184960d1414a52cf868e47da966c051099910ce1f18461086541e6766826b20f14b2e80e851f1f854b2623e849ea58f056c0ed52c5891a1872961c5c125830fbc22c52bf9dee39942168ef4a57b39fc6e781831cc94aee74c8f2d032a3dd295cc01d003e05e295bc5c108ce17d2922c5c108da17d232ec6450cb91ece92287b28f7f19143df52b58c46165c32bc6450cad1c0e3cd8702a56733cc65892b18306344a957c03d007e0b02956cf6d1dda060c7035147a28e0d9232cc6450cb14aae038806f03b54aa67808e1d03063e028d9c3492531435e23b84ea8f7f195c8d987be9de73bcc86b52a79106476443e47498f361d22866c339066a21ca779c51f2199383e70581831ee11c6601e803b00823bcc70781831ee9197632e8718a54b1ef43518362a3df19148f78656a5470cb41604271853e09c2950c5870be94a7e383871ca53b170c125834505314a6e037807305554a662df868aa52f16f42a45295a2f21c9a138c23f04e11d9e3b387c10eea1422949c85b23b2217a3c0c79b0f014a461a882aaa51f)) (q (ReplayFast.packedGroup 6 0x1842f981bd04f20b1c161929684f308d434083ef0d2a19342c98279281201ec155406187de119c2e08239097a115c1e8940b08ce0fbc2e084bd08ae014416285e90d0206f4a0085a727f20fec21583a90a86465c0c981bb03621a543268593280e109c33580910566127403091ff03ba078c7e68e7304021be435f8e791d353a9e084812a9cf3399c7a080c704d63e3a739c2150426412a733c0e31fbd0186048849d23fe07740f18e6700be018402c84630ea21d3437c86bb04023dac7a094051d51399e73980eb1cce3c0c73c821504363a9c7c18f418116030a73cc0eb1cf20f1423187510dae1be409582011e4539e60758f031cf204ac36d86fd04023f3a73cce791e8209ac0634f038d7e1b1436b86f90e7a04ac2318063078a08047a04e6781d6002473380c30d7e1b1437c873d08c6018c1e282011e0604147a04e678006001c0758ea724d60f1473381051cf13a9e10a821b1d4d50167478fb904013b860728e909ce7461406f94050ea21d3477086bb0012030c73981091d01501623183c51fc13b8636586d7023e04ac77053f78dae04aa8cbc6810a0533d610a820299bf18e42a544bd8d0206f423385a707de1704a0a41bd87de119c2e085170a2a186c30981bd0472158c1e8845708a6070ca0c41bd88ce17042d385f3280212f466f81bd07de4fe402580cf0c3606dc8e78ce9824a046266fc5c108ce169ca0085f3097a145c30983ef08ae11649fb8681280e465a25ec3ef282e501422c8681097a506c34a44bd88560b0ca0b940519d2146c28a823503f203dc1f7940508b21a0402882c327f20fec215941f0f32020c09e84bd1a7a35746b08cdf006e087c1e28043283912f611a851707de501422c8681283e03dc02891a50c26185c97284bd08364fe4041813d0a3614540fc83fb0856011c67a8ced1b3a36c46a880e500720f04109926a99eb011c1f793f9046a014407b84590d02507c04183c9043233d2a0fc3a10a0533d611a851700a20b0c309861707f610ac03f813d02aa056497284bd083633d401a8d2b283b49ac0728cdc99d308d428a851b07f636b46af8db704320f1c67480e508c61d4437c81f91a96077c100541b89e6109aa02c6130a2e0fbc22680f10502501406a91e7011a1092a0bc23507de4ff422b540188ce0fbc2e0940108ae114c0e194170c36184ca0cc681058a1344281541788ce0fbc2e0940108ae114c34085a7282b50543268694a82b070c340804b27f2164c1448359058e0c04183938b0a054a3e0788281251e46c2a09c64f0d29502ea058562a8230b1c30e5403846a4ff2a00c0510a6a169c23385c1280617cc11c83d10ac6502ca00864f0cf64b9490dc2c5243514e6313861f0c821ea43d187890d3e14e42b28656a803119c2e085a7280617cc29a83d10472158c28a82c70d2a19349ce9400a81f4b6c267540d8c5647b43c3879aa8171454a04c6810d2a193416384c32801500e23385a707de1704a0180f101ee11642138681280f13cc34a54038a6a169c23385c128060fbc340867b08b20a04a0291e7084a02341aa80d4a3cf0f2c8f35405846a01441f793f90742020c0a7921aa8071a5411a805108ce169c1f793f905de020c279919699eb33d466b8cf719f6011c072803924d512f61f793fd08b212f424e54018c9a4ffe02892e4a7fb0a0407882aaa7f700a48c253f9808200ec21253f78a32186c1d784f908b206f426753f5a212430c1af90a2a7e70c9c9f8c59f0cb54fbe3289168a7db470432c5265a4ca0a529f5c0f501714fa607780daa7cf171c105854aa7cb04749f1c6c90da94f860478178a7bf02540bc53dd81da02e29edc5b923913a5e0ca8e96a7b31a8428553d7843e1ab29eac61f0cb14ece1a493b327694f4e1a293d184960c429e7c3e508094f3690c86e2a797189433953c982c20c3a9e3c62d0ce54f1610682dea6f705ac9bd53c38b3a196a9e0c11302754efe30293bd8ada13a29ddc337241d4ee63e487bb0cea19cc2b285fb0ca94dee18c833326f54ede0ea817b1f014ed631a83490d154ece2c38310a7630cac33453af8c4a4e3a9d4c77123ba494c3e493a8a75b058411e830ea757171c31b83a90a8d4ea61a086750ce615bc30382fea74f0d0c9d153a58b2e19529d1c5b90ce94e862308f788f4b18d42e687a4a73f05ac17e539d88fa18729cdc5cd069a1a429ccc3e90b7610d29cbc32520114e561f2924aa72745cc2765391a3e2164a9c7c655271b4704339538ba5ba0c3a9a2c5c726894e260468030a70f167c32a417d82d205f2987c59d261d4e168a991d0a7071de433951e98b7647a29c0c251061909ce05f85bb04e54dfe35586be886702fc2dd8432a6fb187c981537ba3020be29bcc07900fa074a9bbc07b071d4dd603d81d8a6e715cc2775371a36a13b29b7c38309354db6181817aa6d747048dc53698ace19529b3c32b0cd54d9618a936384860bea9b0c5cf0b254d7e1708642a6bb19cc9add1630a151ed61a087b4a6b319649abc7b30a1549ae9358462a6ab0cec3395353a3ba1f2433953518c4a187c9a0534f8b2e188c32a534d89b64d2e8ba928a81bb025c06e5349849e09448ff5347812246120c6c6e903194d161d48452a687167c1918656a683454c27485670ada19548e0866ea67f136c285533da28a13a42b6866ea1770e442a34f51a176) (ReplayFast.packedGroup 6 0x26c44c489b924531a4c91453ad8a2a1eb29d2c5170f5926264c485a50656191c32894b50fbe26cc4d389ad0a2616c492183e50b421f1c3e1876523aa08f49e484eca31706ec28249b1a31626e432394a113561944a5a89b30a2616c492187c70f8647544d889b70b4a0cac3ef8989134e26b42d083e509da4eb43b249b1a31626e432894a1135652d44d992430f861a7c23e932d0c7607ac28a93a5136152d628b86372739529624f841b0939462ea5089ab014b11f43198651273a462c28a89b3136202944c454a38b4a4ec2a50d4a112de52944dc84fd135e26b44d48477294649eaa52d32d294a52d44db54a5a94a0caca5b89b72973169433454b7a65a52d64d694b38c5a11dc9a054b1a3ba1f24975530fa61e4a2aa57d3390cdd529631694a5294225bc33787c323aa26b43cb8161061619b41958694a95b169c19587dea95711dc274921929531dd499f54a788ee526aa52c9ad135e11dc2b684e9294748643ba85f9a67e26d22fbc5f90aee17da86bc51321ad52860c984a5135a140428189af0b9611dc996949f136e26d499f877723aa1a7c9b484e8a93f1a4c9da549d8b7e4ed2a4dc655293346d493d54978b9613f48fe54958c52136ca49c65529234c6431f54678c6a07aa8c9d3190c8545c62d687df89e619aa3edc08f06191eb623e93ee8f4f145c8c946ff86f614820f5c6510c3902964d2932d136a07ac4dc80a5136e4d0c3d89145248507ae99689a5136a189c2a781eb0f0a0b8431f859b0c6a1bfc4db93430f721e043c4852303d21e9c3d5c32d05751e9e2df86350c4e0d2434882d903f626bc29d84db0b6626ac27b89a88dff193c4da89af09b626aca33847d03aa18743498d3883d74cb44d2854f0b361ea43d1878123aa1c6c34f8523268607a44db80a503d626e417086350b7e1a4c15d878d0f4e0c4c1aa89a312de45fc4d641eba65a1e8c34f9343136e16943d586a3014a26e431a85bf0f1a1a4c197866906260d92052c59b014a0cd44d1854f0c4e4cb41959463248502962d889af0a9e189c2cd932d0fbe1f6c8e4940d0f8e1f143c087410f121cd429185210f5a1e1431f81ed03d60edc1b681fd05ca136c37b86ff0d5e1bd4399869d06fa0e6c052917089a713e4269548f8c760b6aa46c1110581522e197915ea913156c2de85eea90f18d434452298b7e48a2a42c3d7071d51c619a824324354cb69969471136d520e93d9481a3ba51fe3dd865aa8fb46d4275547b89ea40fa996c5a5265a26d2a2bc96f03aa05ec0b58f80a65b4cb44dc945728f31a4c33354738c9e18d430e5457a65a26e430085ff09e6269c4d6945706260cac4d18989048616fc940877124a60bdc19786350f19515e31089b1265a26e4349917ca65b17fca399471136e26d431089b10b52515c4d6852d2502156c8ee932d136551de34f89890f1e2692a39d473134d51d61218988a8e751c44db85ad136a1884a2b9161136151c630f89b4a8df153498054578bf617fc3ee87e10c3e18844db89b10c9a14542d481f51312515c4d1832b0cd613cc4d689a707ca13a48ee87c90ce6490c19789b322be09448ff946d8c721872a2bc24328ae26b430f89b70c4226c42d486010bf617fc33987c323aa1c6c17b83130cd613a4a35c4f307ca269aa34c63505b1519e1708355238551961c18378a8c71f1c3e287810e6a148c320931f83d24c7aa30c38d0b5614cc15b84a0a8bf0adc251545d88fa139aa2dc15b25e551668a291c8a8af0cd44d25455a2c619baa29c35f2221514613781fca89f045430e4f83811a3e0a362c7330d8951362e48290a88b511434e4429820a047a211c5770b0a109220fc4290afa108a207c41f081e164aa25c24f061d51261db836d023a50941be5235847248d2a23c53703fd511636986af025607f40c9944384ce0352a20c03301d21a7225cc54109720ebaa1fc57f0b22109a91ac0210032057491a543d87ba158c299943b8b46158a36ec7330db9116e1b6837c88ab115422d4f61809201147b054398b8a1a42a1bc07d09cd50d6243861ca86701dc27354318256003c0fe542f87a20ec2960c5cb258150b630a849ca857056ca11942980f6076aa13c4110939509639286d0a847056c273542180fe076aa0fc0f5258d50761de86aa883318e42e4820d0a91102e20584190b25506e10e8037008a05043565419828e0414253812ea82f18f41745415887e0362a05c10502390b36166861c820f041c0c1811ca813023c05a5407813605e2a02c087018602ac35a86bca7c704749f1812ca807021c0625401a7ee1afa9fcc08d01da035a338d14522f219c2971c7290e4e1c6c8a28670a58b184c16e528f8c96180c3b2871d0f8e19c2301c6030c16486e8e48fcda2ba0bda739c23103f112f607d9182837b1afc36b812c80231ab403286d90e6604bc008839a80c309e42e0846707de01842d381bd08a612f42f983d11ce60b1c7e692e3075d3f36030921a9ce7170423383ef00c211642d381bd0b26114c25e85f30a823f3473951978c52136c254504ba3fe127a7e6c0971f0703b48c24f6b8c42189432087a90f421e048a285211e0715948e44ea98efe148273cc60705ed39ce21292c5084d12f62e0846707de0184a01845884f31934a094061837a169c23385c100c217cc13c81c3251d09e623385c107de115c23385c10b4e))) (q (q (ReplayFast.packedGroup 6 0x3e405c55c1879a10f41d8555787ae555a248c4910c3955e62538109025d004602484a7000b004400280032af14be60df92f8ab7f01140a186aaab7b14ac0fc55bb810201ec2e182aaab7313e426655b7849a0a34973530781e611040dc9306ab6b17042f995b38afa1162ad8c5cf08ad56be11295ad82921aaaad5c0f72b1156a6078931aab4f03e420b9408ab4b03f4963517b846e45eaad1c09d0136164aad0c09d07f1567e01781f8ab3b11040798472ab3717041f795998b4e164a93ac14d24e9565e319929884f709ec07891b0ab2b0f341d6559382a60742a00d52902125002a19c6bb0da6030c004812a852f01eca19428f852e161c1475591952613ec624558fa2be56362bf866aab1703d4ac4c08f2309561e30f94aeab0b16f42a355838732153c8cf53e5820a4f92a05c13f281546ae8d584bf0c395606262813aaaff0ba4a79812aaafb045c30e557b810e55ea8b0c5ab22c155b6137956c9cd701f4735557b81c202aaabcc6d9025d55de0ef81fcaaeb0f640415573879e020aa96c08b2a5955c60cc952caadf06ac0e953f9889a06bc9fc4761823a1d8427154db81f2536aab6c537040555ae1e7815b25d155a636c812aaacf1ab4ab2c6cd023d412e012801f002e00ac8255563825e1b741cf55618d92047aaafc6d50d92557609f8428aab75004a7e555982b6110aaabc5290ac555561e883aeaaa70f742735551883602d2aa7c0f52309553631984f72a35552e11c8082aa93056caa3c0ef03b153ce38b86daa7cb04fc9f294f2a783067c9e05545810e038406142d385a61872aa1c3cf07552136119918e909721344258082aa830f64273541d80925072a9fc017003e020aa9ec015003a020aa90c1b52a4154ee03b807b28b90dc61b8838eaa7301241b69326aa6f08e42b145498b8e1522a9ac11702fd54ce04880930b25548625b9520aa6314a41c7552f84de0302a96c42d018554ae0ca826b018154a60ca8f40a9db00d4a765527806a051c1e294ecaa4b0db429b839caa4706dc98d40ad810e0ff4056552182a24f02a8fc47d09a9110e01d80f5010510ee21d84430b2554761db836d07360df437a8736aa37172c34852f78c3e195a223c4f725ed0a0e223844f0b2509ee13d82830b2554660da93c0aa2f129c0965515805e0e9c107551387a2150c96a551182a212dc09d41ef83be1bf438b86f303de07f414f82e6aa1f1bf410053d7806e050c02283c927ad12fe25f8115027554363318694aa1711341d5550982b64dd4a1141f18426077c0f85507889a4c1a002c72f0d5a00141cd5505812e09ec06c55038796113499b517b81fe45eaa80c02701b153fe01c83c10d5953f604580c09a1f129c68754fb812a473aa7cc9c51442289c50389d913f20cd41cc940ca9ef186c1bd849e815f0ff407480aea9eb04fca79c105025553c630982df0f3a04d496c54ef8c2606b40d382dea9af535c6ce83bf1b6153b635686cd023953ae076808d01a90bae356863d0e2a0baa044c089015153a603f9428a9cf13cc1c754e58c260b62a71c1b502f5538607d94df82a6076aa6ec0f503b5536e20b80b4a9b300e401b8d44a9af0f1c1e18d948de3077c37841218d4e1b2409054d5803a019c05a4d61a9aa35cc10a8d60a9ab088c10c8d54a9830f3ca6054d3829a1d7e0d481d089c304b43af84e0a9a3038435654cf8d760302a66c6630be1532e30d849aa993147c6934d058092011468254c78c26186c28b851909a2133c21e83ac9b7337246bbcdb90c7a35daa62c3dd0ac5530e23b84ea8e471c8c35454c18a2e146425983ae8fbb1f743f08082a97f1044a5ec3d3071d52ee0b18d12a4ef184c93b4e7d807a39f2a0bc6130a2e146c16d82dd06a2083a1c0c0650e4a0e02972c7c30e360be294ac413093548c619a8d249dbb03e423946af8d5e1a7276ccda71b6a129c6854ecf82ca2f2a766d2f513d53b0630d849c9cfb043c04791ce9cd701e40ed4cf187d213b24b2c16918fd1a2634986889127172c27e913a89934a541b3405787a21322003c045000e39f202ac5770afe0a52003c0491d9e33c467784c1008e3abc0248ecf19e233bc02a8007029e0544a5d8ec11daa150c31e8edc800f015400380471d5e0124767804d19e20b5416492e51d82150c76e863d09ce3b5202ac007008e3abc0248ecf009a33c416782d51d9a4b94106925b1126259419c88d6800f3b640248ecf07a23b741e78ed5008e3abc003805500ae39ac08f86cf0e2e0b24a0b8ec09db3011c7578cf119de0b5430e848f1db11326116923089831304264861ca97701fc1d7837505aa1872834c26f20d1465e23b9196a95718e416d54a1849e457a844c533046614aa82cce4720b20964844546b81ee03fc21254558b4e514e23893c981ea109a4d8d4550a1517e62f285d90b2502964d280a513564f244dc862d136225bc19d86730f921a842fc89ae936326d49e489af014a26ac4d884db068e5284a2986950b4a0cac33589ad28d652aaa29d13328a642a482194b781f64b1aa50d32d279226e405289ab0c5a26bc26d86430f461e8434f91450cde1594a5083130cae0cac4db54a1814a26ac9e489b90c5a1e848a2866f0ada1e8c8ea9203135a0584a3bc47709dd4f264d889b38b7e47e24c4c69f0ca9029605289b9131226dc32894770f86490ca5a89b29313) (ReplayFast.packedGroup 6 0x501ab89c23523495c4607991b0ae1f013402581c4ae1b07a41325605ac0a1d6ab85c3db08e54ec6195915f0afe4ec2997d32f0f2d5c263cb917323995c1ead1817eaceb18e4b3a5705a2e613aab81d21f2e03164414a56ffa3420b5ab7ec0bb05311e462dd83e30f2159ae1f4966aadf718d4b7cc68b0d1a172c28056f78c6a4a62b7ac0d303995bce31c9584a47f48fc3e256f18b4614aab77c59f2b0d593e289964eaddb555c1bc524fa49e1962b75c51523420aeab74d0ed21ea18f485c56e7ab8658842fa56e58c66187272dce570cc6396aa3cc5a528f15b7e2d096deadc716fc34856e1a28a1c02b6fc5b707c64a3ab6ec5bf227557d60a595f4adb70ce49ed56d78b62575ab67d6cf2dad5b662d2866aadaf2ca41928996adab156c9d541cf86a2073ab69c0d3051d5b4607a926cad9f0c8c1908a24ad9b170423385f2ad974d4c3cb56c981a64b0a94bc639252d59f6233967d2d555b1e113820ead8b14540f54571864a19622b5c5710ad55b0e19c8b46ad8307340e4809501b14fb62dc8339064a4fb48e452258b864892266c59f0646577a241c4cf099a120c1d656bf866a0cc45c356bd84520aaab5dc51307d2593ab5cc64f0b9a4892b5bd20d06c95ad61aa95c8ad6718d41aa9298ad630c142c955ff88ce57fab57c55b0be547f631984fb23f95ab619982faad57169c2339638a44316fc27e846724412a4eac88a9309ee2a6aac8c19309fa5642b54c4672d4f0fbc21256a586aa44eab51c35509f644eab50c1c50d02071ab4fc3572d3b13f4a8d568d86565a32b21d5a32c855a6e0c48df2ad3306ac0ea4705ac661c143b85697862e0c544cb569582b607622a3c5c50a8d5a4e22f8454ad1718cc2e6968aad2316a4299568b89f65a2ab47c041007e14cab46c34d22b15a2e1ab8690ad13019c0184ffb9c163ffc1fe8ffaac83167c9a1829f047e59043dc56878a2616ccb42c3e90ec95a0e2ad8418a2cf168c2f991670a5931062a78c40ad03184c1a3920702ea1e740b991ceacff18ec96e567d9f06115a96dc05125b6130408c567b84b23f0ab3cc23f053e58cab3bd533016d415e12c9056aceb171c2a3460b8ae2182c17b567382d6058c50e474f8dea1d3ab38c5ab084959b6b36900eacdf060c70b566d8606400a186c24b06960c32b35c5bb0ec959a60f482608a97013c028854a8df707f437d86d8accf020410746b18d6205c2b32c16127a5598e0f0820eacc3135c321565f86be403ab04c3492c11183e289860eacbb05a4b2c565b86a24f12b2cc331048e0beab2bd40504c559562cd8520aca7474c210513f862e44fab28c5130b661d92b27c5b30f21593619795f6ac9713bcb24c57305f5591e047817eac8b068c0e85643aafa05fab20c70304c52aa60b48aa88c1f18bc307474b87321d2c86b563f8b9a0d4c89d563d82c605ac50d563b862e0c544cf563987de109ab1bd57d030158d63728728ac67029c2d08262ac6301f403b82aaac5f08d4155562d8312400ab15c3e909dd58a61908a4cac4f0d24188858723f110767828f91030638c2206c40d083a164ab12c34d27a1588e1f284ee816b54cc05a562181ee02e2ac6d58d061d587e1a29158ac3b0d2c8ac561b9eda061c703561987c2164ab0bd53325d95856115820eac2717348fc51bba37613bab08c0f92b11447e1cc911ea89b0834a2653c58c724f12920c04d00960732148c29124820a62b07c02901ad578eaf18310ac1b0824147560b81ae0a3ab04d15f0b0e44eab03c56709dd58163c4853ca3730cec8dc521f8b9e487ab01d60102ea05cc8e792cf0c76082496d81eaac03092c1a58310abff0fbc2d392c31f06109a995d1cd08ee4cac3e155fda3ba13b2afdc08f016d57e60a7813aabef083431c841905b215341708640abeb043409d55f3849208240f34f038c4a187c39487270d3e45147818656abe30f949b8934eabdf05948e855edabc6512aaf5d3b50b0e5752ae9c7b10ade574aaf4c16b0cea19cc2b7856d0c0a13c2af3c1d7083257961e883aaabc7009c01581788fb702dc04887daabc31c143de55dfa6724722ae7c3172b9d00160228004a71719449c555d78c8e575a008c3bb002107be10e81ee8ec3051c3b05539876e54e2abfc1412afd4b7632892dca36f0f948db55af879256baa00c195280155b610c956caae30394ab855878c4a561aa95c08b2a5550f60d881d48c0708e4a1e456b8ad6180aabcc1432af149d60269274aa5b0394a96552587865492a8bc1432a2d02b607280acabbb06940e9540581c25012aedc15325e5116e1dd845a8853050c21454478432511a3c2c6270f09555e1199556a5f3110497c558f8656563a825c125209554c61eb9530aa0f06e4a8350d78b66435a25cc3dd097152262d19488a7cf18e49f3540381c2500aa67c22f03f1399e0728e669dc303ac770479f827e1e7a3cdc62b0f3509f6114827c8f1b16fc3c6470981c60a8ca678708934702944d1550581e25412003c043000d224e1aa8892a87318c4a1c533787964cda21bc3cd086d46be1e591aea34300fc8d055d98b9e034c14c55d78a2645348f655d58692457aae9d17905ed0e262af8388aba305a4276549f8b7e527aae7c33502d21c8417d55cd88ee13c2ae5c32f2b9318d434555c7a2e6472290dc5650ad2486aae2c4170be919de11a8676ab87)) (q (ReplayFast.packedGroup 6 0x5534637579bae8e224c62c5717811e00c29a9d35309d9574eb0f8b82a49b13b41f284f318711c863068605067e1c84926521b8c1a18142ff8319066a486cb8b95d30cad5e66226828eae5b5cb44e7832517d55e5e01f803d057d5e568428663213d5e4e1c89196af2307ec1c88cdeab0716ccac1573387de5ccabc7c4fb2f1b0d3cb71578b8a9e435a9cfc16b273e5e2630684eaaf0f1834277520da686483491d578581425aaa92fc62924bd5e0e1e883aca3d314448f4578183c6094aae2c5870b4e024497695c4aeff1a542fa577d8b221082bb8d7710a195dee34a922eaef303c413f96bca6334c6497b577781b63a82769d03527d23b4abbac54d2ee70e442a357718f664d3a3cdc54f0f355dbe18c83352bbd5db62e08452aed716dc3c957698a1a03ac0748262a67b486499e4be3a2e62f8a9c6c62506320cd49c651e98b3647a21d2c3a508a54e369c692b4ae4f0f8cb9350bb8b7a42eabb3c0f723f55d960b491d0aec70ce49d157618c5a2832bafc33d05f55d7619f8674a7cf0c7c511534587525c6c9a293e7026e47c29dcd1dd277139e633a86730ade39e2badc2472cd55d662f192d09de73bcc82a5605ac0a12bababc335182d5a4e19189de8e9718bc3a5564da36a15c2b1bc1392e35571eb268672a6b30c649ac53578bbe164a9a5c5a724494a263d882432c9d13269b28315053e13225f2c6ad0e2a0b9a5f1c5b70cdd2f86ae38796979b0fa49a547238e4615625dcc33b26b92eae1e783ae97374df4534c4db26ad0e861d08bcc9393170494443a197362ee45f28be113922eac1f283a114d20cec9e596930f852f5e8e593b90ce64774302928097871ddc3ba91d5228a4a04302867297732f845dc89c917560f941d08a692c6e47743dd937d0d262f8a5dccbd713922eac5f097571772111c9a68bc2aeaf0e845348bd713922eac1f284610a1a1ddcb49d1d52c6f5d5c27655b9ab4658da4e4c3a114d227240b2817b173607547be84f317c60c941968f70a6630cec8a393ca8ef31de48e893830cea47742fd85652661552e0b28f7ea81f0f6caa543a187422f5a9a5c5b7265546de2d080a7236d1d5e28483912d250e861d08bc317c2136c3ab934b17994d6e26d935a8eaf56e48a28bab281e0e845e184f328f22f945f0862d0cde1d5c5e657038d265acaadcc3a1178626c426d8be0a81f2f8ca078be507422f0c5e6847726a22f82a07d40f2b6b0d54b6e540f97c20e845e18bd709b613f45dc8bcd169745d4ba349b18eea142a201c6250cdd0e865eb89b117c6100c1d08be4880713ec91443a188062f84312866f0f921a8428589b117c60e842018be108fa2d2c5d584f30856135c24d91af0c7604e42684b4b8c4a19bc56fc7c90d4245ba4d8cbe1114e2f9420186250cde1f0c34f861f0caa167c56f48a78b7e5a8a269c50d06ce117c14d85f487432ee44498be517ae04e431d84f9080611f426784d717c218944d841cf827218ec27c85cf01a60d440e781cd114e2d2c10482052b6a503c269809b07420a543cc82daab6b056c04183cf07b211525a5c35123ed229e06985cf01fa03ecb8148a5862645c2201c5af08062d2c2dc96a317c9100ebac84030e7f009c015817e88071cfcb458be50b6e2ee406984f90b5e2294453863b06a204e40e695b90742100c22c859107ee0a5493e940e88075a2c5f285b71772034c27c97592586100c5d5473faeb25a2c5f285b71772034c27c92c3175616bcada840388be05842b6856515be2f344e480a709da1cfc2015759ad162f942db8bb92e3b034c27c81ceab6b0a9c06984592b6a1644116971cab7313e4adc845507b2056c2368082aeaf05944e447578b6216dc5dc85b9169619b43ab934d17551d5e25285af0ada0fbc23397550722465cb478756aeab114c22b80d30a055d4e2f985f70b4a1a52ba8c33b139d1bc610986f0a8631b5c37c9430ae9f0f54020804b01e219daba6c5a72e971a542f856b7ad6e4ad2ba4c3ef08ce1082370c0b72bf60944187469b8bae54ca0b8c69b0dc205c23d3c24b0f4d48be23385c1245d4d861259360ae8f11dc93d5745ad761ec2b29c16919e1517e8b0838d28bd51862d284f322e24bd49809161071a51842f381f50902594aba1c317062a2682ba0c4a308fe0e3ab9fc10529d95cf61f28764abd30d04af456bb8c925aea912c65124495cee326861cacf30c84b3c55e3849e578ab1dc3192c7555c60459570aa57038ca95452b8b4614aab54c5a72d515a062c59680ae731a4ca5c5445808e5112a31c62128c5100e1f28402ae6f156c980573587b211caa3ac24728e9151e3188546ae67119c229568fa3aa1e522d4c5a92d1d14be2ad852eae63168c2c953e3820a4f8ab97c24705ed5cb618b831914715c6e31b971a8eff1dfc32a572b86de0e3ab94c6cb28155abe2e084568a5716f4b5744118b7a156c29584110be51bfe2f984210a9a1bfa99dd301071a153499d849aa72317049c844e182861382b91c49b093a0e1cb9157278a221664b9347318e620df2b93c64b0b72091c3b2572587aa1282b91c12701055c762e7971cabd34bbc8ae95e8ae43494c3e5871f23ba11dc8e4971f8ada13bab8ec0d305255c6e1d484d4831b063438f5719830e38729ccc0bf27315c5e90d95deae2b05a455053df83724f7a8fec58b0b0e19448fe86332afa) (q (ReplayFast.packedGroup 6 0xc8c3de86a306c60cc419b8bdf2d022ad24b3cc210a9e308a4aec95d0a9e259a653d2a5256932963de86a306d1327e28a8c9f0a2e32942a78ca6af6b184c28b851b05b609f496254c9a99234623bfcd5104b2334a290c77f0a4135be3318d6e9aeb354c6ba825919a95ece11691e2af07184c30d86170352068c96f42058a2e1464bc141b38c260b641818095036608141ac57b18c260a0413f82d8af5f348468f83611a395eb628a851b299d5eae30982d905ba05340d485810b160d64aa38292af530b3c14a4d999a9a147c6cc57a78c365e961ea849caf43351c6d4851f1b2553ee08994fa8ee7189c310854f0ee614ea932c5810b1649948f142058b02162c1028292af3f0f6c644579d946e28b42a78a32af3715fc2c385f0a5a3170c968575f81f658ba3b7c3d90edd4fb630f93ecaeb33f0c7f182591c2d5d5e7e38e1d04b23fa2b90c59f25ed4b3e96796810f59574e017820b075956ce2bb95b2a59f01c43289721259e18ec9ce951fa35a34e2967c139068e4b3c9e2801b00ea47141d695d30c76170c96881b92a3d5c86b9092cf2d161a52b90d2cf2e3f0cacb0f52cf868e4b3c8e1822b23c61eb2ae9c06f068e470c09c960124da01bc00a95d301b20712b88c3190cb544b623b93509daf44a476b842d22453b6e8969125085a3b6ab7ec06900da139c319847d09a95aee8ea869f250217fc981562b87ca1d9c3ca523d8b82014402583ef2479479631391e4ac0f16dc20145c58b8a18c42a555d78b8215f421c85ee909b00fc4265251847e494291dc33924751356026805109a93da62538f68aba713e40e4557380a255ca9f3c3ef08260dbc22b418d8636029c0c6936386364d8a99cc1fb2df946fe32494830c1259aa64bc3e509d9325618e8243067e16e43df4c8f8c5a5c8263fc5b104861684aeb4c6f8b3e0c9c32b41b385b206cc16e4c1783f61e2431b4bd9a5fe13b25c1c4772c552c9e1e683ae955f1a4c3d24a238c6a1a22498c6010cad18de31791be8aeb31fc2ba8c6f1262323c31b85171706325423e973a926324c45ec8a23182e2abc64b85b10c562c9c12195ce819f0fdc067845c8aeb2abc64b857523ba24c45ec8c1714464a7e19a862d08ee0c5c0b484ef2e425922139c24704e64a7c8a5524d89ee58fa557cb83192a4ce45579479170632542ba91dd12622f640b5924c85eb11dc325860f05ea5aea8efc5110b2e477c95a4b83a7ce2abc5c19339a672229c63753e792622f6460b83190aea47740b5917f24a61ef432c865b0bfe581a32ec65d05f94ce62ba91dd2f353f36123975e9913145c28a856297072e0c2cf8b26970724c45ec93e7192e24c45ec9757192e3f342d88c8f0b722e0cb418c890c464ce27e6cc9712622f643df8243164d1efe3df95d30c023f32ae9d1c90bf61efa8d5d25b041d15d62ba8c1698b30c742cf82430e3e1eec0b486570c020bf24b2c5990c46195a2bacb270aea2c9c38f893117b20c543e4896517060cc4b9796590c0e5b6c64b96b3155e058c51149658e3e24c45ec87a5192e0cd49b28965144515d638f893117b20c543e487bb0486192cb888b832ba6325c3498c952686167c95a85fd0c02322417b96832356323c62c8c7f0b660fa42ba55d392622f6419a95d2ae2324c45ec83150f921c7c3dd83312e5e180430393432db632543498c96ad7347743e4877124a6580e19a8e78a8b3145412691ff28e546ae4988bd90666224c5574c39846607e2549c5bd0a2e168cb88852a9267093c188493192622a4c9e94931a8b224c41958c9492632e0c4988c97164e305c8d5923a926330e4549893312620d3c188858b0c6a4d240f5545998722a4c185523b8b7248ec90687270bf6516261cd603182e2abc51181d5152646ac593865118fe05947b98d1306020d247bf85052b3630e4b46c3e52799580e60b8aaf14462c9c19081d515265e847b84a93952631faad4c3f126952a4e60b9603192e2c9c3288a2306422a4c1838303069e0d3455781d51706348414f8fd92b5656a47058e95014e02fc61c959b18b12a4eb018c970c6a2a4c64a96030f1a325a549ca23182e580c64b8161164e18d4b71878f0f624864275979d09da11dc1f48a92a6734ce4ae9560382c246acae987c323aa580c6788c58ac0746acae987c323aa058432891d109da32541f2924d187245c418183051b1a566aae9d2110cea19cc9218c590b7218b46478b83242631ba9e6c4ed279a450298bc20d2bb148868a2921908ee5c7c8e651aba62e2e0c60b91ab192e0cec5578c7f2ba62c9c49989312c060cac6378c950c5a11dc99e87b10f1d46ae98b8b8327a60584593968d2356488463f51ab8c6a4c5c5c1963f0b9a1e949e9832f0ca224cc49891ab04125e7cabe96b927be5d62bcfc32f262e2e0cb468a23155e3254ae983130a2a322495a87b124325e7ab5cc63527a607ac1bb96b8af47096465851aba7a6194416c82df253a0bbc0898095239e46aa910cc952d1631bc23b8c170f1e1ec490c97472c4631649108c38a37f16cc8df55d3aba64c5e60b8b27066e2abc511832112625a0419c8c9728e611d463f889318b20fa4324823f2f460cac64a859f09d21db48ee93172cd55e8e4988c17066e2abcb408339192e51cc19789332692457a98bc5fd262d5e860b28c7eaf3f31fcbcec16509da13ac1f4847718b2) (ReplayFast.packedGroup 6 0x146c13881f916663464658825d131334844b3c6631a5d1dfe03d85170a2a01e42b18b0100f6145c28a80790ac616042bc85f301fa34da0d9c5150a2e3074611896713121dfc6bb8b8904e216042bc89890bea145428d8c230a2e30744b3877f1872188457a859b184206cc2b1807f07ae076c612866305760b843c287a90a471e042918c9f9a3a095c6904c258b1215e421080b9193506ce4f182710a2a146c61c88df0c2601f411c822d03b60aec69981b3065649fc5d094bb15052e2628a851b1846145c60e896713121dfc61c85e72f3e08e413885790cce2bd415f8495193d1dfe28b8c210c4e145460e862104e22bd42cd85810af217cc6b985f10efe135c31f87a90f02148c12b8d850cc636fa3bfc27115ea1dfc28a851b171235440fc807d03b634da5c4caf50efe186c12b82591b0a334c331929501711dfe28a851b00f203e40fc877e9313145c28a8c1d12ce0b3c4c48b0181f634da4c4c2cf0a2e145460e89671a6e076c936814d2f690b3e28a8517046e158c2f4807f2a3d09c61388c250a2a307431185970a2e308416782e118461e142a9c9890f4509c634a855304e237222a9cb010aa60b3c30d85150a2e08e42b192a307ba2e242f4849f12d639f4159858b061e5cb46c34b8984725e7c9684b018aa60b3c1388b010a2a145c95282390ac65e7c159806d1712509c968c5810af25dfa952c2b31b0a0c9440c8b898b1639f4187972c9603154c16785810a2a146458092a3254a0e3c5c482352e994a962c0857907a617cc1c3962097130b3c58092a317120c4c2a9803b05c2184c2c0861b0a2a14641c794a52e9a057414d80f70cee252c653832f0f394a8e28a851704724b42622d4a5071d2c065808b890aa60b3c95280f72b5658bc9e9832c9713160428a85790a360b04a67974a96030b3c11c861b0a2a145c5c485628aa7146c28a82cf05da07e4167855305da09c42c485150af2145c95182b32632158cbcf83d7084a2c0459d8beb188a0c546beccbf1af60ff46be4b018b1215e421295751a8632fc6bd8d7d07fa2c0412c94271ac955d618c832315c94c666698d511b0a097459d831915c94a8e2a992a2a5a30f5c2b14553859e09c42a9961f05664b4493682cf04e2186c28a85171a6e08e4be18562a5a3145428b807b05524b4407795371a6d154e16782710a2a145c2a98b3500f654dc2c085791a6e5d7c07e85f2966b162cb178b3505da0ac48f18c9b2306481c30983030c81326e6588d1d04b2346259ac58b0612460c6588d2104b6347252dc51b0a3201bcb4445539342154c1928b3a8c83067c16f4553859e0b8413885150a2e2ccc59a8b3b0b2e188c59c862726321902167cc9b0aa655d415d97bf059e0cb4bcb96811a3e34741af97a31a4a268452783031a26059459042cf8aa655d4bdf8c9b057600ecbde8d13059e0cb4b4093d31a3a0a7c0528a5b02ca2e02be1c3d717115ef693b8e7d057d0b3e64d85532aea0aec138858b065a3e0c18893d315a25ef468e8cdd059e09ac68d57a3af463462bdfd7bf1936154c15d82712f7a0cb2bdfc9e319360afc2a9957524ee5f0c5418d191a3a5efc6898e7d1962096457a57c391be49dc64d82bf021a473c15d920906595f06116820eaf7f059460857bd8c26145c28d82db258a0d14107822d1a6d4ac69588cf2af7708a48f157b9877253b2abac55304e22aee69b85e91a71154e28b851b15765ed407d814d0aa608a41079575065a4f4cbd5c19f03a155d664d82baa84f17a46c3455395765ed40a686130aa60b6293cc31518492aee93c8613284e0b6c0a681d52556076cb40807b00f22aeaa13c2cf03aa39aca0b52798c260b6416e81a903a935de03d80791911327e6ba85810c3615e4b7384172529327610e82211a7d326e2c085150af2146cbd68c392e952e261ee849e957749dcbd582cf24c92ad62c08579156a5eb42f94ab58a2a146c61c41b38c260b7493b851b0a3206cc089803092bb34fc28f8d668827104c1c749498c3612824a2c3232c811aa628b851909760eba2a9c0fb0ebd0b9634f865884e31534952895d0a2a2aec64e854d04e21a546dc42718a2a2aec64e85170a9a257460e97b5193615542a98c9f0c2605446bb82e512960aa4599832323c649e413842e58b0215e41ec86950bdd09c628b851519362e242da8c1d0536187c4a4894516660aac2cf9343047e037c55a87b905ca1c0c38386a904c209c437981f09aef145430f8613054e08a45998b8905b20cbc9064abb92ba327c30985170b2e509c14d8abb19465eb44b382bb06264bdc3de86a31aee08a416c832f06cd35de28b8abb194615344ae895b284e49dcbda97ad0b0215e434a85ef057e35dc07f814b2ae936ae0a681d09577153c4ae94272f6a1a546d58abb2f72053469c4dab8a9a15e42c085ef0a9e145c28a8519027231e4bd68d530a3e367c1e9838f23ce119c6d5839918c55ee60c992571a71256e4ad854f12c531066208c42af6f096466254278a9a4a962bc85812e952f7e59c854f166925762a685790b025d2c64f869517be145c4b3895d0a9a15e42c085ef284e4a946c3542781fe186c28a85192f5a0acc6a9851f1b3e01041e9838f0cee509a952c5150a2e0c94bce4bdf8536327c28a8c1d193a187c59993430f7a1a8c19182e106d12ad628a894705360aa45c48b332686))))) (q (q (q (ReplayFast.packedGroup 6 0x186c28a851907ae31126a8c51700be46bc6948d2d1a4e33cc28a8519196206246908d2f1aa20e3c1fd8d2b085a0f14679814701ca00d402185150a2e356493582110ac53566695842d078a03940218d371a5616042bc85f324d65eb410f8d189aa30e1c69c8d458cc613d2693c05f0932349c6a28d511a5d23ee6958d2d017616042c4804d00a2340c680845711f634a26a8c4990b1214542bc851902a606946a8838f230e109a6a8c153034a4dd26a2c4991b79349e24c8d27156a34ca693cd2f1a2b054c0d292f29a07184c30d804d00a2134267bc04b271133d6136870899cb055caa04ccd821a473a02fcd271b36017c67b803d02a6491c0ea81db035e06c403d807900ce03d407d926529e133160d781d4964f105cae14ab582a649c24aec04b1aa11aa628b8519164d190658780a718590ed60d3954681ab03ec4ae405f80be046c06a82be8727146c28c803b2e2d035606a8ab4840b08a413f91e281ab349c07e895c80bf349c939805e81530a04a91405f9a4e49b41da8d67040a035402f83930d6a184c07a80ef198a339435480870152060c68a864103a9035608d80d500de019c07a80ef2f06075206ac159040a35641da8d67042a0e4c02380d5006a59140e88d15035206b46818ce5027e4dfca9546a98a2a146c12c8dc8876b49bc69343939b2a03ac07280e91ace33946be8cc4840b03546ca822b23c6081407580e51ace09fc67240d5876a0352102c2050592340c09f822b23c60b0c6c58d9f006a16042c586ad0db236fc1c942058456478c13382c31b160b2468185150a361aa436c86c1199a359c13f8ce50336031c215842d299e364c6a28205043e3672666c22b0a2a146c10d81f91a891aa61618d8b0592340c11591e30b02162c6df94f51ace0a540cb821b0446366c6938d151a8a36740779507007e364c8ca94191b2d017e2c0858b0daa017c11582c9058636fc8f18d031b160e4ea7a9267052a065c6cd8d271a2a03bcaee40d58a2a145ca9b94d680bf35641c98d9b058a362c37b85150a2e035402f81471a4e365cab581ab2a22364c01286a91b3a0f74a9b46a9aada14dc672820301de510a06ac2c51b161bdc01a85150a361aa466680d51b3a33d40ef8dc99ce635126ccc4c5076533d6a28820103fa339429b8267037e036c2268d9281ab1aa41628d8b029e013402386f7047233d46a281df28a207f4672826704d206fc06a8d67002a0234a9e8cc5076a36643534cf58472145428d803f01065e7c1da8d950d4e03aca678d668d531aa4666c213042a3514bd68d668d53037c03d80470a2a145c35386a92a6e36721c9cd59008e1bdc36a80350c26185c28b8d03027e0414a7a812f094a37246b3821524ce45ec03d80df199a4ffc3538ce51b2609ac1c98cf4a4cf04fc082812f094a184c30b851700fe05749ff8d972832364a666c6130c2e145c03d80df01e64ffc66686a6a2f7064c0ec8d269b93064c25e8d269b7f08d416191e3059209fc6c58d0319ca066ca7a4d9f808e01146ac82c91a05366607480e11b2a3394025917a999b36541dc8d928d530ed466683bd0d52364a6c3c141280135f604692ec9af716042c597a92f6535be116979e97d72fac02785810b160d2c9338bea9aa734040ca8cdc9aa300f428d8519012a043c0184aa9ace62aa44c34d499a9234a26a6c5150a3252fa6a4cd1b0a6e34da666c3c30792365a612c25b04ba34fa5f5cb012c012f7e6e48d9f0a3e354a59dd4c91a6d2c060b98175239d26260dd830e8eff06b48c1475f8ebe2cec4d0831f15c91d7e3af8beb064e273a3afc31d24f1148e07b8271aa7a46120d9c77f17be06cc4c48ccd0ebe1dfc4ae82710bce34da138c515145a09c44d0859b146e188428b8a330b0215e428d85f318722c0417092a30f0a30943d486630a4533363af877f12ba34dc0d9877f12ba26246668b019a722c041384ccd83661dfc4ae89891a72179c13885150a3630e428b92a32a6e536430183b507a233346958d191a3a34a469680eb009234bc3318c9f1a422ce41ae84df1a4a1bc41618d1a999b186c595849b09e60c8433180b91afa30f2620c2392f3d2aee11b8c8893131dfc3af895d15751d7e3af89890bda1dfc5efc95d1a71262628b85152f3a06cc1388bdf064215343bf85810af217bc4ae898897bf145428b8bdf16651d7e28b82710a9a15e42c085f10ebe2f7c3bf81b30a2a5e744ae83211311257693681db029a075403e94168ebf15342bc85810be61dfc3af895d1882105c05c4c418efe1d7c4ae854d0af216042f980b908ce36f469784ff0a0a49b460ec1b123851d7e28a82710a9a15e42c085f10efe06cc309851b03f2468403e823105b20b743af8b0192ce5eba4aec5810af2153413885f10a2a2ccc4ae8d3f1966096c6a186631a99257628a8b3312ba32e412b8cbf0cc633324aec25904ba35bc6b2477f8b0214542bc85170a3601ec03c81f90ac61dfc58085f301f211c407e895d19362cca4aec5150a3201ec1c7851b00f207e428b8bdf1882257460e8cb3014e5e7260ec51f2f6d2c0603d85170a2a01e42b1851b04e207e42c085890af203dc07f85ef16022f7c5c4946b188236643318c1d0a3e331412e8d7a983b352465983fd1a892e262c485150af21464a738427071d2c0603d85170a2a01e42b185790b0203fc2f780f701f6) (ReplayFast.packedGroup 6 0x331c01a81ed078e16242c080bb08ae039402185150af2145c1fd84272af6124c4fe89fb0d6e36942a881470d551ae602086130b02162430d86170a2a145c28c8051235e0f2c8f38459071e530426294a50d67491c96f41ed817616042c4861b0a2a145c28c8da3235e0f2c8f38459071e530426283fb1a0e032467d94a52816332436686b92af503262c085890a2e46bc22c91e709f2145428c83cb071e15e424c93c914b501f600280bb00be16042c485150a2e0e440f686b300fa032422b8db113fa352c4fd4cadaf5a0afa655c5810af217ca064c61b0a2a14641e98d4d01fa0e3c1fd80c9280a064c6559695093932ae0a980c90a2a14641e9838f07f650140c992f28193104c07e80430176334c1de80c91972038c1118caf19560534bd54cab882632b465a8cab027e5cfa65ac413195a0f4c1c885810b12125c66594c7094e27d468a845c995f038c1e98413008232bc65a8cad032a54a435f86cb0dae355a65accaf0116088c07183bd01fa010c05d804d24ea053496c8103021a32aca768145197a46441188cb5196609ac0ef80c5288e1bf436140c98826334c1e980bb00823574657808b19aa032402c80c30d7e1b2c36b8d57195a013496c8799021a32f40a28caa8193104c07e80410192099cbdd8cb50a6e09bc66194d3195e335405d86130c36185c28b8cd10362210492b815325bd35762098d9f034a3342064c413017601046578cd50116032435f86cb0dae355c656804d25b2040c086811d1955335607e8199032a330ca698cac80fb0e4403e80e101c6335420985eb197101f628a851907ae0e3c1fd839100fa1adc35f957b19aa353407e84130bd632e46ae80c71abf064c52d4d5d84ce09acbd98cb499ab145428c83d7071e02ec2c085891ab901f628a851907ae0e3c1fd8391017616042c4807d0326501466a8d5d88ae332420d807f0fe2110c11b822d1ada35ac1358d5c99ab104c2f38cd49aaf502c0848cab2a2e362a03ec3910176355c6af807d010e35b46cfcd4d01fa296a03ec0bb0722357c6ab85150a320f5c1c783fb0a2e031435e86b5015635b407e81d900fa158a6c5c497199535b628a851907ae0e3c2c085890b16115c664841b0fe201fc4d48d8b0885357e1eb8aba9aaf0f5c13397b31aae35741358abb1ad5355e13397b3082617ac6ab8033196a09ac65c4d579ada03f413397b3008635546cf8d5704423674b4a8d5e9b3f03f48c14d6d81fa010c13585eb1ada460c6b14d6d842e3674b4a8d6c9b3b0eecad646b38a2a146469583d31a9a104c1c78cb107f600cc04380e101561adc35986bb018a099c6ce97b31a3609ac2f58d1c9b3b1b2c0218d37077a364c696849719e6502c6808d9d1a3e051411286aa9b3b0b2468d826f058a34926c9c3bd0df2010c30d84d72b5e127468f82b51a32087cadf8d01058a0b24692956d1a3507b61c88005017616042c4845f08ae07b402f8d2f0a2a14644fd8d930a9a0f5ca7385211401364e28b89fd0a2a27ec69b8d4b8a9e27fa0f6c05f1ab207b2684c41b19fb53a41c741ed80be00142c483910b0202ec22f845703da33f424992470c26186c2658d7d1db227d267ec5150b1215e428c842700fe0e3c03d95dd1b7907b62c483910b0202ec22f845700be1fc4020857925b234240f684271b2507b602f83910b12160405d845f08ae1fc402092d91a12184c30d861725be264408180e50086124c0f68ccb1b6a053428a851b035655bc9bc80fb03f235b412c8d4a83db5a644c8851513f6146c67e9527042207b40fc8d4e9a130e44309861b092e043426889f5093236cc2538d089b370c7432b4d938c36145428c97a5071d362e116829294b701fc0e8400580be001452d8d8b1b2634ba6cbc5970c4647ba6c9c5150a32106c1c7807b0171362e65892b11acf12646974a5b800a017c6b38d8b0932017c05d85890b16027c02086130c36185c6c9811925be296c6cac06903b5364e05d8041009a4b6409a81d49b1701fca1485890a2a15e428c838f084e03f4963861b093a15e42c485150a320e3c55a842680ff010430d85150a3201fc03e806900ee056cb91838e9acf017c6acc0f50a2a14646ac841b28420e3a6acc0f5258e03d49f581db0082186c03e80692e45349e9638ec0989703d420d80b88827145428c83d30825001669380051ace312c02f8d591b79312e02f85890c3614542bc851918965e9c1c7849d2b4a109a625c0bb00be16042c485171a9a11648d78c4b189b36bc2168da69897017c2498517235e186c30984cb1afa3b6428a8c4b189a362c2a78c4e9b17017c249861b0c26145c8d784cb0a2a312c28c8dc507ae539c62885218c46165c2904d7d829a4f026b3c0051a65356628a8519011e106c9bb95509aa30134089839291f7353469740059a4e017c30d80051a9a127469781a528b500169238d2700be145428c8cf31a56039400283d5298254841c7919d1a5234041fd842d027e04140de875108c506f6365811e800b34ac0728d2719e602ec02f85810b12186c28a85170a3234b40a380050856115c1e591e7071e129426284f709f2529468081b302f632c40828189010e34841818d25251a066c0de40059a5634b41e28d2719e6051c47d80e500be184c30d85150a2e46bc694842d1aa20e4c08984d11a02129c6258c4d188a34dc2a88004988b)) (q (ReplayFast.packedGroup 6 0x23602e8b6306662d4202ec34106762cf202cc48b0c39004e92185b90742484c4d1400f8026003c06f80591a0e039402e8cd880b3004c680800f00b2105c9f540598026340406f92c70d9d014e2a880048027014c00980df000a0dec30d92c7093d014e2908013801e037c04680a91a2604241cf8d13001e00ec06f85150a36016466e80e301163474a6785eb1a32014c00980510d520f3427186b880a7146c28a94cf000a0dec2f58b3b1a2601646a985172f7609f49e981c514ce25fc0b48aa280270014694836d1a6e014c02d80391a3635240ef80130d2e1ccc37b9525017a07fa054c00f000a0dec28a85170a3602a469586fb07260164027805119ba038c68e94cf0bd62cec6a4893e8df7001400780a91a56569c087855186f62522054c0df01ca03ac66e8d1d015232d2270c43d09c10e7e30d8ce8811b34ac0728cdd00bb02348c240598076146c28c8cf6801f154437d800f01ce03846708d1d01be1acc0a981d3035e35c2007d7b50aa2038406f800f040a49b466e400faf6a23ec2f586fb0d721aa42a880e100b2017402d80df000a1d8c52d8d2d1a363524694836d094e0e7cab1873b001e543a52dd1830bda53bc6774763af6a154407080df0c2634043b18cd88d73184c30d86b909a123ee2a880e701c203a406f8d2b19ce35acbda82050c261d8e3bf82de8df7154437d80e91a56039ca5b8d6a8df7037c963855101ce3474378c5ed1a711b3e002837b29951ae61e694c68d6753dc002455199a232c42a88cc5195115462a88cb101be038c65c81db02b232b22a8ccb10a43054c06f81da89c719dcbda44e18a2e1464aca441b86da0e6a209c6fb02550ef61de86ac851703b41648d0483df0134666410784263552076c049008e356a03fc6130a2e146c107828b05b5017e6db8d0f1b51001602f80ed000a041c03f81a981de076a083c0ed000a1ae402f86130b02145428c94e929ce1a540ea81ad035e1a42002c05f000a03b408384130352145428c81d51a12001402f80ed03de335c654818319b606946754413835235340f78cd703aa064c209814d27ca3362209c5810af215420d4c1ef0352349a0f7c49929be06a628a851900f61d8a083c0ed00be145428c83d7071e041c24c86b329bd051608484e0820f017c00286b901da041c0a285e92546010430985810b1631140d482952f660b620d4c1d50352068cbc184e31b2905161eb92a30a3214541c7851709261acc2b1822d14b653940d88cea820f017c1eb85150a320e3c07680410b1215e4077814503de041c249815b084e106c0ec410780be1ae4076814503de0f5c2f485150a9a184c30d851b188a2e2461c841326f2069c08344138a2a146c02f86b901da051461c83d70c3607bc6228b8901de012c2f4854d0082184c041814d03aa041e0d784cf08263b6466881071ae209646a741ef80960f5c28a8519071e01042c485790a36126465741458bce1ae2083cb110a422c52076c6b9000a017c66e80ed0bd24a8c47d805f0d72001466e810701da0f5c6448d1f1a3a34ac67981450a3214541eb838f009601042c485790a3608b41198d1b1a321bc46968493084e02340188103023e07bc36746f1808e34740758cf3006a135c1e28c4515761bc2083c5150a3203b41eb838f009601042c485790a3612640838caf884e02340928030820f179c076c8fb1ace34dc69583c719e603b465880e91956041c0a281471a3e5d3c6964107995e34641028d1b03be011c69b821f006e010435386c9197a041c6894cbd840a346c078804b0a36146404a94fb00623404081944481db023407695511a5d32d6102861305bd32be47d97ad1955312e11c91a49577145428d8c3919351ae602f86b900fa0f5c06447638d660e3a35cc05f1a9a3702359c5890af2514a20dc51b0a32012c04680310c36069c0d08118882703bc309861b0a2e479c26781a71b5503262c08579157617d203ec5810af217ba002c05f000a01f4064805f0b1214542bc85190826106c0a9849929d20e3ca6e84268837106c0ea44e38c26186c30b806701ea4b7a20dc517085646bc62681a50362186c30981ab0176010430b841b0f3a4b7a20dc61b0836312c24e44c59b6210b46d4441b892616242bc85150a320f541c7941f084d104e02f8ab51a9a03f469341fd827e4f8a0f6c0870e11032628b842b235e184c30d85150a3234a42168d2b1a660f4c6a68413071e32c41fd803301c255ec35b86cb0ec6032424b8d2d077607b468084d1094e56fc0a18a0b0422138c2aa8c891a6d07b637c8cb101c200cc02180bb1b2634dc2f58d7b1a3a346c135821503fa36740ef8d1f056a3462064c61b19e61274a058d0102a212dc273407d800a017c03e80c91a5207b428a851907960e3c28b91e7235e02ec2c0858908b2131468086b3083634ba359c3fb0b1215e465884272af6126435b972919e507b628a851903da34a2064c05f0a2a146406483d31a9a03f4209838f07f61acc6638d5f28091ace28a851903db0f4c1c7851708ce46ba064c0bb00be010430985810b12186c30b851703da1ae402891af23ce032422c94c1098a311435946b98b12160405d84570a2a017c0f683d70a2e158c05d85810b1608dc1168d691ab60a4c13589a883db16042bc81ed02a615468d685f283db356405d86b919f236a428a851919fa) (ReplayFast.packedGroup 6 0x74e0c085310e3218848ed92fb2396490c0e9885b10d6484c42e41d383021c648e5924323b6074c48284190a9a17920e9c531030257c40b085990e321894310938f065e472c921935125f6177c0e987630e760c74af49213107d1d8e19793d08e7706049218733a4260e820e9c1d31061177e29895f102c211d4038803d008201d4b8e85de8e3314c421b81810aea23cc38c895f0c464d3c3d891450e661184483892725f6490c48b9213129d1cce29885750e325dc44af4719886e23cc241880f00e201bc01d886d014e23540ed87188a6314c41cf89408a6314c41cf892c8a630e7c29845e58c4a00f4020861f26fa1edc3d88735243218fc92f84d7093e11d423e9281121914c62f28437030201cc03a88eb0a62218c2b187330e76250a399c8c900e201bc01d873309051cee30f937d0f6e1ec439a914524be581c4889213120117962a68531808200fc2988941086e23ac038806f0076218c2f2894309062324399c80303b6029c38cc3211c3a198c70545e5a6fa1ec48a281812486106449e4437830212c401f9161086e15342f287191286153c20c89548e33060421b85e50c3e189401f91610e321ccc3b1839310c6232439d89008ec7165c0c088c111fa217c39dc3230b6e52ba399c1810a9a1ccc2cb854f23b210644824733830224041c991d88e3300ec02096a88bcb00ec0208553ad5212c44af803f22c2154c4a04437830212c401f916100760104b5484371282257c2a9c9070b2e4764493443780760104b5484b1007e458421b83930aa623fc8ec891e8aa700fc8b084b100760104b5484370726187c31285530c7e135c2f245538c3e154a35cd60711f9179601f91610726187c01e80410caa1edc3d88735228a497cb038521a59223e221bc625007a010449a894312121884b0387c50e6a18fc92f84d7259224620c0c18112c60e7c4a3862110e201c4037803b008201cc03a843711ee5aa4485892b07d212c44b48817270e1ec490c84ed2ca605840b288b12c02212a241c071007a010403a8482896301c401e804100ea13cc241c4a328ba128221bc181073e251c495848312d224e41f2887112c601c401d807300ea10dc3b58759096211f448d84e709b6465c1c881d7102e158c4ad80a71cb112c632681b300e200f40208075093e45a42734437830213b40b093d3086e22c2241c181073e251c49583e512c6188401e80412f2e4abc170831312ca4c3c3db87b112361cd490c847d09d2127c3029660873f00fc02086fa86af096c827418189620d5c1cf969f108612c41ab839f2d3e20e4038806f002e00542f286b908fa20d441884db0a4207640c087cf09063dea35cc03d0082127c2f2c35700e201d492684e6873f01c401e804100ea17921abc071007a00fc020807506ae0e7c35c847d09ce128c38c8917120e249cba391dd0f764d3c4a0916109e91c661ab839f0c3e1ae423e803f0e3223fc47c88fd09b618a497e88e322c22404bcb934f05c2464a38cc357073e1ae423a847d0ded1bee2d185328def187c957979706260b8432c87b70f621cd490c927b123e243426d86290c851ae61ab8071007a010403a849f09ce5a2c29083ca86af12c4038803d008201d435c835710691ae6258807100de00f400b8015008201d435c882d1072076429081810dee11f425084f30f9e20a4239848327411bde280963e8d7301c401e804100ea0d5eb45835709ce127c30a878c873f12c442389351212257cb458357123224a4ba3876b0eb2465c1cc8955073e496a354c4772905074e01e804100e201d427384a300de064c0e98653007600fc27a83fb22c21aa435c8927121a136c77c8e1503063dea35cc01700e2064c09d803b007a4b8438c801b00ea05947b98f7b1efe066c28092bd0856542c7bb84a72a391aa601d8041101e1fdc40187f30c3e165ca5396a90fdd179630a86330bbf139c24f45dda49615cc9cf44b18326148495784b1065915460ca8f3689634abc25886630f4912c6b1f803d0082128c0388075094212c427345458c2a1282290c34d0496005c00a81790621138e7b986811efd122e7b98e971e55120e0b481651045113e77d966f1ef910fe965903c886f05a440b439f86a658fc20c81d7041a0e7c2f4979887970cb4957439f86a601bc00a801b08320834af385e92d16582a1c9c5970b3e218a146c61f292907fe31d81392cb6120a04cc0990b4e02647b085a303fe0e4c7b180471e8602642d191a11e7a0a346f883fd10b223b412c851f1e96177c7b34393808e3d0c04c85a323423cf41468df11ec20f342f285dd2e563d2c7b38f5f04b2147c432428d80863e0c73d428381e610fc23941ff9ebe03361e5972a8133010c73d80471e863d846868d0b013201ec1418287051a03340ff859285070e7c0218e7b013203cc078807900f6011c7a18f611a1a342c14195d3041e15141c9439f808639ec04c80f101e601e40238f431ec2161c0f2820f0727150c2f94099808e3d0c7b08d0d008639ec1c98099073e150c227843f0be6011c7a180432ef239ea1cfcf61008e3d0c1c98d0d008639ec04c8d0b05060794227843f041e08a411685f2813303640148027012e02648d1966707590e4e0218e7b008e3d0c7b08d0d1a160a1c13f828d0506164ca8985f3083210da0ffd51308324b5205ec03300865342054c19929f9))) (q (q (ReplayFast.packedGroup 6 0xb0418987910036196c3dd87bd0d421a8c1b2833711224cfc43f4015802a0d2431a8651002e05e4188858b27391f5e31a97970ca21e4400d806f0076215446a861f118a4e1c3dd86a1166a142c26d939d11791ea600d881f053e206a3c2c06f00e2074400d929b002e00540bc87848f23120c0c6801b007625a444b87a911ea1fbc46d886f1026168411f829f014e59e465b8cbb0e021e44484889309061ea447a886f1026029c00d889711b60a7c3f7807100de00ec0e88e068f53006c94d84830b321f9c4a1803f00821ea49558fbb1fba147c7f347a9890616643f985a712be006c44b803b00825aa448489430a9a179c21283e1125221bc32491e90eda1ea493d84750c0a1f5a3f9c483031a25a43f3803b00825aa4484801500de006c06c88970fde3aec05f96b3108d1fbe00d929a8fcf120c00d889711b60a7c43747bf9d4609ac7e947a19d72424c137906e8b53164421244b18c6a0d2416c44838b4a120c25886688907120c3df801b003200541958253253616a4326806f00e601d431a8c890b4a16fc34487a128f11efe2d4801b2536154a3d0c5f50f5e164a3c2c03d00764ab22d4c18d11be205c038806f03b616a400d889b10e24a6c14f83211fb2198c7f147198cc63fc22d4c18d10e2006c038806f007600fc94d81db2ead154e2d285bf0be10e7e0c18f92831b0e7c3df88db0e320634258d2af0907198c241418d8aa616a43df88c90b36169432684b10536063411f85b9003600ec00a8019007e35d4957832b04a6227419f8671251e1e841f0859311aa5e5c2de82e10f0a233a258c7190f7e06342a9823f0b721fbc957832b0fce227419f86710e0258cc25888b28fdf1efc1cf88da8f7f1c640c683390aa61efc312872dadb60a7c39647bf831a154c19c87bf2db61f2c35192af062648e23dfc39f12be18ac2d285a90c9a063419c8553047e16e400d8015003225044a7859b0a2e16f4957832b062622ac1299619251d1d8e14f83390e5a5b6a2a9d2af073e154c43745dfa28e5b6a2a9c313031a16e400d832b10aa4334429824725c65e5c1708364831b006c957884f073e006c44b887500e201bc039807506561f7443990cd0aa6006c01d80410b6e21f4b5488790ec606322a9c01b112218941cf8897065621cc121887500de01d403980710fba573c441439f873e154c32983ca8aa700f401f82c10626154c323801b0bbe232442a8875047e16e48ef83e51181177ebcb82e1007a00fc16083130aa6006c3df88890c46177cb5b47bfaf2e0b8401e803f05820c4c2a987bf10c6200c8a480a70bf659023dfc3390b725e5c170803d007e0b0418986510aa616743118d97194e577c14f862d10d652d442e476382d2220a38cc313255d177e19d881f259e21fc98788828aa7154c42b803f0082177c299803b00825aa41c992928aa70e7c2cf801b007a00fc16083132f2e0b842a988b310f223ac14f8339194d154e00d803b00825aa495385b92b0e154a35cc31d0f7d154e01d80410aa623ca297c5a3007e010429745df8b4e215a2ccc03f008216ac299453184960d14a264437ad724a020e9ce0f1ddd060614d91c4803710dc00d807300ea14c428e81d30ac6153447487190c4206043128071007a010447385990fee127cb0384e72426238a2ccc62508ea11f499e88e50f42497a0e9c437003623a429887190c420604312803d00821064478854f24861f1439a863f24be135c96488e480371c64298801b03a615342a7841912491486022930a83a7074c00d81810e32189429885210d72074c00d81810e3218942988521248619cc1978181124a1cec45083351181148631087c50e6a497c486847d0fed074e48f801b8a62166438c86210302189428884370c8e005400d83e503a6148426b85df07f223fc2db960723b61f1c3e289350b8616943b287350c9a08f431f85930a9e145c49745218c42060401e804107ca189424f847508fa243c995933d09d216c43d091dd125e1f24ae341d38e3206042ef81d309ae136c29085e595be581a290c03d008214820e9c015086e006c2ef83f9030214c438c81d30c4a00ec00b87631212216c24187ef0bca05fc053889f02d20c6c6fc86631c0117962d2803f008201cc03a85e5244a32245ef866322b11d8e8ab91632c0d17960c0832f06962f0c8ab882d177222da2efc5e5065e0d142ef45e58a621c64310851d00e601d42f287630ac61fcc0c086252bed1fce0c087190c4a01c401e804100ea1e8499e8475093e484c27347638bbe06043f9928123ba1f2492184190ec51fce0c087190c4a14c423a84190fe61fdc92187628fef1f1439a87d68ec71d8c0c047f38e3214c40c0854f0ec70e8419a88ce8bbf177c0c085310e32189433987c50f861cd48ea871b250211d430687d70a9a153c20c87628faf188401e80410c7e135c24f47638742233c121831505ed17962f283e50f864754b3284ec8bcb177c0c087190c4a490c337856f0bca092c1f28017002a4564188831302c213b43b6870302f2471414d96330fcd1cee12593d32426083431c95d922b517960c083e50a621c64310862527a60584276876b0e6a57dc9e6880a8bbf060438c8625002e00542ef91dd0f92490c339886b065e1794429824b27a64c5c0bc45e583020cd442a45df8fae0f94276816102ca05a440d960110a5) (ReplayFast.packedGroup 6 0x196c32c85650bf648b2060c2ff0ce619d48ee93be80170854a1886bf018200240058412901706c492b472b8b8e337c1d380d306a20a641268249006204d4b2d4655845e0aea141c3cd05050bfe32a82ff2db21f2438f83131cf219cc316921105fe4f2c8f6872b12a2202c62f8c7507424f4c0e781d52cd91cae3e4871f062639e433a85b924224f2c3958bff16be1cec5ce472b8f9219cc38f83131cf218b490893cb0e560d9c14d880f0a6220f2407c7c9101d134e0b4936285f3183417c42ff91221f24269880f27460bfa407c80b2796145c33a85b910d21eb45bb480ba79647b49d18b8a89a7195444887c9279647b413382ff09a631d41d0880b0f5a0d143318d9089a71f249e586551122099c17f888d0a2e170c2d2872b242219cc33a86050ada13a490c8775101e198c2698c050f5a2e72446c3132422203eb0f883c85ff1f249e591ed0e3e484433986750c0e15bc17f8169111a28ba32ac7c9278e1f249e587bb23da484433986750bf615942dc8655101d22463e493c6911b27fc50692131369203e4078ca090d316e45a6483d978a484c5dd480f98ee2e349098c6090170e84b0f8b8a8d7b05245f246b18d621af2404c169101d1dbe23e81368abb089cb3144cb8c9a16f4902445da2d65512103c2070aba4a5a09bd3ab23d608b410583a90c72171c2a5889109965c6c09b815110d61dbc22e478786a204e49e247438c925cf2373c86306f11b961f2932a8d5f0c9432d4525806600dc7108e23094e37a2202d0d70f0e4baa11ec31f1015063e4918809031e21a419088cc8323183417e418f831e15943578953006600d411e869312b22534312866f03221b943e1423d831e21a42d088ef0d5e4bd44a9418f831e00cc01c8035047a23bc1f2840511621d0a11ec6af12a645c4279823d127618844a6423d807200d441e418f8d5e254c0198037007200d411e818f0dce1e043a08525279e24ec477917109e620f61c69161056e3c4a11ec165107a22cc481823d1126256211ec16102ca20f40b483a1119a00cc01b93d3240e4b3c446823d122616e419c886904ca18b4b7091c8916705a41d08165107a22ccba392cf122522ce01980350ee222c63758190915746d4ba346af90d2167c3578033006a196c3dd86e903222022357c8cd064a2022100c037008e1abc1004747832e050442194f30f8110c631783990b660fa423b8747086107be0a181471dc5005600a81ee8edf00543b748a1802a2faa44fc0151601227600a978291370054a2c4897802a55ca448c0152689222600a9390910f0054a304883802a59fa43fc01525b521f600a968090f3005493a4677802a19da43ac015269121ce00a938a90e3005496e486f802a4b7a436c01525b10dde00a83768f3300543cc486b802a47c2432c01523a5218e00a91fe90c300548e7485f802a465242ec015231d00c600a803081070054041485b8ca205ea41cc5b9107121665f68b65053e2bda42bc25b0549215632796e490a7092cb12915f02c20c4c5ec41cf802a073a427c7a52355211e00a83d924a9210e0a0812a907f18ccbc74273867a09ca41cc62d17c1132619884c8906b1924bad481f8b82207a418c65126c101761a1805c8eff167c6cd474b81de1dfa397c14d2add1c862dc87208b9b16cc3a5441b8b9a1cba1fbc3b7083506361fb818c905b0c8cb90473b868a1cea109c2132aed154e349855290531464ad44099808a026237fc5a70dfd208ead191bc903f0fbcb3e44118b4e104240dd65f1fc500460a18010902f00e4a9c4813802a0f7411b927c901f0c7c927472f86aa0924104872f0531045616f82d9022a57e2405c1631f99200e0b593a924951fde2bb857d08ad1fce70b902d07fa40720ecc06900ce07623f7c3d7071a158a3f3d22f256e08dc23385a707de5aac21080f706f6001491282aa8fbb114422485928faf053c25f82cc8e5f58fc31a81bf05bd035e96980db01ae11cc04b85c32b310e6e00a940e86ff18ec9ce400d8d821cbc061800d0735080610d82692aed07c61b683b706fd077e0ef81f10a9e08023e7c03301c21a723d4d6fb0a051e46332865f2011134631d84cb09a204e428247858732465a37bc0d30b9e0d2c990459984da09ac83b452f9d6e3ab41348eca890700a4016817e879740541af8ff6872703cca0a437387820df213ec143028242fa096c1430259063612680d1013d01d619582c080e71c7c92991dd0f7a13bc038c5670cb501be7498fc904d63f5a020d21922f245fa01fc3732aa900f616d827d05b900ee00a804d250d006e87f8e4f07fa43ea00cc03907fa0efc9934015802a120c1e540158f2219140c6801b00e201bc01e803b007e0104039807505820c4c00a889b10e2167c11f892b003223dc2cc894b0a22188c32b87b92cd65aa44854019807a00fc160818d002a205c3c8887111be006c44d8313002f59e438187b9278500563eb80150692006c94d807100de01cc03a92ab002e1e143ee87cf066e3f6a00bc635007a00fc16092cf292e0054bcb82e106261e4400c8ca50f1d005631a879100361f5c00b8015292e4b3c00c859f053e224443f887d1106187ca5340198f2221b442d885f10ba11dc37b40178036221c14f8860802b0d2431a87d70f521e4400d8071002e0064039801502760b7c107852f07265e5c170803d007e)) (q (ReplayFast.packedGroup 6 0x2f865f080eb01ce384a64ac035006e00cc6f04c619676326c1724c5f800a32e46b28d7311f634fa625c3cf25d12ffe14a91e2843f087c10e822520c52e262bf977c90c304644304969832e3dc222ac04512d10fd622a83f5075d254e0228bfe8917122c4a98e7f03363c7a28fc51f17112cce10d82211f79147e0758b32870300dc28f83c3070131163e786bb28052ffe02480471e7d25a602380431ce1087e829821f218d23a64748fbe824300d409042eb844a0baa4b2c96912c92436025890c97d7013c04142b981c203a4759422f845e08d415c4be19c0e03a47ef4bd99d2203847034bc3978603a40728dce9787384c0708e9a97173e0475281951e712e267338ee11d652d2e1178235057d2cd695a86231d51172659a90088a9717242a54b3586c23fda149c24d25ce0a4a599c0e31d352cc612c82e4965f010c73b48f984b223e2596c0e301ce373a591c105025d2c6e0a3813f1e652c46ade82be877b01241de42eb87920baa3a3c1090e8d2c262d3974896030f3c25d8afd82a2139a577c6d329e92b7ea5b85f295bb1a0434a4acb8af2162421246c5885a54b436283f6957703a434e86ab0d761adcaa2846101552a8e70a81871ef5299e70c8f7f030e401252dc04700863a3a524ca4920fa086c8294a49843a0884826499993322924111821520e529264cc9067043241fa4ccc217044a08848374969843208947e449659fa6085c7fa41f1a84a07c24b1c10f2e0d257ea7982e692b74e040184959a726100a4aac185030e377a4a9c48b0332065c737400b84d6002a4a8c9bb12e605ac4eb45519efe1544750494f835a4fa24a6c1432801252e75d842d21350e7e1cf8e348ecf136c3b397469293275494589d687070e0c01845fd8b3e08fc32283e90b7617f43b2876d0f7249ec2ff93868bfb18242fe949a928f47049c3494388ee4c54ba349418c621e32498c31d0486167c49882f6927f05ac90c917926e6452a401c3e5100520c64508830927b145ca36439b82b203f41cd46b984861ae249dc6631f0124e62cf8c94926b05a47b8492f821e4f820a2c3c5028924b62c1858d08ad24ae2c4858108ad0e7621695710d8a0e7204dc09501360a52294c5292b3e54c2494c0452866030c000869c924f03bc0d7950b089a583a492c05107a2312a491c37f2be9247e29491a09237044cafc4413864a4cf43d8841292335ae494f49178c4a4d52255c4ab06c9244e2e7975492232aa4537490f838a072406984fe921b03c4041490b921625f4b8a8a649217242c76789c49217058c0b58a1292133974483cfb303063c6a482c3ef0b8e115a481c04f045a020a480c1910f86490a47fc477236d0d5e0c48efc84bb41641ab825704ba38ca1abc3571c4d23f67068ff903123bc247dc25d11f3147c17248f794762b640b2898a91eb00e401b80331c3d23ce1cc8b0691d70f94ae648e9a026147c80548e7aa7a54fc0bf486785124b4c2c948538b624caa0c8c71b23aa05a4ae884eb0ae606423c1cc3905751de6195958c8b2b159c2ff84e885cb2c8c58d899915de165419782e516660bfc350850b0f062c4426d8b2e8b2b2bbc2ca8add05ca239c59945958ef22cbc30f859516611de61728b330b2a2cc44748b1129662c6a2cac32b0b29177e19c85de8b2b0b9459988672c3e457c9018acb02c216e44418b112e122c6a219c34102d61de2172cb2315de0b9434988f316362cc44298acb11d62b7417289990b2a2924ada8433165d1656192864f03260cdc0b281d51ee63494808867d0cf207ac23a918d09d6568c8ee859528fd23ce47588f290a72c6c1728693166223ac56e88f5069a23dc58884f716120fa4429861f165d23de4758add04960d34188816111ee2cba47ac8eb2c262b72475c8f505ca23ac58d48f788ee4bc499f48f596362cbc2198a4906660b9434082f102d605ec343c1d51ee510ce27d84fd16222c6c58484db16950b96172949d15b90b9659182e516621e94565863525320d545248b2f08662c6a172c7a515962bbc198831916462cbc30f863515de4a64a4386870c9e0b94394877706ce0a6c286933f08be2c442fa8579273923ce1a48adc85f7091c19f82fa91cf2c6c4738b1113321e0c59148f186565b62473cb1b066a18b433987c323aa23c23c1c8f30f86475438d878315ba0cd40b483172c9257423c1c8f30f921a84286845f0a16135c3e191d511ce4b3c52481d502ca57bc27584ed166211d41f083e515fa16b42799171084e12748078f7d021e1e0a473c33b11cd23ce060833b066a29249678adc91e34a7c4cc48ef8a1a1ecc32d48eb95de1a4c5988b2f0632187c32c87b1008256d4524443391de2bf41f2843311d613b2477c69325e923ae0b2899888671db490c87490eea10cc99f8b09162213dc91448e9a59e292447487c323aa23aa476c37b000923ae58d95ef133123a60c993a724862b2c1488b2c91cf4b3c52448e582e6480a471c16524b213b246fc6492375236e3d89710852317241258345041a4f4c39d8291012a0a6246ac23304720afa467c2e1057d23362ce9481251523262ad96f08e57083439548c5ae4a1272460c43d09fd22f631d863923cd22de2d285bf0d2617ba459c03301ce1ab2458c0452af20eec984489181de541a446d0c50cc642da434d54d2d3a04ea41ec875240d203e3ce88748827) (q (ReplayFast.packedGroup 6 0x384a004ef396363be2778c0e11d493bb626e84d918092b2e002837b15953b96431849c9dc721d41884ee184a2027a767d74109393b2e57084db15ad22fe46b84db117d2cc677990551662390242bc22110ad15862b0855f01053b060f194ce9d73022c0cc8cf49d6f3adc07180e11be93ade74080e71b993ace2be85850be53abe880905d219e392c47d90f692070f5c4814ead87920f14895445188a209ea713c57f0b0e17ca0c7c0330a6e063a670ce271ff233847f540b581ee02d2754cea9064e0c7c56d4ea996520c6c5ed4cf799ee403a74dc6e518753a5e5ba8b85225a2dea72ac3431ca935663148c72881703fc205492982863562001d43312521a7435f800327ed3a4e112941c9d2303e42054e8b933a136c4c94d5982923c9a676ce711fc23a747f78f3319da3f3a205d5c3268e102a36ecf7d20663cd46ac9027203a04241fb86dd025939ee7bf81971e6d39de235846d2349386e066852b23cd14de70285371c3539c67f080e31d39384672690f9220e23ec82f45378a6e3842175c14905d539a60a08f329ccf00448064e598686587c052469b8d364bb26bdc59f1af512b62dc84db0959395630f93ae9ca75214a5e85f29c3f2b6c58c8b0f066a5a5c0be4d599e6a409c25390329a375b6470f49318e361a7c4984b9f84fa3cd2579caf315c72b8c68d4af39ab22bcc5698327173d35664dd898d063a2782238cd591fc911be238846f010538ce26d8b9c967b2cf45b0831f1349389e713835d06b63f5a713cfed06c23f6a711c69521e13886b678c1915da0c9c4ec42878d760a1a358c08b1e8204243584e1f8d2a40fa709c4ff2271383e94591dd05fd381e18c83171449380e6018c09183644b460c4e0192fe260c2a789809bf32ef42308bae9b9317546e44d478afa16142fa4381800a0e0440b8d469be73e0c05b95c301261162211c58d0846590a6f8c4f509265aa26e8cdd1092a40ea6f4cfb71cc2060c78e4de59e223eac0c18e4e9ba33bf470c81831efd09ae135826904da3742135c26b1bad378640d8ff09bbf109c2ea8592819316042bc80c90bdd376e7a493e51e09035e07980d69b9317842c94dc5a2220d7c8654b3599322cd46464dc187ba0f642f94dbf87b256726dec3dd07b217da693c3d51a4d36de00283c3076e36a26dac01f003a012c0268179256634543e94db3841600c26d8c33b202131fe1f28c7e9b5f0a9c15480829b570d448854da78b3a11844774da3866a0ce452845958cb6165432c4d9f839a0c0c0e34071a4360cd406096b90f8613a434f80709b3b169cb664d9ba2f2365e198972e9b270dec5844d91a3ae459432c4d8b83220cd43e180c083db09b40f64d7b8b2e0b926b3d07904d209b475747178dae1e7a361c7170d850e761dc839c873f0e7c783458d8af61634212400d8f3e003436c487fa8161b1c369887e998f0cac0bd489d8fba025c16b489b835a2272124c2491135329e3249686966b165c59a47cf813a05fa143c0430f9d025e04b82869647331c6b3487f827e2c8a294c635194d08ce11985288997145c265433d8b825cca015c02b10fd077e10c81de803303a400c408d9cc20964832405d811a017419e8337174135d6a9991849ae70cccba84d7181de49b26b6c1cd2482044c0184d6b83ca078c11d4d699e2a3eb40c18e52854309b407180c725060a8222ece9f1df63cd470b845d0f3d0f2e1e58fe89acf16242c084589acb59ec70b4d5f9fd23a94071800a84d709ac7144d5d8b9e5c04ad8436f80a200c4431836f0941356e8948e5d07fa4472599cb331f7608747eb4287850e466259fc339066a2cfa6accff306c24012656ccad1fe5355e02681c70fa5335677d8cd52005355612b825b1c0512b6316866f23e612b26a9cf412a8a37ca41ec83d03d5353e7348ddb03063a2a6a6c0f32635330e0478cc29a97381c7dd8fdd1fb223ec7f34d2981ca03ac75d486790ce46c215cc0e705712f6610e8217208d2cb65968bd89a4f0f6420f4af386360c7cb1d8af286e30f54066837108ad349607480eb01ca374a005cfe91d4a3ce40058fd49a3758ec4c58323139934566a98d129a1f060c0c28e489a1b038c67645c98b923fa266bccd714fd332e66590029a1701b403484e69a13199c2bb96b499af29d453b8a8125fa29c22cccf6d1d220654792452f8b3214bc66b90909a0f0c441964cfd9e2e39540c18fae99f733ec4b6859f130933ee4c1897d12f20a344c24cf9a3f205ea67bcf3503363a7a679cfd91c0e06247764cef87de16b42134ced8282002a2d4c57f0b512b8e18b832506422b8a674cb9106362b9a673c501227533861af8fd899bb21941c186e692b75284472895a99b70c0c1964cd98e8e421a66bc26f20d5218630d886099ab06147be4b2f808a2cba669cdcf1be650046f344c5898a33b24aacef70312384a0e9c1d312aa5a6c7724cd199a20c5c1928a6c99a3297418f8a80999b0204a1b4ccb9c2e061c7be4cc99e6a403c0cb8f7c8b3316642974cc7a98224aa662ce13030e3de2661c10f02fd32f677d962d1c2d32ee1a781cc9973401c77f81891c3532de3279642996b0f3c1d84caf811e54d2577caef0d8d32b67f2835f202132a64358456994f0d2416d46e78dce00c2652c0f710d9328601a8039006637925ffc61d0b162ffa597c049165d011e02380451e45) (ReplayFast.packedGroup 6 0x139caa99335065a16fc32795b50c6a04d405981d3092a3eea059cd21016504d61ec82ab061a370471381350af20c021cbc15102ae3c9c0e2430d838a54041864135837e04d44368059286a113a1cac635266a139c0a8815d05b50c0605c91851d22103c20685a7012610820b7c02f0b4607d42c9916107f105b60b681751a16227c067834f052e33342ba942b2b6a18d40dc952105be0b6c0ae885f03d6139c44b85472b12121c4318d27201e106c155816f1d3e3f8c1368b67170a4bf45bd416d819e0d5424180cf052e15d42df96a5112618d40b695212a860c04313862918d905b6067857502c216fc2418ea9052e50ac26b96a5112618d4a909543065a0c040b6959118ca31c45e08b0f07d257f462c416d82da320462d8c9108ee0fa41cc84a9262613ba0b6c16d18a631f41cc8ffc861b083c16f430199be561442f82da82df56446328c7116ea2c3c636861f18de08fc2cf974482db11dc30f84eb0ed647743ac87bb095231bc4798b24819f15d426b8193036e033c5138a07060216943d78a1313b205b4195866b061a12e20b6ca2708ee271419a93cb0f8a1f0c3e587590e6a475438d86a3246610ec0b6816f072a19ac9de8fbc872b12a41c887fd0ff60c4c25589970256090c36a82f70c020ab431f86970a9a0e5c1ca8a212cea27e23d7c3010b4a033c5038a270aea05844ec8a13087627143cbc32b26ce587425ccfbd0b7226ba21dc33527961f0c8ea87968603033c2ba8a25140e289c8968a12819f0a5ca1580cf060210ec2d286691f9a19aa21dc301285612e2180d42b019e0c0421d87511ba20a5c6858ccd05560634464849702ae0adc09288972be63c4a3a8c5a50c9a588497684f325ea024c2f6869b11da108221dc297199a0cb4b0082aa8603033c14b942b0ea2194446f85a50e0a37442e08dc109ce05440ab844f25663ed42fa88530602164c21d87af038d1c162d2870491bf1d442ba942b1c061a541a390068ea3033ca15832d0b4a1d446e885c11b82139c0ab88c99f6a4aa2429c1c5088207223a8c32d0b4a1934382c2971a1602e48c2934709e6009c0128f2500a622247f645c9882e13d225cc6951c424022232c61f29224f520dbc6251ab1033e14b8ccd019e06dc23283090943092c1554465836e05d40b98d0b019e3334a158465094216943358493092a3f6c2e091c51b82139c0a8815d097206ec1ab44b9a94200c47e78f12894315d434a8e031b7a1e2c2e44465852e56220dbcfdf0b4a033c33584930cd206dc2f484950e7e3334ade82c0836f3f7c2d2942b019e19ac24a829722e250247ed85c11b82139c0ae82bc819f403419580cf036e0a5c6669290819f40340db95ab2856128406796ab1fd9033e2d286670bd2175c2f695ab0c9a50ac0c984b90856033c0dc952117862c8cad197072a6a040c08788c5201e40b481e84e71e2a0f1c09e826708ca1d443a686cb0dae1aec08f80c70256398a067c4830e7e50ac0678f15201d12e6241864d09fe550c79f8497021e356c0bf9707184e02546268cea894340340db829b0b4a19341898161199a50ac249849509e6198c7ee85c1203a034c2508705202a057439f84b90bd62c4225cc5c109061cfc0b08b230bde590c25c95b1057e0f84a6788c911be0cd45e08bcb10a60e8246fcc0918062e645f88c1515da11dc28985b10486168446f44a19a163334aa988470bdd033e0698d6d2dea2c0406741b7a01a169414b942b094206ec0db88ff0cce32b42e092c31b82502427381571e7d32b647f942b1fd923fe80684a1037650ac90b44a1a01a1694326829728563c6c2508f2500a63fb42e08d752d55128680685a51e36199c326942b195a17046e084e702ba055c02995a32a6a128422f8de111fd32b614b940909fe5cd479f84970566356c6568bf09e3740342d28297285613cc3318dbd09ce054478d85c10bea117c80388fea03b3c5480a4f1b89fe5cd491596c089432314250900f09ce3c540ae85c32ea608cc15f4f159e363c52806c57528563f7c34a83031c06401cad58fdd1be240fa803cdbd0f160f2a7fac4091b91374627f8dd09fdb13fc81d4f2599ca125c0ab8f2508413f7ea1586951d520cb48044fdd89fe410a7edc4ff06ad3f3ea8a82d69f9b12543318f4b03a51c166398bdd19062cac23b82430e093f267828c731932320c9ea847728f93efe123833109e13ef62798a130dca27aa47fcc0911fe300a7ddcd2f00b13c6e78d96bf2d853ed6227866303a53ebe616967916e93d8e632862d1ec53eb66048c030dca2fc27bdcb4716f624645ba4f7997822ea49458bca9eef2d1c5bd817d16e93dce6048c03173245b45ad4f6d863e30627b3c33525ca19d27b1cc3516322decb6d96e12cf13d86316922d244215943d886ae8e0b320c2758705187933be2798cee9ebf0c6c18b8aec90730ce441c4f4b89e602e27a1d23d29a93cfe81d866306af0d5c8024f3da7b6457417d48ff97e223fc5764f379806306c604817d17310d5e1ab8e189e4f3e0c0e94f25aaa63aca1fac3f5243d3c761af82211d713c6e5cc8c1b067e2d6a2c2c57d0b0a17ba78bc39912852cc6598908280ab01549154f15970e306c1988bdc9e2721ac3734f11abae5aba784ce371e12060c7ca4f05990605a45ee4effa21e3d9486490a70e8e3ed22a2c54505b539ee73d90109df3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x314c1988d970c525964255860b055a0abc0b382750b3e2c6213ac5bb048e19143b283e70d2e1b5409584af2f2209d21cbc169072a159c27642fb97822f2c17d839682db05b41fc88628843305c3b643f9a872082c0da82de872f529c5db43958cae1ec490c816909da13ac2b9860d0cb909d632b87b122f21edc3ac87b90e0e091c40482750c165cbc6328c530eca181c21784ae83034c0463d40cf82d2530a059cc7117b632045c28c1918b605a423b83e91f7d005e00b8a27140e033c05985a50f2d02ce00b8a27138a276419a8a070c5a284c33984770f8647549de8017140e02cc51380cf138a284c31689d9066a19cc2ba89972d2e1f1c3c487ff1f7a1cb44d78421144231fc4f58887143e153c3cd94f90722207a067c0171426033c5138a070c5a27644cb8e2103021ec48a292212db60584b0089ae83034fc451240cf802e28944cb859f138a1ffc51389d9066a1ae449c85b10b6e26bc510872b13f1028619f8f3c802f033c050832b22e2005a050c017030231cc0678c991656167c1938c83072a58045c38c1b0aea1a5430f86a9128a3174050922f2d5215341bd838d16690e560c08c73190611dc64c8b2b02c2306c27591dd0aea1eec4164017830231cc0678c3d002e306c595832b2c3a2e1cb3c87011906486423b92272c45005e0c08c3d18e6033c64c8b2b064e306c6418477072a580400b8b86872b32645958327187a0584b1191dd0f764f0a1c1c65108ce4adcacd92ed049e0e0c2d44181819e0604a5681810b4e225c06786511c420e54450824b10524d2cb00959b07c2058426983f9072e31c44368c80872f167c1cb8f6118a616dcac3857487f3228c5874395872a0fe43d787fb0b3e1abc3be87b087f32d6c2dc83f88ce331c46408b8318b515be23f936e872b2ca458c8ac90b7248b20c0c897019e0604195961d10623d8c1ca8b0f185a48045ba43959ec61df423b86e3072a0584901832f0ce61f0c8ea928116ce2bec19087fc872b5c242dc8ac922822d9a0c0c0cf112e38841ca960102c2227c0c08c71161e319491193f08303228c338856f0b6216dc46392211ec21c0461d818118b5231e629873b18f9228e5948f611631227e60c8c0318122fc491087b127850e564188f630f5e1df41ca87b10aca16e43578b848f5f31c43d78b0e912f18942ba486d88ee13bc8ee87c925d6490caf38c5689a7300c5fd94b109a5217e19c9238907b398472e86631c8d1ff62dc83390cea1f1c3e187cb0e06475435187fd08ee4a0491c8afa90632d6c2dc8fac8ffb3ebc58747fb8ec62e123d7d23b16e91df631691450cde16e45bd8477267919c6316866f072a1f0c640869f27e11906b0a82de83030604b1944d3981211dc27783e107d220c45fd43f9981248b460c4395a45a3a6a0dbc317123105f6170927e819f033c059817d17ba2f041ca917109e615d41fc8adb28be2f543108bc1036e10843e383a10f021e242a7978b2caa364c5db43f9a2e20c4c5cc8bdd0c5a2d1c78a96db0f961a8c91c8ada872b05f45ee8b99178218b47bc91dd0f925b6c5a381b79146490c97583a10e562eda0bec0cf016615d40be8c731e0a320c23b8c1b036e45c42798b2b28be3234288859b07f21084649854f072a2c248f3881e87f3090c60d83171e2a2e1c269829f0e3a1c0c41a82632f0a31720dbcc83187a588c3b886eb227e2caa0becf5f0aea06dc067817d09e645c4059945f25ea0fe42d2864d06a210843208335180630245768c13182a05a4310854f244210143be8bfb1b265952320c1b707f2170c6c6864102d23eacb219707021e50b2320cc65163231ec63e82430b36153cb6b910d080a50341f085e718a612e61c8891287f33c547b98f7b0b72091c97195cf24722c620bec0cf0b4a15d40db864d097219c42e1835107f20cd470f8d8d02fa59dc72744b9819e16942ba864d0f5e170c1a883f9066a387c0be86410cc61fec25c4641adce39420bec641014e05f461a43f9918e3eb41fc85b70e562fea3fdcd7902fa59dc3208e408f5f06dc338cf151eee3cdc2dc82472b9e19c461a87012cf2387a25ccc09186a2c6419a80a71af259dc720443b96f62dd45b781691705108631c81d70832152c39583d124c60eaa1fccc150b623eb21cacc73190611dc62e83e921ae4a1427740cf9d5210840678bdd178218b45ed83510aea0e541fc83a08843033c5a38bdd17b62e6491d8ada87f3490c3528bca861b18b42cb94ae85f716742cb8ba92e6e2f52067cea905f631c406783511932306434a8335065a4362067cc991d522e1419f862d27b61f0c38d80ce85f70bec18f8fc90ae90bee186832f06a20bea186c30d0aea06dc1fc85690aca167c70195cf16310fe618f8575036e0e5430f83f90b625dbc70143f998da52cc63e43958c3e5a0cafb87a30d3e0e521cbcc491b2231921cad2b50cae167c172430d8aea0bec19f8e9685f715d430f8e971272091c4048b18819f0bec0b48c808167033cb8180b3019e281c2ba84d7144a187c1aa95b509fa27e450984771c424c3c4f5830d072a2882186c5b30732560c8cf946f143d05b631a813590fa20f2059c0b32e06033a06cc6352c8502ce0678297199a50ac0b680b3069e16fc44983110afe092c12884a101b2370457e81c48167033c1aa816d019e0a5c6858ccd28563aa4449832d072e) (ReplayFast.packedGroup 6 0x5040a48f329ab3370457e44398b82164c21c85f48c83190416d4d278f5a140a40bc6510942178c2c9409d813a05e21c0c817070236a2646cc8d05ad105620a8409143d349621c8dc899db210c6ee4ceb8ba2176c50f49699ff225a47944cc583aa400a65bc16914ed32d634a8c26995b0ff47cc4c57a646315a649c6790cfa32da613d009184e3c02648d17d099654da20bc4171db9323e2fb943b0be90ede1db83c11b493236a55820e991733d475c80871bf931fe4948e691fdd08ee142823a98fb389c2a096ae95472a8c8004c7b8a02565c2824c738c7a4112638c95b09e930f661e900898db16fc2e0850485bb18ec16e4be390c62f8a632c4992d4d1036029840c83db07b48694b6f96de3c223f7cd9d0fde5aa24add6a909325aaa438c871062123b64ad81750061228e47688a284d309b41348e8e98bb3bac0c48e0498af469c7808ea51e724ccc0069028989b55f4b234c49a94a4aa261ed7191f010d2e1a5824b24b926264c4915e9877574c59a4c35a172422c7d28ec91e3a4362613c1851f01305e8048e1d03123c0260acef11c3914867fb8f391f0224dc81890211c3a3f54084803901d2085c2904be3871a127a3e7c499021e1f3c212452182821482362c6c521392f566b3909520e209bc75d46c5a1363aec84b86c51f252ede2bf92a0970b1704ad985f497073934847825920bd2dee1dd83c122292dd61e283c721812dbe5b7818703123ba25b7cde3030a37da5b3cde7030e3c7a59ac5432f8107b684390b506be42d48438ec71c8a08840f6443faeb210fc1724b2983da3afa591d0b51f3a061c71f4b1b8ac24c02588c5d51d212bbe28b85bd13612bb612886e692832bb470447199f963ca44a0871895db061c7b748ed84d223b2564cf83051d28864948cec92ab010c4aa4a1f8ca25ac24d8c63b259e590a4aac26d0e19060e72281831f41251675683c7226125066868e94923b3a7c7e88f351fe234347f148ff96363bcc0a18ede8787247447f91270786445a49bc93720560f0480c4937878a0efc80d491d878a2472490cfa7030e392a48ec3bf078e446a48cc3bb0782444a47fc3c107924462479c3c5077e436a44bc955112d23b61368eaa91bf331444b48c99d2a3fe41378fca918f528439f48ab9e723c04577955c914741a475848a181ee4d1c207418383063c2a44fcab502a646b42fa440d881a128a44bd02d0cc63ffa38cc7191fd521f634a92b690db019c6ca483183063c62414d63123591ff618b8d8a8ff731a46c58bc4836f30dc0db8bac8f472c340538c2a8c97090c325964e851b497c14687a30ace5a3a3d7c54d0722151c1d0479b87d225623cbc6390a9a56121d9ccb507651df63318fb28ecb191c2dc823f23c11d263168477267a52a2396c4db0e5743a48998663225d1b8e99e89b08d73187ca4846af82c2530a34bc29b1bc10ae615c8d251c7519c66e290a88cbb37d47c683fd1f1d0c0e2278303201d18fe2e08f83258637ca2dac5130b6a1d0a31bc02f075d152631c96750a920e9c6d943b3a4c60eca318c32527a9181e9dc8cf08a972f8c678453d853e08fc13044358b660e643a48789086a4ce431b4539864a4f0a277d3f127aa4f0c57f44d387f20e82257cc8f26c910ee18b831b15d50f9e2db831707d205a41f3442f8c3e18fa210c6250c5a2f121fcc63907f1104e316847708250fe62a5872a87cf5ae4bc38f6684eb486c19a807322aa46d413a42fbac0e47049ea42f58c4a4f6a124c3172cb9005e00b8893016627e4503801705ea284c1f482fb14420fa423b834f0c6a56d412483e685f70d3c2ba8a1308ee1ffc28b86311282289471092fd13d65cdc50f92b50f624864277816105f33b8c0f542f5816627e45038017138a0be451097030aea28944ec8e0714260bd42cf899685eb0fa423b861f25ee1edc3d8921905ea13ba17cc0172e0602cc51280b313b2281c2ba8a1325fa27acb9b8a1f0b2e22acb8841678836059a0c0d4a102cf0d3c31a887d241207ac3ce8862816702ccb8180168167059c0c08c910166005c1a78c71190211dc2df88930c6a44ec62d83e707d209260b081b509de108416f40b39d5206040b38c91002e2f6c640816918e218bc49b85bf06aa224c62d80b30ce215d41f483990b661db43a48789086a14f4bc580bb03f6322c12482988303005c31a8e21002e06041a785750c3e525c17c83e702c20bec6328c490ae20fa49b842fb802e06041a78575292e0f9c0b0861f05f20bec23b964d09d50f9e3ce813485f7005c0c0834f0f3a482443e8575292e059c2df864f18fa314c0f593d510c621d43dc816f0f125e2c63d4181802e3aa42ba861f11260be40c08bc1072e31920c0c0171d52059c2ba861f11260be41aa862905f60e5c63e8c53073216cc1f3818105c20b6ca34812903f6581423a832d2dd651ca1f3c645186a15c42ce83e325122c621cbd64d072d0bee5e58bb708ee593493d418198fa314c1cc85390a9e15340c042f998124bfc17c4167802e059c31885170c9e224c30e847f02da579c75480b282cf005c318851702ce07ac0b6d209069e1714318816c85f3300cba38bfa82cf005c2ba8ea902cd09d617c964a82cf18c428b85bf0c9e064c449861d08ea187c17d847f2bce196430f87b90f6e1ec43de8759243245e435183970876319448e89211812)) (q (ReplayFast.packedGroup 6 0x2c0438984e7016e175c15595f3195213fa010c009000e0cb43318fb505663fc409382b7012a064c33081c1018a31fc01085e90bda40f45e1822509fe10ac74f902d128a008e6a982871c2d00860e08fb5024e064c27f842b0b82008448e81012ea608b4481885d0db90086b5585c10bce3494236846b0a5a040c30a849b1ca60084011802904a608ec0414103892210fa062cccd052e139c94880b79b8a370204ac007065a1a4c281400986fe001c004809503724634663832d0d2a19e40f54093ad5e31f4aaa8e268013024c19580070cc2324c05b86630012562414b8cc309390026049832b000e198464980b70cc6002424e82b3021e049ca8c8503032606ec06297070ba2175c6f08fe31786255480740c58baa5c1a010c3d3005e00846b5846f071d0026049832b000e1984331817b0012043cb8382b70bae3722004c1bb03260a5c6669521192602dc74f8043118a139c09e815d1fe200242f485ed0bae0aac81e8bc3205a568c1338225078e05fc27f81030856031c62286bf0d961b5c08f8cec816f045c6e8400980123fc204ecab314ca0cd453c4093800e1a5404981b519b602741598096813b001c34a85bf065a0c1404e95fb2b12103c14b840c813b0cb400386950cf207ac23f809309fa06d40c985bf060a027406282b102ce13d420a848d07f6169c50f8bc311fe064c0b6913d03ce405c05b81311cde3cbc796842d0e9e116a098c2e929ea342409842e98daa1b6436487392aba4afc23141e7978623fc74e9017204a406c799902b06da10b4a19873082cf3a7c2519337204e059c2d38ddf080e40b42168f352066129c22e4167ab425cc499b90272b4252f479a90330b2640b425385e3085a5d6458140c58d2a336c04b40b79dee406479884292045027619680070d2a19e40f5809309fa05d40da85bf060a336c14b8d0b090e1224431816f012e0ac491a81e702ce5af421f40099bc20022049c32d000e1a5433c81eb2afa0c1466d85012bc6027495c817908563494acd96af11121dec675808509ea168c2f180cd01260acc4918de119ee335a049cbc31d3e0c0c81e8fe3094640b4650804304da03141e3822318961afc09e86aa800f1a0c577800703863e0c04992a90566470a04bc63505b5024e57780071f061a0c954903f05661264247849501260cac332809728e613fa04bcf83038606fc429844d0fba4c8c04b852081273e0c95482b3037e070c81f8495207224a415b849911ea3fdc09280b300960cb468389632c02164412883cb115622fc77683931665001e577809302721a0c0038aed016e18d46ee40b79b264aa2003caef0166024c0c9868306260d3c19592f509fe10ac174838305660adc00380b72c4240fc04886650871001e81f90391fee1264247814911ea187416a8bd9000e136426e8eed0ff631e2003cc15000e1a7435d8d531d490e0e81f92a90cca588492280b8869f2bbc04981c1009a1a0c1968d070b0e1644128887528f613fc1a78c49024a0e0a1a7c1511602550422b42e982a22c04aa095531e21024e3418aef0126071497a8de281271a0c57781c5012613ec1a78685065a377462b409386fe0c4c70182e9016e024c048903f0f2237142c942e99c06315c15b82b315de001c0c98683207e3fdc24a8d5b093213fc21582e917863e047528e1d206224dc7e38f41043a1aeca2042e9a07240fc21e8499091e23d45bd861d20723fdc6ad8007038a0b446af8bd90bd6411463982e90e2a1d4c35685591de214da62bcaef03261a0c81f92a90cca02dcb1080b92b8659dc014851f00f60a5c62b844b0755380e5778683038a378e1a3832c9bbb187424794789a13129c77a4cf582ca058c5cb44298852509422d4aef95de24cc6c989330d064aa46d4903e98cb29fc53a84db14f12bbe4998aed8d064ecc196493386fe140a455c32d1a0e24cc576468386fe22ac0878c6519ea2bbc1958d09091e199430e86832e0d2bbe5778cf59156043c67a832b207e19946e8c4ff0b825c1a67ac32d060a13fc81f959b09e93196663850315df22ac0939519056614a419648ab91562bbc19596b302f52bbe455949d065926c64d88aef0c76170c32048ab98ca06d40c988aa98cb40fc0bd832b060a31925f2c1bb26d92cce5f08b3317c92e7e7f18ff1201e2e7c79a42a194923f8c7f8900f173e3cd40df84c71fc6064c27f842b1d3e5d641504b9f8e8e3df22e9c5d326ad2dd68d484e692ab40f41118e9f173e09b467a82a3000242f45ba8954881310242d387ce9b93125c0ab86fb2aa610fa6e2c5c109fd1d3e3a784629b7b0e34a354c6589ea566c2824b2984da0a8a0f2c1e50061258e2bf81c52a0a13d44298c6492330f1448c458f8b0e163c2bf8962898f131c9ce4713a3523392385ca49165238fa004ce9f201e3f8c136870b0442002467a42a384420a8c38982e68453163c114827703ca24f410744b7896e3562385cfe30442403c5968cf71d3e0a8c67a870b010e1b5c4218de69b675b4416d48319cae20c47d84da9891e51ca6afc1930382070c1688d5e8bf346a496444098bf2102427a4da598e231ea6cbc8b72ece17d26c9c5a50b7e364cb3b4d958b4e194474885f49b2716fc2d38e912c2e17d26c6c4b32d5d362e2fa85a72bf5357e5108d5e9af3123c0f54d6d8c4a4fb26b3d61b1fb125064a08fea9ab7) (ReplayFast.packedGroup 6 0xa64088816d03de0c5c1908abe83df2d8c5af8b5916ba16c44ac416d98ba09bc73281891b9d044622a88c91dde3ca409f81108013001c6798c170d2a1694326810302ce06e447e88c702c20af44d882c105da0bbc7ed81f90b8200248af834b0b2205b4165826903ce5d4c080884d2d5d079e233846d08d6020c4288877110a5a3443d416d901e5b12004c5c12b46590c165828f2f02164c6928eb3020200220b3c007028e05ec281811727dd052e0038d1b0206052ca3c8181029f2bcc801414b800e32f40878103028f05eca03915e8207040c08781470376216c63688230b4a169c27a4147800e346c340903e820706ec003817b18da57b415e8103058104467e58e951c1608646224103846206ec42d81f90b46208c08b9410818b40dc7e08e1511f6406a000c22105ce1c3c35d871508aa1af4a7f88b300024aec0618dd8813f1efc3d040939662404c04f8093111622542a7888e813f412484688fb1c59024e135825b11d20b9201ec5a7021e05fc3e7801d08dd002639f88e70abe07e2003c0092d320024a1e80070c2636cc0038009248e00f4309943d05660b6a01ec6130c36185c00ac1d510da06bc4374009807a001c00480930ea20cac30985890b16538c95982b3002a027c10281bf01e25ec416c82ab25f20d6411b88b681270024003803d0b0215e404980c50cc62c9c2fa40c580a61b3a049c007007a014c004832b0b0216242c585150af2146c3678663002217c42fa8c3907b60afc00a92f52b3a538c04f4009807a001c2c4861b0b16024cbd680c52b564bb41968f831a0e00940e082c52a220afc367814b00122c9cac083492d5e1342062c00701265eb401e800506f616242c585791a5e031400a81110bda040c04f8d0705024be2081c1b509ea2f94b548c7a818b34bc026813116960afc27a814f08dd024e01e80070b02162c2bc80530d9e024c6a88d07164e2b742fa4093807a001c2c085890b1615e404992b3065a341c00a8ee115ba17d49e992f88127001c01e80530d9e00141bd8515036a13d45f286b31596369415b85e718c1014e2c08579096d00f600386130b0215e4049803d0566014c34994790f1a2f949598b2706a6365a029c03d0566024c003858b018a08d40298103026256ac07b832d05560d346834131800a0dec2c485790223109427a4103800e014c30985ed25322f9459392b2818b00f415982b1000e00141bd85810af2145c06285f30c061aca062c007007a004456e86130b02162c28b851b065a0c4498382950c8100462c08579002217c201ec093000e184c01e869315ba0b6a04bc06d00d6322201ec0070c26145c28d803d000e16042bc85f10bea02566b792c48127001c69c89670d29015668f81411a01004662085f480130704afa400780120dfc00381d5036221b492380112d6651cc34980928023001c008926d01fa037c93796d105660ac40ea942b036206bc0d594e9248e0154a86809509fe064c21585c12d565d4ca9b86fb1c362cbc64a841d1a9e20c46f28d6919fa09b406381ef07721afc355821b1c4a3cec77c8f84812b0754a1581b1035e06aca7485bd0a5618e4ba982df0a8613fc4828ece80ab001c008926d01fa49bc0ea81b1248e2edc68385a5087213fa008c007285607540d881af035639aca74886d248e025c16d82d70c72015415b8ab502a646b40ed844301be0254a8680110b864974ba9859109fe158c48991e70df50046059820f005e0ebc00884fe816f2cfc5b58331176100865f68b9116a62fcc5738bf509b60cfc5c14011832610ac5248021002202dc0628e3f1d7e3e747a7827d1df103160a4835f1f2241347a49099006e22c205bca49165e3bb405b86bd0e1641f205bc5251175004687e80111eb900860109103213e0d7c85f4095800e054c8d68ab51cd653a46e28c8e80ab001c0ea81b103560b6c31c861505ae025c735886d248e046415f9663234207d42d180550452018644484fe80ab168c0fa800703aa50ac0d881af10da4974126803100aa543424e4055a4ba16442e180550be25704b7640219492008488140238046136c57b8b151b4e2c0a011cb371616369c57f40219da2322c84f4007800e00263269268800f001c03080090cf24e72004c06100423e0c00480070d2a0cac3308fb505660adc01191c31f061a547da80231246523a011c1c31246008a030c0210096002400380610cf21a0404a866305f20cb204ac00700c21a040108f830012113c1598095037e13f43498d072a0a2e7a04ac00700c219e400480211f06113c30e82b30d0202543308f83089e248c280844908a22e7a04ac04b01273b8c196406180423e0c00480070d2a0cac3308fb50566140c0df81c3113a13fa011c3590c760b74af985050222013c142888880430dfc004800700420cac56e86950b7e0c4433c96250b2207ac771806b009a013c033970f0a02205c2458821247a35142974021800e0cb43498007065a1984331802116221d4428f84ff0e0a17047a18fe32cee54cc2f983ef28be48dcacd881f27ce015c0498491205a3b940f182bf00c2403c8198fc31f723f4477d8147078a0802010c007012a064c19686610cc600247da82b3056e049c0928ff100420714b8780b709fe10ac06285e90bda40f410f8bc31d3e40b481983c70292008a062cfe30d2e0a8205bcccd052e))) (q (q (ReplayFast.packedGroup 6 0x348465888fb1a6d02de4c492b88127198c3c1409191361a4200ac6130c36185c0ea81ab002901960a48d1e808f32746b140219a5a050c68040198436085469e400b9a4232c40c38d128007001c000800b0032008400181c1240500860da816729390066003800b2e7216fc327800129c6006400184fb004251cc247814e8043013466a80c509ea169c20795331ab2529443181e30581000e3278002803300840e9400b8002001c05b81c1036a480c04980190016000400380b7036a01940268047091e0b3406c962080cb335406285770bae19a465a400b80020194263800a80cb000405b81390002019400c80b7037e06d40e08007008e123c166861d19c20b5456481030d2a30d45ea8b3c80cb000405b81b5000e01948b88cb480cb000405b80190272001c00080b7036a040c65a40198126024400080b70272001c00080b7036a332c0e984951546123c24c81bf032624f4166861d12820aec16a8149187a1a542eb85ed0bd2178c46f8bc314b65bc41e184ff12ca10ac7608593088a063c34e80650d761cf400c4091800202dc0da8007038206fc09c8b2d1ace332c0e984951546123c05982cd0c3a33844a082d5117e052411082a31dda09ac01986bc8007248c3eb82bc8003001c00080030b7e052c0b680f9061e480c37080910d024bb46ca416d80023e0c001800102965a84b5940f98002000c2df864f01f203dc05c85a72c2d03e6001864f00023e0c07c851f0296001cb9c85bf28e618d41bf848108fe14042158f4302da1a0424582df19a206042d3959b2a6607920c0c0b909ea0a5c7ab8ec71f422534873416da56e2bcc27a900281f3000c327800101f202e4233837f0a01052e003814b293a19e434081eb22be5624033887482cf193c33c86812afa051a0a5c5bf0c9e313433c95ab2c22362a001c0930005036607b82bb057a049c9768b1b004e533a001c37f000600040238dc50189000e1bf80030017001c8b8887d09fd000e1bf8003016e00049ee81c5008e001c0058103001232d2005c0470002000c05b93dd038a036424a848f032618741688b2700161a54081c5a509fe1704b3b400b8a3e288400540d9800e0af2037c06f1fce0bac7eb406f93321c343df82eb00dd031607b88a1017102de49980938c9a1a5469d403d80525552001c001000e024c00181bb13121f6c2c396112b56362c00391710d29000e0008093125e001c16095ab057a19447c1808f231a000cad385030a0a31b42fc93a509861fdc01e4093800256ac00080471986591c08b95a7012619342bd85832efd024e003809322e257ea049c4f50d2a4adca5291a909fd011e0038d1a80071274462815d16e90006001800703a60004010cda9199500665e184631aa63fec73f81871b9d00060038003187a1a5466580010bda237c2f481d3092a2a8c3268ccb03a6049c24c848f06fe5cec28184ff0856008400c81c5046a243422683de80430f1466581d300120b440e1892912ca011c5e18cd3006649ac7fd83fd030e3dd2000c0070006332c0e98001240600843428d788043000400180070042480a01ed5570be500861a38d268003001c0018ccb03a636a40038003000200f461e800719961a5432681d3092a2a8c15a8d670932123c8b8837f0c3a140c27f80b3059607144878853085611345f0895312323ee4010809316ce0d7473340939ff23fec05b402197c223d45518d6700423fec5b38d5502860a9201ec007187a1a54326801985b61854a4782bb05ae24f428181e1044e243c1074001800e000c00c80070006332c0e98c3d0d2a19340008009891e5042000c003000e30f434a864d12660dfc0e181930006001c4a08ccb187a1a540e984951ab62a8c27f80b308562cb44a0864d1ace332c0e98499091e187416880091dda000200cc681187900261b087188007001c081814b000616fcb9c84f50b4e00246d488c7045e00648af82c10942533c2c88dbc8033193c06c40098006052c0818da9000e5ce427a88c700120af48af82c123fa08c40fc84110fde060428040098c9e16fc27a85a701b1000e00381030296231c0b080090236043c24a93df028e064c01e829b012619448af915902ea15fc24c848f0452115416b82e1056a58bc37d89b1127a01ec03380df01fe54dc27f80b3006210ac1b581670032000c04f8321018a2b1c26d8acc80070f0c47a84551f8a03140b681b91bce373c0a18002837306e474c88fb1d1906e6aa2826f0d7e56fc791416d9fa609bc75140199c223abc7e28f2b1c1a402c0a1801882cf059c1b496350315059e464809f96c62d5c5ac932f16b9024e08780070b1e024c8b8869515e63624204409389ea169427a86690c9a175cb83403d800e040c0a58009021e051c9ef88c702c200f4328915f06964b3c2c38591022213fc0aa82b505da31c424c848f27625cec37d893d0596018473b85e703ce024c04f88a302ce0d746a54167919623642a788d080c35d4c080885d2d5d00f608793df118e163c0bf925d003a04440aa82ed007a13d432685a506fe0182088c2db05760b5c31c96c68013040c00381670372002460b86950bda225c2f48cb9078e19342d285d72b4608bc46389b105823f6c088915f02e61284ade859100ce5abc2a491e6822310ac16082bd197208bc47e88c702c2590c16586392b7a22f4b5783e10b22) (ReplayFast.packedGroup 6 0x144444205800a4892100c0052e7500ae002802a83d70014ad141e7800a56da0f2c00509210716002959a83730014a9941b3800a50420ccc0050981063e002939c83030014a27416d800a07aa0b3c005291905560029472829f00149f7414b800a46c2098c005098504560028592821b001430e410782c25802081d2cf002d040600287ac81f30c7c1ca40f7922e4704318407f863201fa076c00528cd039e33792430c5a282a06cc57f0b0e17ba06ac38503f103260b2963d17a1031667a8cb714b902de19a89c2815f167c2ce898e812f28bc20289fe812b1cec0524093a94223b2048c6250c3e454caf7408981120c94b144089947a0c9c540408586862d7a03fc04111b501f60b2891080e305a4024406f8c4a5d82032d0111efe0664750406180be35cc1a089ba80bf25cc19a897080ab0014169405386720cfc4dd4049863209d2010c31900e1005630a81148023010c55d400f845603e2005c04b1aad0016005800f2b4a0012007c00f0016079c002400f801600146bb92c6800b0014697400b8d9e0016005800500ce49b493b400b800a01a4033801d00da00840088015092a139c27991851b6a002c27c9735001d0056002802100ce00748c2800b0029004600280110043025c028804f009a184c30d851709aa342c76c8d49122900460108005003a0044a6d800a8043001428a8517102a2044403880d002a187c9a786270a9e135ca48400b800a01a4033806b00da162c003800b016e239a00acd03012e014402685150a2e1fd44088807101a153c02f400f8096014449580970a2a145c4088807101a003c3f84011802200143098add0f390046002809700f9003e2a784c4800b004400294e1001d0046002800f156a15e401081c4800b003c06a80050042086416040058b0215e400286630be2001433185150a3630e400882be800b003c00286130b02005401081b92a1a02440ea4021820e003a00ac5810af2172408385f2801f34cc002c00f000a03ec397926f2f69001602a8021000a003cbd680150091011e4cb89d9062a2712002c021001e079400a805300fa011c03f8021001e055411a8add0d2a018408680052e26243465240618b160c3c30985150a2e0b7c1028af32d4234547008d8480a7008400a800f00a6011c010800f0a2a146c03f800b299e03dc15d82011a410016002837b0c26145c28c8495021a21a46cc83de80ab1bc4007403981fe00e2029d7ad009303148b89620808f003c01085150a36533c1604021801e001c00a80470566008424a97ad0bda00141bd85151b722f7c5144047801e0084bd682bf001e03fc359803987b219da010c0150b0215e401086630bdd008600a800f026216042c585792b56014c2f74015859e003e0078613002a054c04a8048803345c49f54015802a003c00c80210a2a145c024849509c22c9c08180af0aa606cc02a97af00ca011c8d080ed007226344ef89dd13b61894921859b0a9e518a01cc0652f5e02bc0028039001601bc6964049803232aa010c5810af2533200cc5150a2e01240078015011203242bc86690bce5ce400c849512ba024c08085810b12186c0aa8239124a01840734019802a02242bc86690a2e145428d8c39000a0dec0498603002a0224064800b0b160c3c2bc86690bce145c28a97390366146c61c953707a2006464d898d2462262a00cc28b01b2002c0a5800500720b1416180210032348435386b5010903262bc86690a2a145c049953700f63d2a044c6130b0215e433185f5002235bc69c943d05b100560078613002a054c044809581fa4bcc397926d012902260448caa812b06c416d4089820e0052024ce6b29d2158a023c00500720dec28a8c5f008e059c0c782e5054a0124bd0408599623094044406f92ba01ba02ac2b500a901fe73e813080ab00141bd851502d9005669c80150b162b748af8af31a41005600784950af2160400780150be6138469c8007000a0acc03282b70302011c59380af1a8a0fec1c040159a72003c2f380150b16014e56e8d06802b00141bd85890af2351473e8424801f1acc007941f0029003e00785790b02086c2f9821900a9003e00786630d6616042bc8dc100a617c406480110129003e00786b30b0215e46e0807f2b4a17ca03fc8d51911003e00782bd001e089c0a785790b0217cc02acb270189003e35982270c2608a4007952117ca0b6a007c6b3044e08a4a608db7000e001401c86130b02186c30b85790be6014c593800f00aa3414430886f010a36fc03f83fb0d4e1ad40558cb0845306e4002837b0b0214542bc815d05622b7434a8dc10be6139caa6841718c1089e35983dd191208b428b851500a654dc9624015a48e0052083d4e91cd6322200cc019020e34fa10dc5150a3630e41604219829e0af210ac3351395080611a8af32c3e0aaa0f7ccd1130a25c418c897280ff084403f8d6083cf16042bc8ade83cb5eb415d41c58b0217ca0dcc5790b0217c20c7c25704b632ca0c0c00506f6145402497a1100905b668c8b3b193e0b92062c0050a2a03120b3c0050a2a32fc6a188f91b09039e26884fe815f34740738cb08113001404480af1a2d053e002837b0af2146c11895bc829734ac0758d1c82070edc00240f985862ffa023c047193a086c6a0406580ca34b206cc005077e0f046d640938a2a146c04940c59a32)) (q (ReplayFast.packedGroup 6 0x125c35f87171e0d003685481af213a34a41da8f4d034a3aec0c9909b0d8a10241dc800d0781102e1ec83d5079e1b121efc26f23ee22021cfc3b51e9a042409686d50d92058455a839f07bd10264a581af2151101e7358fe8873f0e7c59390a687eb558439b43b583aa06ac854414d829a0ed20d3c1a704d10ef611283bc87cf540c99b8ebb1a5210aca9443dfa8163c1a1e1c43d266d0f0624b8f06877f0414a0d9564876f169410241b793de2fcc18b81b7185e0edc3e18191186d06de5f982f1036d0ede19a867523da48442dc8c3f1852484c5b443a58b4e170495b81b925d90e5618f83190fd10e4e01492ec80a7014c4e7833f0662278a1c1d55f0f3d09862cf83812bc209821b0c6b910590d7602692cc845711f4115435bacd20aea1a0c00714450ae602182b885e70fa42cf864b0f621dfa15cc2b909f60bcc64c8c8318360c641cb8a2685e713e41798c5318b62fec03889f883fb33fc0fe8d1085e713ec11d869505e6001c6c483171ed90bce51289d906320bea15cc4f909f6187c0218c5b1902326460c83e71449080618f91810486316417e91dd2f11060e19b920c81ef30bc4f3818318660d6c15c81d517da30cc54280f718620cac281820120090ae60c18c3306b618945f689e7057213d4195961d16ca0ce4b6d87cb0d46450c57b42b991e22fb46188695064a43c4003913883070ae40ea818313ce000c81d418393ce0ae454281d517da060c1798c3106821e945b242f3a72e001ca434183830616fc00191f92c7e0bca0c1c3410cc62d941a9818286b72fb461689e7174a1ff4615434197da16fc13386930b4a0d04a4f8ba50662216441489e705a6075444f909503460e7a1a0c6350d12000c4f342f398622e94617861f17da2d94198824713ce202461542b993ce56d4136c007001d060e5f6818313ce08061908af68307064c5f6818303aa3fe20c1c333066e2e94b0f8b6482931ef435187b90e06098498f8362819726944d689b5014a26e44d789a3004226dc06589a90c9a0cd417f875d23ba08ec4d5928b232e269c1c884f3103d032e4d180a5137226bc06589ab0042010c4db40cb934602944dc8335135e0bfc8ee9746814b268c99680cb135a052410089a907d202944b784fb135611dc4d2818303db0c6497f84e8814b032c0a48681135a02944d1819303d9080606581490d0226b405289a3112625bc0f6c17b0682269419986868293032c0a481838d2626da0a4c9ad13464cb44d283190cb21ec402095b512dd032e05289a3135a5acca2b40c788ee24fa054c3670e521c9c38d91451cf1010e326823a804721b4001400f800621b40638003008649bc10093eb035606bc0d894e924da03f4065800f2e7213ec27e84f5015202cc722908721ce0ad482b8022801f1a54326800f2db1032eb598d47176e17dc64884f51c45031e001804324de08040d881a5240606ac0d78af30c9a5ce4b6c94e924da03f4007c0c7047613fc2e09753001e0b7c30a86392a6e032c15a84990df5032e1608233093d003e165800f091e0b048d0852b0ab9031e2e180cb051e08241658863001d010e00193eb0362069490181af0326010c57980a902a646b427a81ec8153000c0d284f50305010e0018201035606bc0d281b103260e54063804329c20af2021c39501665b6400181b1034a06ac0d7819300862ad415e4043a7d6480c0548043030e05246eb8dcb0e8e374a0a4c08b02920e4c716822106c21c24133818985760784088414981160d6c179826d172a2e7426d8e2e80873adc0218dfb1b9a37f46fa835b02922ca2021ceb70066010c7438e891cda3a041ad81491dda011442b40438066010c0c489211f163c847d483c506c2050442b4189810e06241ad826d1dce126432e8ce884db09b4110870881534fac5b783830572054c0ed83b7015237dc7cd8f8704b60d7424c8cad15cd02a60c383a51c561b6413686c101510ede74181871ba90e9617981871c5637ac71e835d021238cc09640c7ae725b649f580c71f2a38dc75e8b6f215a038455a94e1216241ec24c88f304da13fc85794fd08560ff48a840c7adb219341d280c7057a123c49e40c783b6037c8d6973907820b5c15d855d04ce13fc21583b7018e39d474287471d61031e06386c3077d0f060a481411ea90efe3e08f8928023d121dbcf531f3e361c76143a582a60af21cacc1d00050e4e7168ded1bae343471443839c72061c7cb4201800606c40d29203285613ec25a847d040208ec34a8af31b110e062cf865686ff18b48e68477247d0d3e0378a110c5228da1a5c5a705161bfa1a0c16902d625ba181c61f292501f655489cf00fa2f4a180c3f901a60fd217cca1d140628cc78b8a1085b30cd416c42e990d60e9401842d9867e2d6216ad2cf18090b4e2df96e685a30c4c33442cf942e1cec4d6400982ca05a45364005800a0022166c0051a490a9600285d28003001400042a3800a3fd2001c00500050a860028b1082df00140b74299800a0c0205ac00501690a4e002840a8517001434d4287800a3a42142c00508450a060028d7484fb0014433427b800a59da13ac0052c8509ae002829284d300144914257800a5c1a129c0050fad08ee002837e845f00149a540d7800a035a116c005059908ae002885480b3001402c4229800a09ea113c00522d1086e00295b88433) (q (ReplayFast.packedGroup 6 0x1f941a383450fa64ae40ec400b8fd2002c18a87d880170bc402d801f003a002c40c835506a61f4c0bb81d8801720443f4862500160b840bf85df019505fe3f4805b06a24cc43e9400b80b6002c3f083510fa657a43fc400b8c4a1fa40bf800b102a013c02696db0f86475416e87f522e21fb494587f882ff1fa402d832f062605fc15587e506aa0d4440c80cb0b72091c971885f0fb10aae1a3805a82ff016c00f801d231205fc40841d98fb21fa4033804b009a01ac06582ab053e16620bfc04d0fa6012c2a8805b02fe20643408b8a82ff002c40a87d306561f94189805b065e4f2c3e1871b25de1fe202dc05b003e0074436817f00960134245970f0fa5016e034806703b61fa402d87d324825c3c0b087f91022076440c86250802152c3f84401809e1bdc27c80cb10721fd21efc5b70f3507662e284fb09fa20343ff87f50fe218bc26d8f1680b7012c026819303b21004245400b80b6012c026886d00160e543e9400b90da002c40c805b009601341f381c7248220340b0832f0c564e0c3fc4395a572154202dc3df0fa6101c3f8839500b5101e005881907ce203492184090f85016e005805a872b002c40c92cf0ff21f941ca8d9087bf0144027840707be2032203c00b1032490c3e18407081348f43f696bb0ff1101e00581930a0910060c992b887cf014402783df8b7a337a005c00b0ca656d41ef400b8ca61ffc1ef85c5101a002c3fa862f09fa1fe43f883991022136c4a143df80d2019c0ed87d32572012c02683de801701a403381db003e0074025804d00161f4c0bc83df89162e2c56e85508017007c00e8193107e13ec0bf800a83db0fa4300860d03d90f565d68bc517ce23345e743c1999a0a5c15543b989b64a2c3b592190eb21dd43ab9196876b11f424984ce87471884515439f821e095a1cec1d520090d6e38e87c71cf10c360f7960312e507c60ea8db0837306e40c6404783e227144cb8243008e276402181dd0666005c503830d25ea284c48588eb13d507c60218017061a0d6c0f88a2686b70c3476689d90086284c18680170cda140c1f289970b42281c0ee833b222218b46e3876506b50e062d2866686b70d144d742b985720d6a186c64d061a0db611d801686b74b3c4e2430d8d2601241868a130c9a289c1ad917113d60f941b6890b138a4ea4a3b823b140d0db64ec8049061a284c1ad917113d6289c2ba89170f86475494084770202281a1adca270626198caf4877913890c3634980490aea05ec0b08a13144e1894478866309e627ac1f28e5926a50a3e2a882691df9084e0018f7e80930124559821314f2291c2df86352c7e44ec3448a57065e483c558421383aa000c4be4049948e0124532857504262ac41478aab06b6295c4be83270c3e19441488aad0b620c3411d8a9a86b7291c91d8a78851f291c4be821315620c9c2ba859f051e295c2dc9586851f168c523897d04262ac419385750c3e19b41c087b1228a1ee43a0859f0092299410283e10d2a0a3c2c296f12602117c1bd840115110a3e2ad92431559084e2ba8a4714f20a3c1ad821314ad0d6e312897d10765b6c3e388870e0659e4544428f8092299453c8a4712fa0c843128aab0b36084c52b823f053e5b6c8a487c705c20cac137c70306b5084e024971f14c9080e23e816c813b07540014049813a2ac4178890b1542012453c409d85e2291c336864d14f2027411d890b154212bc54d41f186925bea0eec01712f906660cc91f4828b07c408e400d9fd200340ea408b8a7e112ca17400d801a3fa202dc42b09fd01562478054801b064c1da8f4d215206940d781b11f263aec84a8109011641c4137800d0d7e1b5c37c884329ea084c8408f07056a4142006c193076a3d3485481af034a3e4c0d89095001a022c838805b2146056c75d826f094a53f469495412139016e75d826f094a050c2538ea721361b6c36c86fd0d8253f402d8d290406427429a95c08117022c0a281dd2145022e0458267001a0ed47a690a9034a3e4c08481af1d76064c14790a30286129c84d83cd213a34a4aad428f80f64b1a045d0a9036242540d78ebb034a3e4c20381452146022c107853503ba0f641ea83cf051d07760ad800d094a139a045c1452146056c00684a5076a3d3485481a51f2604240d78ebb008a064c01781dd03c2414401b820b1756426c273808b07b20f5484e90972a5a0db4986428fa136427484b836d0739051685481a51f260ed47a681090326050cab4800d094a0ed47a684a7213642a40d28f93035e101c0c986c1051e53a40d88145109e13fa147cebb085610f47a08d2921390516017820b075d030e1e88b350a8618da006d0a9034a3e4c0d78ebb01160ed47a68109036242540c9800d214604b436c86c1051e4274694952d2a5e53f4061909b20e2099c2158145073e30ec14785f6873f0f441d190ab0aba4f5c8284145a15206947c98193076a3d34084800d214604b436a828f213a05140d78ebb0db21b040458d2901861184215952d21361bd41f394e9212e428c1d5836b06e50a3e8548193034a3e4c006839f2145003685481a5036242540d78ebb080e064c0ad840b001a03f40418beb20e20a3c1ef400d832642a40d281af08163e4c0d883b51e9a101c84e800d00a212ccaac8e350772425c1fe80f70b524bd41888d0715e6422a1dcc4b307ce) (ReplayFast.packedGroup 6 0x2d42161cb4d0c4a187c5a2934108ea032c0488a5105862d242cb934f23b21ec45a0914509f2490cb1b83a08587032c5a282c30d4a0c9c55f42c3969a581c9218b412daa0e82156c185200909be1d0833513b9017602e8da304dd09f616182ba84df01745298a8284c311843b3424581e609f20e9c31d048609820b8cbb707365e6a0a8c6010bf60c54a38410ba59e017a055c15103a5017e02f898502161ec48bc91450156261c0b8830d12e107ee2dc975c82e3017c4c280ab130e042c3d8914502e2032cbb1897282e3017c4c280ab130e042c3d8914524860a444c0405f92da25cc024864d0156261c02f831512e208ec4c1971f12f20d3c065935b2db5017e02f89750b4225cc32680ab130e05c44b8832b2e3e08ec065834f2db60a7c11f91490f8e0b84137417180be25d44b9864d0156261c0b885b1130224f423a843712f505c6121805f12ea1684055898712e60cd494783e512f5017e055898702e252b402f864d009205dc4c1823b12f24f2c3e287590e6a25ec8cb925f07221534b798e0082e305c44bf81fb0bfe02ac4c38983048a16e42d880cb2d062602122c9750156261c4bd928122e6100a0fdc17712fe05c63108982821725cc3c7896c815725cc052c0a508161032052c6350156042c1a980a4821725b44b9840b130a260c41687bd0d46187c31a80ab065e08fc14f826106c607a417083490f5502ae0b8951b09ee02ac4c0840b130a25b42cf804912f6196c3db875912f2260c67d9775232d02ae0b8951b09ee25e44bd840b130a25b42cf865b0f6e11dc32280ab0c1e187c4c140ab82e2546c27b89790c5e102c4c2896d0b3e01244bd865b0f721c0c3dd86a10f6248643ca85732ed20fb41f5856d08ee13ac3c488cd12ea1f343e8810b048a0ab434c81550d6e005405581fb04c614ec14d854d1b3909160b0897104830e540b64171881626144b6859f0c8a1f343e88977082a26044bd948307d2196c2ff847908f61ee43d882f32ca24864122824102e213b220ad4390c9e104611d8500881f0a7cb2b9250881b2614191896c851b187c146440b8c6a012434985bf0d160cbca5c92f5062625d44bd804312f24a2c3b5877124321cd492987751306136c4b6850908be528c45b89710a9a090c17b860124bd0ba623a927a8003000417440938002024a01cc00100710e6e000839a8813000465443f380022f8a1f3c0011dc90ee60008b1a87470004789439580023b8a1bbc0010ac10d760008dae843300043734201800233720e9c001108d073e0008812836b00040e7418f800208620bbc001110d05be0008882826b00042214083800221d2036c00110e501a6000879880cf0004432405b8002218a018c00100610146000808280970004a4e89b3026a000c32786810cf205b42d3804b02ee11d434985bf02fe457c0e2811506220c4c28083e107e60ddc0b081b502de106c16f8051014a07ec105806b00d218a402d806713a5016e03685bb00b61dcc50a417f800221d40b64135800252744d9867903aa491c09a4177800221d40e280170a0101b631494770ed61d6439a8785232e016c1c885470a9a497c21783a280d328645148a3500d22672035ce8b09b628645148a3500d327fc2cd86a880a32814507805113e9019e4c88a0113fa27ec2a7836080b728c450b80519af6520a025c00102da16fc327883f009621c2027c633031d0136003868e80971214011c1eb02f1007e26d93d8803b530c27683e501ed002e0b48200800321b40bb8653001601a4033801f003a0134035806d00a2016c0bc88e7004648f427a80010016012c02692411b3e0cbc93088c317ae22d2011c051003a007c0bc8023009e05fc8c591f709fd05fe0bb806700d201ac028800b00da239c00e801f02f2012c02692411b3e482c028832f00b605840bb88c30c0e22e202dc02300a205dc005806900ce012c026806b00da016c473817f1b3e482c470417f83a6002a02dd2b900a3002c025804d00a200040e340518016012c026805100b6012c027929d004605dc005806900ce01ac036884b104221146b6882680a3002c025804d00a2016e000855080a30f9c0118177001601a4033806b00da212c4208825108a16c418f96ef1039008e011806900ce076cb7e835d0b8a0144025804d072a071c2a8805b0092210442284db223e20bc0bf83b9106d0e560348067003e0074025804d00d601b40bc8cbb11cd09c6059804882ef012c026817710da008c1388395109109c6011800b10da05dc46e804b009a49040e3816104e225ac1a383e706a222bc4ab889912c20c5c31380a084e356d4011c0230015074e026800082ef1024005801f03a60074138817700ce01a40e8804b009a00042a88827104a20dc18b816912763dc2204c00b003e074c00e827102ee019c03481d1009601340008551104a20dc0b48f7c84e3019c034806b03a601b4473800b00960134011886d038d074e005804d03a621b400083472481074e138840900ce002c03481d1000616949b3832b00ce002c03481d10c9a007c00e804b009a01ac0bc81d3061e154400284a108e2209a204c32b2572480a138c06900ce01ac036827080b7012c026805a880f44cc7b491248803010c28142dda2ee19ba155c62d2d95076611f85b482ff48f4415405b838e1544419400b80d2019c0ed805b0016))))) (q (q (q (ReplayFast.packedGroup 6 0x53ac4a7880b0e963924687844d001a42e407490e104425ee20d2d2472011037e133900901be0ae47ad80ad1e1e041409f83271d9207540c981a51f4a06f4a7e4327835e552206fc0df20110a7601a956681bf050c87280df01ca5a540d78ec88287569480440bd815a3c3c15c93e51eb502b68048327076a402415c8f5b07723e941e180df01f603bc07a800d1d9239240ca83f321da050c1e28425085610b4870933721ba0f3c36a86d90d6a1b0405e80ad053a53f21e7c3b91f4a0f0c80480ef1d920fcc87682b91eb6050c1e74425857225347ad43f3892a43c21e7c109032a04aa1e1d4df20110ee6804924721e50ed66c4823a87270f0c86e42b9857243ca0dec1bd0d7d0e266878fa4864f2ad487240b7816e287215cd6992011080e85c821d0406416a13cc0672ce1080e85c8217044a41d448f90f48377149c61c409382e606ec04940b1816201ec03b8203064e139a101c0b104f2119c21583fb01be1944326832d15e636046bf8cc1078a118c691874d01de075435d820319c509e6328864d01ea0ae2058c27912b63e0c31f83ef08ce5abc327864d071213e4058977a87131944326959305730cb45798d2284f30ae430c803d093e0e1c13c88d50ac509e613c922e8573119c2c1857b05720c9c1e780b123ce0ebc2f983932d510c9e15c84670c2215ec25d84b30c7e57fc1da96a68573119c326892d103e3e0c6f840b1a3ce55549fd96a8807b0fbc1c69301057202c430c849f2d52119c31f8f83064e5abc8c284b3007902c61c680b100ee5aa49a381c481630e342d59301211202c41ed846900a102c6980855f071a16acb53916103ea0ae4844805101620fcc193c5ab2d4e3e0c1f782971b1a18fa15cc2b909e616ac1c69089091e0e24b54863f024e0ee429192452826043433c869485730e3458440d5805e0352101c1932a8907762528270808327640ee8425132e01045138575064e20b2023c9d903ba0cdc0208a270b7210942ba861f0c4a13344cb40418406281c4ec842500822714023804b2d9e27ac4668a12840701044e2863304050106020822b13b2109418c81dd144e57a4509404193b2109418c804083bb01240ee8443057215d2221c1dd00924b3c22280cb138a110c51381dd0092276419a83511b1e08ea222c443144e27142128939132d110eada804883f707ec3909704887f05541a4808322bd10960238a24881710641374375883227b2139c93d0832075c3c383f906ea5792131d3690f29029626d861f094a029418993d50f6e1d6439a925f0a9a098cbce86392b0a0e448cb8a1c84c7136c25280a506264f543db87350c3e497c2a68263260227ca131c4db094a029418988cd143902964f180a506462682052c6530d2a43b4a159008808307742ba89d90c3e265c12193430f6245e49248a12804328341318a0f1382275418c8021142228149ea87b10816486418c8041084a0292131c021142227544e08263019609cc4fa889300be264c264816b1409098e0108aaf142100860108a0c812b0cd412183152dbd0086010809501ee10fc4c94095812a27040108a050c8e0f94401805f088627d413189930196168412183f91416144c2d8914d24850256222809484c7098c4c94445a95a00863368a07140a283c34a80210889025607b8443012a27d2222c66d0a06075482140218c4a187c9c2816113aa00844e09601019616e419c84cd132502565028445141e472c9218403141616e404a4445940a0f944ea844900be10540b089590b721112224ca05140e0fec19d891705fe1f1c8ee80f708862814336801d02c2112420a850303aa410c81d950d061e264c125826301951126940860913ea27049ca805f1326168413182430e86111606585b107f2282a221c5e5140d10fe50289d50c8e45c4189832b13820cd41ad82430ad64f2c3c087c30e360bdc30081771412166c21c89f50b6e5a1221cc4f30b82119c1f78cef0ea21bfa131ca0513aa01bc19c8263141205dc8a780f684c727d42dc806f0cde1f1c4ea87070672494405d829f047e1c0c33685110b3628143a180f72586140c0c99405114a098a139c9d50b7e1a4c2d2899305a209ccb5a80a484e7275414f8273140910be4728092884b224c502927b13e9108e195961c883b140c821439586920e52200d4790801106ea2a81da882f0a7c4d04395872a03b220ac32b06150fb681d921720090ca619486df0e210f8e0b28c9680eb5a4424c807487ab58fc3d28693082a13dcb4583d507da0fec6fc8bbd14da2f441f188e3139910563d283d5082a0fb43498bc7269a2f4220ac69317cd0fb63d283d50d262f6a1eac3ed07aa193c11d8bc087db58fc20a84f7082e2e741f68bba882f105427b841726fa1eec350841b22de2e4a20dd37d0f6248641f68bb507ca13b40b289be882f1054b458a6b26fa1eec350963f09ee45bc530441587aa2efc1ea8bc526fa1ec490c9281081711d40aa43d5882a102c20b832527861eec35084a50ca60fec99f83d4882f10545cd89ca882b271425280b3081b0754001963e88172e745cd8b9887db45bc6d38777064a5aec4e143eb8c3e136c96b42c3968a032c1618b43168e11dc5a684db0c524c1428586e314a21ddc5a891d524f6224c5a04327a382245a186c6330d1213ec04e42c38586010c5a742f389ee1dba161c2c30456) (ReplayFast.packedGroup 6 0x265450c861f270e1edc39a864f047605540258a05091e0cb431484db26be0af2058c10b016206bc0ca89a1008228dc30f93870f721ec490c859f0ca2278c19181bf045e032c11f91bf140602940e2816f142106fe1f08795037308ec50841af89e6042c51c8195809602c6085804109e602c451c8195004228d431484db035e017c4498a012e8e3c5c4a1876b14620e4439a97370a8e28ac2a6862124bd06be26d89cd02d645d4a61419589e602c4085822b147102c6324810b008213cc05881af032a1d7c4d08a37140606e42cf824327aa0fa40de85fd00be1ee4b288a1101961e1c5194195835e02c402081950b3e0c740df8021039229a49ea41c980421aa44ff41bf8376229c02f4195835e02c4020899d132206f40ca8992837b187c14694a70a9a4c046bd41958b7e5a8c02f8195131906be058810b1316273c4df822b00425d1c8ee87bb0f1e26ea058c10b09e606bc05889cb0c3e4e1c3dd8041139606f400f8020837b042c11589ce816313cc08581af008206ec02f8893146e0294508847d09f204dc058823a8377090c18e816b2302177417e91dd0c021eec3bf41af9342262c449805f02f605ac0d741b982d64f548c087b1243217720d7caf3065a07547b8419b8ca216e42d885b70196285c4fb85a70f4d042e08581a7035e167c0dd80cb033647640dc89cb13fe194412581c48373167c8ec86250c3e44b40dc93850b6205849e989bf0e6600820cdc1bb0196270c50c83450c4a187c9c387b70f621cd48a295f7033506ee2dc81bb037228620ddc5b90372272c0dd85fb2d2646ca0ddc5b9037252cc9c38a0d0f624b3c8a293a700bd06e630f8947080506be4ca899d1316189430f912d22a647444c98161259e4eb49e9805f1af63954065410b89e6069c0858a3509e6273450d80410ca206b411d8a0e835b007c17f410b89e6069c4e68041146a06b4065810b0b72283c9ad8402835b13cc51a832f034e27343288a1b049607145008311035305841ef410b81960d0c08541a789e60bc433681a7065a1a5401a41a789e60bc457941a58c5a11dc99e87b10cb615942b3932a8337490c50b41978c7601b20cac1ed26f50626449805e82c7140c73d41598b6e0e641bf414d842a28da0a2c045028706840ea41418d1a13f4b7c413f83660af206dc0db0b82052a097c3fb0039047e0da8300823b0b4457940618cda0182084c5e3051503160628950820b06d40ff40e98c42479202ec66d00b903960f581b881af0fc4a3240c98456005a008c033002100ae1928396804b009401540bda942587c64640ad87160ddcb78408ba68e0a62004c0c9001101167c18045017a3df2022c0451996001c81d4045808a022c0778153035a0742022c045029a022c0228d3101ca09a2022c04501160acc05680bd1e6a403cbbc8fe30e8e3fc205ec0d7011501160458ccb017a069c02240bd999e061c6c14045817a02b4022827f031102f66b88cca808b2c8c05e8045030e336486940ad811602b406bc153035102b60568ccb01ae3cd4072c1bf2075035e0948007039102b60458ccb05663fc415b8fc3043a3f4469880ad04d2332479a8109108655fc06b86db10361bf437981df0bd240f206fc8f702d2058c52240ad811640fc6e18e5f030e02b415981a71eca054c09491ad1dfd02f605e8dee81af04240a0895f108502f60c38f5680130024553408b889e022c0ea844e811706bc48440459bde38c46ff8e4f0e8e38fa01ad009006a36240228ec901ca038407190e51c92422c031c5d9052501167c180351b12392407490e521e606bc220921501ad00d615c8f5b015a3c3c082813f023e02f487682b91eb6047425390e1094a018c87290f3078a02b4787813f006a01146c486cd0d5a037c85c83bf042e0884112905b20ea422c87a81e10a862cd404581bb227a09dc08a40df85723d6c02280ad1e1e00d409f80bd21da018c87283c50d9a1ab436386d3023a129c87084a521e64024937800d044643d40a194f480c74024031812f01be43841e680bd21da0ae47ad80ad1e1e041409f80fd08e60fec08e84a509b24cdc1d590dd06d60df439286d1023d037e09780bd21da0ae47ad80ad1e1e041409f8045077643cc14e900901fa037c86e814502b20fec214415981fa11cc0079214828b02f487682b91eb6129c1dd80ad1e1e041409f8761289205141fd85572e1643d2097c2b9017a43b47ad815921c2129c21580ad1e1e04bc80480fd020a04fc022829d01be43741fa83f682b310f4879412f80c602f409790ec81bf0f4c06f412f89b2047206fc211040605640284063817a43b415c8f5b00c6047487984a721c2037c80480ad1e1e4fe4448838881bf0ae487990091d923d6c06f811d03ba018a08ec2b91eb602b47878105027e557c097406380c60ae47ad80ad10fe3c3a031c0bd21da0ae47ad80ad1e1e041409f8045094a43cc25390e1023a1b34031952729fe0e4c872406385723d6c0568f0f020a04fc08e86d10eaa02f487684a721c243cc2528d8900c6139480493e5032a42e4b748221042e0f4484590752336030c13b82a4832b064c0a190f5044612f4845414385723d6c1e889271d92037e0cd943d21b102f687981a520123e9406f814321ca02b4787815b032a02f4a0f8d0e832b0ae47ad80ad1e1e041409f8045032606540cb8ec921b2)) (q (ReplayFast.packedGroup 6 0x142c3903b2086198c8af817a800b40ec82186630c9a19fc2e085d70b8617449888359000a023c0bc811703660352002d0432c3e17042eb85d12622193481d8357000a035203ac1d500ea563c0d1877880eb07bc0ea94e91cd61934b0492cf068e0c2c1848d7d085e050c2c38591017a11640349753010624f4a17856303ba01d20f6c1690efa3eda0f3d14d2c0d078e11d80f683bf329c3e3924283a3410c9f58e6083930c6c0c840e58b9e03920dad6ff057d05be0c981d50006552a03fd1812d5a15a403f4121a67e1ecc318411188ee1b8a079c16506764d4a071cb6327962d7a06dc1f7015a014206bc0d7293a346a06bd4a32086000c04fc0b109e9024e0da80f127fa12848af408181265874040843f06120d1c1859209049e079c472809f1a3605c40cf8110813f079c040979b07b6093ca5181010ca213d40418467040224f41d840938102024c82180fd2306576c15e4093820210fc2814081887e07bc08080811a36027c4c4824f04a20c2c0b9809309fe10f41d18499070a0af473982c0813f10fc0808503010307bc2f085e70bda07440908081013e03562388ff3206a41047f2863d11ae234c07182ea813f194496980f3040a036a040c43f0d2a105421f81ef0202020468d846b08ce11b4b0e812105760af42f085ed0baa117c328816103d605cc00b8127093201440f98031031e0e8c183839105060e9c0e6812908e2027c06a9259003903566088c01095a303a040c121057617842f385d50202194418581eb06120d1c127842f01aa016c0408079040e0ec406b847281c7038c750412183de10fc3288d1b024205bc24781250366051c901416f8616048421f81ef1a361944087816f091e1264184830703920a0c11681cc824310fc34a85e10bce175432882c10462048420a81eb02e607b40f1830882df10fc0f78d1b0d2a19440ef82a2824317842ea8651050e10fc34a81ef0242480c7da8245058a05ba090c5d50ca20a1c21f81d103de040434a85e70bda246c0ff8b2d1e7e026409041ffa5a60edc6a641ef81fa2ad493682bc83db0354018412191fe3bf48208fe5206a088c1e4812083cf03fc0da84a081ab0354ade41df8afe1f7a0e8c3d903a20af40ae86510476139a0eec0d506f10746328823b19c907262c88251049e08620dac2350ca904de17682ef00a103e62dc85b1019609cc4ee40c98d2a2bcc01a40c5a67e008205cc20b00b502261968034808f0134023804f8c9a0db2023c04d0aea032434a81031812306c60c861f008e2fc4a5991db2606300c5fd87b1036a45145ad8f1505e9011e5cc8c1b1832011c5ad8351009e45844ec8017063e470c1588034809f30645cc861f1826165c07c89d8808f187c19f82471012011a026c04d14fe189453b804f14ea11dc0248c650dc5013e0268a7f0c4a29dc0218a810c3e4e1408080c4809b2a0c0278a810d26075402f804d20720c34632404f8c9e013c0248a7703a229fa026c04901722a0453b804d1506017c0ea8089034a36443528a7514e6490c23e8a7d000604da05cca77009a2a0c32680b909e645c453f805f03aa000c0e48fb307be05ec18281c514e507260b08779018902e602f81d5000640ec0e481d500be000c3268663090e12541ab80b9044e0a5a0e4c05f03aa000c821404d8392169434994792e724bd424a805f03aa0b4c954936d009907460e8854d0519072654081dd0a9a072453d8623269e1edc39a81df14ea497c53f41df94ee2a040e48a7b269e1ec490c87b70e6a165c0ee854d09ae29fc18180e90c0a29f493d82f314e507260ee854d1502135c53b855b14fe29f4146862714ea119423e86330391077632781dd009f013c53a41dd950229fc0e8ca77051a4bf4538930114f64d3c2a787b714fa1d64bc985468113022402f41c982da07ba0dfc09d00bd06be126826b03ce0a52042c0851845066e21583ad1dad0656110821720d905f60c98d351efe0ab4147416f8aa2017a085c16f1342042c0589479133e05f44c8899d008206f4115899282fb16fc32795ff2d56224c27b808b03aa010414b8e8b206505be0b782e502fa05dc4cf417d816205bc172838d161226444ce86252e6e266c980854d0c3e581c20287c513261cd423e933a82df267428e80b1032a264458495ff2d56207c1bd816f131622f40cd899f0ea226346ce83350a9a015c7b5817d0801066e9c6898c82df02c40ca899116120e1c40f96ab0b820fbc28e85a70ca204540b7808b0106042403c8d9d0ac615040864195808216dc4ce86210216100c3e287c30eb21cd434f934f133e19340ca823b132506568cb878524be0e443cb899a82df0e94b55410b8216287450c899502de119c05883ef243a28542cd89d7032a0c4c19191711435065623383ef243a28542d3819513864d9c0cd958714350656310938d066a286c1ad8781087105be4ca89f7021628742db816f143645c402083131432275c31296070f8a1f0c3ac87350e36010c50284db065605dc4e18a1504860cd40a880e905ee497c50b860d0a9a18e485d84a882df26542cf89f7021628742db89d70646561c50c410b8162193ca3c8a1b021608ec502410b8082275c4ca86530216286430f882d0c52136c3db83610e6a1534321930105c2285415d854f23424a5c50b410b80960cb2058c0b1008213cc50d810b143a) (ReplayFast.packedGroup 6 0x32cae493b100a500fe2f5823700360cbc252801f007e5724197864d1ae6017c00a8563298a53a41eb83d1208613fc06996af0b22412caec8209081100fe32685eb003e006c15485a5065e010425283772912157c03e8d7300be04dc09982d705b609fc13b82090c2a04541f0803f015a13fc0c781230232491c0af84d7016e45d43ca40ad880e52dc0e6407dab96006a00fc01b065e4ec200dc01f0082006c50e8a1909b618b49ae401f803e01f200dc041003e12940d684db00364424a159014803706b402084db034e0bc40ab801f094a1a4c00d8663015a4354868808b09fd02b618a974305fe4774945812a811717042d2864d28561254666829709260af416084870f160bbc032822d021a02b46e095bd05960f04760873f2bb2058a00dc1ad034e1a4c02084db02ae11dc00f84a50c9a5b6418981b709fe140c2e081930382440c14b808b2d56070c2f483c101a603ac945843700361db487f8e4f13420dc438183ff0486459a075c62908ee192409587eb13e60dd412182ff0ce616c4350875d0f8a4b8c0a8873501d6183a0e1c5a50be63704aa9806515fa049c15f82330a89070634984a50082007c0d684db036e13fc2f6846b2206055c00f84a528561e2c6f041b7a20a50ac80841ad834e055c23b8649003e12944ce8315048601f41a78a370ad60d6c33984370f021f0c4f7871b05ee180497a80b102ee28a42cd81ad13fe0fa4bb541ad8c9a5aac2e0846707de0d2a0d3c1a71396055c0d3898b036e032c14f801f0082129426d81ad139e1a4c88483c1001906de0d38041139606dca3c81ad139d06de02081a7139606b44e783d5016226f20d3c15708ee010400f93b1065645649018693019605842758839243252a451b4157803e055c0d389bb06561abc90141a78082007c0ab928b13a201f44f182ff0eba18b401b898d0c92193433989df0f8e465c1c880b122e205dc40f831313b6075c4e9856b0b3603e4b4241578082477417f89e300fb1a4cb7b4037931a090c11f89bb01960cac8ac401f80fa00dc020815705fe007c4ef4037838201f4020815705fe47749458347006e04ac11f81b68257042c4c74037834e00dc18996d8806f069c03e815700820bfc8ee928b0c5a19cc3e38703006e07040c987cb0d461f0c38d87c50e6a1c1c3ae86a10256070c17b860b01d626741a880cb0b7220d420741c380824a2c32389cb137a465c1c8881f137e0fa42db81770f2614444e3412b8082055c03e82ff23ba4a2c095898b137a166c0bb89c6825701f4020815705fe47740d3928b0c5a19cc3e38703006e07040c987cb0d461f0c38d87c50e6a1d74350866d05ee03ac0c2899d02ee166c51440eb88ee12ac26d9197246604ac1b380eb0a1d00de3f587d50b5a4d9cb6c81770fc60c4c40082430b3600dc01982650fa905e626d92f502f1069e03e804102ae0bfc8ee928b0c5a070415584770dc60584336804109b610540c281a71395070603e804102ae0bfc8ee928b0d4219b4252850303825d1c28689ff08be27bc31f8cee83834cfc020415780fa18b4020866d094a26544eb8a1909b6055c065829f038207542818201078240d20e0c9d7132a01f4020862d0ce6286426d815701960a7c3e586a306ce26544eb8315068e270a0abc35113ae01045dc805e80fb01f450e815706aa0754349904282af01f450e8041094a1a040ab8a1909b60d4cb1883c1235a40e20abc68113ae2654006829f03e501f602084a503f207fc4f189a100fa032c14f8a3709b6081c27f8503036207040e1842b0326082c0f78fe10b8216946e084e702ae376a0f7c9e31342032c14f800d0326198c0f790851ce25d0c101420b8a0606c41e090332072140c33183470a0606c44f189cf2e864002103c9e31342032c14f82072c620f048d69034840f4284a158fe484073ad43588f46840307542818fe480fb07e40ff8351068a01f20ffc69306aa16941a4804103aa017c0b5866702aa272c26d8487207107e623b84eb0ee2494c0fc81ff13c626849b289ce83ff0d540ea817b1efe1a049db41f9869211dc27592190eea010499f8a3683ef198c81d416382c6017a0f9caaf019507be3268495090e04fa0eec4f32075075e0ea85052021000627c800082571804157925f0c8604ac1de86d8836f0d4406541b386420c5c5724199a4de17da0caca0314660e645084185975a05e60db8c4280ff05ac03f414b8a2616c43a1413b89e62fca092c5a10b69037631c84db0c4a0fe42e380cb0b72100c1bf87c507224c92063c54d0a9e031a06ac33506720b0a00ac273127a075c10681990029031e20c8c0c817b07ac8c640938c5e3c5a044caf3011101ce32c865b0bfe18042b4807305f9023e0b58319018e1ec497b85690ace13c203ccf831c3101960ae9552806356d434a4025a076410c331865f0c9a0c3ca2585870b22092c06e8093029653ac229807b00f201dc5338031005a0494160802503f22a4c1d74031a076410c331830f0b22161c22982510496512c17890050ca6193401880012a2a0e9c09d93ff058e3fcc63f8471032a0ca4173405da00a3bf40c28f7e800b410c002805d202219fc2e1835880bb40ec8218663000a023c5338f83200a0cbc032804d062e1a4c53785c300b900162c3903b2086198c05e9011000a0c3a05ed0430b0e40ec331948a811f))) (q (q (ReplayFast.packedGroup 6 0x308c00a864d005a53a401b8be902d213245c781c92d1a1ddc621850b2d92135c6318273020a328c1d88c79073213cc8914037865601d2016c0290d2600640088c23002a0c841f6401f80220064014869318460054190801e8053005400c94a3004e2fa40088c8502d2308c1c0968d09e6310a013c0110b4a0d0433440198aea0064607866d002a1694008802706260c6c3358b9d005207540268003005a0cbc17f91dd07c604ea016d159010a4042014c01900220054013831b173a108c5af85b90626303c014801100320054013831b068e2e72013c019004e006a014d20302c25c2416a402783aa009c5ce832b00ea491c0d89202804f303c008864d02d224040fd8c1f04e62d7a00dc01b002100660088015064200b400c8027179e108c5bf85b90672217c39391450ce9009e0088027000e0cd400c8015064200b40148c550152025414f8c3716fe13cc6d540298022009c0038019002a0c84016863f008631a43168763107a2dfc05396c9186d009e00c8011002a0c840169171186e003c053809518aa18fc723401980220054190802d0b4a0064003866b09e6003a00cc57500221ff400a80190702528c279801103a2029c5d640198022005419083ed004e0064008801506420fb403a85a50cd619b472380a709e60612013c0110aea005419083ed29d21ff42d2864d0656198c0a28027006e20f4150954f01ea18fc1408029177616f40cd40378022418445488ad0cda005405180a704be095412c8185214a57fc2f491ad24de52dc5dd9137043e04f489781df07921c8a013c32b0022005419083ed056e00dc013873f2a9e242201bc2b7065615d4008801506420fb43fe85a50c9a010ca158bc508422f343b18bbb058603941f3402d8022007e0ea801b80060fb200ac011002a006ca51869316722bfc5788b1f07ca010c589862d0dca03cc2dc8a4b08462b3200dc575163e004400d8b3906825ce200dc01f002100562d28011002a2c7c279936716722bc400d8574803f2bc400dc7fd15c10056349949d2d6600440ea80df02f6084a008c0150022010c4c94015802a004432681b90022010ca4f8020802b0054008864d0476275200ac66d0022010c0108a05065645c41a780f72e3e480406540118022277c00a801f0022278c4eb864900360cbc01b898d02ee00b44ed89d30a22166c1f485b703cd0056008801f13c6275c00d832f006e2634252864d13a225242d083e50eda4cac0a585b913ba0054065402d803e00444f189d700360104252864d02ee119c8b880b1038a276c5c4832b103e188403080dd23cd007e349801113ae006c1978041003e496c4ee862f13be136c78b89d30b96572200fc01100360cbc9d889e300c2193402980cb04e603e44dd89d70082129499580e707ca1f240bc93d880231694016801f0022006c19784a5001a00ec06585c30bea17c401f83db0796410c032823909fe491421e8038807f00341af832f094a53a473588792b4a0e6c9fa867111823d4201dc339082d00b600d801f094a5acc016403980764c8a016c32f03aa1ea4821401f80360cbc252801f0d2600b40ea850300be36c451b402d8d26007c008801b146e0ce419a85a50196272c0318531238a153404b401f8b4a1a4c00d804109b6004419784a50c9a007c2a685e70ba200e40298d730196017c0d78015007e198c03e80d32da63574b0691e72aaa015c0168533056e0dba03ec4a500fa28745198a03032a11dc2d9919e80fb01f400d403f80361934197803900a6032c00a8d7300be174402084db0c520044252803f0b220a5406982f900fb0cd413789c302b226fa01fc01b0c9a0cbc01c8053019600542f3804109b618a400884a5007e0cd413789c30b6205641bf84b9137d00feb6c864d065e014c06580151ae6017c2f389a1139e0be418a96d30116244cbca83d106be4ffc16590b28073006c197864d2e3e0cac01f401f8022006c197801f0656457c0408e26803f006c02084db0022014c06585c3083217cc22f801f143a28cc2188a031b3a58ac4f9401f89b618a420585b105b9004600d801f007216942f4801100c728dc03e82148023006c01c801f0bda17a432681090bae1694197804109b6004418986630656014c065841900c6268450e89cf1466090c04189f30b424a2c3b6876b0e061cd48b380e91459020eb558427287e280c1f084350eb61e12031c01b0072007c2f48053019610642f6864d0212169419a826f1386490c0ac87c3137e4754b1c928b1379004602084db003600e400f84a5069e17b42f4864d02120cbc03180531ae6032c154841900220cd408889c28023017cb6c834f008226844e782f914660c54069808b21c63b1472190eb010e5e741e38555238e004409e80da80c700e400d832f0c9a5c7c01fd15f2406032c0b0833913422874a61808322e21db449e89f3146616840ec40398d26007e00d84a5003e170c2de85c10b7e56ec06584ff07620ce40ca9124803f006c19795c9094a19342d2803f0bde018c00d832f0082007c08e80531ae60e0401a80cb00be0a9c01c80ab09b60532055c41901fe44d472d9133006613fcae0842b01a611ac8908ed506ba04dca0180e1027a430c74986be80731254249803901564c740da407d943228dc23b83390196106410293d3145e0f840b08769248500fe00d832f007e) (ReplayFast.packedGroup 6 0x2e4419289bc81b72e440138bad045603dc06d8ba881bb142c3bb91d50d3e098a06dc1211379035623b927b0ed61d6414691970f0a1eba016c0ab005a320c6088b2100221e3c3288c850f761a8411d933f18d5034e0039042806b02ac01a40a5807e029451b405187ba057402840c9a94a006a05ac5d70bc602d2018c0a900324012000c0010061027e000809e818f0004064400980020022035c00100d502de0008ae28167000456e40b180022a02056c0012c7902ae00086948153000419640a780022d82051c001153d02860008b78813300045de40978002314204ac001152d022e0008a588113000451a4087800231da042c0011571020e0008be680fb00045e340798002286a03ac001133d018e0008a0e80c300044e6405d8002278202bc001146101560008a0080a700044f8404f80022a9a023c00117a1010e0008abc807f000451c403b80022f6a01cc00114d900de0008ab6806700045c6402d8002321a014c0011515009e0008bae804b0004567401f8002293200dc00109e900660008af2802b175c2f181ea802300040444005856e5d62000c0010d26009a000c5a50022006400f801b0066170431f8001000a299c326839e800b00040128011003200cc31f85c10b4a001400d86690052007c3268fb504ae044c08b802d027e23f2000c019002200cc31f85a5003619a400f8f3f00360014185801b010200dc00c80330c7e1694335801f002a12548b88499000240d480f8e19205e136c1fe80f6800300140ba801b0066043c04085c100020d1ca504037809e0012019c00500360094014801f003200540279171002219348028317064200cc11d8b050e922c0a019c5e515aa2be40d48414805b0cbcb7a80d4804b009400d802d0032007c5338010805b009400d802d003e0064008805d0032007c0028f830396071c32680548037007c189801a805b007c00c903a804b007c00c903b003e006490b8015000a064c02380290022007c00c864d00660d5c012810f09e6126401b8081005a40bc80f874907fa078a01bc5a50cd200540148625003e006432682570b5e170c2e085d70ba219bc7f2931d200a1f1c12d82e515a62b9c5749727158100ce27995fa804b007c00c8e18800b007c00c8011004a013482180051efe40ec33183ed02fa061c03c402d95d60044afd932917dd0096014801f0032005401280492086245c3e191d503ee0044802917106422c641f18afa804b0014012402384762c32002c011003e006482185a50c9a40ec33184f32bf60d5c24a810f000a008a012c0150052007c00c904300223dfc01680df004a1d240b7903b1486198c0cb4025802a00a4312801f003200445228db1065602040be8bb909ae0092016c01f00220c8400d4029808600a400f8019002a1694326802d26ce0cac0198423006e00e457a8c0716c60c241859209047e093c0b0805b298613cc49e876d17ea04946104039865600448028321162e136c81a81dd092a1b841ab4037802230445908321200900ce0089005006630441908b208067004401b8321009a00cc60340378022293c58b803388ee136c982402d805a007c0088af517420c6c00d402d803e00440d9801a8053007c00c80111836320c59583210086005c1388165200a331c7bf401f802219340ea80290072007c00c8015002200b457a831b008650ac3968c06805b006400f8011006e06cc019864d005a1caa019c01509ba137c26d80110032075401b801f036600e40c98053007605a40c8968d0e521ddc28680610346050c0cf958b0906026441e80330146015c031803f05620ad478683831eb1018e22f94e90032018c00a40578022562c41e80a3006607540cf8099006e120c0a181a308be53a400a805706d2018e17082e3291e0b6c93580f70c7213cc0cd4061802205a40f68fa280af0a6c41e825d011a0964331906080a7193411d8b168077193411d8c6a8073007c00c8037002a19345ee80390076136c11d8bc88077004401b8ba103661caa00fc01f003200dc00a864d0076014c5cb874904762e52029c0190022075400f803b002a189401b94e90c9a08eca15805306421d8c16182730742490c3e486a10e56136c5df850d08be047c5d985e507be03dc0b084f30ade01140cd405395b22b5c7658110807f2234865403b809e075200fc019002a007c01d801102d253a40ea804f0ffa0f7c0fd8043003a48643ba850b0a1a136c22f8b57023e2fda01dc01f002a0064008843b007200440ea804f27d61934395883d09b608ec3d140398c9a00b611d942a803f005400881d5003e013c21d8625003213ccaff8043005a2c145fc8c47066a1d8c26d8b6d06a206da016c043002200640ea801502ee007c027843b0b6e581c3e387c50f861f2438187890e6a1c6c3508039005a2bac1728b0d0152188426d925f2f160a6c287854d163a117c7138eb3099500e619a82d91816300431080c724bd00b6121801103aa05dc00a804f087618949b18161005a4a3c2cd8c671816136c3b181b706a22df2016c4f30022159c1f0841b05de049c15f89072e19007e00a80190022075432684f322e257fc189801f005308ec059401f8c4a00440b480a10c9a1ff448083df16aa09cc5fe40198022001c001801903a90056008801f002a001c00cd171001d005600f8575002200640148693190a)) (q (ReplayFast.packedGroup 6 0x1eec35080a7270a058418885870afe032c89c801b2b8a37a444f9042814f4b3c99f8b728143005c5af806d259e021c0d28b7e804b032c00b802501422b34967808726d61e3a050c01701960094036866d1e06028405582fb06ce2b1414d92b7068e006c88740a1802e032c012882d0f6245149e540258cda2d7c560861f18de47040714017804a029c96780cb0642005c019c0c7009609b200bc0cb0066028400b84db015600d400391332856410a06ac6350079034e03692f680e711f42528139044e34446e18383092a33fa015c05f005605a42ff807309d5033e8b081f5071a16ac14282790b1a12040c0811880cf019c11740c78c6a5e3205bc06d27a9019604880f1176d0146ad2806500a20662032c15b016e076a028c05100ca073c11d857b0b0617d2061c0fd0185010e0588042803f007400f40c580065b72028c239016e0142061c0fb01de2e12060c59f00da074c29e86011b361c02004c00900bd02c60df864f0476028c027963f011602c404a80390182092402f40c18e3e4774067805e812b06fc4d9408f8dca013a03fc335009901c6038810100fd01c603f80c500e101fe0268a61152a025430f8a910056017a038ca99009a02545478a910826017a011c50520750076011801d00fe01c403680c101be1f0c04789a0818301fc4ca408f8676030203fc01d03aa01b401a80ab01a5008e00e802308fa01b401a814f015100f60b680a880470074595806d00e22c3c8dc87c30d3e4ad4172802315f614e40204023961e4c04b9b854d16322c9401e85cd160d0076115802300e201b400e8b0f119a2bec03f804b15b501fe01184770666023c2ba401d845601c4011806d00fe037c3bb850b1d9601b401180df0eee007205dc7710f7a165200ec22b018a01c4286845f0096008c036834909de1ec43de92190dda1a8c00e816127a60c4405d8337158e233456140bb8b220d941b382e1053614a42588e270252030c0ce80bb2d5d031631a8501018a0cbcb7140c58a020d240ea901080e3292c30f80c7147e03145218071149e008c327806d0b7e169c02481bd051a290432c854d07de119c3db8d9d0eb208a44e49196818f03145218071149e008c03688cc818b01c41158a4e80e3291402f80711476104c0808a428047193c58f8023018a2b6430f93591631008e58c84db004503160aa8b1f1632012c57c937d0f660372036c0c506460c9418980c7132a26744c7937d0f624864945899301ce18d406a806c81cf0314063832500360c8c4c78995133a4df43d892192516264c05592cf01cb075481f40dda67e11f458640d582c2325a063c323064a042a062c32500b101ce8da80728043024c01040b7aa7605540554093818e016402e809300be004c4eb81bb1319024e03080590082277c31484db1126274c4eb828d0126250c2a6977313b9018602e805980d6031402a80c70c9e022402085bf00c201e431a96a300b2008426d82730126015a030c0a9016e01ac009805f03aa0182062c0c7031201ac00980c70326075419980d500f2064c06240d5832602b2063c0ab002103160b5817b09c502b605693b680d70354063806b018903560548013063200d2063c0a9018e004433d806b00b1031600980cb066202a418c809f21a501ae05480130632027c662968b11260084801809f008243bca1581ab21ce3d5c03584a72d060ecc86f4059816e02a401a85bf0c9e032c0098331018a01642d1809f04ea434c7d0835501c9031605b80a90196004c198947501aa02dc05480350082267406e92f70f761a844ce822b018903762ce812a81ab0a7c2cf81490f1d016605480350c9e01040aa80d523420aec13e82c102ce0b2402c848f0456008406e889300d6439a06ec05f03aa051c4b440d5802202a401a80d501ba1a041ce40dd8c9e5b8ca34825305bd035601a85bf2d4a0d5404f82df0356400a030c17b015a3dc2009c0411396004c26d80e700c203744e140138026273c06a80211126004c4e780d501d2032c4dd80e700c2017c0c1898a81d313dcaa6864f07aa009c23381c505124b02073c0610c3e272a06ac9cb137e01844e18013139e035411580208027272c31280e71396018407489bd26fa1ec48a28013139503a64e1806101d2271c311934f29661ec4010914524860e841d4809f103d03a6b9b803c81cf01844df85b70cde1f0c34f89c323ae4e1c4c5401380c2187c4e194b30806004c01040e5815a017a070c0e1013e44e2070c3110afe161c128954f113e37a2043ca0d010e03844498c4f02aa11d4634949901c9021e54e808701ea2ddc0738bc50f6a103463c40e781ea2ddc073834d01e5039e07387c301d603a207aca9d010e03d407b80e50f6245e411e8bc5228a4e9c0258c7881eb021c54e8c6902ca04bc8ee87bb0a723012079c6352736001c8ac40eb810e30141928a0c81d31a7c8ea80870b2a31a2073ca9d18f2490c9d380e918e903860438c7901c22f1407387b124325d9463440e1810e03ac3e1869f01c103ae3288c79248631d4075827316ed03aebb18c0481d30a445bb40e7941a039604380e1a7e62c4a06fd1d50d3e165206dc12100bd03661078bd481232edc8fd80d8804f2e9c06d8bb1004e2eb431280df0122297c91680db176216dc2dc85b11746134c161409181b62ec40138ba7175a02444de40df804e) (q (ReplayFast.packedGroup 6 0x600980190002007405580d7003d000600982bd29d201a40008309006602ac0b8400180260af493680fd05de0b0411894e9026a01a40088001004a02ac0d5800f016619f416f85a70be607840678c38803f40fc6138c17195e032200cc013057a014400e80ab002b00d406b80188027004c00a801d86aa031200ac01300060022009c153235a2ad40098bb706120042009c15329d239ac09a8ab500020094055800f0c9e05540f2848f083d0016010801300f2010400a803f003a001400f80cb06860bfc8ee809f00c6140c0118e0f2bfe014a00fc01d002a0084281801f003a00140098015007e0d140f8805c8047004c03c805507d2007400a80630a0e008ca3b40218202007e0098060803b004c030801300f2004c02e8015007e007406583390082027c967834700c602ac0158e0f09fe1f9c029401d8026005401f86512c020584967827300c64cbc02b40158026017400a822b0042012c009805300c601e402088930112098402a4013803a075400f866d0026140c04f903a80470584005401d8046007c00e861f13be01b40d28a18803b007c01194b3003e008c33680ab0026275c04f801d1c25008e00f8013004201bc4ea80871326187c41687b1228a5b6c50280cb020e4e1200ec01f0c5a004c010806d034a26548d985b90b620b3a009c01d13ae040400f8013004610cc0024023803e19b409c819300b2277c30f8625094a4d04055847908f601cc11d8dc31b7634440fe801b025a12641fd86d51b421bd41b9401f8046007c1158020803f007c011804b13a2009c1158022804f25248ee87bb26fa277a011c9e3003f027c013801f002a075402c8651004640ec016881e804f007c00a801b0156039200fc04100da016496780270096224c0aa80af003e13ba013c059259e01040528a10803f11d43d89219003e03dc4f486a913c9007e9408a0513ee0fac50c401d8202016200ac64f000a009c2e5801500da18d401880372a3605040ea801f0006007404f8241277633148ad80cb005200f201bc349003f075402c8003003d00c627b954d0692007a00ac027006200541788037002a0bc400f40158b9600548fc801e802b001427b80390096006c3408043072a005401d915e802b18d43278015231a00f2021c6810c6a172c327803b2baa01140038042808b0c442ed80bd0079010e327803b059a575402584f70b9617cc2d1804300f601dc14b80ed097e11fc294838f0566128a021c6350d0213dc01d831122b6193c16685cb0be6168c75995d503aa012ca0480d500524c6cb5780cd0fe6014a01dc63502fd00c601385cb000a111c9da80310073011c01d807d010611dc26d930500b100c601385cb276a02b40024027804e0bc4327823b0a02007a013c0430692010c0188027000a01b43278045047600e45df8121012500e603680df016e1ddc3d8933f243200e45d94045865e193c5e78bbb06a608ec05d80df0586021c37787450eee02fc9cc850b094e0672021c5bf0c9e08ec673403985d20552013c03100da16fc327863500862f2c11d85011782233401385a70436002a018c5bf0c9e00c401c803a806300c4021c5bf0c9e00e620891f88063193c01882c32c7e00de04e805880630014041809904ce02fc11d850100fa136c7699509052e5dda015c0ab2221007600e80748017002c00fc1d50061002e0ea9627001302ac821400580920024005800514d6007c02680ab0056036c531402b8056370c11d401f800a002c535822b003e013400480d30f761a84024800b000a4cfc531401f809a00242cf801e800b0124328802b009a0024036805f03aa498481f801f27e61ec43dd87bd24321a8437486a3012a008c0028161060a45040e28a8723a22a32002c04503aa194401185c1006e00142be859104f60c44227832f056e35941b34005808a075401180370b8200e46f98459089e17b400240398a0604c4286845f2d5d00de1f795ff08ce5abc016c1310a0500ae01680ab045600aa016c1d51a7608ec015c01b03aa00ac02580ab083900ae026804900be002c0048a63024229aa005c04d0016007a012c6350155002e0048025005600b4005805e80570134004806d066a24c43e1802b26861ec48bc9602805717ec3394029841200a402d8015013500960aa8009009a00ac41680370b7e0bc403581bf03aa05ec89d963f24c200e41978a55091e009201cc2f100da01ac0ea893480570024026806d00562a9201bc2f1015100a6104805b049a063406881c5016a0a52012c06d053e03040f487bd0d46233c1b14009804a010c01b8161005216e404593d3001100a602180a3005201c497587c323aa5d1c0274029807200a4021808f014500e60518043010a02c402780490a06136c1bf8391067900de05180370f864754a61804e806f010c042862500ca00e4921866f006e16e4148808a80cb010c042862500fe19ca012c025009a013c021805f0ffa0122012c1010071005e00b80cb004a00cc5c38b6300da2b442cf834700ca117c47740658196005c0128033171e187c5b185710f761ba43d8921900da00d400380ab0ca22b445c08065062205848a08cf116d607145b840658afe161c2fa806510520c140e54025804a0cbc33680ab014202048af80d7176e03ec04840a181960094081866d065e02ac00b80a10c3e189418980070cb2) (ReplayFast.packedGroup 3 0xa00040ea8003000e002400595eb0021002e00480070002075400a400780020754003800b0012410a001c0030015002600081d5015616fc0018cf880030004054800924120d1c0008007136602ac070819f001e00040048007068e26cc05580e102e60684735800d0026005c41480d88027019c00d9138801b00240008007259e0d1c4d980ab01c206840cf816129d2508c904954f062600bc1d78407001a0b5c0f08209057e20a408d8ab50316351cbb68edb0dd6025c05d8c46801b0ac409b806901fa030c0068edb011a2c0a007c6510c7224f405c82de80130004003801d0011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33121 : (runProg 6 (evenMask 217) (s33121,get4 s33121 0) p33121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h86 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s33121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4025 u78 78),(R Z7448 u16 16),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z4857 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1945 u46 46),(R (R Z5617 u96 96) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2918 57),(R Z6778 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4220,(R Z7642 u64 64),(R u68 Z173 68)⟩,⟨Z1163,(R Z4989 u96 96),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5821 u109 109) u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3247,Z6920,Z3247,Z3247⟩⟩,⟨⟨Z384,Z4530,Z7785,Z384⟩,⟨Z1475,(R Z5137 u86 86),Z1475,Z1475⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6174 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3527,(R (R Z7081 u16 16) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z651 u109 109),(R Z4746 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1738 u42 42),(R Z5291 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2742 117),Z6552,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3780,(R (R Z7306 u16 16) u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,(R (R Z7467 u16 16) u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R Z4884 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1971,(R Z5646 u96 96),Z1971,Z1971⟩,⟨(R u57 Z2948 57),Z6799,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z228,(R Z4390 u109 109),(R Z7679 u47 47),Z228⟩,⟨Z1203,(R (R Z5029 u109 109) u112 112),Z1203,Z1203⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5866 u124 124),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3337,(R (R Z6943 u16 16) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4623 u109 109) u112 112),(R Z7826 u64 64),(R (R Z466 u26 26) u42 42)⟩,⟨Z1514,(R (R Z5171 u86 86) u109 109),Z1514,Z1514⟩,⟨Z2581,(R Z6310 u16 16),Z2581,Z2581⟩,⟨Z3596,Z7179,Z3596,Z3596⟩⟩,⟨⟨Z733,(R (R Z4767 u78 78) u86 86),Z733,Z733⟩,⟨Z1796,(R Z5520 u96 96),Z1796,Z1796⟩,⟨(R u53 Z2763 53),(R Z6628 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3858,(R Z7358 u46 46),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4104,(R (R Z7486 u16 16) u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4910 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2012,Z5701,Z2012,Z2012⟩,⟨(R Z3074 u64 64),Z6839,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z302,(R (R Z4438 u96 96) u109 109),Z7725,Z302⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z5060 u86 86) u96 96),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨Z3386,(R Z6991 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z554 4),(R Z4682 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1569,Z5224,Z1569,Z1569⟩,⟨Z2647,Z6358,Z2647,Z2647⟩,⟨Z3675,Z7222,Z3675,Z3675⟩⟩,⟨⟨Z750,(R Z4817 u78 78),Z750,Z750⟩,⟨(R u4 Z1833 4),(R Z5552 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6698 u46 46) u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3881,(R Z7406 u16 16),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4162 u86 86) u112 112),(R (R Z7561 u46 46) u47 47),(R u4 Z156 4)⟩,⟨Z1098,Z4968,Z1098,Z1098⟩,⟨Z2032,(R Z5750 u124 124),Z2032,Z2032⟩,⟨Z3199,(R (R Z6882 u47 47) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z335 4),(R Z4468 u96 96),(R Z7753 u64 64),(R u4 Z335 4)⟩,⟨Z1394,(R (R Z5112 u86 86) u124 124),Z1394,Z1394⟩,⟨(R Z2264 u42 42),Z6054,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3446,Z7041,Z3446,Z3446⟩⟩,⟨⟨Z599,(R Z4724 u124 124),Z599,Z599⟩,⟨Z1617,(R Z5245 u96 96),Z1617,Z1617⟩,⟨(R u120 Z2705 120),Z6442,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3726,(R Z7275 u47 47),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4836 u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5578 u124 124),Z1871,Z1871⟩,⟨(R u120 Z2899 120),Z6734,(R u120 Z2899 120),(R u120 Z2899 120)⟩,⟨(R Z3984 u78 78),(R Z7429 u16 16),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4029 u78 78),(R (R Z7452 u16 16) u64 64),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R Z4870 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1952,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1952,Z1952⟩,⟨(R u57 Z2926 57),(R Z6782 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4230,(R Z7649 u47 47),(R u1 Z180 1)⟩,⟨Z1169,(R Z4995 u112 112),Z1169,Z1169⟩,⟨(R u106 Z2164 106),(R (R Z5840 u112 112) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3258,Z6927,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z398 1),Z4546,(R Z7790 u64 64),(R u1 Z398 1)⟩,⟨(R Z1495 u89 89),(R Z5142 u86 86),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6218 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3545,Z7118,Z3545,Z3545⟩⟩,⟨⟨Z669,(R (R Z4751 u78 78) u86 86),Z669,Z669⟩,⟨Z1750,Z5302,Z1750,Z1750⟩,⟨(R u117 Z2747 117),(R Z6568 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3789,Z7333,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4074,(R (R Z7473 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z4891 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R Z5660 u124 124),Z1976,Z1976⟩,⟨(R u57 Z3002 57),Z6809,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z249,(R Z4409 u124 124),(R (R Z7686 u47 47) u64 64),Z249⟩,⟨(R u120 Z1218 120),(R Z5035 u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2210 u47 47),Z5954,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3352,Z6959,Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4642 u109 109),(R (R Z7837 u46 46) u47 47),Z493⟩,⟨(R Z1523 u26 26),(R (R Z5176 u86 86) u112 112),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨Z2602,(R Z6322 u16 16),Z2602,Z2602⟩,⟨Z3615,(R Z7192 u16 16),Z3615,Z3615⟩⟩,⟨⟨Z737,(R Z4773 u78 78),Z737,Z737⟩,⟨Z1808,(R Z5525 u112 112),Z1808,Z1808⟩,⟨(R u117 Z2784 117),Z6646,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3862,Z7365,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4116,Z7503,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4915 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2018,(R Z5718 u112 112),Z2018,Z2018⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z307,(R Z4446 u96 96),(R (R Z7729 u46 46) u64 64),Z307⟩,⟨(R u91 Z1375 91),(R (R Z5066 u86 86) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨Z3413,(R Z7000 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z566 4),Z4691,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1592 91),Z5229,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,Z6378,Z2661,Z2661⟩,⟨Z3684,(R Z7234 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z754,(R Z4821 u78 78),Z754,Z754⟩,⟨(R u4 Z1838 4),Z5558,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2845 117),(R Z6710 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3885,(R Z7412 u16 16),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4169 u86 86),Z7568,(R u68 Z161 68)⟩,⟨Z1134,Z4974,Z1134,Z1134⟩,⟨Z2060,(R (R Z5793 u109 109) u124 124),Z2060,Z2060⟩,⟨(R Z3206 u122 122),(R Z6897 u46 46),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4486 u112 112),(R Z7760 u47 47),(R u4 Z347 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R Z5116 u86 86) u96 96),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6082,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩,⟨⟨Z609,Z4730,Z609,Z609⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5255 u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u53 Z2725 53),Z6466,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3735,(R (R Z7291 u47 47) u64 64),Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R Z4841 u78 78) u109 109),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z5585 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2903 120),Z6750,(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨(R (R Z4000 u78 78) u96 96),(R (R Z7433 u16 16) u64 64),(R (R Z4000 u78 78) u96 96),(R (R Z4000 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4040 u78 78) u124 124),(R (R Z7458 u16 16) u47 47),(R u1 Z16 1)⟩,⟨Z970,(R Z4875 u78 78),Z970,Z970⟩,⟨Z1961,(R (R Z5631 u96 96) u109 109),Z1961,Z1961⟩,⟨(R u121 Z2935 121),(R Z6786 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4242 u124 124),(R Z7656 u46 46),(R u65 Z207 65)⟩,⟨Z1177,(R Z5004 u109 109),Z1177,Z1177⟩,⟨(R u106 Z2171 106),(R Z5845 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3263,(R Z6934 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z422 65),Z4598,(R (R Z7795 u47 47) u64 64),(R u65 Z422 65)⟩,⟨(R Z1499 u89 89),(R Z5159 u86 86),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6232 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3582,(R Z7141 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4757 u78 78) u86 86),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1765,(R Z5509 u96 96),Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z6598 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3801,(R Z7339 u46 46),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,(R (R Z7478 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4896 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u47 47),Z5678,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6825 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z258,Z4418,Z7691,Z258⟩,⟨(R u90 Z1325 90),(R Z5040 u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2216,(R Z5970 u16 16),Z2216,Z2216⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4662 u112 112) u124 124),(R Z7844 u46 46),(R Z518 u27 27)⟩,⟨Z1555,(R Z5181 u86 86),Z1555,Z1555⟩,⟨(R Z2610 u122 122),(R (R Z6336 u16 16) u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3632,(R Z7196 u16 16),Z3632,Z3632⟩⟩,⟨⟨Z741,(R Z4778 u78 78),Z741,Z741⟩,⟨Z1816,Z5531,Z1816,Z1816⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3873,(R Z7388 u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4124 u86 86),(R Z7511 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z4923,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2023,Z5723,Z2023,Z2023⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z323,(R Z4452 u96 96),Z7736,Z323⟩,⟨(R u91 Z1385 91),(R Z5072 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2239,(R Z6018 u47 47),Z2239,Z2239⟩,⟨Z3420,(R Z7027 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z581 68),(R Z4700 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1596 91),Z5234,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩,⟨Z3691,(R Z7247 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4826 u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1854 68),(R Z5564 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2890 120),Z6718,(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨(R Z3975 u78 78),(R (R Z7419 u16 16) u46 46),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4186 u86 86),(R Z7577 u64 64),(R u68 Z165 68)⟩,⟨Z1151,(R Z4979 u96 96),Z1151,Z1151⟩,⟨(R u120 Z2072 120),(R Z5800 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3233 u64 64),Z6904,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4494,(R (R Z7765 u46 46) u64 64),(R u68 Z366 68)⟩,⟨Z1447,(R (R (R Z5124 u86 86) u96 96) u124 124),Z1447,Z1447⟩,⟨(R Z2321 u47 47),(R Z6100 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3489,(R Z7073 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z4737 u78 78),Z620,Z620⟩,⟨(R u65 Z1692 65),Z5267,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R Z6482 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3741,(R Z7297 u16 16),Z3741,Z3741⟩⟩,⟨⟨(R Z888 u26 26),(R Z4847 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1903 117),(R (R Z5591 u96 96) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2907 120),(R Z6761 u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨(R Z4008 u78 78),(R (R Z7440 u16 16) u46 46),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u78 78),(R Z7462 u16 16),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R (R Z5636 u96 96) u112 112),Z1966,Z1966⟩,⟨(R u121 Z2940 121),(R (R Z6790 u16 16) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4248,(R Z7669 u46 46),(R u65 Z214 65)⟩,⟨Z1181,Z5011,Z1181,Z1181⟩,⟨(R u106 Z2180 106),(R Z5852 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3321,(R Z6938 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z436 u89 89),Z4614,Z7806,(R Z436 u89 89)⟩,⟨Z1504,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1504,Z1504⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6294 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,(R Z7163 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z719,(R (R Z4762 u78 78) u86 86),Z719,Z719⟩,⟨Z1782,(R (R Z5514 u96 96) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2759 53),(R Z6614 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3823,Z7345,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4094 u112 112),(R (R Z7482 u16 16) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4903 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2005,(R (R Z5690 u112 112) u124 124),Z2005,Z2005⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6830,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4428 u96 96),(R Z7696 u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z5054 u124 124),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2223,Z5982,Z2223,Z2223⟩,⟨Z3376,Z6980,Z3376,Z3376⟩⟩,⟨⟨(R u91 Z538 91),(R Z4670 u112 112),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u91 Z538 91)⟩,⟨Z1562,(R (R Z5191 u86 86) u124 124),Z1562,Z1562⟩,⟨Z2634,(R (R Z6346 u16 16) u64 64),Z2634,Z2634⟩,⟨Z3647,(R (R Z7201 u16 16) u64 64),Z3647,Z3647⟩⟩,⟨⟨Z746,(R Z4783 u78 78),Z746,Z746⟩,⟨(R u4 Z1825 4),Z5537,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),(R Z6686 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3877,(R Z7398 u16 16),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4143 u86 86),(R Z7528 u47 47),(R u4 Z152 4)⟩,⟨Z1088,Z4935,Z1088,Z1088⟩,⟨Z2027,(R (R Z5735 u112 112) u124 124),Z2027,Z2027⟩,⟨(R (R Z3181 u46 46) u64 64),Z6876,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z330,(R (R Z4460 u96 96) u124 124),(R Z7740 u64 64),Z330⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5107 u86 86) u109 109),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2247,Z6034,Z2247,Z2247⟩,⟨Z3427,(R (R Z7033 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z589 68),Z4705,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1603 u96 96),(R (R Z5239 u96 96) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2691 u56 56),Z6418,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3719,(R Z7254 u47 47),Z3719,Z3719⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4831 u78 78) u96 96) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1862 68),(R (R Z5569 u112 112) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2895 120),Z6723,(R u120 Z2895 120),(R u120 Z2895 120)⟩,⟨(R (R Z3980 u78 78) u86 86),(R Z7424 u16 16),(R (R Z3980 u78 78) u86 86),(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4206,(R Z7604 u64 64),(R u68 Z169 68)⟩,⟨Z1157,(R (R Z4984 u96 96) u112 112),Z1157,Z1157⟩,⟨(R u57 Z2100 57),(R Z5815 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3243,Z6912,Z3243,Z3243⟩⟩,⟨⟨(R u68 Z373 68),Z4518,Z7771,(R u68 Z373 68)⟩,⟨Z1470,(R (R Z5130 u86 86) u109 109),Z1470,Z1470⟩,⟨Z2445,Z6142,Z2445,Z2445⟩,⟨Z3501,(R Z7077 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4742 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1706,Z5283,Z1706,Z1706⟩,⟨(R u117 Z2738 117),Z6534,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R Z7301 u16 16),Z3762,Z3762⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4852 u78 78) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1919 u109 109),(R (R Z5600 u96 96) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2911 120),Z6769,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R (R Z4020 u78 78) u109 109),(R Z7444 u16 16),(R (R Z4020 u78 78) u109 109),(R (R Z4020 u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u78 78),(R (R Z7449 u16 16) u46 46),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),(R Z4858 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1948 u46 46),(R (R Z5618 u96 96) u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6779 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4222 u109 109),Z7643,(R u68 Z174 68)⟩,⟨Z1165,(R Z4990 u96 96),Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R (R Z5822 u109 109) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3254,Z6921,Z3254,Z3254⟩⟩,⟨⟨Z387,Z4533,(R Z7787 u46 46),Z387⟩,⟨Z1476,(R Z5139 u86 86),Z1476,Z1476⟩,⟨(R (R Z2450 u109 109) u112 112),Z6202,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3531,Z7102,Z3531,Z3531⟩⟩,⟨⟨Z657,(R (R Z4748 u78 78) u124 124),Z657,Z657⟩,⟨(R u106 Z1743 106),(R (R Z5295 u112 112) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2743 117),(R Z6556 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3784,Z7307,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4066,(R Z7468 u16 16),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,(R (R Z5651 u96 96) u124 124),Z1972,Z1972⟩,⟨(R u57 Z2951 57),Z6801,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z242,(R Z4396 u112 112),(R Z7681 u64 64),Z242⟩,⟨(R Z1207 u56 56),(R Z5030 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5867 u124 124),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3339,(R Z6944 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z469 90),(R Z4629 u109 109),(R (R Z7827 u46 46) u47 47),(R u90 Z469 90)⟩,⟨Z1515,(R (R Z5172 u86 86) u112 112),Z1515,Z1515⟩,⟨Z2582,(R Z6312 u16 16),Z2582,Z2582⟩,⟨Z3599,(R Z7189 u16 16),Z3599,Z3599⟩⟩,⟨⟨Z734,(R Z4770 u78 78),Z734,Z734⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6630,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3859,(R Z7359 u47 47),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4110 u124 124),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4912 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,(R Z5706 u124 124),Z2013,Z2013⟩,⟨(R Z3075 u64 64),Z6843,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z303,(R (R Z4440 u96 96) u109 109),(R Z7726 u64 64),Z303⟩,⟨(R u91 Z1372 91),(R Z5061 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2232,Z5994,Z2232,Z2232⟩,⟨Z3388,Z6992,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1573,Z5226,Z1573,Z1573⟩,⟨Z2649,Z6362,Z2649,Z2649⟩,⟨Z3679,(R Z7224 u47 47),Z3679,Z3679⟩⟩,⟨⟨Z751,(R (R Z4818 u78 78) u109 109),Z751,Z751⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6700 u46 46) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3882,(R (R Z7407 u16 16) u46 46),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4166 u86 86),(R Z7562 u46 46),(R u4 Z157 4)⟩,⟨Z1100,Z4970,Z1100,Z1100⟩,⟨(R Z2053 u56 56),(R Z5751 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3200,Z6884,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z340 4),Z4470,Z7754,(R u4 Z340 4)⟩,⟨Z1412,(R Z5113 u86 86),Z1412,Z1412⟩,⟨(R Z2266 u42 42),Z6064,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3451,(R Z7049 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z602,(R Z4726 u124 124),Z602,Z602⟩,⟨(R Z1628 u64 64),(R Z5246 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2716 u124 124),Z6450,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3727,(R Z7280 u47 47),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4837 u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),Z5579,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2900 120),Z6737,(R u120 Z2900 120),(R u120 Z2900 120)⟩,⟨(R Z3993 u78 78),(R (R Z7430 u16 16) u46 46),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4030 u78 78),(R Z7453 u16 16),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R Z4871 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,(R (R Z5626 u96 96) u109 109),Z1954,Z1954⟩,⟨(R u57 Z2927 57),(R Z6783 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4232,(R Z7651 u64 64),(R u1 Z186 1)⟩,⟨Z1172,Z5000,Z1172,Z1172⟩,⟨(R u106 Z2166 106),(R Z5841 u112 112),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3259,(R Z6928 u46 46),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z404 1),Z4550,(R (R Z7791 u46 46) u47 47),(R u1 Z404 1)⟩,⟨(R Z1496 u89 89),(R (R Z5145 u86 86) u124 124),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6222 u47 47),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3547,(R Z7133 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4754 u78 78) u86 86),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u106 Z1752 106),(R Z5304 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2748 117),Z6570,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3791,Z7334,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4076,(R Z7474 u16 16),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4892 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R Z5672 u109 109),Z1977,Z1977⟩,⟨(R u57 Z3010 57),Z6818,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z250,(R Z4410 u124 124),(R Z7687 u64 64),Z250⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5036 u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2212 u47 47),Z5958,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3353,Z6961,Z3353,Z3353⟩⟩,⟨⟨(R Z514 u27 27),(R Z4646 u109 109),(R Z7838 u46 46),(R Z514 u27 27)⟩,⟨(R u90 Z1533 90),(R (R Z5177 u86 86) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2607 u122 122),(R Z6326 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3618,(R Z7193 u16 16),Z3618,Z3618⟩⟩,⟨⟨Z738,(R Z4775 u78 78),Z738,Z738⟩,⟨Z1813,Z5527,Z1813,Z1813⟩,⟨(R u117 Z2785 117),(R Z6650 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3864,(R Z7366 u46 46),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4118,Z7506,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4918 u86 86) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2020,Z5719,Z2020,Z2020⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6850,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z310,(R Z4448 u96 96),(R (R Z7731 u47 47) u64 64),Z310⟩,⟨(R u91 Z1376 91),(R Z5067 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨Z3415,(R Z7005 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z574 68),Z4692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1593,Z5230,Z1593,Z1593⟩,⟨Z2665,Z6382,Z2665,Z2665⟩,⟨Z3686,(R Z7235 u47 47),Z3686,Z3686⟩⟩,⟨⟨Z755,(R (R Z4823 u78 78) u124 124),Z755,Z755⟩,⟨(R u68 Z1848 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2846 117),Z6714,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3886,(R Z7413 u16 16),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4170 u86 86),(R Z7574 u46 46),(R u68 Z162 68)⟩,⟨Z1135,(R Z4976 u124 124),Z1135,Z1135⟩,⟨(R u120 Z2062 120),(R Z5795 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3209 u122 122),(R Z6900 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z353 4),Z4490,Z7761,(R u4 Z353 4)⟩,⟨(R Z1420 u26 26),(R (R (R Z5119 u86 86) u96 96) u109 109),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6090 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3458,(R Z7069 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z615,Z4732,Z615,Z615⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨(R u53 Z2726 53),Z6470,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3737,(R Z7294 u16 16),Z3737,Z3737⟩⟩,⟨⟨Z871,(R (R Z4842 u78 78) u112 112),Z871,Z871⟩,⟨(R u53 Z1888 53),Z5586,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2904 120),Z6753,(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨(R Z4001 u78 78),(R Z7434 u16 16),(R Z4001 u78 78),(R Z4001 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u78 78),(R Z7459 u16 16),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,(R (R Z5632 u96 96) u112 112),Z1963,Z1963⟩,⟨(R u121 Z2936 121),(R Z6787 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4243 u124 124),Z7658,(R u65 Z208 65)⟩,⟨Z1178,(R Z5005 u112 112),Z1178,Z1178⟩,⟨(R u106 Z2173 106),(R Z5846 u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 Z3292 120),(R Z6935 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4601,Z7797,(R u65 Z424 65)⟩,⟨Z1500,(R (R Z5162 u86 86) u124 124),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6234 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3583,(R Z7148 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z705,(R (R Z4759 u78 78) u86 86),Z705,Z705⟩,⟨Z1773,(R Z5510 u96 96),Z1773,Z1773⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3803,(R Z7342 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4088,(R (R Z7479 u16 16) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4897 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2001 u47 47),Z5679,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z3037 121),(R Z6826 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4422 u96 96),Z7692,(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1326 90),(R Z5041 u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4664 u112 112) u124 124),(R (R Z7847 u47 47) u64 64),(R u91 Z525 91)⟩,⟨Z1556,(R Z5182 u86 86),Z1556,Z1556⟩,⟨(R Z2611 u122 122),(R (R Z6338 u16 16) u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3633,(R Z7197 u16 16),Z3633,Z3633⟩⟩,⟨⟨Z743,(R Z4779 u78 78),Z743,Z743⟩,⟨Z1817,Z5533,Z1817,Z1817⟩,⟨(R u53 Z2818 53),(R Z6674 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3874,(R (R Z7392 u46 46) u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4134 u86 86),(R Z7518 u46 46),(R u4 Z144 4)⟩,⟨(R Z1070 u86 86),(R Z4924 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2024,(R (R Z5725 u109 109) u112 112),Z2024,Z2024⟩,⟨Z3158,(R Z6865 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z327,(R (R Z4457 u96 96) u124 124),(R Z7737 u46 46),Z327⟩,⟨(R u91 Z1386 91),(R (R Z5102 u86 86) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨Z3422,(R Z7028 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z583 68),Z4701,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1597 91),(R Z5235 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,(R Z6398 u64 64),Z2674,Z2674⟩,⟨Z3692,Z7248,Z3692,Z3692⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4827 u78 78) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1857 68),(R Z5565 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2892 120),Z6719,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨(R Z3976 u78 78),(R Z7421 u16 16),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4198,Z7586,(R u68 Z166 68)⟩,⟨Z1153,(R Z4980 u96 96),Z1153,Z1153⟩,⟨(R Z2078 u112 112),(R Z5801 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6905,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4502 u124 124),(R (R Z7767 u47 47) u64 64),(R u68 Z367 68)⟩,⟨Z1450,(R (R Z5125 u86 86) u96 96),Z1450,Z1450⟩,⟨(R u106 Z2391 106),(R Z6110 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3495,(R Z7074 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z637,(R (R Z4738 u78 78) u96 96),Z637,Z637⟩,⟨(R u65 Z1698 65),(R Z5277 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),Z6486,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,(R Z7298 u16 16),Z3756,Z3756⟩⟩,⟨⟨(R u90 Z892 90),(R Z4848 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u117 Z1907 117),(R (R Z5595 u96 96) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2908 120),(R Z6764 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4014 u78 78),(R (R Z7441 u16 16) u47 47),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4050 u86 86),(R Z7463 u16 16),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z4881 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,(R (R Z5637 u96 96) u112 112),Z1968,Z1968⟩,⟨(R u121 Z2942 121),(R Z6791 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4250,(R Z7672 u64 64),(R u65 Z218 65)⟩,⟨Z1182,(R Z5022 u112 112),Z1182,Z1182⟩,⟨(R (R u106 Z2183 106) u122 122),Z5856,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3323,(R Z6940 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z440,Z4618,Z7810,Z440⟩,⟨Z1508,(R (R Z5166 u86 86) u109 109),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6298 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R (R Z7167 u46 46) u47 47),Z3591,Z3591⟩⟩,⟨⟨Z722,(R (R Z4763 u78 78) u86 86),Z722,Z722⟩,⟨Z1787,(R Z5516 u96 96),Z1787,Z1787⟩,⟨(R u53 Z2760 53),(R Z6618 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3830,Z7347,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4096 u112 112),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z4907 u86 86),Z1018,Z1018⟩,⟨Z2007,(R Z5691 u112 112),Z2007,Z2007⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6833,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z281,(R Z4433 u96 96),(R Z7717 u64 64),Z281⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5055 u124 124),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2224,Z5983,Z2224,Z2224⟩,⟨Z3382,(R Z6981 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z541,Z4673,Z541,Z541⟩,⟨Z1563,(R Z5192 u86 86),Z1563,Z1563⟩,⟨Z2635,(R (R Z6348 u16 16) u64 64),Z2635,Z2635⟩,⟨Z3649,(R Z7211 u46 46),Z3649,Z3649⟩⟩,⟨⟨Z747,(R (R Z4813 u78 78) u96 96),Z747,Z747⟩,⟨(R u4 Z1827 4),(R Z5539 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2822 53),(R Z6688 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3878,(R Z7399 u16 16),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4146 u86 86),(R Z7530 u64 64),(R u4 Z153 4)⟩,⟨Z1090,Z4936,Z1090,Z1090⟩,⟨Z2028,(R Z5736 u112 112),Z2028,Z2028⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6877 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z332,(R Z4462 u96 96),Z7743,Z332⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5108 u86 86) u112 112),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2248,Z6038,Z2248,Z2248⟩,⟨Z3428,(R (R Z7035 u47 47) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z590 68),Z4706,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1607,(R (R Z5240 u96 96) u112 112),Z1607,Z1607⟩,⟨(R u120 Z2693 120),Z6422,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3721,(R Z7256 u64 64),Z3721,Z3721⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4832 u78 78) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1863 68),(R Z5570 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2896 120),(R Z6727 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨(R Z3981 u78 78),(R Z7425 u16 16),(R Z3981 u78 78),(R Z3981 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4208,Z7633,(R u68 Z170 68)⟩,⟨Z1158,(R Z4985 u96 96),Z1158,Z1158⟩,⟨(R u57 Z2102 57),(R (R Z5817 u109 109) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3244,(R Z6914 u47 47),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z377 68),Z4520,(R Z7772 u46 46),(R u68 Z377 68)⟩,⟨Z1471,(R (R Z5131 u86 86) u112 112),Z1471,Z1471⟩,⟨Z2446,Z6146,Z2446,Z2446⟩,⟨Z3503,(R (R Z7078 u16 16) u46 46),Z3503,Z3503⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4743 u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1712,(R (R Z5285 u109 109) u112 112),Z1712,Z1712⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3763,(R Z7302 u16 16),Z3763,Z3763⟩⟩,⟨⟨Z917,(R Z4853 u78 78),Z917,Z917⟩,⟨Z1924,(R (R Z5601 u96 96) u112 112),Z1924,Z1924⟩,⟨(R u57 Z2914 57),Z6770,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z4021 u78 78) u112 112),(R Z7445 u16 16),(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4027 u78 78),(R (R Z7450 u16 16) u47 47),(R u1 Z7 1)⟩,⟨(R u91 Z948 91),(R (R Z4868 u78 78) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1949 u46 46),(R (R Z5622 u96 96) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6780 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z175,(R Z4224 u109 109),Z7647,Z175⟩,⟨Z1166,Z4993,Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R (R Z5836 u109 109) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3256,Z6922,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),Z4534,(R Z7788 u47 47),(R u1 Z389 1)⟩,⟨Z1481,(R (R Z5140 u86 86) u109 109),Z1481,Z1481⟩,⟨(R (R Z2451 u109 109) u112 112),Z6206,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3534,(R Z7114 u46 46),Z3534,Z3534⟩⟩,⟨⟨Z658,(R Z4749 u78 78),Z658,Z658⟩,⟨(R u106 Z1746 106),(R Z5296 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3786,(R Z7316 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4068,(R Z7469 u16 16),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R Z4887 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,(R Z5652 u96 96),Z1973,Z1973⟩,⟨(R u57 Z3000 57),(R Z6802 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z244,Z4402,(R (R Z7682 u46 46) u47 47),Z244⟩,⟨(R Z1208 u56 56),(R (R Z5033 u109 109) u124 124),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨Z3341,(R (R Z6945 u16 16) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4630 u109 109),(R (R Z7831 u47 47) u64 64),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1516,(R (R Z5173 u86 86) u112 112),Z1516,Z1516⟩,⟨Z2585,(R Z6314 u16 16),Z2585,Z2585⟩,⟨Z3613,(R Z7190 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z735,(R (R Z4771 u78 78) u96 96),Z735,Z735⟩,⟨Z1802,Z5523,Z1802,Z1802⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6634,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3860,(R Z7361 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4112 u124 124),(R (R Z7488 u16 16) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z4913 u86 86) u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2014,Z5707,Z2014,Z2014⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z304,(R (R Z4442 u96 96) u112 112),(R (R Z7727 u46 46) u47 47),Z304⟩,⟨(R u91 Z1373 91),(R Z5062 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2233,Z5998,Z2233,Z2233⟩,⟨Z3390,Z6996,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z560 4),Z4689,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1590 91),(R Z5227 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z6370,Z2658,Z2658⟩,⟨Z3682,Z7228,Z3682,Z3682⟩⟩,⟨⟨Z752,(R (R Z4819 u78 78) u112 112),Z752,Z752⟩,⟨(R u4 Z1836 4),(R Z5556 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),(R Z6702 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3883,(R Z7409 u16 16),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4167 u86 86),(R (R Z7565 u47 47) u64 64),(R u4 Z158 4)⟩,⟨Z1101,(R Z4972 u112 112),Z1101,Z1101⟩,⟨(R Z2055 u56 56),(R (R Z5789 u109 109) u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3204,(R Z6886 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z341 4),Z4478,(R Z7758 u64 64),(R u4 Z341 4)⟩,⟨Z1413,(R Z5114 u86 86),Z1413,Z1413⟩,⟨(R Z2268 u42 42),Z6070,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3452,(R Z7053 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z603,(R Z4727 u124 124),Z603,Z603⟩,⟨(R (R Z1629 u16 16) u64 64),Z5249,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u53 Z2721 53),Z6454,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3732,(R (R Z7289 u46 46) u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z849 65),(R Z4838 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),Z5580,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2901 120),Z6740,(R u120 Z2901 120),(R u120 Z2901 120)⟩,⟨(R Z3996 u78 78),(R (R Z7431 u16 16) u47 47),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u78 78),(R Z7454 u16 16),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R (R Z4873 u78 78) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1957,(R (R Z5627 u96 96) u109 109),Z1957,Z1957⟩,⟨(R u57 Z2928 57),(R Z6784 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4233,Z7652,(R u65 Z202 65)⟩,⟨Z1174,Z5001,Z1174,Z1174⟩,⟨(R u106 Z2167 106),(R Z5842 u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3260,(R Z6932 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z415 65),(R Z4590 u109 109),(R Z7792 u46 46),(R u65 Z415 65)⟩,⟨Z1497,(R (R Z5157 u86 86) u109 109),Z1497,Z1497⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6224 u47 47),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3550,(R Z7134 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R (R Z4755 u78 78) u86 86) u96 96),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u106 Z1755 106),(R Z5310 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2749 117),(R Z6586 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3797,Z7335,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R (R Z7475 u16 16) u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4893 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R Z5673 u112 112),Z1984,Z1984⟩,⟨(R u57 Z3011 57),Z6820,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z251,(R Z4411 u124 124),Z7688,Z251⟩,⟨(R u57 Z1253 57),(R Z5037 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2214 u47 47),Z5962,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3355,(R Z6967 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4650 u112 112),(R (R Z7841 u47 47) u64 64),Z515⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5178 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R Z2608 u122 122),(R Z6330 u16 16),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3619,(R Z7194 u16 16),Z3619,Z3619⟩⟩,⟨⟨Z739,(R (R Z4776 u78 78) u109 109),Z739,Z739⟩,⟨Z1814,(R Z5529 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2787 117),Z6654,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3866,(R Z7379 u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4120,(R Z7508 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4919 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2021,Z5720,Z2021,Z2021⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6851,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z317,(R Z4449 u96 96),Z7733,Z317⟩,⟨(R u91 Z1377 91),(R (R Z5070 u86 86) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,(R Z6014 u46 46),Z2237,Z2237⟩,⟨Z3417,(R Z7008 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z577 68),(R Z4697 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1594,(R Z5232 u124 124),Z1594,Z1594⟩,⟨Z2666,(R Z6386 u46 46),Z2666,Z2666⟩,⟨Z3689,(R Z7237 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z756,(R Z4824 u78 78),Z756,Z756⟩,⟨(R u68 Z1851 68),(R Z5561 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2847 117),Z6715,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z3973 u78 78),(R Z7417 u16 16),(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4178 u86 86) u124 124),(R Z7575 u47 47),(R u68 Z163 68)⟩,⟨Z1137,Z4977,Z1137,Z1137⟩,⟨(R u120 Z2066 120),(R Z5797 u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3211,Z6901,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z361 68),Z4491,(R Z7762 u64 64),(R u68 Z361 68)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R (R Z5120 u86 86) u96 96) u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6094,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3460,(R Z7070 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z618,(R (R Z4733 u78 78) u86 86),Z618,Z618⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z6474,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3738,(R Z7295 u16 16),Z3738,Z3738⟩⟩,⟨⟨Z877,(R Z4844 u78 78),Z877,Z877⟩,⟨(R u53 Z1891 53),(R Z5589 u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2905 120),Z6755,(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨(R Z4004 u78 78),(R Z7435 u16 16),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u78 78),(R (R Z7460 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z4877 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,(R (R Z5633 u96 96) u112 112),Z1964,Z1964⟩,⟨(R u121 Z2937 121),(R Z6788 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4244 u124 124),(R Z7659 u64 64),(R u65 Z212 65)⟩,⟨Z1179,(R Z5009 u124 124),Z1179,Z1179⟩,⟨(R u106 Z2175 106),(R (R Z5850 u112 112) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6936 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4604,(R Z7802 u64 64),(R u65 Z428 65)⟩,⟨Z1502,(R Z5163 u86 86),Z1502,Z1502⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6262,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3585,(R Z7154 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z716,(R (R (R Z4760 u78 78) u86 86) u109 109),Z716,Z716⟩,⟨Z1776,(R Z5512 u96 96),Z1776,Z1776⟩,⟨Z2753,Z6606,Z2753,Z2753⟩,⟨Z3806,Z7343,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4090 u109 109),(R (R Z7480 u16 16) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4901 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2003 u47 47),(R (R Z5680 u109 109) u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6828 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4424 u96 96),(R Z7693 u46 46),(R Z277 u86 86)⟩,⟨(R u90 Z1328 90),Z5046,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2221,Z5978,Z2221,Z2221⟩,⟨Z3373,Z6977,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z531 91),(R Z4666 u112 112),(R Z7848 u64 64),(R u91 Z531 91)⟩,⟨Z1557,(R Z5186 u86 86),Z1557,Z1557⟩,⟨Z2613,(R (R Z6340 u16 16) u47 47),Z2613,Z2613⟩,⟨Z3641,(R (R Z7198 u16 16) u46 46),Z3641,Z3641⟩⟩,⟨⟨Z744,(R (R Z4781 u78 78) u124 124),Z744,Z744⟩,⟨Z1818,(R Z5534 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2819 53),(R Z6678 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3875,(R (R Z7394 u46 46) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4138 u86 86) u96 96),Z7522,(R u4 Z145 4)⟩,⟨Z1082,(R Z4929 u109 109),Z1082,Z1082⟩,⟨Z2025,(R (R Z5729 u109 109) u124 124),Z2025,Z2025⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6870 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z328,(R (R Z4458 u96 96) u124 124),(R Z7738 u47 47),Z328⟩,⟨(R u91 Z1387 91),(R Z5103 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2241,(R Z6026 u64 64),Z2241,Z2241⟩,⟨Z3424,(R Z7030 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z586 68),Z4702,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1598 91),(R Z5236 u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩,⟨Z3696,Z7252,Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4829 u78 78) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1859 68),(R Z5566 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2893 120),Z6720,(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨(R (R Z3977 u78 78) u86 86),(R (R Z7422 u16 16) u64 64),(R (R Z3977 u78 78) u86 86),(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4202 u96 96),(R Z7596 u64 64),(R u68 Z167 68)⟩,⟨Z1155,(R Z4982 u96 96),Z1155,Z1155⟩,⟨Z2083,(R Z5808 u124 124),Z2083,Z2083⟩,⟨(R (R Z3235 u47 47) u64 64),Z6907,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4506,(R Z7768 u64 64),(R u68 Z371 68)⟩,⟨Z1464,(R (R Z5126 u86 86) u96 96),Z1464,Z1464⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6118,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3498,(R Z7075 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z639,(R Z4739 u78 78),Z639,Z639⟩,⟨(R u65 Z1700 65),(R Z5278 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z6490 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3758,(R Z7299 u16 16),Z3758,Z3758⟩⟩,⟨⟨(R u90 Z899 90),(R Z4850 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1909 117),(R Z5597 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2909 120),Z6767,(R u120 Z2909 120),(R u120 Z2909 120)⟩,⟨(R Z4016 u78 78),(R Z7442 u16 16),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u86 86),(R (R Z7464 u16 16) u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z4882 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1969,(R Z5642 u96 96),Z1969,Z1969⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R Z6792 u16 16) u64 64),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4370 u96 96),(R Z7677 u64 64),(R u65 Z219 65)⟩,⟨Z1183,(R Z5026 u124 124),Z1183,Z1183⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5861 u124 124),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3327,(R Z6941 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4621 u109 109) u112 112),(R (R Z7812 u46 46) u47 47),(R Z462 u42 42)⟩,⟨Z1509,(R (R Z5167 u86 86) u109 109),Z1509,Z1509⟩,⟨Z2560,(R Z6302 u16 16),Z2560,Z2560⟩,⟨Z3594,(R (R Z7171 u47 47) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R (R Z4765 u78 78) u86 86) u124 124),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1788,(R (R Z5518 u96 96) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2761 53),Z6622,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3837,(R Z7349 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4101,(R (R Z7484 u16 16) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4908 u86 86) u96 96),Z1023,Z1023⟩,⟨Z2008,(R Z5692 u112 112),Z2008,Z2008⟩,⟨Z3072,Z6834,Z3072,Z3072⟩⟩,⟨⟨Z291,(R Z4434 u96 96),(R Z7719 u46 46),Z291⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),Z5056,(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2226,Z5986,Z2226,Z2226⟩,⟨Z3384,Z6982,Z3384,Z3384⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨Z1567,(R Z5222 u96 96),Z1567,Z1567⟩,⟨Z2639,Z6350,Z2639,Z2639⟩,⟨Z3651,(R Z7212 u47 47),Z3651,Z3651⟩⟩,⟨⟨Z748,(R Z4814 u78 78),Z748,Z748⟩,⟨(R u4 Z1828 4),Z5540,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6690 u46 46) u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3879,(R Z7400 u16 16),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4154 u86 86),Z7533,(R u4 Z154 4)⟩,⟨Z1093,(R Z4966 u96 96),Z1093,Z1093⟩,⟨Z2029,(R Z5737 u112 112),Z2029,Z2029⟩,⟨(R Z3183 u46 46),(R (R Z6878 u46 46) u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z333,(R Z4464 u96 96),(R Z7747 u64 64),Z333⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5109 u86 86),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2259,(R Z6042 u16 16),Z2259,Z2259⟩,⟨Z3430,(R Z7036 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1608,(R Z5242 u96 96),Z1608,Z1608⟩,⟨(R u120 Z2699 120),Z6426,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3722,(R Z7261 u46 46),Z3722,Z3722⟩⟩,⟨⟨Z811,(R (R Z4833 u78 78) u96 96),Z811,Z811⟩,⟨(R u68 Z1864 68),(R Z5571 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2897 120),Z6731,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨(R Z3982 u78 78),(R Z7426 u16 16),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4210,(R Z7639 u46 46),(R u68 Z171 68)⟩,⟨Z1160,(R Z4986 u96 96),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5818 u109 109) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3245,(R Z6916 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z378 68),(R Z4522 u109 109),(R Z7778 u46 46),(R u68 Z378 68)⟩,⟨Z1472,(R Z5132 u86 86),Z1472,Z1472⟩,⟨Z2447,(R Z6158 u47 47),Z2447,Z2447⟩,⟨Z3505,(R (R Z7079 u16 16) u47 47),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4744 u78 78) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1734 u42 42),(R Z5286 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2740 117),Z6546,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3775,(R (R Z7303 u16 16) u46 46),Z3775,Z3775⟩⟩,⟨⟨(R Z938 u27 27),(R Z4854 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,(R Z5603 u96 96),Z1937,Z1937⟩,⟨(R u57 Z2916 57),Z6774,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R Z4023 u78 78) u112 112),(R Z7446 u16 16),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4028 u78 78),(R Z7451 u16 16),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R (R Z4869 u78 78) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1951,(R Z5624 u96 96),Z1951,Z1951⟩,⟨(R u57 Z2922 57),(R Z6781 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4226 u112 112),(R Z7648 u46 46),(R u1 Z176 1)⟩,⟨Z1167,(R Z4994 u109 109),Z1167,Z1167⟩,⟨(R u106 Z2163 106),(R Z5837 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3257,Z6923,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R Z4542 u124 124),Z7789,(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5141 u86 86) u112 112),Z1487,Z1487⟩,⟨(R Z2453 u109 109),Z6210,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3540,(R Z7117 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z660,(R Z4750 u78 78),Z660,Z660⟩,⟨(R u106 Z1749 106),(R Z5297 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2745 117),(R Z6566 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3787,Z7332,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4072 u96 96),(R (R Z7470 u16 16) u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z4888 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,(R Z5656 u112 112),Z1974,Z1974⟩,⟨(R u57 Z3001 57),(R Z6803 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z248,Z4404,(R (R Z7684 u46 46) u64 64),Z248⟩,⟨(R u120 Z1215 120),(R Z5034 u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2198,(R Z5872 u124 124),Z2198,Z2198⟩,⟨Z3351,Z6946,Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4638 u109 109) u124 124),Z7835,(R u106 (R u90 Z482 90) 106)⟩,⟨Z1520,(R (R (R Z5175 u86 86) u112 112) u124 124),Z1520,Z1520⟩,⟨Z2599,(R Z6318 u16 16),Z2599,Z2599⟩,⟨Z3614,(R Z7191 u16 16),Z3614,Z3614⟩⟩,⟨⟨Z736,(R Z4772 u78 78),Z736,Z736⟩,⟨Z1803,(R Z5524 u109 109),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6642 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3861,Z7364,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4114,(R Z7500 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4914 u86 86) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2016,(R Z5717 u109 109),Z2016,Z2016⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6845 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z306,(R (R Z4444 u96 96) u112 112),(R Z7728 u46 46),Z306⟩,⟨(R u91 Z1374 91),(R Z5064 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2234,Z6002,Z2234,Z2234⟩,⟨Z3412,(R Z6997 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z561 4),Z4690,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1591 91),(R Z5228 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2660,Z6374,Z2660,Z2660⟩,⟨Z3683,Z7233,Z3683,Z3683⟩⟩,⟨⟨Z753,(R Z4820 u78 78),Z753,Z753⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2844 117),(R (R Z6705 u47 47) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3884,(R (R Z7410 u16 16) u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4168 u86 86),Z7567,(R u68 Z160 68)⟩,⟨Z1129,Z4973,Z1129,Z1129⟩,⟨(R u120 Z2059 120),(R Z5790 u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3205 u122 122),Z6896,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4482 u109 109),(R Z7759 u46 46),(R u4 Z346 4)⟩,⟨(R (R Z1415 u26 26) u27 27),(R (R Z5115 u86 86) u96 96),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6078,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩,⟨⟨Z607,(R Z4728 u124 124),Z607,Z607⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5251 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u53 Z2724 53),Z6462,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3733,(R Z7290 u47 47),Z3733,Z3733⟩⟩,⟨⟨(R Z859 u89 89),(R Z4840 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u53 Z1883 53),(R Z5584 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u120 Z2902 120),(R Z6749 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩,⟨(R (R Z3998 u78 78) u96 96),(R Z7432 u16 16),(R (R Z3998 u78 78) u96 96),(R (R Z3998 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4038 u78 78) u124 124),(R (R Z7457 u16 16) u46 46),(R u1 Z15 1)⟩,⟨Z966,(R Z4874 u78 78),Z966,Z966⟩,⟨Z1959,(R (R (R Z5629 u96 96) u109 109) u124 124),Z1959,Z1959⟩,⟨(R u57 Z2929 57),(R Z6785 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4236,Z7655,(R u65 Z206 65)⟩,⟨Z1176,Z5003,Z1176,Z1176⟩,⟨(R u106 Z2169 106),(R (R Z5844 u112 112) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3261,(R Z6933 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z418 65),(R Z4594 u112 112),(R (R Z7793 u46 46) u64 64),(R u65 Z418 65)⟩,⟨(R Z1498 u89 89),(R (R Z5158 u86 86) u112 112),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z6226,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3581,(R Z7136 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4756 u78 78) u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1761,(R Z5311 u124 124),Z1761,Z1761⟩,⟨(R u117 Z2750 117),(R Z6592 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3799,Z7337,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,(R (R Z7476 u16 16) u47 47),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,(R Z5677 u124 124),Z1990,Z1990⟩,⟨(R u57 Z3013 57),Z6824,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z254,Z4416,Z7689,Z254⟩,⟨(R u57 Z1254 57),(R (R Z5039 u112 112) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u47 47),Z5966,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3357,(R Z6970 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z517 u27 27),(R Z4654 u112 112),(R (R Z7843 u46 46) u47 47),(R Z517 u27 27)⟩,⟨Z1553,(R (R Z5180 u86 86) u124 124),Z1553,Z1553⟩,⟨Z2609,(R (R Z6334 u16 16) u46 46),Z2609,Z2609⟩,⟨Z3620,(R Z7195 u16 16),Z3620,Z3620⟩⟩,⟨⟨Z740,(R (R Z4777 u78 78) u112 112),Z740,Z740⟩,⟨Z1815,Z5530,Z1815,Z1815⟩,⟨Z2806,(R Z6662 u47 47),Z2806,Z2806⟩,⟨Z3868,(R Z7384 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4122 u86 86),(R Z7509 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4920 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,(R Z5722 u124 124),Z2022,Z2022⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z322,(R Z4450 u96 96),Z7735,Z322⟩,⟨(R u91 Z1384 91),(R Z5071 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2238,(R Z6016 u46 46),Z2238,Z2238⟩,⟨Z3418,(R Z7021 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z580 68),(R Z4698 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1595,Z5233,Z1595,Z1595⟩,⟨Z2668,(R Z6390 u47 47),Z2668,Z2668⟩,⟨Z3690,(R Z7244 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z757,(R Z4825 u78 78),Z757,Z757⟩,⟨(R u68 Z1853 68),(R (R Z5563 u109 109) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2848 117),(R Z6716 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨(R Z3974 u78 78),(R Z7418 u16 16),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4182 u86 86),Z7576,(R u68 Z164 68)⟩,⟨Z1146,Z4978,Z1146,Z1146⟩,⟨(R u120 Z2068 120),(R (R Z5799 u112 112) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6902 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4493,(R (R Z7763 u46 46) u47 47),(R u68 Z365 68)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z5121 u86 86) u96 96),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R Z2320 u46 46),(R Z6098 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3467,(R Z7072 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z619,(R Z4734 u78 78),Z619,Z619⟩,⟨(R u65 Z1689 65),(R Z5261 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z6478 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,(R Z7296 u16 16),Z3739,Z3739⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4846 u78 78) u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1900 117),(R (R Z5590 u96 96) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2906 120),(R Z6760 u46 46),(R u120 Z2906 120),(R u120 Z2906 120)⟩,⟨(R Z4006 u78 78),(R Z7439 u16 16),(R Z4006 u78 78),(R Z4006 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u78 78),(R Z7461 u16 16),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z4878 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R (R (R Z5635 u96 96) u112 112) u124 124),Z1965,Z1965⟩,⟨(R u121 Z2939 121),(R (R Z6789 u16 16) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4246,(R Z7666 u64 64),(R u65 Z213 65)⟩,⟨Z1180,Z5010,Z1180,Z1180⟩,⟨(R u106 Z2177 106),(R (R Z5851 u112 112) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3319,(R Z6937 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4610 u124 124),Z7803,(R u65 Z431 65)⟩,⟨Z1503,(R Z5164 u86 86),Z1503,Z1503⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6270,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R Z7159 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z717,(R (R (R Z4761 u78 78) u86 86) u112 112),Z717,Z717⟩,⟨Z1779,(R (R Z5513 u96 96) u109 109),Z1779,Z1779⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3808,Z7344,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4092 u109 109),(R Z7481 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2004,(R (R Z5684 u109 109) u124 124),Z2004,Z2004⟩,⟨(R u121 Z3039 121),Z6829,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4426 u96 96),(R Z7694 u47 47),(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1331 90),Z5049,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2222,Z5981,Z2222,Z2222⟩,⟨Z3375,(R Z6978 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z535 91),(R Z4668 u112 112),(R (R Z7849 u46 46) u47 47),(R u91 Z535 91)⟩,⟨Z1561,(R (R Z5190 u86 86) u124 124),Z1561,Z1561⟩,⟨Z2623,(R Z6342 u16 16),Z2623,Z2623⟩,⟨Z3644,(R (R Z7199 u16 16) u47 47),Z3644,Z3644⟩⟩,⟨⟨Z745,(R Z4782 u78 78),Z745,Z745⟩,⟨(R u4 Z1822 4),(R Z5535 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),Z6682,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3876,(R (R Z7396 u47 47) u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4142 u86 86),(R Z7527 u46 46),(R u4 Z146 4)⟩,⟨Z1087,(R Z4930 u112 112),Z1087,Z1087⟩,⟨Z2026,(R Z5733 u112 112),Z2026,Z2026⟩,⟨(R Z3180 u64 64),(R Z6874 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z329,(R (R Z4459 u96 96) u124 124),Z7739,Z329⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5106 u86 86),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3425,(R (R Z7031 u46 46) u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z587 68),Z4704,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1599,(R Z5238 u96 96),Z1599,Z1599⟩,⟨Z2681,Z6406,Z2681,Z2681⟩,⟨Z3718,(R Z7253 u46 46),Z3718,Z3718⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4830 u78 78) u96 96) u109 109),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1860 68),(R Z5567 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2894 120),Z6722,(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨(R (R Z3978 u78 78) u86 86),(R Z7423 u16 16),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4204 u96 96),(R Z7601 u46 46),(R u68 Z168 68)⟩,⟨Z1156,(R (R Z4983 u96 96) u109 109),Z1156,Z1156⟩,⟨(R u57 Z2095 57),(R Z5814 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3237 u47 47),Z6910,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z372 68),Z4510,Z7770,(R u68 Z372 68)⟩,⟨Z1469,(R Z5129 u86 86),Z1469,Z1469⟩,⟨Z2444,Z6138,Z2444,Z2444⟩,⟨Z3500,(R Z7076 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z646 u78 78),(R Z4740 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5282 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),(R Z6530 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3759,(R Z7300 u16 16),Z3759,Z3759⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4851 u78 78) u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1913 117),(R Z5599 u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2910 120),Z6768,(R u120 Z2910 120),(R u120 Z2910 120)⟩,⟨(R (R Z4018 u78 78) u109 109),(R (R Z7443 u16 16) u64 64),(R (R Z4018 u78 78) u109 109),(R (R Z4018 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R (R Z7465 u16 16) u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z4883 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,(R (R Z5644 u96 96) u124 124),Z1970,Z1970⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z225,Z4378,(R Z7678 u46 46),Z225⟩,⟨Z1184,Z5027,Z1184,Z1184⟩,⟨(R (R u106 Z2186 106) u122 122),Z5862,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3331,(R (R Z6942 u16 16) u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4622 u109 109) u112 112),(R Z7824 u47 47),(R (R Z464 u26 26) u42 42)⟩,⟨Z1510,(R (R (R Z5169 u86 86) u109 109) u124 124),Z1510,Z1510⟩,⟨Z2576,(R Z6306 u16 16),Z2576,Z2576⟩,⟨Z3595,(R Z7173 u16 16),Z3595,Z3595⟩⟩,⟨⟨Z732,(R (R Z4766 u78 78) u86 86),Z732,Z732⟩,⟨Z1789,(R Z5519 u96 96),Z1789,Z1789⟩,⟨(R u53 Z2762 53),(R Z6626 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3854,Z7353,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4102,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4909 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,(R Z5699 u124 124),Z2010,Z2010⟩,⟨(R Z3073 u64 64),(R Z6835 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z301,(R Z4435 u96 96),(R Z7723 u46 46),Z301⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5059 u86 86),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2228,Z5990,Z2228,Z2228⟩,⟨Z3385,(R Z6988 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z548 4),Z4676,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,Z5223,Z1568,Z1568⟩,⟨Z2645,Z6354,Z2645,Z2645⟩,⟨Z3671,Z7220,Z3671,Z3671⟩⟩,⟨⟨Z749,(R Z4815 u78 78),Z749,Z749⟩,⟨(R u4 Z1831 4),(R Z5551 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6694 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3880,(R Z7402 u16 16),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4158 u86 86) u109 109),Z7534,(R u4 Z155 4)⟩,⟨Z1095,Z4967,Z1095,Z1095⟩,⟨Z2030,(R Z5744 u124 124),Z2030,Z2030⟩,⟨Z3198,(R (R Z6880 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨Z334,(R Z4466 u96 96),(R Z7750 u46 46),Z334⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5110 u86 86),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2261,Z6050,Z2261,Z2261⟩,⟨Z3443,(R Z7038 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z595,(R Z4722 u124 124),Z595,Z595⟩,⟨Z1611,(R (R Z5244 u96 96) u124 124),Z1611,Z1611⟩,⟨(R u120 Z2704 120),Z6430,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3725,(R Z7269 u47 47),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4835 u78 78) u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1865,Z5576,Z1865,Z1865⟩,⟨(R u120 Z2898 120),(R Z6733 u16 16),(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨(R Z3983 u78 78),(R Z7428 u16 16),(R Z3983 u78 78),(R Z3983 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4218,Z7641,(R u68 Z172 68)⟩,⟨Z1161,(R (R Z4988 u96 96) u124 124),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3246,(R Z6917 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z379 68),(R Z4526 u112 112),(R Z7783 u46 46),(R u68 Z379 68)⟩,⟨Z1473,(R (R Z5135 u86 86) u124 124),Z1473,Z1473⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6168 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3506,(R Z7080 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4745 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1736 u42 42),(R (R Z5289 u109 109) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2741 117),Z6548,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3778,(R (R Z7304 u16 16) u47 47),Z3778,Z3778⟩⟩,⟨⟨Z940,(R (R Z4856 u78 78) u124 124),Z940,Z940⟩,⟨Z1940,(R (R Z5605 u96 96) u124 124),Z1940,Z1940⟩,⟨(R u57 Z2917 57),(R Z6775 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7447 u16 16),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33121 ok33121)
