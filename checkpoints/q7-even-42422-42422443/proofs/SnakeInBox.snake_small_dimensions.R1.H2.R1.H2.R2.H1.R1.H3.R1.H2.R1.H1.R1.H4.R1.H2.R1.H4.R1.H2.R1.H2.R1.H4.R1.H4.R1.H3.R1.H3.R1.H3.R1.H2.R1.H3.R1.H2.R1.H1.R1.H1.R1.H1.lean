import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37302 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326221) (lf 7231790286609372577804) (lf 155653)) (node (lf 127005875364007) (lf 819749699107340332) (lf 8117423177522647384120) (lf 127005875364007)) (node (lf 1144019321196298414) (lf 1135019264605519900) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17047486670) (lf 9298239989218691383372) (lf 17047486670) (lf 17047486670))) (node (node (lf 1006739467) (lf 3350935) (lf 6494001589552452780046) (lf 1006739467)) (node (lf 130304812884133) (lf 1008906381015384118) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286981) (lf 12080283700) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 1022413881831981068) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1220629) (lf 3342697) (lf 6493974572352735019030) (lf 1220629)) (node (lf 6863008549520194945170) (lf 123154362794068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12322920480632667160590) (lf 16107044954) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 1022413882771505178) (lf 8523751535) (lf 8523751535))) (node (node (lf 33537051025429) (lf 9060384796) (lf 7674638256163890004000) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 1144052852743716988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12618104419557713788998) (lf 1135006070466052148) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800679) (lf 1022424879364341808) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1138823) (lf 3326231) (lf 8117261023746805940236) (lf 1138823)) (node (lf 7046897705) (lf 1135001673023848492) (lf 8117540284307098763344) (lf 7046897705)) (node (lf 466993) (lf 125351037190172) (lf 466993) (lf 466993)) (node (lf 15101304993) (lf 1135030259721961556) (lf 15101304993) (lf 15101304993))) (node (node (lf 24740957921293) (lf 3342663) (lf 6936669407425293664276) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 1008908580172857402) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 1022408384407977998) (lf 909421) (lf 909421))) (node (node (lf 10256632912558071889926) (lf 3473779) (lf 8560280124589605617686) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 1008923973335646294) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192783) (lf 139654083887216) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 1130504672277626912) (lf 17114718415) (lf 17114718415))) (node (node (lf 85837127663781805736280076) (lf 138547391594524) (lf 8117450185926272122912) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 16107044892) (lf 4094124061) (lf 4094124061)) (node (lf 12691792317210438467608) (lf 1144014369366638646) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 1022438074040942648) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3211559) (lf 8117306059743079727116) (lf 1155205)) (node (lf 11745468587) (lf 1135002772535476270) (lf 11745468587) (lf 11745468587)) (node (lf 55531042021443) (lf 1135039055815114780) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 1135030259721961562) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 7969714097152671875092) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 1008918475643289676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 13690945612) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 1022407285298987028) (lf 2056431) (lf 2056431))) (node (node (lf 5972893717) (lf 3408255) (lf 6789194537325686030362) (lf 5972893717)) (node (lf 30239992635415) (lf 1026943869269082208) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353737) (lf 1144008871808499756) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1130504672546062372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87650737709102135901454371) (lf 12483354682) (lf 8560226089090658467876) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 1026916379263352860) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817037) (lf 1080966172667232314) (lf 53332555817037) (lf 53332555817037)) (node (lf 14093884496544902529086) (lf 1022435875420307518) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3424565) (lf 8117459182130410602508) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1080962874132037637) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 98967723868206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8855473108646722584676) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3539291) (lf 8117396136133673811988) (lf 5436219409)) (node (lf 131953275027624) (lf 963883578881130574) (lf 131953275027624) (lf 131953275027624)) (node (lf 121510062301325) (lf 737364) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 1130491477466808342) (lf 7315693613) (lf 7315693613))) (node (node (lf 50029725442059) (lf 95666571690012) (lf 8117540254620284813338) (lf 50029725442059)) (node (lf 1515577) (lf 1080989263955099748) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 9371864819434403758126) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 1130507971215212582) (lf 811059) (lf 811059))) (node (node (lf 125906229502117) (lf 15435874309) (lf 7231970450385677025328) (lf 125906229502117)) (node (lf 4228309039) (lf 100061195714588) (lf 4228309039) (lf 4228309039)) (node (lf 51132995575837) (lf 1080976068271833164) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 1044959922079203408) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3260687) (lf 8559955859918876213260) (lf 155655)) (node (lf 8486322024707362447494) (lf 918828890909671468) (lf 8117459208518689669180) (lf 8486322024707362447494)) (node (lf 4228325409) (lf 117653516222492) (lf 4228325409) (lf 4228325409)) (node (lf 53332555800657) (lf 1135020364117262414) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 5033287691) (lf 3522881) (lf 7674638246268285353998) (lf 5033287691)) (node (lf 8707709976289488486564) (lf 1080963975053443126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047159881) (lf 126455917625396) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960214593576) (lf 1022424876948422668) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46732801187861) (lf 3457387) (lf 8117288050842128351254) (lf 46732801187861)) (node (lf 33538930286629) (lf 131948912214021) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448519) (lf 126458870415456) (lf 14027448519) (lf 14027448519)) (node (lf 7449927759) (lf 1022424877887946778) (lf 7449927759) (lf 7449927759))) (node (node (lf 51131384569883) (lf 6040027141) (lf 6936804522011184791584) (lf 51131384569883)) (node (lf 103916399648939) (lf 11677319196) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384967) (lf 9298185932829023305780) (lf 14564384967) (lf 14564384967)) (node (lf 7986798647) (lf 1022435874480783408) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3490077) (lf 6493974566855176880140) (lf 1204363)) (node (lf 15637749927) (lf 1144008872412823596) (lf 15637749927) (lf 15637749927)) (node (lf 4765294659) (lf 139646433181724) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1144040757645852756) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 7674539170375017906196) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 1080966174076698682) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107521035) (lf 12482936890) (lf 6107521035) (lf 6107521035)) (node (lf 892971) (lf 1130504671069667342) (lf 892971) (lf 892971))) (node (node (lf 118209782145171) (lf 3449251) (lf 6789122479731647971354) (lf 118209782145171)) (node (lf 846777897163571364) (lf 1144031962157006934) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 101553901350691461298487368) (lf 9371729710346070769708) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856913489) (lf 1130507970812559392) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214830097) (lf 139646432673799) (lf 8117504229121800667168) (lf 2214830097)) (node (lf 68723570860085) (lf 819749693805658140) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384969) (lf 9371954895824997842998) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1022424880169648188) (lf 2072701) (lf 2072701)))) (node (node (node (lf 122887) (lf 3375405) (lf 6789194529629104635916) (lf 122887)) (node (lf 11745452195) (lf 837768490630152197) (lf 11745452195) (lf 11745452195)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 1135033558256894042) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 113259295359110) (lf 3490135) (lf 7231862348601457147924) (lf 113259295359110)) (node (lf 3288719401) (lf 1035940073407561804) (lf 3288719401) (lf 3288719401)) (node (lf 100344827885064449117683724) (lf 131955086458956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 1130504671472320532) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 3244417) (lf 8560081968405024210970) (lf 10268893333)) (node (lf 105015777091763) (lf 1080987064797626464) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670280) (lf 9298167914032467279916) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 1022424878559035428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476983971) (lf 1089620) (lf 7010591501604692099110) (lf 11476983971)) (node (lf 139100906021037) (lf 837768490630152220) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605909) (lf 9298167921729048674362) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849825) (lf 1022431477776384068) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1106053) (lf 3424567) (lf 8560280119092047478796) (lf 1106053)) (node (lf 97318390292645) (lf 1144013269854748677) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023109831) (lf 113261375242286) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 9372081021903331885156) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570207763) (lf 3391845) (lf 8117414150532183326740) (lf 5570207763)) (node (lf 3959857203) (lf 1008919575289135182) (lf 3959857203) (lf 3959857203)) (node (lf 130305886822541) (lf 16107044948) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 1022420479572934678) (lf 16175177957) (lf 16175177957))) (node (node (lf 10404368996933625331722) (lf 100064484048924) (lf 6936714450018637217824) (lf 10404368996933625331722)) (node (lf 12416639145) (lf 1144039658604183652) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610133) (lf 8855446057362144362542) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056403) (lf 1022431475763118118) (lf 2056403) (lf 2056403))) (node (node (lf 8412526040113556504708) (lf 16107217008) (lf 8117414165925346115632) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 1144014369366392860) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553499295948) (lf 9371909871923351961676) (lf 138553499295948) (lf 138553499295948)) (node (lf 3514795) (lf 5903597691702104670220) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 6125012663782550487052) (lf 286739)) (node (lf 3288670247) (lf 94564040146949) (lf 8117459212916736180292) (lf 3288670247)) (node (lf 516129) (lf 131948912214044) (lf 516129) (lf 516129)) (node (lf 53332555735073) (lf 1080981565829988436) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13624254603) (lf 3227973) (lf 5903633724897170210836) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1144014369970962486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 102266795671606) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 1022435872064864268) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83418980840616371656237060) (lf 3375473) (lf 7674638250666331865110) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 138547525812308) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967695) (lf 126459138850916) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 1130524463084568602) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537319477261) (lf 123154362794012) (lf 7674692299359418548256) (lf 33537319477261)) (node (lf 9224227824150620029098) (lf 13690830876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14430134423) (lf 9371981916323250487348) (lf 14430134423) (lf 14430134423)) (node (lf 1900728) (lf 1022420481854636088) (lf 1900728) (lf 1900728)))) (node (node (node (lf 1597587) (lf 3244321) (lf 7231844329804901122060) (lf 1597587)) (node (lf 12416589993) (lf 918829990421299246) (lf 12416589993) (lf 12416589993)) (node (lf 13356277955) (lf 1135030259721961500) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 1135024762163773526) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 94567463469188) (lf 3457359) (lf 6051252713483388846100) (lf 94567463469188)) (node (lf 131403519221903) (lf 1144016568994218042) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893198019) (lf 125356808634426) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1022431474152505358) (lf 614443) (lf 614443))) (node (node (lf 963870386017198214) (lf 3391869) (lf 7305631313796454940698) (lf 963870386017198214)) (node (lf 846777897163456660) (lf 125353251864666) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 101553901350691461298454544) (lf 8264979109117012951084) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584161873) (lf 1022431475360464928) (lf 7584161873) (lf 7584161873))) (node (node (lf 10625756950164750401552) (lf 11543830572) (lf 6789149506826970382372) (lf 10625756950164750401552)) (node (lf 4094074925) (lf 1008900880973791260) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 9372080996614564446262) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852565098911132447113276) (lf 1130517868296405052) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3506477) (lf 7674638245168773726220) (lf 1171591)) (node (lf 12550758539) (lf 918833288956182580) (lf 12550758539) (lf 12550758539)) (node (lf 8412634141899923931268) (lf 113261241024556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 8855464099248444571744) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 2214731791) (lf 3277145) (lf 7231871355800711905300) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 1135019265209892940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510062301387) (lf 117661569302606) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 1130511268542185492) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780629) (lf 95666437472263) (lf 8117414153830718210074) (lf 10805780629)) (node (lf 105015777091735) (lf 1144037459110920197) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107603027) (lf 9371981911925203976236) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367650955440) (lf 1022435873675477028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 29140078338083) (lf 737285) (lf 7231979452087373643814) (lf 29140078338083)) (node (lf 138551150198964) (lf 1026919677798285340) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718605853) (lf 9298194943326812946490) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040481) (lf 1022431477910601798) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1253509) (lf 3277113) (lf 5903633721598635327502) (lf 1253509)) (node (lf 95119232770189) (lf 918834388467810358) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489772093574) (lf 123156980039726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071984270166999238) (lf 124807858315334) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12013707411) (lf 3539301) (lf 8117450179329202356244) (lf 12013707411)) (node (lf 12550840499) (lf 1144027563976278094) (lf 12550840499) (lf 12550840499)) (node (lf 8707800064226900869260) (lf 123159664394326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1130512368188047382) (lf 16980484325) (lf 16980484325))) (node (node (lf 12483518602) (lf 102263641554972) (lf 6494001599448057430048) (lf 12483518602)) (node (lf 833265998702641304) (lf 1135033558861054054) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 102762974726248130400632852) (lf 9372026949020989390894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 1044959919260631078) (lf 1728691) (lf 1728691))) (node (node (lf 56628003266595) (lf 16912539772) (lf 7674728336952530599984) (lf 56628003266595)) (node (lf 140200551866551) (lf 1035930175722176540) (lf 140200551866551) (lf 140200551866551)) (node (lf 138553499295948) (lf 1144026463994593356) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 7010456379322219577356) (lf 1138821)) (node (lf 3825541157) (lf 1026915281966759980) (lf 7969930297422576746566) (lf 3825541157)) (node (lf 4094042145) (lf 1035945568885194780) (lf 4094042145) (lf 4094042145)) (node (lf 6510288929) (lf 131948912263252) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476885643) (lf 3211591) (lf 5903651739295679725588) (lf 11476885643)) (node (lf 26941189316623) (lf 102263507550266) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564335817) (lf 117659958689846) (lf 14564335817) (lf 14564335817)) (node (lf 15638241449) (lf 1022399588314824718) (lf 15638241449) (lf 15638241449))) (node (node (lf 810731505810817156) (lf 3539313) (lf 8117414151631694954518) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 139647037456468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 131956831289446) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 1130494776672829472) (lf 16175194287) (lf 16175194287))) (node (node (lf 51129237020685) (lf 126452763508764) (lf 7969849211738563002400) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 737308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348821) (lf 9297996782744185028662) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 1022424879901212728) (lf 2056315) (lf 2056315)))) (node (node (node (lf 106501) (lf 3195173) (lf 8560009903114404757516) (lf 106501)) (node (lf 3154485291) (lf 1008901983103090734) (lf 3154485291) (lf 3154485291)) (node (lf 14161633475) (lf 1135032458745249820) (lf 14161633475) (lf 14161633475)) (node (lf 811043) (lf 9371981935014948159574) (lf 811043) (lf 811043))) (node (node (lf 1171471) (lf 3342673) (lf 6936696429023057936404) (lf 1171471)) (node (lf 131403384938639) (lf 112159246417996) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 139650460008506) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 1044959917650018318) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 3506557) (lf 8560009910810986151962) (lf 3825410071)) (node (lf 34638441930775) (lf 138547391594586) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178595529) (lf 9298086849239174463532) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225344864161882050265136) (lf 1044959918857977888) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 15033704600) (lf 12080701492) (lf 7674638258362913259556) (lf 15033704600)) (node (lf 8389107757) (lf 810743593928343580) (lf 8389107757) (lf 8389107757)) (node (lf 104576584816600607743361050) (lf 1144016568389894202) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139104999932092) (lf 1044959920737026108) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 139271) (lf 3440943) (lf 7231970430594467725324) (lf 139271)) (node (lf 24741897609229) (lf 98964972716084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 125355869110316) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 9371981940512506298464) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3288473613) (lf 3391835) (lf 7231916391796985692180) (lf 3288473613)) (node (lf 132503030833321) (lf 1144026463994478599) (lf 132503030833321) (lf 132503030833321)) (node (lf 121509793849485) (lf 131955220676686) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 1022438071625023508) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563942553) (lf 1089564) (lf 8117459189826991996954) (lf 14563942553)) (node (lf 855785096552530086) (lf 1035953267547095140) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 117661905731730) (lf 6863008546213539004462) (lf 117661905731730) (lf 117661905731730)) (node (lf 958515) (lf 1022418281623388198) (lf 958515) (lf 958515))) (node (node (lf 88253503491431971867082756) (lf 15033171975) (lf 6936804530807277813808) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 1144013269854748700) (lf 1564735) (lf 1564735)) (node (lf 68725987057741) (lf 9371873843126332932172) (lf 68725987057741) (lf 68725987057741)) (node (lf 925793) (lf 1022438074980466758) (lf 925793) (lf 925793)))) (node (node (node (lf 1646745) (lf 3440955) (lf 8117261024846317568014) (lf 1646745)) (node (lf 103915728511117) (lf 963870384875814966) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416071) (lf 100067638165556) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1022401787203895308) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3457383) (lf 8117540251321749930004) (lf 14161207443)) (node (lf 12282388643) (lf 6040485893) (lf 12282388643) (lf 12282388643)) (node (lf 1695823) (lf 139652339056726) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1044959918186889238) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143888236557) (lf 113258757996572) (lf 6936768493214165762080) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 1135039056419192944) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1761367) (lf 8486322028001467220020) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 846773495223779376) (lf 8389566517) (lf 8389566517))) (node (node (lf 88859811120682653817520134) (lf 783720902088310828) (lf 8560226095687728234544) (lf 88859811120682653817520134)) (node (lf 1144019321196298414) (lf 112156226453532) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114521807) (lf 9371954907919625748556) (lf 17114521807) (lf 17114521807)) (node (lf 3326217) (lf 6493920523659648335884) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 7674512144379207122956) (lf 286725)) (node (lf 6715398561535624495238) (lf 837764097616855084) (lf 8117423179721670639676) (lf 6715398561535624495238)) (node (lf 4228358193) (lf 1144026463994478620) (lf 4228358193) (lf 4228358193)) (node (lf 139653010866382) (lf 9372026965513663807564) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 1812045835) (lf 3375425) (lf 7305658328797149446158) (lf 1812045835)) (node (lf 130303739076749) (lf 1008906381149601846) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 12080332852) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 1022418279878557708) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801122323) (lf 3359083) (lf 6789122477532624715798) (lf 46732801122323)) (node (lf 1482805) (lf 125351037140997) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 16912449626) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1022418280818081818) (lf 7584211023) (lf 7584211023))) (node (node (lf 51129237069845) (lf 117653515763717) (lf 7969786161343779700768) (lf 51129237069845)) (node (lf 105016045559987) (lf 1144052852273938439) (lf 105016045559987) (lf 105016045559987)) (node (lf 12618104419007622332438) (lf 1144013269855010868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 1130511270421233712) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204359) (lf 3244315) (lf 8559982881516640485388) (lf 1204359)) (node (lf 11342766245) (lf 1135001673158066220) (lf 8560280156475442823248) (lf 11342766245)) (node (lf 466977) (lf 126450683035676) (lf 466977) (lf 466977)) (node (lf 15101272273) (lf 1144037459110920276) (lf 15101272273) (lf 15101272273))) (node (node (lf 42333143965709) (lf 3375437) (lf 7010456383720266088468) (lf 42333143965709)) (node (lf 97318524510375) (lf 1026922976333217797) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 139650191573046) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 1130494775464869902) (lf 893027) (lf 893027))) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 6051252716781923729434) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 1026938369496236037) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434513) (lf 139654889193596) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 1022420480244023328) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663780156267462668) (lf 138547525812252) (lf 7674737335355692335136) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 16912449564) (lf 8389107771) (lf 8389107771)) (node (lf 12691792317210304249880) (lf 9371909859828724056118) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072827) (lf 1130524465097834552) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1220741) (lf 3227943) (lf 6494001588452941152268) (lf 1220741)) (node (lf 11611234467) (lf 1135002772669693998) (lf 11611234467) (lf 11611234467)) (node (lf 55531042086981) (lf 1144046255204073500) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1144037459110920282) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105863934074886) (lf 3539285) (lf 8117288049742616723476) (lf 9961593105863934074886)) (node (lf 1450033) (lf 1008918475777507404) (lf 1450033) (lf 1450033)) (node (lf 51132458639373) (lf 123158993305676) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 1022408384810631188) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 3441023) (lf 6936768489915630878746) (lf 3825475609)) (node (lf 34638307581975) (lf 1026943869403299936) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322191048) (lf 9298122878036193493036) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057856689) (lf 1022420480512458788) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11208532131) (lf 13691314252) (lf 6936768496512700645414) (lf 11208532131)) (node (lf 68723570745373) (lf 1080959575597105180) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 1135009369000984634) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114718399) (lf 1130524465500487742) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 335897) (lf 3473717) (lf 8117504218126684389388) (lf 335897)) (node (lf 90673421238059478307651596) (lf 1080962875541815348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768226848774) (lf 100067235512366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127207) (lf 9298194966416557129828) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1204243) (lf 3318163) (lf 7231970434992514236436) (lf 1204243)) (node (lf 131953275011240) (lf 963883579015348302) (lf 131953275011240) (lf 131953275011240)) (node (lf 130306155323533) (lf 15033172052) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 1022408384944848918) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738724379) (lf 98959536390149) (lf 8560280126788628873242) (lf 50031738724379)) (node (lf 3825655861) (lf 1135032459349426276) (lf 3825655861) (lf 3825655861)) (node (lf 51133264076821) (lf 1080959575597416494) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 1022424878693253158) (lf 679987) (lf 679987))) (node (node (lf 6641602578041397330052) (lf 15436128358) (lf 7305757426680649449520) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 100061598367772) (lf 8523341879) (lf 8523341879)) (node (lf 68725718556701) (lf 1135019264605585484) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 1022438076188426328) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 5903633720499123699724) (lf 548871)) (node (lf 8486322024707295297670) (lf 94563637493765) (lf 8117540273311982485564) (lf 8486322024707295297670)) (node (lf 516153) (lf 6040485916) (lf 516153) (lf 516153)) (node (lf 6510321753) (lf 9371954909019137376334) (lf 6510321753) (lf 6510321753))) (node (node (lf 9597722763) (lf 3547567) (lf 8117360104038119899150) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1135007170581987382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 131953475846196) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 1130511268005314572) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83417800140907063963435012) (lf 3506539) (lf 8560009908611962896406) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 131950321729620) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858267791) (lf 131956428636256) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 1022431474957811738) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888187405) (lf 8926216220) (lf 7010591498306157215776) (lf 18143888187405)) (node (lf 103916399648923) (lf 12080021532) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384919) (lf 9371972909123995729972) (lf 14564384919) (lf 14564384919)) (node (lf 7986667575) (lf 1022438073504071728) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3522845) (lf 6789122472035066576908) (lf 1335435)) (node (lf 11879653541) (lf 810743599364210734) (lf 11879653541) (lf 11879653541)) (node (lf 5033746499) (lf 1026943867054456860) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 1135039055815114836) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 7969687075554907602964) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1135009369605242938) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214411) (lf 117660227125306) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 1130506870092955662) (lf 909355) (lf 909355))) (node (node (lf 819738705199775878) (lf 3187075) (lf 6936696432321592819738) (lf 819738705199775878)) (node (lf 846777897163571348) (lf 123154228576346) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 101553310987325458780586000) (lf 6862999537914772619308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 1022424878290599968) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509830173) (lf 139647037456412) (lf 8560226086891635212320) (lf 6509830173)) (node (lf 33539064438813) (lf 837764092583575580) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564384921) (lf 8486529194683838267446) (lf 14564384921) (lf 14564384921)) (node (lf 8389501021) (lf 1022425979681292348) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 188423) (lf 3391789) (lf 6936768482219049484300) (lf 188423)) (node (lf 12550791339) (lf 837768495663366196) (lf 12550791339) (lf 12550791339)) (node (lf 97926681115943860034904068) (lf 100067101294636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 64328208785445) (lf 1135039055815114842) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 113261375774854) (lf 3178841) (lf 8117306064141126238228) (lf 113261375774854)) (node (lf 3288719377) (lf 1080976068271767557) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 138552156323916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 1022420479438716948) (lf 2056395) (lf 2056395))) (node (node (lf 10805780631) (lf 9059926021) (lf 8117396139432208695322) (lf 10805780631)) (node (lf 101717107957927) (lf 1080987064931844192) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 9371954890327439704108) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587504) (lf 1130511269615927332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013854883) (lf 1106004) (lf 7231952430489609371686) (lf 12013854883)) (node (lf 139100905971885) (lf 98961684070428) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398294557) (lf 9371954898024021098554) (lf 51133398294557) (lf 51133398294557)) (node (lf 1040509) (lf 1022435875822960708) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1253511) (lf 3473719) (lf 5903624714399380570126) (lf 1253511)) (node (lf 103915728511147) (lf 1144013270325116980) (lf 103915728511147) (lf 103915728511147)) (node (lf 7896134315035445444742) (lf 11677630510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 9372026979807314968678) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3424613) (lf 8560136008302017871892) (lf 1812127763)) (node (lf 3557187619) (lf 1026933971449659397) (lf 3557187619) (lf 3557187619)) (node (lf 130306960629901) (lf 16912449620) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 1130506870629826582) (lf 16980517101) (lf 16980517101))) (node (node (lf 102264984453258) (lf 100064618266652) (lf 7010501426313609642016) (lf 102264984453258)) (node (lf 12416639129) (lf 1144039658738401380) (lf 12416639129) (lf 12416639129)) (node (lf 51132995510293) (lf 9371954891426951331886) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 1130517866820010022) (lf 2056371) (lf 2056371))) (node (node (lf 8412526040113757855876) (lf 16107233392) (lf 8560136023695180660784) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 927843783054671900) (lf 69823216705583) (lf 69823216705583)) (node (lf 15034196172) (lf 1008918473160212556) (lf 15034196172) (lf 15034196172)) (node (lf 3547567) (lf 6493893502061884063756) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3293461) (lf 6493947545257412608012) (lf 548883)) (node (lf 3825541159) (lf 94566926204972) (lf 8560226106682844512324) (lf 3825541159)) (node (lf 4094107697) (lf 138546787287068) (lf 4094107697) (lf 4094107697)) (node (lf 6510321697) (lf 1135024762163740756) (lf 6510321697) (lf 6510321697))) (node (node (lf 10403045515) (lf 3260741) (lf 6789077440436839301140) (lf 10403045515)) (node (lf 1433647) (lf 918836583665713157) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 112162400469046) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 1022438071088152588) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516071190675) (lf 3408241) (lf 8117360108436166410262) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 139646433132549) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893197967) (lf 131956697071716) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 1044959918455324698) (lf 16175194343) (lf 16175194343))) (node (node (lf 51129505521677) (lf 125351036682245) (lf 8117414157129253093408) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 13825064988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430036119) (lf 9298239976024551850036) (lf 14430036119) (lf 14430036119)) (node (lf 1769656) (lf 1130506872911527992) (lf 1769656) (lf 1769656)))) (node (node (node (lf 1597603) (lf 3359011) (lf 7674566187574735667212) (lf 1597603)) (node (lf 15637815465) (lf 95666437783598) (lf 15637815465) (lf 15637815465)) (node (lf 14161584323) (lf 1144037459110920220) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 9298167937122211463254) (lf 1859683) (lf 1859683))) (node (node (lf 112159649513604) (lf 3211601) (lf 6125039689778361270292) (lf 112159649513604)) (node (lf 105015105904807) (lf 927853682350473292) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 126456320278586) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 1022435872199081998) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253401) (lf 3416479) (lf 7674566195271317061658) (lf 1253401)) (node (lf 1499191) (lf 126452763508826) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461164236816) (lf 9371783753541599313964) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161841) (lf 1022435873407041568) (lf 7584161841) (lf 7584161841))) (node (node (lf 1319064) (lf 11678031918) (lf 7010510435711887654948) (lf 1319064)) (node (lf 4094074909) (lf 1080958476085461020) (lf 4094074909) (lf 4094074909)) (node (lf 12765696388745191374922) (lf 9371864826031473524794) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139104127525053) (lf 1022435875286089788) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1237127) (lf 3522861) (lf 8117360102938608271372) (lf 1237127)) (node (lf 6862972516324592599178) (lf 98961684070405) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026930679425286276) (lf 11543412780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 9298185957018279116896) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473615) (lf 3293529) (lf 6789194534027151147028) (lf 3288473615)) (node (lf 97318524526761) (lf 1135019265344110668) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912724082829) (lf 13825163342) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1022425976996937748) (lf 1941613) (lf 1941613))) (node (node (lf 12416393365) (lf 112159246352389) (lf 7674701303260138422298) (lf 12416393365)) (node (lf 101717107859607) (lf 1144037459580928096) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107619411) (lf 9372026947921477763116) (lf 6107619411) (lf 6107619411)) (node (lf 1085497268139327664) (lf 1022438072698765348) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 55528357437477) (lf 1089626) (lf 7305766428382346068006) (lf 55528357437477)) (node (lf 138551150198956) (lf 1035926877187244060) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555767885) (lf 9372026955618059157562) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389533793) (lf 1130517868967493702) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1384581) (lf 3309881) (lf 8117243010447808053262) (lf 1384581)) (node (lf 103915460059277) (lf 927841587856785462) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486466157489704943750) (lf 131953073193006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999206) (lf 1022395190134030348) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14161191059) (lf 3359079) (lf 8117459186528457113620) (lf 14161191059)) (node (lf 12148170915) (lf 1144027564110495822) (lf 12148170915) (lf 12148170915)) (node (lf 8707854109071898132620) (lf 126458199326806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1022431474689376278) (lf 15906676941) (lf 15906676941))) (node (node (lf 102264984453258) (lf 112155286536197) (lf 6789149504627947126816) (lf 102264984453258)) (node (lf 1531963) (lf 1135033558995271782) (lf 1531963) (lf 1531963)) (node (lf 102762974708232082422267924) (lf 9372080992216517935150) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 137454121795762) (lf 1022418282294476848) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 56628540203047) (lf 17046741118) (lf 8117450194722365145136) (lf 56628540203047)) (node (lf 140200551866543) (lf 1144016568389681180) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101255887) (lf 8412724216084984234060) (lf 15101255887) (lf 15101255887)) (node (lf 3227913) (lf 5903624713299868942348) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 7305604284502109274124) (lf 1204357)) (node (lf 7046766629) (lf 1035922481221517356) (lf 8560226107782356140102) (lf 7046766629)) (node (lf 499761) (lf 1080981565829988380) (lf 499761) (lf 499761)) (node (lf 6510223393) (lf 138546787336276) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624369291) (lf 3227975) (lf 6125012668180596998164) (lf 13624369291)) (node (lf 34637904994319) (lf 102260621656069) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638077641) (lf 12214550582) (lf 15638077641) (lf 15638077641)) (node (lf 16175145161) (lf 1130485979371716622) (lf 16175145161) (lf 16175145161))) (node (node (lf 98966046916740) (lf 3359091) (lf 8117423158830949711894) (lf 98966046916740)) (node (lf 103916265447603) (lf 117653784674309) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750412365) (lf 138553901154406) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1022413883174158368) (lf 17114718439) (lf 17114718439))) (node (node (lf 51131384569877) (lf 126452897726492) (lf 8117423164328507850784) (lf 51131384569877)) (node (lf 1548349) (lf 15033171996) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 9371783759039157452854) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 1130512370469748792) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3260709) (lf 6493992581253686394892) (lf 172037)) (node (lf 3959791659) (lf 1026916381478387758) (lf 3959791659) (lf 3959791659)) (node (lf 8338874188302428700867) (lf 1144039658134208540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 9372026971011221946454) (lf 1876195) (lf 1876195))) (node (node (lf 43433863553039) (lf 3375445) (lf 7010483405318030360596) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 963882479369502796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 113263388508236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 1022399588717477908) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 3539325) (lf 8117306067439661121562) (lf 5972893719)) (node (lf 65425170178103) (lf 138547525812314) (lf 65425170178103) (lf 65425170178103)) (node (lf 132506252353743) (lf 94564040474668) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 1022408385884373028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15033704600) (lf 12214902838) (lf 8117360116132747804708) (lf 15033704600)) (node (lf 8389107741) (lf 819750793317302300) (lf 8389107741) (lf 8389107741)) (node (lf 12765696388194831515674) (lf 8855401027962940342330) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548160517701820) (lf 1130531062436134972) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 335877) (lf 3457327) (lf 8117414146134136815628) (lf 335877)) (node (lf 26941055082509) (lf 1008905281503756340) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 131952938975276) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070778040484) (lf 9298240000213807661152) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5435957261) (lf 3440987) (lf 7674638249566820237332) (lf 5435957261)) (node (lf 97318457409704) (lf 1144026464598868044) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510062301381) (lf 138552290541646) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194605) (lf 1044959918052671508) (lf 7584194605) (lf 7584194605))) (node (node (lf 14564139161) (lf 1105948) (lf 7969930273233320935450) (lf 14564139161)) (node (lf 855785096552530070) (lf 1035953267681312868) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 48933972369477) (lf 819750795330633774) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 1022420480646676518) (lf 974947) (lf 974947))) (node (node (lf 88255274378863047984037892) (lf 15033491552) (lf 7010591507102250238000) (lf 88255274378863047984037892)) (node (lf 4228341815) (lf 837769590141796380) (lf 4228341815) (lf 4228341815)) (node (lf 53332555702301) (lf 963882476215369804) (lf 53332555702301) (lf 53332555702301)) (node (lf 1729451534465237088) (lf 1044959921408114758) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 1646761) (lf 3473723) (lf 6493974567954688507918) (lf 1646761)) (node (lf 130304812916909) (lf 100061598367749) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286983) (lf 102266661453876) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 1022405085738827788) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013756563) (lf 3539303) (lf 8560280123490093989908) (lf 12013756563)) (node (lf 12282388627) (lf 8926216276) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 15033172058) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 1022405086678351898) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537319477275) (lf 5637373957) (lf 7010555469509138186272) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 1135039056553410672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106587207) (lf 9371765743541136310324) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 1130506872374657072) (lf 7852564565) (lf 7852564565))) (node (node (lf 88859811120685952419553286) (lf 783720902222528556) (lf 8117540266714912718896) (lf 88859811120685952419553286)) (node (lf 139650796044470) (lf 1008918473160097820) (lf 139650796044470) (lf 139650796044470)) (node (lf 139653010866382) (lf 9298185946023162839116) (lf 139653010866382) (lf 139653010866382)) (node (lf 3195149) (lf 6789068428839538032652) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 7969660049559096819724) (lf 548869)) (node (lf 8486285992611741450374) (lf 837764097751072812) (lf 7969876248729490063420) (lf 8486285992611741450374)) (node (lf 4228358177) (lf 113255335444508) (lf 4228358177) (lf 4228358177)) (node (lf 17047404750) (lf 9372081008709192351820) (lf 17047404750) (lf 17047404750))) (node (node (lf 2885787659) (lf 3440961) (lf 8117315068041846112270) (lf 2885787659)) (node (lf 130304812884109) (lf 1026920779524898870) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973352521) (lf 123157382692916) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 1022420478901846028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 3391851) (lf 7305631311597431685142) (lf 29139004497941)) (node (lf 31339638579237) (lf 125353251864660) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448523) (lf 17046683738) (lf 14027448523) (lf 14027448523)) (node (lf 7584210991) (lf 1022420479841370138) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537051025421) (lf 117656670355484) (lf 8117360113933724549152) (lf 33537051025421)) (node (lf 105016045559979) (lf 1144052852877934716) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384979) (lf 9298122882434240004148) (lf 14564384979) (lf 14564384979)) (node (lf 8523800631) (lf 1022425978875985968) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335431) (lf 3375389) (lf 6051252709085342334988) (lf 1335431)) (node (lf 11879653543) (lf 1144008871808172037) (lf 11879653543) (lf 11879653543)) (node (lf 401441) (lf 131948912263196) (lf 401441) (lf 401441)) (node (lf 15101272225) (lf 1135032458745249876) (lf 15101272225) (lf 15101272225))) (node (node (lf 42334217805837) (lf 3440973) (lf 7231817312605183361044) (lf 42334217805837)) (node (lf 105015240155307) (lf 1026922978548154426) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107537483) (lf 112162668904506) (lf 6107537483) (lf 6107537483)) (node (lf 1007725) (lf 1022413881966198798) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546404981246148614) (lf 3539315) (lf 6125039693076896153626) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1026938371710943318) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 7527055302971760164908) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040714415) (lf 1130506871300915232) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663781805736230924) (lf 139646432673797) (lf 8117459193125526880288) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 17046683676) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272279) (lf 1144014369366687798) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 1044959920468590648) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3260711) (lf 6789149493632830849036) (lf 1351813)) (node (lf 12550774955) (lf 1144009971790233646) (lf 12550774955) (lf 12550774955)) (node (lf 97926090784102505085681668) (lf 1144052852273938460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971941) (lf 1135032458745249882) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 113811198697611) (lf 3424599) (lf 8560009907512451268628) (lf 113811198697611)) (node (lf 3288719405) (lf 1026932871938015237) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 125358016593996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 1022413882368851988) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 3473791) (lf 7674638252865355120666) (lf 5972959257)) (node (lf 65425170161703) (lf 1035951068523839584) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080978823360118984) (lf 9371909854331165917228) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057660081) (lf 1130506871569350692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476967587) (lf 13825064965) (lf 7305703377987562766374) (lf 11476967587)) (node (lf 103916399665325) (lf 1144009971319816220) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555816989) (lf 1144016568389943354) (lf 53332555816989) (lf 53332555816989)) (node (lf 140204511707326) (lf 1044959920871243838) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598057) (lf 3506485) (lf 8560226075896518934540) (lf 598057)) (node (lf 90673421238057828838834188) (lf 1135006071070359604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211393167559) (lf 102266258800686) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 9371981942711529554020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 3514795) (lf 7674692292762348781588) (lf 1543675923)) (node (lf 1466419) (lf 113258623877198) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 15301640276) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 1022413882503069718) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707987) (lf 98964972404764) (lf 6125057710773940551712) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 1135032459483644004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 64327403610181) (lf 1144009971320127534) (lf 64327403610181) (lf 64327403610181)) (node (lf 111830139851395718072385586) (lf 1022425978204897318) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8412490009117514285188) (lf 15435874311) (lf 7674692308155511570480) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 1008906378532012060) (lf 8523341871) (lf 8523341871)) (node (lf 68725718491165) (lf 1144026463994544204) (lf 68725718491165) (lf 68725718491165)) (node (lf 3416479) (lf 1044959922616074328) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8117243009348296425484) (lf 155659)) (node (lf 1384489) (lf 94566926155820) (lf 8560280145480326545468) (lf 1384489)) (node (lf 4228259873) (lf 123151745450012) (lf 4228259873) (lf 4228259873)) (node (lf 53332555800609) (lf 8855464089352839921742) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10403029131) (lf 3178821) (lf 8117423154432903200782) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 1135007170716205110) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399367) (lf 138550545711156) (lf 14027399367) (lf 14027399367)) (node (lf 15638257893) (lf 1022425976460066828) (lf 15638257893) (lf 15638257893))) (node (node (lf 83418980732527781374738436) (lf 3539307) (lf 8117315072439892623382) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 131950455947348) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730831) (lf 138553498501216) (lf 16040730831) (lf 16040730831)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119))) (node (node (lf 33537319477269) (lf 9060433948) (lf 7674674284960909033504) (lf 33537319477269)) (node (lf 105015911276699) (lf 12214255644) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441649815) (lf 8855473082258443518004) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 1130524464560963632) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597579) (lf 3178785) (lf 6936696424625011425292) (lf 1597579)) (node (lf 12416524453) (lf 819750798618968110) (lf 12416524453) (lf 12416524453)) (node (lf 5570617411) (lf 1035951066443415580) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 1144046255204073556) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000834017453136398098436) (lf 3408207) (lf 8117261028144852451348) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 1135009369739460666) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980291) (lf 12482986042) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 1022424877082640398) (lf 811083) (lf 811083))) (node (node (lf 963853893275631750) (lf 3219847) (lf 7010483408616565243930) (lf 963853893275631750)) (node (lf 828761849185206420) (lf 123154362794074) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 101553901283135817486237712) (lf 9371756731943835041836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 1022425977802244128) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509830169) (lf 11543085061) (lf 8117540257918819696672) (lf 6509830169)) (node (lf 68723570860077) (lf 94563637493788) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272265) (lf 9371972910223507357750) (lf 15101272265) (lf 15101272265)) (node (lf 8389500989) (lf 1130512370738184252) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 319495) (lf 3440941) (lf 7010555458514021908492) (lf 319495)) (node (lf 11745452171) (lf 837768495797583924) (lf 11745452171) (lf 11745452171)) (node (lf 125907840311491) (lf 102266124582956) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1144046255204073562) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 927837190347636870) (lf 3211609) (lf 6494001592850987663380) (lf 927837190347636870)) (node (lf 7583703087) (lf 1080976069681348684) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939107644646129676) (lf 139651667968076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056363) (lf 1022421578950361108) (lf 2056363) (lf 2056363))) (node (node (lf 12416393367) (lf 1105925) (lf 7305757414586021543962) (lf 12416393367)) (node (lf 101717107957911) (lf 1135030260326170720) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 9371972904725949218860) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 1022425978070679588) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8338730055520019054755) (lf 14362386518) (lf 8117396146029278461990) (lf 8338730055520019054755)) (node (lf 103916332548268) (lf 98962086723612) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718605901) (lf 9298185936127558189114) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523751521) (lf 1022438074846249028) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1384583) (lf 3522871) (lf 6493920524759159963662) (lf 1384583)) (node (lf 97318390292621) (lf 1144013269854748679) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 117659421818926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 9372081023002843512934) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3457381) (lf 7674701299961603538964) (lf 10134659219)) (node (lf 3959873587) (lf 1135020364721520718) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132676) (lf 17046683732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1022424877619511318) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403070090) (lf 102258473926661) (lf 7674584212968361459744) (lf 10403070090)) (node (lf 12416622761) (lf 1080990363332509798) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400632900) (lf 9371972905825460846638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 1022435873809694758) (lf 1859795) (lf 1859795))) (node (node (lf 1368103) (lf 16912449541) (lf 7969849220534656024624) (lf 1368103)) (node (lf 69823216672815) (lf 102260219002908) (lf 69823216672815) (lf 69823216672815)) (node (lf 16913268957) (lf 1080976068271882316) (lf 16913268957) (lf 16913268957)) (node (lf 3383707) (lf 7674485122781442850828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3326229) (lf 6789095450437302304780) (lf 548899)) (node (lf 7046766631) (lf 1008900883457245228) (lf 8117540277710028996676) (lf 7046766631)) (node (lf 4094107681) (lf 139646433132572) (lf 4094107681) (lf 4094107681)) (node (lf 6510288977) (lf 123151745499220) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476787339) (lf 3342661) (lf 7969669061156398088212) (lf 11476787339)) (node (lf 26941189349415) (lf 918836587491065914) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564270277) (lf 113261912113206) (lf 14564270277) (lf 14564270277)) (node (lf 16175145189) (lf 1130524462145044492) (lf 16175145189) (lf 16175145189))) (node (node (lf 810731505810817156) (lf 3441009) (lf 8560081966206000955414) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 139646903238740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893165199) (lf 138553766936676) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 1022407286104293408) (lf 17114734831) (lf 17114734831))) (node (node (lf 51131384602653) (lf 125353251864604) (lf 8560136014899087638560) (lf 51131384602653)) (node (lf 9224227824150619963546) (lf 688156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 972895731106496662) (lf 9372026952319524274228) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 15571026104) (lf 1022421581366280248) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 7158066364012550996100) (lf 3424547) (lf 7969714092754625363980) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 95666437832750) (lf 15637881001) (lf 15637881001)) (node (lf 13624729795) (lf 1035953265466703900) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 9371954913417183887446) (lf 827491) (lf 827491))) (node (node (lf 918828891447050372) (lf 3244369) (lf 6493974571253223391252) (lf 918828891447050372)) (node (lf 105015105904783) (lf 112155823800325) (lf 105015105904783) (lf 105015105904783)) (node (lf 927853687049044106) (lf 131953878499386) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958125) (lf 1022438071222370318) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 3441021) (lf 7969714100451206758426) (lf 1677910037)) (node (lf 31339772796951) (lf 131948912263173) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085573325) (lf 8855355984270085161004) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 1022438072430329888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15033704600) (lf 11678048302) (lf 6936768495413189017636) (lf 15033704600)) (node (lf 8389107765) (lf 1135001672419213340) (lf 8389107765) (lf 8389107765)) (node (lf 12765696388745191374874) (lf 9298086856935755857978) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105000063196) (lf 1130522266342981692) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1368199) (lf 3359023) (lf 8560081960708442816524) (lf 1368199)) (node (lf 1417261) (lf 98964972666932) (lf 1417261) (lf 1417261)) (node (lf 1026932878448541828) (lf 11543461932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 9371972933313251541088) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957263) (lf 3342681) (lf 6936768486617095995412) (lf 5435957263)) (node (lf 132503030849709) (lf 1144026463994478597) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793849541) (lf 123159127523406) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 1022431474555158548) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877013) (lf 9060384773) (lf 8117423161029972967450) (lf 14563877013)) (node (lf 105015642841255) (lf 1144037459110920199) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134467) (lf 9372080991117006307372) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 1044959919126413348) (lf 958563) (lf 958563))) (node (node (lf 55528894308389) (lf 1106010) (lf 8117423167627042734118) (lf 55528894308389)) (node (lf 1135011022429913260) (lf 1080962874132037660) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057749) (lf 9372080998813587701818) (lf 68725987057749) (lf 68725987057749)) (node (lf 1024113) (lf 1022435875957178438) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1646725) (lf 3359035) (lf 5903651735997144842254) (lf 1646725)) (node (lf 103915728511141) (lf 100064484294710) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 138550143057966) (lf 1646665) (lf 1646665)) (node (lf 1044962122311188646) (lf 1022398488668962828) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403111059) (lf 3408231) (lf 8117504222524730900500) (lf 10403111059)) (node (lf 12148170899) (lf 117653516222469) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 131955757547606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1130517865746268182) (lf 15906676909) (lf 15906676909))) (node (node (lf 102264984453258) (lf 112159112134684) (lf 8117315077937450762272) (lf 102264984453258)) (node (lf 34638710399003) (lf 1144040758115811430) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726246480931749908) (lf 6863008549512073887796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 846773493613166640) (lf 8389566565) (lf 8389566565))) (node (node (lf 88858040197222780681601030) (lf 17046683655) (lf 8117459201921619902512) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 112155823800348) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603735) (lf 8855446073854818779212) (lf 17114603735) (lf 17114603735)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 7674539165976971395084) (lf 1335429)) (node (lf 3825606697) (lf 1080958476085460997) (lf 8117540278809540624454) (lf 3825606697)) (node (lf 499745) (lf 1135024762163740700) (lf 499745) (lf 499745)) (node (lf 15101305049) (lf 139646433181780) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 6493947549655459119124) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 102263507599418) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638143177) (lf 123157516910646) (lf 15638143177) (lf 15638143177)) (node (lf 16175145129) (lf 1022405085873045518) (lf 16175145129) (lf 16175145129))) (node (node (lf 98966248267908) (lf 3391859) (lf 8117459187627968741398) (lf 98966248267908)) (node (lf 101716973740197) (lf 117656670388310) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434573) (lf 139653412798566) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1130500274231050272) (lf 16040911055) (lf 16040911055))) (node (node (lf 51131384569869) (lf 131948911755269) (lf 7674728328156437577760) (lf 51131384569869)) (node (lf 4094124085) (lf 15301640220) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210438565912) (lf 9371864823832450269238) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1040507) (lf 1022431476971077688) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3309861) (lf 6789140486433576091660) (lf 303109)) (node (lf 3959808043) (lf 1035923580733145134) (lf 3959808043) (lf 3959808043)) (node (lf 1613893) (lf 1080990361923141660) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 9372081014206750490710) (lf 1892579) (lf 1892579))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 7231844334202947633172) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 112156226453509) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132727140421) (lf 13690896460) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 1022401787740766228) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 3359103) (lf 6789149501329412243482) (lf 2214797333)) (node (lf 31339772698647) (lf 139646903238746) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 1008900880974118956) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 1022413883442593828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2617548835) (lf 12214919222) (lf 8560081973902582349860) (lf 2617548835)) (node (lf 33538661785629) (lf 837765192095219740) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 9298122885732774887482) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1022424880303865918) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3309873) (lf 8117423153333391573004) (lf 204817)) (node (lf 33538124849165) (lf 1026919680013271092) (lf 33538124849165) (lf 33538124849165)) (node (lf 98530627489893313900199942) (lf 138550008840236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 9372026976508780085344) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 3288604689) (lf 3473755) (lf 8117360107336654782484) (lf 3288604689)) (node (lf 1080961229026328744) (lf 113255335444485) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 114912724033677) (lf 139651802185806) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 1022401787874983958) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269787) (lf 94566925828124) (lf 8117504225823265783834) (lf 1269787)) (node (lf 828762948696850582) (lf 1080989262411497477) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48933972369429) (lf 9371783754641110941742) (lf 48933972369429) (lf 48933972369429)) (node (lf 974899) (lf 1130506871703568422) (lf 974899) (lf 974899))) (node (node (lf 99517413531813) (lf 15301910628) (lf 8117396151526836600880) (lf 99517413531813)) (node (lf 4228341807) (lf 918834384642424860) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057693) (lf 112156226519116) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 1022435876628267088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900812294652477572) (lf 3506491) (lf 7674566188674247294990) (lf 900812294652477572)) (node (lf 130304007577741) (lf 100064484343862) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028807) (lf 112162266251316) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 1022407284762116108) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 3211625) (lf 5903651740395191353366) (lf 14161240211)) (node (lf 12550824099) (lf 9060434004) (lf 12550824099) (lf 12550824099)) (node (lf 12322920481182758551622) (lf 15301640282) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 1022407285701640218) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521691) (lf 8926167068) (lf 7231916398394055458848) (lf 51129505521691)) (node (lf 94905178124558541550600218) (lf 1144046255673950320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106587159) (lf 8855355988668131672116) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 1022421580829409328) (lf 7852564533) (lf 7852564533))) (node (node (lf 127005338427555) (lf 810742499852582956) (lf 8560280138883256778800) (lf 127005338427555)) (node (lf 139650796044462) (lf 1026932871938015260) (lf 139650796044462) (lf 139650796044462)) (node (lf 15034138830) (lf 9371972922318135263308) (lf 15034138830) (lf 15034138830)) (node (lf 3244301) (lf 6936642381429482881036) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 8117234002149041668108) (lf 90119)) (node (lf 8486322021408760414342) (lf 918828887084204037) (lf 8117450201319434911804) (lf 8486322021408760414342)) (node (lf 516157) (lf 963883575726948380) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1080977167783460942) (lf 1843297) (lf 1843297))) (node (node (lf 1812062219) (lf 3473729) (lf 6936768483318561112078) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1035927978913873974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 125356405981236) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960348811304) (lf 1022421578413490188) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46732801155093) (lf 3441003) (lf 7969714098252183502870) (lf 46732801155093)) (node (lf 29140480991253) (lf 126452763508820) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300559) (lf 125359358771296) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 1022421579353014298) (lf 8523735143) (lf 8523735143))) (node (node (lf 51129237069837) (lf 117656804573212) (lf 8560081971703559094304) (lf 51129237069837)) (node (lf 105016045559963) (lf 11543085084) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441748119) (lf 9371954894725486215220) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 1022431476434206768) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3440925) (lf 6125039685380314759180) (lf 1597575)) (node (lf 12416524455) (lf 1144008872278605868) (lf 12416524455) (lf 12416524455)) (node (lf 11806195463340117327904) (lf 138546787336220) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 15101206689) (lf 1144039658134208596) (lf 15101206689) (lf 15101206689))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 7305604288900155785236) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 1080966172666970117) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107553867) (lf 113262180548666) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 1022418280012775438) (lf 893003) (lf 893003))) (node (node (lf 118207768879251) (lf 3252619) (lf 6493974574551758274586) (lf 118207768879251)) (node (lf 103915996881045) (lf 1135024762902249558) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418129) (lf 8264925065921484406828) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1022421579755667488) (lf 1974385) (lf 1974385))) (node (node (lf 1318945) (lf 139646903238684) (lf 7969930276531855818784) (lf 1318945)) (node (lf 33539064504349) (lf 810742494416699420) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509721) (lf 9298167919530025418806) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 1130507972691607612) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3309863) (lf 8117315066942334484492) (lf 1613957)) (node (lf 11611234443) (lf 1144009971924451374) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 95669054717996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1144039658134208602) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95667109314694) (lf 3473751) (lf 7010501419716539875348) (lf 95667109314694)) (node (lf 62125695688749) (lf 1026932874152804428) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344237589254090412032012) (lf 126457528238156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 1022418280415428628) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 3506559) (lf 8117360110635189665818) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 1035951068658057312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898670284) (lf 8855446056262632734764) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132506789224625) (lf 1022421580024102948) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013838499) (lf 13825531982) (lf 8117360117232259432486) (lf 12013838499)) (node (lf 139100906021045) (lf 819754091852234780) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398294605) (lf 8855446063959214129210) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523849841) (lf 1022425980218163268) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 8117540246923703418892) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 1135006071204577332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118211393151171) (lf 112161863598126) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 9372026978707803340900) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3375461) (lf 7969840197942238478356) (lf 1812111379)) (node (lf 3691421747) (lf 1008919575154917454) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 15435874388) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1022418280549646358) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707979) (lf 98965106622492) (lf 6493992592248802672672) (lf 50031738707979)) (node (lf 12416639157) (lf 1144039658134208517) (lf 12416639157) (lf 12416639157)) (node (lf 48933972254741) (lf 9371909855430677545006) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419))) (node (node (lf 8412526037914533249156) (lf 15436144742) (lf 7969840213335401267248) (lf 8412526037914533249156)) (node (lf 34638576148527) (lf 1026920777309929500) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103322218701) (lf 8486466156383682871372) (lf 139103322218701) (lf 139103322218701)) (node (lf 3449251) (lf 1044959922884509788) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 5903651734897633214476) (lf 286731)) (node (lf 2751782949) (lf 963864887183458348) (lf 7969930293024530235454) (lf 2751782949)) (node (lf 516145) (lf 125351037141020) (lf 516145) (lf 516145)) (node (lf 6510321745) (lf 9298239990318203011150) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476770955) (lf 3195205) (lf 8117450176030667472910) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1144014369836744758) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270279) (lf 139650057355316) (lf 14564270279) (lf 14564270279)) (node (lf 16175145191) (lf 1022431474018287628) (lf 16175145191) (lf 16175145191))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 6936768487716607623190) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 138547391594580) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448463) (lf 139653010145376) (lf 14027448463) (lf 14027448463)) (node (lf 8523735087) (lf 1022438072027676698) (lf 8523735087) (lf 8523735087))) (node (node (lf 51129505521685) (lf 123154228576284) (lf 8117396142730743578656) (lf 51129505521685)) (node (lf 105015911211163) (lf 12482723868) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134471) (lf 9298194940028278063156) (lf 14430134471) (lf 14430134471)) (node (lf 1900760) (lf 1044959919931719728) (lf 1900760) (lf 1900760)))) (node (node (node (lf 1335443) (lf 3211553) (lf 7010483400919983849484) (lf 1335443)) (node (lf 15637749925) (lf 837765197128482862) (lf 15637749925) (lf 15637749925)) (node (lf 5570650179) (lf 1080987063388209180) (lf 5570650179) (lf 5570650179)) (node (lf 123709622460577) (lf 1144052852273938516) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835723) (lf 3440975) (lf 8559982885914686996500) (lf 112711552835723)) (node (lf 131404458762415) (lf 1144016568860000314) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 123157785346106) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022425976594284558) (lf 811051) (lf 811051))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7231844337501482516506) (lf 7896026202252887867526)) (node (lf 846776247694688404) (lf 125351037190149) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 101553901350691461298487312) (lf 9371765739143089799212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194641) (lf 1130512368859136032) (lf 7584194641) (lf 7584194641))) (node (node (lf 6509830161) (lf 11543814188) (lf 8560280130087163756576) (lf 6509830161)) (node (lf 68723570860061) (lf 94564040146972) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272217) (lf 9372026953419035902006) (lf 15101272217) (lf 15101272217)) (node (lf 8389369917) (lf 1022431477239513148) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 581639) (lf 3457325) (lf 7231916387398939181068) (lf 581639)) (node (lf 12550758563) (lf 918833285130780677) (lf 12550758563) (lf 12550758563)) (node (lf 918844288368394372) (lf 112161729380396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1144052852273938522) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1140973581) (lf 3227993) (lf 6789149498030877360148) (lf 1140973581)) (node (lf 7583703085) (lf 1080976069815566412) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 13825114190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 1022424877485293588) (lf 1663147) (lf 1663147))) (node (node (lf 14563877015) (lf 94566925828103) (lf 7674692296060883664922) (lf 14563877015)) (node (lf 105015777091751) (lf 1135030260460388448) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 9298194935630231552044) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 1022431475628900388) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1351717) (lf 14362402902) (lf 8560118003799113007142) (lf 1351717)) (node (lf 1135011022429913260) (lf 1008905279020367900) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 51133398229021) (lf 9371972912422530613306) (lf 51133398229021) (lf 51133398229021)) (node (lf 1040497) (lf 1044959921273897028) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1646727) (lf 3178809) (lf 8117234003248553295886) (lf 1646727)) (node (lf 103915460059301) (lf 1144013270459334708) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466154191170060422) (lf 11677679662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 9372081028500401651824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3506533) (lf 8117423157731438084116) (lf 10403094675)) (node (lf 12282405043) (lf 1135020364855738446) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 14362034262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1022425977131155478) (lf 16175177901) (lf 16175177901))) (node (node (lf 12483518610) (lf 102263507337244) (lf 8117306070738196004896) (lf 12483518610)) (node (lf 12416622745) (lf 1080990363466727526) (lf 12416622745) (lf 12416622745)) (node (lf 102762089264516544363790356) (lf 9371981913024715604014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1859763) (lf 1130524463889874982) (lf 1859763) (lf 1859763))) (node (node (lf 56628540153895) (lf 16912523388) (lf 8117423173124600873008) (lf 56628540153895)) (node (lf 105015911309487) (lf 1026922976333217820) (lf 105015911309487) (lf 105015911309487)) (node (lf 16913244364) (lf 1135019264605634636) (lf 16913244364) (lf 16913244364)) (node (lf 3178761) (lf 8117206980551277395980) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 6936669403027247153164) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1026915279751708677) (lf 8560280149878373056580) (lf 3288670245)) (node (lf 499769) (lf 117653784674332) (lf 499769) (lf 499769)) (node (lf 53332287299617) (lf 125351037190228) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624270987) (lf 3162439) (lf 8117243013746342936596) (lf 13624270987)) (node (lf 34637904994343) (lf 102260219002885) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012101) (lf 12214501430) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 1044959917515800588) (lf 15638241481) (lf 15638241481))) (node (node (lf 83572884127876) (lf 3482023) (lf 8117396137233185439766) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 139646433132551) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781587041621250719886) (lf 139653278580836) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 1022408385615937568) (lf 16175194319) (lf 16175194319))) (node (node (lf 33537050976269) (lf 125353386082332) (lf 7674701306558673305632) (lf 33537050976269)) (node (lf 9224218816401005428890) (lf 14362001436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 9372080995515052818484) (lf 1777753) (lf 1777753)) (node (lf 15571026104) (lf 1130507972423172152) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8117288045344570212364) (lf 1089541)) (node (lf 1400875) (lf 1008901982968873006) (lf 1400875) (lf 1400875)) (node (lf 14161600707) (lf 1080989262411497500) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 8486529212276024311894) (lf 843875) (lf 843875))) (node (node (lf 112161729912964) (lf 3293521) (lf 6789122476433113088020) (lf 112161729912964)) (node (lf 105015105872015) (lf 112159112200268) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 138550948364346) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1130524462279262222) (lf 1941731) (lf 1941731))) (node (node (lf 2214797335) (lf 3473789) (lf 8117288053041151606810) (lf 2214797335)) (node (lf 34638441930791) (lf 131950321729626) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 9371864818334892130348) (lf 132505178595533) (lf 132505178595533)) (node (lf 7583965233) (lf 1130524463487221792) (lf 7583965233) (lf 7583965233))) (node (node (lf 1835169) (lf 12080685108) (lf 7231916400593078714404) (lf 1835169)) (node (lf 4094009373) (lf 1144008871808172060) (lf 4094009373) (lf 4094009373)) (node (lf 12765696388745191309338) (lf 1026922976333430842) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105000063164) (lf 1022438074309378108) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1630343) (lf 3408175) (lf 8117396131735627300876) (lf 1630343)) (node (lf 26941055131685) (lf 98962086723589) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878649892996) (lf 123156845821996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 9298194964217533874272) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731789) (lf 3359067) (lf 7010555462912068419604) (lf 2214731789)) (node (lf 132503030849705) (lf 1144026464464650316) (lf 132503030849705) (lf 132503030849705)) (node (lf 112713566560397) (lf 126457662455886) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 1022435872601735188) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416458905) (lf 139647037456389) (lf 8117450182627737239578) (lf 12416458905)) (node (lf 105015642841239) (lf 1144037459715145824) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134419) (lf 9371756733043346669614) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1022413883576811558) (lf 958547) (lf 958547))) (node (node (lf 55528894341157) (lf 15033475168) (lf 7674737338654227218470) (lf 55528894341157)) (node (lf 138551150149804) (lf 1135006070465789980) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555767837) (lf 8855365009061525962828) (lf 53332555767837) (lf 53332555767837)) (node (lf 1024097) (lf 1130522267014070342) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1384601) (lf 3391803) (lf 6493947546356924235790) (lf 1384601)) (node (lf 97318390243469) (lf 963870384741597238) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 139649654702126) (lf 4899528773) (lf 4899528773)) (node (lf 1071983720075411622) (lf 1022399588180606988) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013723795) (lf 3424615) (lf 8560226080294565445652) (lf 12013723795)) (node (lf 12550856883) (lf 117656670355540) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898083468) (lf 138552827412566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 1022438071759241238) (lf 16980484301) (lf 16980484301))) (node (node (lf 18143888236565) (lf 112159246352412) (lf 6789194540624220913696) (lf 18143888236565)) (node (lf 32439015923739) (lf 1144040758250029158) (lf 32439015923739) (lf 32439015923739)) (node (lf 102762974726248130400518164) (lf 819754093865517108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 1022420481317765168) (lf 8389566549) (lf 8389566549))) (node (node (lf 88859811084653856798556166) (lf 17046757502) (lf 8117504237917893689392) (lf 88859811084653856798556166)) (node (lf 105015844192430) (lf 963882476215304220) (lf 105015844192430) (lf 105015844192430)) (node (lf 17114603727) (lf 9298167931624653324364) (lf 17114603727) (lf 17114603727)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 7969687071156861091852) (lf 1597573)) (node (lf 7046832169) (lf 1080958477495304236) (lf 8560280150977884684358) (lf 7046832169)) (node (lf 3825606689) (lf 123151745499164) (lf 3825606689) (lf 3825606689)) (node (lf 15101305041) (lf 1080987063388209236) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3293511) (lf 6789095454835348815892) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1008908580038639674) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443769540) (lf 131953610063926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 1022407284896333838) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 3424627) (lf 8560226081394077073430) (lf 1237015)) (node (lf 103915996995749) (lf 1008923973201428566) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843434569) (lf 138554572243056) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 1022418281220735008) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663781805736280084) (lf 131950321729564) (lf 7969876233336327274528) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 15435874332) (lf 4094124077) (lf 4094124077)) (node (lf 12691760790363645214744) (lf 9298086854736732602422) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 1130517868027969592) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3162407) (lf 7010501415318493364236) (lf 565253)) (node (lf 3959775243) (lf 1080959577006932014) (lf 3959775243) (lf 3959775243)) (node (lf 46734412128323) (lf 1144040757645852700) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859779) (lf 1080987063388209242) (lf 1859779) (lf 1859779))) (node (node (lf 9961593089371192508422) (lf 3473749) (lf 7674566191972782178324) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 112159112249420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 1022405086275698708) (lf 1958115) (lf 1958115))) (node (node (lf 3825410069) (lf 3383707) (lf 8117315074638915878938) (lf 3825410069)) (node (lf 65424767508503) (lf 139647037456474) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353741) (lf 1080958476085788716) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 1022418281489170468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2885984291) (lf 12483338298) (lf 6936804524210208047140) (lf 2885984291)) (node (lf 68723570810925) (lf 1008901980485435420) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817045) (lf 9371909862027747311674) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523735103) (lf 1022431477373730878) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 335889) (lf 3375413) (lf 8117450174931155845132) (lf 335889)) (node (lf 90671650296583557193433100) (lf 1035926879268028468) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217785703672605851654) (lf 139649520484396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 9372081019704308629600) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5436088337) (lf 3490139) (lf 8560081965106489327636) (lf 5436088337)) (node (lf 131953275027628) (lf 113258623828046) (lf 131953275027628) (lf 131953275027628)) (node (lf 130306960662733) (lf 14362001492) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 1022405086409916438) (lf 7315693645) (lf 7315693645))) (node (node (lf 50029725442067) (lf 95666437472284) (lf 8560226083593100328986) (lf 50029725442067)) (node (lf 855784546461073558) (lf 1080989263820882020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 46734814781461) (lf 8855355985369596788782) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 1022421580158320678) (lf 811091) (lf 811091))) (node (node (lf 125905692598437) (lf 15301927012) (lf 7010609521500759752752) (lf 125905692598437)) (node (lf 8523341883) (lf 927841584031383580) (lf 8523341883) (lf 8523341883)) (node (lf 68725718556749) (lf 1008918473160163404) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 1022438075651555408) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138699) (lf 3522875) (lf 8117288046444081840142) (lf 1138699)) (node (lf 103915460010125) (lf 100064618561590) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 113261777895476) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 1022408384273760268) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 8117261029244364079126) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 123154228576340) (lf 12550824083) (lf 12550824083)) (node (lf 12322920481182758551566) (lf 15435874394) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 1022408385213284378) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944730714125) (lf 5637373959) (lf 7305703374689027883040) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 1144046255808168048) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106488855) (lf 9371864822732938641460) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1130507971886301232) (lf 7852433461) (lf 7852433461))) (node (node (lf 127005875298467) (lf 810742499986800684) (lf 8117414170323392626744) (lf 127005875298467)) (node (lf 139650796011694) (lf 1080976068271767580) (lf 139650796011694) (lf 139650796011694)) (node (lf 17047486678) (lf 9371981929517390020684) (lf 17047486678) (lf 17047486678)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p37302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a43b281ed05da0d746d34dcf969e01f25b2c15900f92d3699087a50d821d2c3a4878f0f22373c1188b65169a01f45c286231b131f445a74b4d8f1e1e945c087d10c462d325b2c78f0f4a2d943e587d70c462d4a5b2c7910462373c03e878f0f4a1f2c3eb862316ad288e0f98f60940b4c843b386c1262636245b286950e9619643c8865b0462011c03e928514461b043b3867300ae1e943d38a051f7629363e58b76940b0ee41da83a3140a07845264a238d821d9c33980570f4e2dcc5568fbb073e0e7451181e114cd3eee7dd8f5d0cca3eb25b2d3210d824c545b282310d3a1d2a990c6c10d361d2498fc4990f1d2d966c4931f1b122d9298acd890f221a7434d933896cb2d8c5b2807c9bf7265c03e4d899b9e1a546c44dcf8f1e056c3c84d89a6261e943cc86c10f4e37ec3a78d89267e0dbc0ab815b06d64cf431885bd262a0b543e58dcf1b1635346d683a905d21de411d86e507b60de498187b0a62b0dac0ab87a50f4e0fe499b8dcd9e5210747d34d898f4a39a498a87a71b9a1e94734931306de0dac6c4839d07be0fec7d34dfb8f4e4cec6e6934106de055c0ad8d890f1e1d1c1ce93211bf54d063d2933b1cd24c563c985af26294cee3d287cb268216bc99d53418f4e1e943e58dcf0f1e1e4c3a3836f02ae362c1d493339ef64c862128f24a6274c4c68a932126664cfe3c985af0f4a4cf63e5933b8fae3952999d3210f221a6c34e933aa6434ccc990869b046a4cee98993399a2a4c7e3d2931ea6671e9c99953378f4a1e9c3e58dcf07ba35b299ac8390fe14cce1b783d0a663015492d820506d60074942532f8b461fd603387f511a14cb619183d0a657019c2999323a6461fca994c485028a185c2d193278a664c964679323924e22d2990d3131a2a1e94360874b0e921e3c118849902b64c7e3e5931aa63b1b34360928500fa0144160531b96d22dac03e53138ece1b043d3869526261d2c32d8275079d37ee72287a51cd21f44729853f1bf6187c7c685c71c494c664a2930525f905c63d3816f82de05c298bc5370bf54c563e88e5282df00a40b753138ece1a543c883210cb54c461be887f0b754c3e1af835901ea053409652e18f4a1c8c970487f90fe222c470530d8f4a1c6c3e248c592522312985c15b046201f292ac7a102c6173c92a5309911621fa983c86b260b245c47c52af8f420fa49575303a47e24ba980c7a107b64aba97fc07b05c54ad631b92b4a5fb116c33352fb8dd61eda97cc0a50886133297bc93f11054bd629b8516a5af125c03e48d991b2241496b52f38aa616ca978c7f500cd21ce47188728fdb1fb442452ef8dda1d22976c9090d6524c638c82ba8fcb1f9449852eb84961b42974c93f11ad4b9e03c81b4a5cb12cc25880348cd718dc33552e38c7a1c742348676a5c30fcc3e252df87ea1f1296ec2290446196a96dc63d0c82081296cc8d712064b5e2d9875f0d654b563f689030d654b4e359829f120a24cc42b52d18f621acc497893f12054b3e29f84b491bf22a447288508fd31fa446f52cd92662362965c4af095a00d291ed23d11b14b26018816ca58f026c21c80fd00694b1633d8668a5874adc4a152c18c7e190401a48a7922e229a95fc6db0a3a128c05284caa57b1bec94452bb8aa2171c2d952b98c761bd494452a78c6e1acc48287e512821f023f3c79d0f82250c3f3886912821f9443b823d05da4a9c1bc8413068d216642c92b7925223da916d22d0d654ad622d866aa56723e448b88c6a54f1f04953829ea5631acc46e891712114abe1768378a55b16cc955c4cb11ae24fc45152a991ae24fc497485b922e216a953c85b122e2512952c2030e3e081a3fac90f0fe94a8e17d877301f20d6a950c43108d94a7e02282230386079a94ec35106e14a6e02a82250552080a058c04104f202c2417c92d105d4a6607980f10ee5016e02f805b0106029a94bc2f107214a56177835aa527189c3a752918b0a1dca947c04302a601f293fc66d092249fa337c63d0cde1b42946c1c303c910d602b8435095611aa945c0550482090c10252898f4e0914368528789561b428b2c211042e4592141c0410506138c05a527f80aa49fa942c055044e01f208ac0ef02294a0e1fb872307f54a060778153022949fe103803308dd49f62c78772a4f7055c0d95279891a14242a4527780ae124403e52758d1a079a8d5c7330e6e46aa939c27905c549c631e926f8f4a1dca936c27f24c949ae1978370a4d3499405986fb0511499e1c3816aa4cb01040585263926623d241cc92d1071497e111925ea4c3055c0dc525f80aa070c103525d8552496e02a82250411225e4958896a4b31fb449787b0a4af1e6c43a887d0fda1fa449788df0b6a16dc3ab86a70f6149561bf87630b71494e0eb83bd248549463d186f10f6d493e24d807ca49b49243d8892f24971fb443a891b06f21abc3b252498d461aa43b28379248f247c4948878a48b03b408d52438bc2110c3bd80a50c6a194c47587e72483213445292330d62133291fc93f10e948f63f28940a4671b9c919522f8c6a1df4370922ea4770bc419752398c761962444c81b124e201a3f5c7eb111148de24a878ea46b24cc43b5233814a0992918c2e906f148be0eb8652a45b24cc482522b85da0dfa914c79f0aa217242d9493d927e24f2913c3b7014a0682912c07705c5) (ReplayFast.packedGroup 6 0x49341968f41060e361a6dacf9f0c361e943cc876b0f4e1f2c20e84111c6a39646e58e431f2e154c3c385c9055249341ae82ed1b513616033933503b1353e475892912692b8e1548204951b299c1fd4a4d96ca29343c94a879196205e495881694ff16ac03e4a79a60a2372539c14d00f929360ab807c94871b043ba86dd0d1e19e431a87a50f321da4365805300a2015c28b8a8d0736290c3c6859514fe29343848a7308b63f4c7eb878725fa23cc49f88e7125e19343d8843d0b7a12f42b084ed15710d06384878925fa23d41a0891d926624743b24a738f962ca2521c6cb00a21b0402b851700aa014c3d2876b0f260d745218a731dea3a6c77884fb14f129ce36580510d82015c28b8a7314ff1e9453cc7cb15e529ce539805500a229e419e8f6b09f63a8a53ccf9f09f63aa2539c05700aa3e6c19e8f669487165c5488a7f150e29cc3838a430b4a29e42a9845b25652a3636580510d82015c28b805500a61dac546835d15c63ec47c98eab1eba3eb4775833d167f13ec5394ae387461e943d38ae2951b1e943d3878d151a0e8c571c7cb15612a363b4805300ae165436580510d82145c7d88fb51d563eb477584fb0afe2b8a200ca0510ee2d34990840091f306c46a7881a880310043a3868f0d3a2a343d287690d9a1b046c2805300a2015402b8a4d057a16543e58da7167e2ca458c8a470a76172447c8af30c5a116c7974d858f2601f41b781571e3a1e9c20d83d126652a3620087930e8e1dd4347869d0c86361429f84571b6a01f41b781a70f4e0f445464dbd955a0434466880f925a203a6dac7a50f96109456d8b1908863e0a6c2c7a50f321e9c6c28da78f961f5c5ab4d8580fa0dbc1b58d850c262c9c3e585c91c8536163eb8b270f96104420e8e431b9639646c38da90aa20ba43c4924c964f1f2c7114aad8902168a546c41d266525162e1894488031e343a3868f0d3a19e4311840094872a0c3e48a9091f33e3475b82991edd100636e863511f217a4200807d02b2290c7198a8d154338542ef8dea951b1e942ec87c91be1290e3eb8e33128b17342e48dde88031e943b586cd0d821e9c029805100aa0d7415e8401128a276c029876b00aa0d743d285c30f923f0c7b78fa3066e2a424a2c7a5148523e63d287990ed61b3436087a70a6e23e4029805100aa0d7415e894514872cb43e48b3e928b25145218b57168e2ba455083eb0e1e1e04253823d254d290e2e187c916ee2a445588af30e1607cc3c4823d094e19a493188d8928b291c3e48a389287039409148f98f4a01f42d585fa90ef2d34347869d0cf2281499087a50f321dac36686c110ee1d3c47c8793128625146e7807d0b56056498b85e91c66288e5118a431bee171c7104a438b7e17046f14a239c8237bc2e98e1a905f053c09547fb905e1fea4a2c63500a6014402a8b8516e60af41ae87070f02290c54681f31b0a19a24a1c7a50ed61e9c1ec894300fa053c1ad894491f32d3434e932111f2250c5118a6786d601f2511c7a50f4e25164a28dd507b636c24a1c3d90f4a1dac3d3805300aa2e14556835f07d22a32434c92910d123e65a688770d1e1a74502932111f2250c1b7815706d61e9c3d283cf07f6373247ccb4d10ee1a3c34e8a05264223e44a1c78d0c6a1e943cc87690d9a1b043d3807d24ee4a14029805116762e145568b730b2a0af43838781164e288c2a983670f82299c4a182e91b3f1df46c7c9291a87247c3b248f98d9a1e9c035836f02ae0dac47c8d43040e070c1e88288919f249c46748039256200a6a7c9271061350e3d286cd0d821e9c577c3fb057523e63d287a707f23dfc2128f2890ef2d34347869d0cf2281499087a50f4e1d1c6d387931f762bbc1b78157029a0dac4a2887705aa0fe43d383d11b9921de3d389450c860b6c0f5887711f125161ef83e31b3121de3d383cf1b9a0ab443b48f98f4e0f3c6a78dd111f2363a43bc6350f321da436586c10f4e34e46a18877128934e63c087071a7216526c2d2c30f81350e3c087070a2e34e622c87c12586199a4a2c7a7079e36f46c28d4311f30e747a248778f021c1c3e089451282245c49988f910ee4bf46da8d391b3e08ec1cf92ae95df1a7434787931f761d1c33c86350f321da436586c115de4c7403e927707b20ab40298b730b2a145c38387811ec22c9a577c69d0d1e1e4c7dd8aef06ce496c03e8a238f4a1e9c1fc8b7314862a341f28a2295df1d1c33c86350f321da436586c10f4e01f493b805300a22ab45b98a4314ce165428b87070f020f9411e839d05d22c9c577837925fa4c4e982887a9f771e945c28fbb00fa1e946b98e6d0f4e37541b593311b620fe41ee8a229f771e945c287a71baa190c16a807d1aaa0dbc1cf83cf03d6365c7a2c1d71e89369e5a6869d1b4e4c843d28b8516ca3eec3c69312a5671e1c2c092b30ccd4c4e3d28e4f1c5e397c2df85ed1c653eee9908b4d0d3a1e946d38b851b9f16bc03e4da7969a1d1c347869d0cf2281431a93211b4e16bc2d28dcf00fa1e0c3cc86cb0d821e9c0288057155a2dcc1ef85170e0e3d863e0931915dd22ce4598e57925a1fea719cfa308463cda6e7cb2700f9369e6d387d11c81369e5a6878d0d1e1a7433c8a050c6a4c843cc876b0f4e1f446e48e570e0e1e046e785ab029e38cc71085530ef60f7c3e089451286245c49488f9123e)) (q (ReplayFast.packedGroup 6 0x24163e5890500d201cc00e88fb04061e6402383771f463c960348073003a080c0228047151e29145b48b7507f22abc1f086350e161e240f991d123660e8c11e864726024c4c334490580d201cc00e88fb04061e6403880410032007c0238905034e215438a81b92526188431385f705b613dc25a928890ab010c0228a8f148a29ac5ba83e105e21c2c0f9832f065a0e6c1e28361144e08e4162829f084e4bdc42a490580d201cc00e88fb04061e6477a88d70e2a010c0228073120a28ac178832f078a0e1416d86d10e9e3c947cf490580d21c54039801d04061e640238377008601144dd89b705e20cbc1e2838505b61b443a5874f094219e47928f5d120a3daa7aec7d71689241636e86350f361c2c3c481f30cd223d449989050d661f5c11c8a149e53449c85a817f20513bd60348073003a080c0218041008a2a3c5228a6b16ea0bc40f9832f078a0b6c51389a7058a410c866818b22e123ee6fb89b690ef27bc3e5806900e6007479482030f32011c1bb80710082006400f80b91dea21b438a88d70372188494986270bee0b6c27b84b525120fda436c071060601cc1b88069003a080c5478a4516d22dd41f082e706c618d4385878903e621dc1a3867910da19a444588fa9deb01a4039801d1e52080c3cc807106060dc405c8f5d1f462a3c1fc8a4516ea0f8477a4fa387ee235a7cfc7d7146d3e6e11e93009f2f08f49184f93a24a409c0bf90b29ebb01a4039801d1e52080c3cc807106060dc44f7804706ee006c00c80b91f1a0b6c7ae87150e9619e40b68f83145b28ec5168eeb13f13d767ae8b689f1b01a4039801d040601040228245051e3e3446b838713663e0e4dd89e300860d8c0f98f8312b13e360348073003a080c5478a45134e2dd41b181f31f191e6634787989f1b010c02090cf22e6062c8224f83a27a433c0bb91729eff09ac3684f2992063ca27b7c7cb16d13dae3eb8b409ecf1c5c29d874e9ec31a3c389874a9ebb01cc16d8303008a291451383b5058a075c1eb91b49e970fc446b4f219e423d2a778c043008201147784f2993de02e47948f4a9163245c4584f4b91ae3c727a2c3e507be28ba794c9ef06061f2c79483d1076a010c020801b003205ac7a290a121723ff40bc89589e8b006c00c816b076a01044ac8f419e5e40b40bf912a9e5f05dc0c590169e530fc44f94dbd8ace36f2792c5050032007c9674f2187e23c763e589f2923f1dec37086350f423b24176887510f224fc49488e7123e19343b2855f0ab63b5a775c1d71dd53aa60eb8ea89213010c0208ecd1d0e062c79344bb8dbe1df431a87a1047a0ba41bc887510f624fc48b88e71212193435984bb09723a3a78cc62b03753bd60f9836323913a6e9838e9a9de3431c8b5818b207d3bae37086350efa0ec417383630c9e3b8618988ed91da245c4314ed185ee0fbc1eb83909d9308ec1cf93009d6f1e7438387c09d57010402282d504820a2a754c77d0c6a1b8416282390762193c1308ea391d624a442646cd858a1b3274dc2e706c60d1a745c6c50e9d38d642d887a9c67491c3b24df78086011459cc2ef16712d3649f885496730d9c1964b278c5e06ea576c20f1ee1290e15382ad0731281638b853b0e91240e03881b291ef0c34187842691b301cc16d48d78e2a1f1243bc045008e46c48e7864723951e6638986728d9b08e414f46c18b4a1e3a1bbc63b06ed101e47b8929115d100617b835886ef1a5432c40b98f4e1b0436586cd0f321e945028b4d0cf21a3c2008047008a010443b8b8116e21e0438383770a321d1c14584070a6e13d42de80b886ef1e9c5558b390082011c31a87990d9613c456886df094a2c3c3bd85510886171c32688e7127e235c481891b0b721acc1bb876490ef10040208047169a19e450287a50f321b2c3d3887709e21f2c3ba86dd0c6a2cf45578ad7162a17341d184430f62353c3264877940a10040208045169a1b343a3828b080e14fc3e587a509ff1f5c5a940b98c6a2ce45c08aab16e22884576823b0f021c1c37084a711b224cc45688f5128213fc33487c101720a740f682bd1481101e34786350f4a1e643d38a430dbe101c59c8b8115562dc451084a504761c1c3598909122e237495d8b0e880f1b7c33c86350f4a1e643d38775080e21da546c91711d9290e31a8ad715922a545688a09157e1c1c11d86dd0eea0eb43e48ac10a762acc43b84a70b92496496c48779532283455b8b15160e2bec1d6823b0e0e12942e692d0880f1dd436e80430082011402386350f321dac22185df0c9a3a2c7688f4b11d624a449a87b107360974187832f13f910065939321169a1a7436084010e9e281443b8a43149a1e943b587a70f96101c7948a8d07f60ff43c982a900fa053c1ae44078d3a2934347840b080e3c8479287a50f4e01f40a6836f06d63b841e782d526623c641a18ca29ba31e943d382ad07f92c9e5028b4d10ee100452186c10e9e1dd49908dd108462c9a6f5c7070ccd37469908b4d0d3a1b04200874f140a21dc52187930f4a1e9c20e84111ba20b5403e836f079e2a347d347f3924e1fcc0334dd18f4a1e9c03e836f06d60fe41e88fa69b9b14c46dad32300cd2c9e347869d0f1a01f47cf861b0f4a16ac0a785af02aa2c9c6da82db1d921e943cc876b0f4e1f2c20e84111c6a39646e58e431f26154c3c385c904ea) (q (ReplayFast.packedGroup 6 0x222c43348539116214a415c88b1055232647288c89183239446048a991ca22a2414c8e5105123ae48b92ec838324a40e048619252218245ec9291179225649488ea9103220444a48ff9102240246ac88111a922e644088b89143220445048e391c623fa42ec8e310b9211e4718846907b238c41e47df925a1f7a447c92d111d1f7649587dc907f24ac41f4765924a1d92485c9230ec9241e4908764906b246c3b246b3921a1aca419c90b0d651fe648386b2838320d40e047f790660702033c7f900cd1fc63fb80668fdf1fc403347e38fde019a00bc7e3002d1f863f080168fbf1f7c00b52a188861b7c3bd84cd013e0a3c0e78652a52f1bfc31b92c486f31e841bc43818f420e021bdc7a106f50dfe3d0837e8f631e6c3d847c18f3a1f022dbc79f0b6d16ee3cf85ba8b671e7c2d945b58f3e16d22dcc79f0b71193e31a864e8ca318d432846538c6a194a929c6e724a541160289044905f014c41748d78f4a235a481c6ed120521de376887681731e8c05c528d8f464bea940c055254949fe31d92dca4c7015c95052598f4e4a5a923c223251949160219280a46308a493f4115808604528e8c08d24d9080e02a8202840b0154102420780aa081a105c055041511be02b846e88e7015c239446d80ae11b2235c05708d511c602b84708f8b1e943e2420980aa08220f2c04503c90e663d383988f731e8c3dc40b3808202ca0e6c641039910ee31f843a8237010c08d41178086045a066c051019919de31e8676a39f010c922412d80a604b2097c053025d04c602981308197014406540c780a2031a064c051019102d602080b4816f010405b411980860462095c05302550476021811c8cb718ec32d465d8c76197233ac63d0ce919ce31e86728ce318f433841e3808a078a0f5c04503d5079e02281e683d301140f44451808e1142227c047089d1156023845488a7011c2294457808e115a1c8c7a707210e4e3d38392872b1e9c1ca43978f4e0e5a32fc63b0cbd1eee3d187ba8f6f1e8c3db47b58f461ed2835c05120d5370e3cd8dc29fa71e6c7e943778dd20dda755c6ef1d55472e02a92da8fbb1f7400b51c98c4a16c28dfc4791b9946ce0638095012e1b428d8c0670216203c3f8443788de18fc21b8772a1fb402c848817f21f944f63b980ff22794626793861b1f7d45ce3648251049e45ae3b991698aaa155c01a513d8d9244f26dec141007e36f289ec6c7013a4b02867d1c323b20cf488750cda19a46242109178a19b108c21291d8a18f00c401484b4887310e425a80290ab142ce282861f0a8541ae2839045812e0322821c05100aa0af26e1c79f0f42370a81fc6950f1d3f5e37081d704c13f4e3cf879d1c9d3f0e32086c903ce0a2a7ddc42323093c861b58f208cb348dc32c4fb588461094824817922813ec66f186309f5b4174877818b23353e9e0ac81ba9bc716b46e74a2d945a30046f185cb1bdd3e8e0bb818b20413e7e0a7814d0f253e362d585949edf1e3c3c88f6b82b60dc2792ced1005e03d4102835e9e430da403e4f1d8d3a0da43c84ef5a05e42ec0cc919a9da3014c02a835e9a8741d47f4817f20d5297e010802302d928b651685e10b9e386a516cc130b8e309a4fed0f122ae05fc82f49cd9a1a06ac5d149038e2e14dc3a748fb8e2e1a6c29c874890eb18dc385878903e619a23f6c7ed10e91e6631e879880d327bc3e5804706ee27744f787d713de1dd431a80691d56240c47d89b71bee27f43cd89bb137e26bc4eb82ed1d9217d443c89cd13a624a43c585531a8527f63cd804706ee2abc5b48a27151e0e8c36e87751d9221d449f892f0f621f5c2de8b5310ee2b5c2ef8b14920701a44f792e11e3923ee4f7830300d23aac05c88fb079e0ed44818eab008e0ddc4d789fd03ae27724fec071060601cc1b88045237e108c0d9916892073aac38c804706ee4b7c7b783b50ef21e6c36e87cb155e289c48182e903ae08ec205840f06260984482c863109f245c4274903955e289c17481d704760de443a893f1092217c1308421062523ee47d806913de011c1bb92e11ede01a497089ef1d561f2c038830300e60dc45478a271dd619e43c848fb80d2092c1818eab01723b4243bc041008e14fc27b406993de011c1bb80b910ee01a4481863d11f60fdc46b87cb1e49240e4d9887700d20c0c4f783b507a21afc36480430082011402380731f523b2c1478f2105b61d2c7bb878d058a3ecc2b38a0c90db129c9144855884a3dda034c8770d9218f44f7804706ee02e443689fd0f96215446b8903120a01a44d949e382fe3bea482c041008a0e6c1dc8f5d120901a631e89bb00d201cc96d804313c628b45ac838703e63b0c78b8eff02ee26524f1c01b00e201a4095807325b618f40218041006e011402389bb145a0e1c52f81f313c5297e7618e7f1ec63cec78b8ee31dfe1f5c32381370316108c0758dbd1ee23d643c68f6c945b18f47ad8f5d03e6297a42acef5034e21524fecdf71e961f2c5354905851e27f2436c87713de02e448287cb00e20c0c03983710f2219e43c9863d008e0ddc7cf8f8d145a01c4181807306e21e4c02383770c7a21b446b8f9f076a3c841c3806925b63daa7cfc0711f0718940dc4f6b80e20c0c03983711f053c8602180451d963d0c1868f90920b27bc05c8f2090ef27bc05c887712093d7602180452475) (ReplayFast.packedGroup 6 0x1be43dd544d89a6138c368544b828203942bf8124a893142c066544781f602341c58172a88b4c14483544381f61dcaa20c1c703cd50fe085943d801a029aa1dc5790b6150e60778116869b0d343b954378cae114aa1ac0e702fe0432a19c805015550c6284942f8b2611aaa16c46d0d161522a15c08d0165509e2849426a85302640b6542788da1a2c2a254258d2a152a8c5c43124861a34229517b810202fc05488059cae2012060c0810181208e8c5842122f505a607581690246206c41154238b1211aaa10c08b0191507e3b7835ca83b08ac0f3541b845a0792a0cc2e706c60c4aa0bc137282603ac403881b02454b5e02392d69b934bc4033881d11420494009845c9a6334c41dc8dc8a82b034c0689180a827021c05f541181be035483d452f807600fc01e90c88a5314a4030852ea81f158c0864dd1855a37447d1540d86a204c2a05c7f12813238c34442a1847a0a82921c48b2485501e0de81d8a80b09dc0f24bab873a0ec41d98baaa8070ab416d540187720e8c1da8d2aa7ff011c02084f0a7fb1f4462153b38f4e4eca9fdc15502394fe61228394a7ef4a6408d53f5814a0692175c2eb03a20c5a9eac2f727a90bfe17f8396a7e7203c40c53f18e3a1b429f7c08d02d94fb6049816ca7cf0ecc9f353eb90c20c529f4c3c705e21edc35e8396a7cf21849f2c77f06c60b9c9f1c10906294f861739376a7bf0bdc1ad53dd8fa239329c1c77727054f6e1e192f38eee4bca9dcc2f707e24ee49dd53998dbe4e629ecc7ff10214f5e174839d06f54f561f7824b07314f4e25284cca7a304242ba53cf950e167a9e6d2e910494f2e3b993c981fa4f1e2ac802d02d94f1637c93c387921eda9e0c0db0a6622cc05553bf81ea04b2792cf25040a00ac0b64e5b9cb639ba9cac7cb27294ef60b7912ca74f0d9c9d34e5b8f961f4472d53bb87e21f129dcc6c507314ede1fb87c4a76b1be43db53b385ee1dca9d8c61509894ebe2cb9344a75b1c742348670a757042462153a983ae1df432753a785de0caa495c72312554e961b38792a7470bbc1b38328a7430904146539f84820afa9cec2410da14e6e2a885b4a733110c329539783c20cba9cac7d71cb94e4e1b08792a7230bc48b99258a71f129c3888500a71b0e2c3b9538b8fae30ba9c4d2e50da122de42e88b6a70f45cc1cb46ad8d5a16ca9bcc7790dca4de29c2c08b00694cee3bc933aa7071b8c3d853818dc64aa29bfc14902554df60f0865aa6f707cc14f5379877e1ec29bbc6370f12363a924c71124914dd641a892ea6e71fcc40353338c6e1e2499953718d9e0a32708c5530aa238429b7c2ed06f54db625585fca6d7089c10453698d6a1f129b3c7230f894d96178832aa6c70e1c0b7428185021b429b0c1e126bf1bd432f535d8de6114a9adc2e906fd4d661cf935784760df29aac7250da14d4e1228390a6a30bc43b94db5872e092c1ff452d9b6a14b29a7c09501994d361229258a697023c932488b911622d29a2c6790f1d49fe34686710cea1ad438f927f268a080a9a4c1c703c54d1e4608938a68b070c32d5343886211aa485c8a7117d2326464890aa683179c96e533f8452080a99ed2cd0b654cee1e087b0a67311144408066a66f1bc43da5335891e12443c746598d2e1962999c7e912154cc63789238a4eb110c93a53298126031a991c791264312743c9531d878e0fda98cd3150f1d4c5e0a6812aa62b08d434f531384620dc2988c7f1108e07d2987c15302314c1e1258390a5fb4aa42db52558dbe495293ac5c724ea240297dc1e106514bde4a092cd12014aa695487b0a5e71b943d852ed824a4b7e40b87e2a5bb1bdc3da52db812603222e0c5c1094a243a96cc5c125654b4646088eea59f17ac3da52c591622372961c6f70f6d4aee2a985cd256712942d952ad845607aa953c2330d3d4a962a8929d894e16ca93ac56d24d322f446d5267894a16da92ac4430c99493636e87b0915f22bc4628580a49308e44755243886211ba480c4a512010d0631b83409a731e7469c51bf809e46fa915c7a1262146ce3cf92ac8fcf0fac3f350b3845a49d27e1c79b24993e8e02891b29f2f18ec7e14f2585f63c927a5c6372565373e2a08dce9e5f129492a4deb9da24c3a571c04124d11a9635292488cb318ec32c4a4381be4ca24a1c78725f924fe373924292671344859492d8f4a3d2a495c7a525bd24a60c78fa2924f1e9c5214925831a3cba491c7a11f2d24860258942923718dc6f5491780aa2b8a487c79f25e524360a6929c92031e7c95d48f3811a499a1bec7a106f9193631a864c821700ec08546678c6e199a0edc03d03b5076601e81d8888f00fc2234445807e1112224c03f089102ae01c80aa814f00e405340a9807202a2056c0390159049602581248247012c091412180960482087c03b021d02f602480bc8183012406040bf809202fa061c049018507de02681f683f301340fc41f5809a07d2088c03b0221112e01f844a83f701340fd410d80760432474c7a12455117e027845e88c3013c230445d809e1172231c04f08c519a631b8668909724cc42548e5926623a241ac93f10691fde49f87f6913b24fc4794893921e224a422c90f108920ee487883a8fff243c3ff4809921e202244dc90f11391f8649387e09123249c4484843924e210a40dc9271035222e493889a90cf)))) (q (q (ReplayFast.packedGroup 6 0x3cc430a8f3327f63afc150c17f035f05bc77d4089873618f404486790d361a741508bc1058609e416a8747035e12ec33f8bd3178e2ee417683db10ea08f447a923506f119fe0d7895f177653fc1ed867e92bf0ba411e83dd06f248fc441895f0f260d845ed495f9f4e19fe1fb91888977190431e820512be2f9c25d8999133625c433f4be792ca259c4b8842e92bf257c4b081f112e33c847cf94fb0f2512ee1748679047a0f743858379097648fc4418971283e0d843c68bdb884e2ef630c861b1fb925c636380531f3e4b5c03e84f112e906be320863d040a25c45de8bc917e225bc03e8f9f17a206bc5ed4bd18f120f8443a81f31d352f0631d86410d3a079c35f86c90e9e2f0414542a18d3a1a6c33c86bf0c7626545f78bd105d20a843a78f97178313842f542a18c76265c31e8c35132a190416a807d040a2f047cf823d07ba0de443d930510ea2f9c0d7c36b283d02261cd86bf0d9218cc31d863d04aa1e443c787490e960d84930950b02b6047424c82c304f20b547b781f1085e19fc385950d07ba248c43d885b054206bc04489951bf506be1998fc51d2e3ce476d8351035e06b477c80e50242020440c8e57014d54364b8896f2a0102261ee80888cff26644cd807c885f25944b3807c83e3257c4b0807c81131df4174867f0cfa1e8411e870b124621ec43c923f10b62184441829f05420c541898427009a07c4331803b027a19140d78d8f11d61fbc074842f01121f7aa85c2d9046a1d2aa84c6f90f69541e19e8edea9bb010ca6e55059eaa3b6c1868fa4a9f3054c08e54ef861a3d4a5eac63b0c7a2f545e9867b17a1539e24984dd0a95539631d863d1c4e38b433d8e28a9af18ec31e806f00da1a7a3f3c7e729ad2efe5a38e9303163b625a3c18f032639d2541d4db0f2928e67d2841f1f1d1f9ea7294ef0fce09e41ef8f7d084210947ca92611e4d24267f087371f1d1f9ea7294ef0df20f2c35f87e726464c7ca7b8bbe8fcf53bca72876f0c7a53e44848b471da228e454187810e0e07cc3f34bbfa9ce1f3c6174909a9f25394a77890907961b2437c94ff177e54041ef8f2708463e52a80c15b00fa08c4a804bbf921218f4320878f0f2608d4790820507be539c7af8c2d177e07cc5f2550383e63d7aa73c3df29cd53fe93094fd9f4e1e4a484c07103762422a7cd4ef29ca0f2c3b7863b0c7a1be4a7e82d305aa4a9c3c78f6f1da253e47d38908a9fb1afc364863b05164a7c15d54f98c7618f416a8f2129eb4a9c3c84909931e0f7c48454ef87961b2431d863d0c821be4a7c94f529fa53bc0f3828b05aa4a9ca7f54f58f7a0f241fe82790d7e1b2482194f90df21ef41e483cb036e0feca7a94eaa9df1b2437c94ef05a65406116828aa9ff1e447b794f50f9e2d2aa7ec7bd07920ff2a7dc76f0c7a190403b815b040a0d72a7cc7bd07920f2c037807500f201ec9919335263e2434a7c878f0b52047430186bf0d8e1db43b7851702de0ff407f80c5258153e61e5807b2646243499a87bd0eda1e342ca85fea9ef1a6c3a454f58c7619041b481e729ea0b5479087cf169153d6364828b00823c82a79c22d03cd53c62128ec4a9df1e4c3c882331f4e53aaa76cf1f1e2a0c3475f54eba9d23c7c2108f1aa9d3108c2128f72a9cf498479384251efa09e4743817903163c1c9228ecca9cb0f2465754e385aa1d2aa6bc3c9195e2e6ca6b94e182c633eaa6fc23506e15376077808d2581536e31d863d00f201dc34f54d79a1e06dc1e483cb0d7e1f141ec816f29ae3beaa6cc8e126120deaa6bc39b0c76108c2128d07190a3c043be82e927ae09e443c8e7910c2062c18a53cf86e20ccc9e781248feb1fd42cd488b911614aaa6ac6f52471534e2188452a9a3224c46854cf844e081aa66c1c303c54cfe33b933f0ce1532e32f822f24711d163a2873f0da153262a985baa98f08b40f554c58f323d84a61c22505b55306389868f0e914e0637592bb878e1eda3a9d2bb0b9a4e023a8c7530d6a1d42a5fc6ed0a7e1d224a1c637128552f639884fca977053409854b9a5d22402a5bc2cf04c152d617b8390a967131428c8748a9631a2c3898748a95f4b54424490791d6241aa56ca8d11b952ae32684c5295322a447754a788ae125c91b54a5892e115aa51c3610b2e1e4aa50c7a5293f0bbc3b9549d84760de2a4dc1c304055266178923b0652054c08b53918cf6193294ac36725294df60aa85b0905f1bd49be45878f4e4e421abc0f7029e04b4417858706ae1dcaa4bc69d00d201f2a4ac29d03e94fc6237846b086a4fc207bc0f901ee1dcaa49c08b24ca02cca1080c7292312ac3929458a91f159c072810ea91b1ad436184f0a91719dc34f44f789ee1aec277548989d61364368548785fa093c1cb548582a2045aa41c66503ed4a1e229844f0de64a1aa40c83f03ea51fe14980c6a8fb00e406d87e2a8f71af436784f2a8f3055c96b5477831602b2a3ac7410e761b42a39c0e702ee0432088c88f101e0194031810d0222004ca38c1d5089151be4508820a8db159c214844490bb1fc442e82d0a8d711144408800a63f126c98f546989c2152aa33d44d0a95519603b82e0a8c7048400881f4a8c30b84118945f84661e5aa2ec49108e1516e35a86c309e5516637d939ca8af220440a545580f61522a29c47d0fe550ce0409433017d51461778358a89f) (ReplayFast.packedGroup 6 0x3dcaaf5581923a23d4335542389321424a11557fa5320462abec4e7089d4ce60278429267155ee18e81e6aaf31c743395473827a51caabbc3232489023e04780910da155be2c5956eaaeb12640a7858b0b6150de24b9436a99b088ca66557389f602faab8c299017954f601d953c88bf10a4332845eaadf053c9df556d808201f2283c5070a221b42ab5c47708521174222888f113137761ce83dd12452a861e5944e944725145114a2d8dd22812511ca23154217542ec8ddc928b251451142b1945a0ac4ab585e30bbe2fe2ab5c2b1181617946ee42b18ba217242e68bf4854f0a9c15886d0aad311d4446946d2acf12dc05955658afe048aab1c0e7061a042a133c25b0155097e12f86a904cd558631081b4aabf053c2c5812caabb211c0fc40f98b2203e4096555b82aa045aaacc51508d5555e01580c6a7e74fcc086400591364bc4002845caaab15242a186ed09e94d0e24585152685554e01f848125e1554604380bc924b24947f8817b1ff9022637c80890f6d54e6a9c819102f639e2aa7c0b3051d51de47288f4882b10547bb841f1f21106606b9476882b105420c8f72aa9b024c96055478d92551aaa5c36729e5549e0298055283d3b1ea938f3f1f220c3c763554981a23ac2aa3c28f283a0a32aa2cebf02823ccaaa1c1352a470394090550faa1e3f3c23f8fe095db548c5768f54aa830c3ca03553f828a04f476b553da5e22044086553b8116031aa9ccf0502f23a12a9bc04500820a3aa97c6c90ede18ec320828d05125374a97553581ae54ce04180a6a83b18ec320941caa6303840698eb0aa5f0cac0f3552d829203b408b552b82a206eaa94c33d1aed549ea938ecb06123b02a93c30b061a3d0a0eec07703ba0472a92c4e10165548e10d82151e75545e01f803d1e91543e24384831f9136160de8d84aa1b19947d554f1a9e206340bd8ebca9e33b2c0bb8f04a87f035c06f8e8ea87b1fcc3f787fd2557203ca1f4f0d807600fc767485d90ba3a140c58eca90bb063442e4f0b804202ca769c32529e53aee02680491d41383604580cc90bb064473a467f8e6a19fa074c48f10b9022607480890df2381e30e87b49baf3cac0bb8f089b6f3cc40bb8f0a822338346eb84431c0d03a6a8b83cb2a1a022430383c90df209543da934129f21e3c08880e91dae05140b78ebd1b6e544473a4db784f253c24bfc747262906be769857f1d7503a609e80e9035e062c0bb8e9128563c320d7c25502de3c342128f8904f2543c74840e9827a18ec31f845529e609540d780e91e9239f42b38aad01ae23340c58e57287a36f2297c1770623039c6de40e9835e095407441af8c7618fc22a8279027a50ac6db8567155a23344079473035d03a609e86790c7618fc22a80e90ace3a24a88816f1e1103a62de813d29e653e431d863f08aa14bca918c0f17da25fc5e58bf518160c440ea86df01d23a24326841111ce48fca8893d681d3129409e8481155a36f446880e701d24bc42dc80d701be4aaaa91c18b02ee05bc73c4db7884a3e020d7c4251e0104463c794f329f218ec31f84550a5e3c547998f2b1d7e159c0d78db7090205042b385a311a223346de898112fa25fc08880e301ce4b049788efb011a024c73d80cf1d3936de31d863f08aa3cac24094f91d7e05042b385a3119a203c46894f31e2a08d4297816f1df605fc0738e7b021e09e40ea8f1b081e3c9c4868edf00964bc406980b301163a720d7c63b181e385c6db8163035d54867ef87351f15547e31687b4aa3b052c0d9551b9d9a159c7de551982a20472414c37b033e20a443e4a8782462a1c2cd551781121be431087b4aa2b03bc08d551391aa168aa88c1792a1f035c04180a70ff71fec0d8550d81121be43da95018c3a1e4aa79c63b0c8253caa7dd23f10bd4ff67818efd061a3af291ac6471e55462609b81229d37224c40e4e61809e012c7774dfb8eda18f431f85951b1b14242364bbd83562e825b7cbbd16dd30d61bf86b10b71306e31d8641045e079a5f8c61b1f392fbe934857097732ee47954be79e56159c7994bdb8a1e50825e0cebf0c323b5a5ddc5530b692ee630d8fc88fcf186c7f042a18c363d3a082c63b0c7e114a044c6f907960f243f39509011253fc0828971263e127415081ab16df3cc430a8f32854325c41e582a092e318ec31e9315254e53aa150c6bf09761f143ec94db0eda01ec9919335263e12741b8890d0b2a24ac60d8c1128c216641508f32820b53fc3c793fb020a1f645d044bb8fb24ff2150c4250c363e1a082c78f0f221b2431e81ab1e723afc3ec87d100760a8478d840f043e3c9c25d807b00da01cc11395011e2e51a40268f31090e038442e8f2d0cca3634343810512bf238c3f8485d8c7a18fc2c4846e89773ce43c8878f02b61b2431d863d0c82079c7b78f1505160d3c0208f17097601f402b8b6f0cca3cb225dc63b0c7a4cd424a8f2d1e5619943238e6085433ce43c8878f02b618ec13a82311e2a0b847b7892b16fa399c5bf864700fa125479540898d7e02240d584bb0f221e3c3a5926127f609e475f82a11cf512ee31d86410d3a079c34d81ab0e4e1afc364863d0c7e0954a7f8f15007a12eca75874f05163c6c3c6804109c202cc10b8f3308a200840458f2b1e4201f474e8481040e04cc02480d31e2e19fe14c885c897706ac13c87471cf6)) (q (ReplayFast.packedGroup 6 0x169c0f383030352042a32ac15b0922047c07180310b1211bc33690cf0241169e0ac91790922037c06891e5210e142c23585a72859078644091e32546478486a802f23ce29fc0f081e30caa190c2b38491026a012c01d805b005200c47bb8f7b284e112c44788cd0fde50d413880b327e215e42cf5435a0960a3406d80cf04824794a249086a84f12440148031096e02cc82584bf284e479274dc4bf23c9078653f864321aa22048f192a323c2159c09a804b0076016c014801b06060bd40f0948f0656204444992f1089612dc93b80b502ae412c06b917894ff22048f1802f03ce0bd4195801b24ee00bc1b781e6910343540188a7f1102479ca1a888d826a038c01784290ace570ca47830303ce190c2248e9b1119570e071880d1d37205cab2488194fe22040178e9b03ce0bd4ae155a18666047c011801b005e01f40ad815923b2433c8bc833904060344ad04e9b8666047c017868d040e1e348674a7f88ee4a8c8f04881a1aa04d4025803b00b63a6c8f3849d25464784214878d14fe574403388812b8e190c224856b23d21874ae485b0ab8f00bcae381e6aba300a4011801b00fa05648bc80df01a24794ae7d0872b9b143c06455c982b2433253fc49d0046006c53f55c785ea435474d91e72b871e341955569824a5546a378460a54700c4a1b4e9b805e00c4a1a944b1032203c09a8e9b291e190c18181e6913304d4025805b0052126c24b91e523c251f4ab4904a80b73ddc7bd929900b6476410991c3041a00bc7bb8f7b1132081c10282fb0ee60a4c199805b23b2084c8e195bb221e018c02f80e31eee3dec07e92a322860adc8439551111322240904e9b8ace10a4a258e9b0891226602d91d9043246d411091eb005e083444c868d03cd42ce0ac956c9133016c17a832a80cb09c4a4480b280b756ec88780312166478c44c830305ea016cae190d5065e50dc8f080650f1a479aae1c89905ea3ddc7bd80f30ee501962bf806500c6523c2b393f3902a23542cf405ba166016c01793f2a8e300a49324899a166016c106802f113247ac10d8215236a470c0f3927fa4fe081a44cd0b323c6016cadd910f00ca083401780311eee3dec3c691e70afe22643219471040e470c10791b5286e4784214929921aa159c224888d112e205c23081ef28955346a68859aa8e3016c93f4899ab76443c106802f00623ddc7bd81e7236a083c8e182070cc24a6486a95c3085201942bf84611132203c4479470a7e708348f58215238645ae10392810ce142ce106802f216647ac10d91b522d63ddc7bd929927e65354adec48b2b0d4fce86a820d22d60c0c9f991e7091e561a9f9d5bb221e019403193f3091612348f091e50ace523c40a88d50b46185c0d99178a7e70834ac350b380b656ec887806500c6083400d802f00623ddc7bd84910f1a572c94c91e72386435410791b5286e47842b393f30d1a42ccabd8303291e203440a880311aa571c2cf53f3a3ce0194031805f0052008c00d802f00623ddc7bd846d08de13e42bc91690b3e1dcc28a88cb01f6421c40193f2a2d7016c106802f00f2056c0a9815706de479c86a917922d6572c30c91c32b9256f2ae5c66d040d572601880290046006c0178f771ef6079ca1b868d23c211bc29791692886450a8b5c36f00b608340178f7b23d6086c10a91b52386078c0f394d5040e080c37a824122d656b2ae3c05f00623ddc7bd857908d613e4aac8773210e03f49f9d413228545ae14684d70cdd016e0148023003600bc0188f771ef60bec02d91b5041e086c8e191eb27e619b48b58656a7e7016c8da821b23d60bec19995bb221e0194031820d01c63ddc7bd91e306d60d9c3c6929923ce43542bf93cf2896159c40c91e11cae4fcaa38c06500c6523c2b39470a7e7017c0188f771ef6125c22784b725321dcc86a80fd22864fcc2b191e909ce412cae2c17f2b51570e8f095a3892e114aa1ad43723c1195e248846e80b70bec7bb8f7b0cae1dcc199820d005e03cc07e90d52286016c8f3943506ce53560f194d503cd50d60ad820d0046006cad1405b80c656ec88780e302422064407802900b60c0ca47810b23c2060cae091e880b7018cadd910f01c6048440c8e57041a00a401781e303ce095437a923927e6158c8f495c100b650d2ae0c17f286b1a5c82553f380c656ec88780e302422064407802927e650d40c1904b23d21a5e27380b28caf0d9c7bb8f7b2532435417d83332b76443c10680e3005e079c32b877323c2155c07e91430d2e056c0ab91e722f2159c0bb93f28d2f56ec887806500c6083407180310d1a1e3434b91e708de159c8f1857f279d56fe011801b092601f2ab3c4452ace412aadec20f23695686ad09086ab773ddc7bd80f6ab73032484355b7896e12fcadac0b3209556ce10391c2ab63159cad7c44f23c156b6218848b089d56ae06d84bf015156a604180a8ab4f11e422e48f9826e23e409155a5846a01f2a91c873103d4fce09a93f32a45568e24a807cab430adc8ef559f8d2a1ba43a5559d81ee04b2acdc0d701a256668258bdb210d565ea499086ab2b022c059559389ba02caac8c3490ee5563e1179276ab1b27dc4f9807cab1703bcaad5453809e514aac4c2f12521561e00d802300f9561600c802100f951ae94c8116863b0c743b952ab9cae4aaa009c013001a130ca3580a8ab07) (q (ReplayFast.packedGroup 6 0x443c02580a123d601948f384890252435405685790cda134c8bc466d8076016c014803102ee062c0c78aad2286412c8f491e50cda204c32ac6170fe9134e0568579221e0a0c15c91e88507012c05091eb00ca479c244812921aa00ec02d80e30052008c0178f771ef6158c0cc904b292655b484392650166167c46588d1102e4bc409280d5066606a48f292810406134ca2c40ada21e0a0c05642b98c4206da141c031009602848f5806523ce122409490d50076016c40e92f104e311ac284955923ca035484340ad806211bc235871d09f2443c02580a123d601948f384890252435401d805b01c600bc09083330a1255648f2908701aa1f8c40180c30526080c3394065825202848f590d50076016c071802f00623ddc7bd881522f201948f1848f015a479406f848704e250b40c5910f2096012c3f18803102e048c0908579066611ac23784f90e3a19cc10182930186565a138c0a123d602b48f28487102a45e406f806523c6123c2cb812921aa00ec02d80310b1211ac27c8271221e03d48a18515210e01249b9941284e3037c01d805b01c63de47ba804b0fc64bc4a9e88171022042c3bf81230242153c3c5858105ce2322056c06523c600c4a11406580ca479424c80ad0caa443a056c02921aa20548bc806523ca2ab424c8129014247ac02d80e30046006c0178f771ef602b406b95a101a201f48258121210e056c40f881923b2211c407810b06060c348da828303c609c42838e0d05263dac15c8a7e9ed71264a26874b0a8902b640a917900ca479401490d5155a02848f5847d009e04a401d805b01c61f8c40b80ac955b062c0c7904b2a4a47a2056c0ad024129fe8e181e18cca07ea056c333009e016c05091eb08fa04a486a803b25e22044071810b06060d8c7b591d880cb013c02d80a123d611f409490d5007620548bc80df25e22044a2987fd106200c453f8079029e056c88791d900ca478455681e101592ab60c5818f209655f48f440ad902a45e406f812921aa038c017803102160c0c18691b503c60954056904b2afa47a430881b080cb435401d804f014247ac23e805b0252037c3f7888f005210a4adb8065088d29fe86a803b009e02848f5847d00b604a440a917901be1fbc44792f11022038c014802f2b0e12548f084292b6e111c321864700ca46d488781e701ea0c0c8a1817702150196027805b014247ac23e812921aa00ec06f92f110221f8c40b889701c600a40178f771ef6190c32391b503ce0794181810b0316063c82591e9292601940909087066613ec940845f238522663f188172876248240ac625036d167624781590b1247220f0c4b7089d04a686a81351101028686a80230252028409e814122f250948f341a98296055c86740a18252435401880a10352479c2b3856323c247a424b957c8353008c0d440a18252008c05091e70353509494540a18142038c86a810d102a235409480311132478424b81a90b46167423d84850af2478c8f2865709ba1a3422841a9913247840d480a100464b5c0f081570c3245e244cd0d503520284071810d102a235409480231eee3dec55681e101ee443c30c889922f2055cab641e1a1aa46d48ec8331061a2f2a094d0d514fe412c9f880a121aa038c011801b021a04a403080d701b6033c8bc91e5210e126c0f0807d23ce052ca21943523c5510e887881511aa15fc2cf54358052169e28580c88253412c9f880a101c64354094805b006254f423a9435096e169c24095ae8b4f4354050904b27e250d425b812901c6016ca9e84750062479cad7803108ee11fc2d391e2a86b038c08688110ffe3ddc7bd9434a7e304a405090d50076016c0188f771ef64fc48f381410ace158c8f091e9092e113c25b84db23ca036c24287ef1cae50d60548083288504a60258129221d4fc624e878d03c24332050d0d51eee3dec05093f1286a412c0bf9443a28603f607e9442a86b00a401180b3284a479c2b3856323c2139c8f45425893a42ca9f8c03122f205dc0c5818f2286412c8f480f5221e226440991e725171e3486648138ace56c427391e081434354050917902ee03ee8a180fd01f60a42336c0df285613848f242919eee3dec3b940a1a1aa4fc4ac390d503524fc4a16910f0cda412c0cc91e9026a012c8da803b00b6038c017815902ae479c8ec830d021e2044409883b10e60284a0391c32b86478cae5833306c9028602d803101424bc4aa9848523c2479426d862d284a1142143c2870d7a0a42336c135236a016c0718029004600bcab6926502b2055c571825523ce4764120830d021e203440888171076501c8e1820325160ccc336944b23c550b601180f5228605dc0bf91792096052cab653f188ea124424d849d092e478c8f291e723c2050444c93f1221d226624e91e7092e478424891e30852126c8f28475005215fc44c88972b4e509e27c84fb2b714fc601d805b00523ddc7bd80f5228605fc82594930166421c25b80d5267129fe0a0813f23ce1e348ec4129805e00c4027804d14fe478c8e18129092219b423752a3ab2e412a53fc04f009a478cae591c2835306a4440d5bb221d19560a79586835300c444091e3254647840d4848108fe479c2d3d42323c907860ac9586835322048f190d503c204d4025803b00b6038c00d802f006249dc0ac91790caa206440e880f25e2) (ReplayFast.packedGroup 6 0x37c47c861123d207448f0957d2096043c22741d1807e11fc978416982d2002e0bb800b21a905a6068941709f2021c0719189103a202440c888f1cae04dc025800700f6016c018816911f2181c0e891e308d616248f386172aa618348f291e123d2136c2a141d18c0e021c03d806523ca150c25b80a92096137427091e123d210a423b85bf088904a6011801b02aa049e24c807c815b1fec05440a1891e01f2032c0872ae5001e003800b81e603c4148400780b6038c01480230036435401d80a123d604a403291e7091202b407a9143066a049c0a5800723ca56fc03e91e1091a159c8f1804f267254f425b817f2b69001e0568127029601948f390d5000e159c8f0800b009e56f48f1410f896e56a2005d0d501c600a405680f52286049c03291e7000e159c8f0856323d2570409480a123d6122402d833500764bc4408810b06061fbc72b87e3107e200c0a58023003600bc018807d0d2e122c82591e3010602a405384b704aa11540f191b5061a07448ec9573210e031c149948323860d4c93f4007866a02b407a9143014247ac03291e7091204a486a803b00b6038c014802f1eee3dec003817f0306412c8f480b329261a5c25b908723c2012497887ef1022223c225810e800f02b4093814b066a02848f5806523ce122409490d500b6038c0148023003654f4086804f000e002c40891e30ffe224c03e848b23c256acab34127866a02b407a9143014247ac03291e702524354071917902ee049c8f28617050636f48f0428381ea450c0bb848900b6038c141953d009e01248f190870b264d0a141c6170076016c01482830916478ca138731237d0a0e2b191e90c2e03d48a18177091200ec02d80312b62204c25b904b010602a43fe880128a622e48f1852b09f250ba093d0d5015a03d48a1917902ee0cd405091eb00ca479c24481290076016c071803109a6412c04184e50926049c3f7953d1cae0a0cad841278046006c018804f0092478c843850b08d6049c03e44e5866a02b405091eb00ca479c244812921aa016c071803123c2159ca9e804f23c61234a1844d3a1aa02b407a914322f205dc19a80a123d601948f384890252016c071802909ca47842b3953d009e01248f185a7210d0cd6056802300360cd403e814b22f2037c06880d72b32479219acf771ef60cd426991e4866b01e4014833520962f6c84380d122f2127e31381b4866b033cae741a9891a142c23540ad814247ac03291e7091204a486a805b01c600c4887804b015a06a48f085672a7a0cd42bc857f23c609c6138848d23ca036c06a904b210e1454a104335891211220d4c0ad221e02848f5806523ce122409490d501c60cd40d49179093e043440688171241127e244849f066a012c2ae449f866a012c01d805b0926479406f849e8abb158c8f484890076016c01895b11026136c82591e501ae127e30b833fa5e223442d04335809600ec02d80e3006215e42bf91e3091611ac13884f90a121fcca9e91e5116a1664ad884b70a5506a605680a123d601948f384890252435407180290352412c34b91e90ac611220d4c1a923c6122c056910f014247ac03291e70252435419a91d902ae561a19ad1e30916122401d805b01c600c47bc8f75089215a42ae95b108a6190c19a856323ca136c8f443358096036ca3e87f1102e238c09286850d120cd419e833f0dfe5602224d3f3021906a6056910f009602848f5806523ce122409490d500b6038c01480310352512c40c8817101e04342b191e90d2e412ca3e91e50926136cad841a9a1aa02848f5812900ca479c887804b091200ec02d802f0666127c224904b0352421c27291e509f6035423188a100cd13960149592835300bc05091eb0666127c056806523ce122409490d501c6139486781a906e20c0ca10810b09f2203444b846289cb0ccc0508459005e45aa224c02f014247ac199849f015a443c03291e70252435427282030892036c06791e5210e56fc15b815723be0ce48ec44498096122401d805b01c600a4a2987e32a7a1ff444b856308c647a427c84492b71139619980ad221e012c05091eb00ca479c244812921aa00ec02d80e3219e06a4adf837123ca0c0c06d91b0893f198433295b28893020405484b70c4217aa141c4b7015102b6887804b014201948f3812921aa02b48f1857f093e45e4224828323c1112603291e70afe02848f58489025243542b38429111a46d43238449111e23342cf4283814247ac03291e7091204a486a805b005200c414191e50926564c825819923d218b426d95b10a9611442cf87270c8650244694283814247ac03291e702524354014865500f213948258697050647a2272c0a123d601948f3815723b201e402584890252435401d805b01c600bc0188f771ef6036c0cc947d25e247a440b88d1024a167c19981a9067256c4940820323be135427282b30da1195602584890076016c01486550ac647a434b904b01b64bc446881b50c0e168224fd1eb23ce1224014818b031e2ab4336904b23d21a5c24f40ada21e00a4056848d091647948f095b7119201948f390d50ace012c05091eb091204a401d805b005e4bc43f78811111e523c225c44b0606190c32381e723691956025803b0caa1fd48bc465581be19523fac04b007623243fa8607036923267bb8f7b09a7036c06a92a2815b))))) (q (q (q (ReplayFast.packedGroup 6 0x34121c0c3812ac956ce3c38d8e90b30a7c42c8668ab631c6c33943818f42236c4708d8f26121abc1c055658b8e5592ad7c4a70b7156ae25584f2ab4303f40ba559b996e0e7c62e55998ec223aaa9ac5c72a69565e05286e704c5564e03b82daab1343a482d818b2325560611882daaafb065c0cc9192aaf7347c1668c74aaf30cf48b8543982a650e2abac3b3191955ce12282f1078a0e5a9a6c3c5269916ee25385baaae30edc62e55679a3632840f98c7489d343748a3817f20a5135e26b84e90da154d63bd84432a6a55962a88804aac7452c8c7817920ad553ea3281b2a5432a3445392a0900b12942dc40c1900a0302aa3c08f01655506aa7808d051d54d6a568652aa5f1ad436184ecaa231254229550b876e24faa58c3b7076634b2a3ed4b12a16063ca88455d87de1572964d45928fa113a6dac02d259119766da83928917019c45c852a8863196c32e848b08621bcc227552380f206caa88d50b0306449a7d6d1ef21ae158c8f64ef59f5a3bd40c781931ffd542e84e817d216952c68c290dd02ee451aa47d4b1291e354aa69d0e1229605fc82b428387620a0aa68c2270409532e33d8e6ca96b48940d954b1859e0b146b8549d81fa05b2a4dc5e10b9637c2a4bc5510b714eae9d58d94a91f0b346945483805a032217ec2fd005e0e62a3ed45900f6125c0f1865aa8f332841f08c74a8db1b6c13154598cbe532c0f1533da3f643742b391f28d67129435988eb261223747974941a67a2502a29c02f2895514604680b4a8970bc4a2580ef2476506c195544b85e252640f28077045a045c19554498dde1d3a435c347053e216c435412d81da04b2a21c2c30ea150ee36e87750c9d0cc60228073008601c49358330a86b00bca43543187620b14a17c2391fad50b61d983b1175948ce36f863503ae08e41de92d5109248ca8d8d3bb0d8a46c2a13c1d7047652daa12c2410dde1b42017c02b005e05b297ec4a50b9a4bf21f5c79d0e1e08f41f588eb10f623741c087630b71508e1638239295e098a49dc8531275505e2a0807ca82b0ba41d2949c9e4b3c9410454138c6e5602a08c69b292d4e1e3d393869a7318dc69c51b58d9646d2222c481088911260a08448a67311dc99c41db8272076aa07c6b72a5d45ce3d39172886f015c21b51b3894a46ca613c489184d50363d3958891f303ac47c41e1842a0782a04c0872ae149d63bd92749f2f1adc7cb51bf85da46faa03c71b267d001609d8004a80b04fcab1406581aa0192133c0d904cd4fce06a957288bf120c22f53f1827655929edc20f2a814e8609b9510a72b1bbca85517b819e45ea9c8c23528f14dd623d946ca6e704eca47518b892e462a31cc7d52729070631c81c08fef18e43fb535d8a1e032a9a8c22d2af54d0e3119574a547083ca03529b8d6e551a945c1792a694a061b3945092871c244a1527f8dd252c2060c0cf018149ce2f193daa4c708aca02524f81aa5052923c0e1282147ae0a6940c924304d4490491b8f02246a48bc225122d479e1189272a3cb022c93251e38446526a8efc48b29a5476624a810481731ae405c51c98916498a8e1c045248d46fe11d83e906f146d607e809b02e946c61f894b491030bd4440516b85aa4e828a1c2752b3d443e34a882ea19f56b433850878d2a1d227bdc7e90b6d3de643f837e9eeb08ac13b82e29ed70d3c94d47f582a651aa304c6090fe91fee1ce87fa9b9312342848470800b15fc07581248003013c2bf8dc9000a000440e81249e97012c09d87f29c4348e40f24e158a1e4b6a6efc7250a2d30c607381410306503a613c221028e1fca556c4e1285529fe3178fa691c70ad436848d382aa04a408b48c98d6a1b14144489384660b8a446c271183e302c2ea8c26911308cc927409981360264368488185e600d2409c7170956200637686d08ff70ba46ee94fb06291fd623f8561097a1116a6884448d271e9c9a846898d621aac458930509fa1cc43334685854e3e8a33ac4a3098919b699d82e726e91956246846c8c2305440d9460da82603ac444459f8bea17dc6684335866a13b22b4d35d09e513be27784f30de6534a2aec2f7260d139636a939089bb01e422944d3811a4992138c2710b7e17142e18c1288ab307c70a85e31c81112e2f285e31bbd0cd637d926509ed0a4622d867b1e950a0e0eb91b484e309c461885c9181909c62e885cb1c41016e0a683510255002e06481310be606e2003c8811eee3dec003813525324352003c00700b6479c00590cd00ee3e0a0edc3652a460482005c00b0af2001c03d807700b6479c0188f771ef6089c11a9299238647ac07e81db23c619d433285b1228643548f586250c4645e48f2875102ee1cc461e41db88d655e423740fb8102076a02dc0fb001615fc8f18031000e01ec2bc846b0a1247942429559210e13e4138804b023e016c0719413100e206c3f98121007a46d41168223219d078614e81e083b7033c0544015802a076a005c00b22f2001c0e8c0770365002e00580fa821f120c978400b821e4794acd800a82d35134059400b821e4794025813701c6462440e800b02d2421c40c8e57000e01ec02d803111f2181c0e891e1007e4bc423b848323c647ac285846d0d2651520e8c607000e01ec2878543096e1374ad4904a821f012c09b80e32312207400588191cae001c03d805b0062) (ReplayFast.packedGroup 6 0x154436f84430f3a18d4b4d890124ea237446d8a8d114e23ac45e9255099a131438385750436121c06d814112bd574e22195d327314abe41d88709c671e741768e33255d5ab633d8942a42719ec90956ab8bbe49546a787b0ad531d0c368466b809e013433556a78dda4baab52c5c918415a8e03c80770d3e1e5ab50c6950ea15a7e0eb969a84b30964266569d8e2a5a5a9d8c90111ba229c25284430dbe4ec493a495f92be1a1ab4dc901295a4e62b4cc48f08dd5a5e37486952b3e40fc32c9695a6161e420bac09302e95a4e1e89150ab4b126cad251b38b9e1b9c05291b297df52e445142a3ac3a04242a88bee839308940e482a3040536161078d84a8c7206c4219462ad23020405e54cd84ea533207bc0f702555a3e13c84d2ad1b40ac0cc90b6ad17495422195d2a48302943739240ad130ecc9f15687895614dc276535584964d52b2fc55325394f4e2e793d2ac171c6412082d52c15499e2e79266ac5b0e841cf8bb6ac17597c15e4e318dda38c2434c2d910d14bae3d392eaab870edcb0544478906111a2cfc59f2c5955f60c5957c85fb1bccae1424f849e0bf2a04c0d32811589e31d8692a7331dec9cc466b8f0219aa9d4c6ed2c4d4e763d1939ca4ab1dec92a53918dc24ea29a8c0512721071e0e39350a79f04ec9e7466d8ef219b2770c6e12752075c77052298dda1d2a356cd1724a6323a1a3c2ed068e3e6a351c5510b921ab43d886a30d4e363c46d9228ad0b14fc27984f728b612b4ad194be9c6314fc3a746af91b623846c793090d5e0dfa60ece310b963072b41cc450b96393a218d1e308615a061f38c72ac2b1bc4b0a46758886146c33a53318cf24cc2b3fc23d06f159f61d083a3188959ee0188116a6df0e849b7567987420e745eb54e38dde1c64a7156778e321d2a9c4c71727112a1e09d8a868a47148c27e56678f46599a97bd2f70f8148f691e964cac7741acb1d539f8e4a4e7a9b7c16326dd59d616a96738dd63d9ab38c163100b173c40256618e2e5982af7c5cb2bdd59be35d86c30e9559b629f8750889b1bcc9658035089a13b2b35c3bd04720b1cacb5669848a0b6aa36c23d0756029416383790fda51b2ad5c4ab2b55599e392939c862b04241d38314accb008cb32530386f24c0c3d8566580d60462b31c231251d5266178832f01de5262233c46708754fae9f58934a72b058c2da48c9875646fa434c22d11924e521a3c1f310f221a41a3468b8dd61a2a356c935125e363c97486acacc314dc977565fab2a0a2ab2ec5e3075e57c2b25c23d2c95596e1148208acb30f1c92c86bd2575595e3708832ab330eac11d86db2b3159568e1835c91db075c9d488ed062d56ae38b85372b56477c27654fb85d208ec0eb837f29f60c5aa21c0a508861b8454688a7109e495426795970cf21464a2156538ae249a693485b2aca348fc473564f8a321d42b26c70d0f814ac695895aeac971c4425192d4abe7129caf956498f8a591e39085fcac8b1b1414656438dde0a2ab20c55d29220f5ab1fc6ef051919ae383866aac7b1b54475563ba53e0af2b1cc6f907961edab1bc443234158d65fd84431855583637587b4a9670c7c3b9537b84720b149bd52d38ec615d20a4c04500860cba096c149025948e646d8900a19f0f1c9f49251278a514a345c7130d1535a631b870b03e64b4a345c68b219e48e26a4c6df0886129438a86eb1202237454688a724aa19e4a594d4790fa1fa44804d279a4e351c1628d689a63352469855ab8a6e5834ad5563385ee0fbc9758ed1258148f691e929ca5d71c6497540ab8102033c05554258e3250926a4c3a3073e3522b18c7a50e464baab17c6f7257558aeb15837cac0f581c1cc55ab8dda14dcad5562d99aa17e4678562b90fe4e6ab14c0c70a2d589e29b9625895613c2249c49308ad588e22195c89a4f0b3c1668d26ab430264ad05621832e403ab0fc85311c14c1e1f99306ac3b16fc952561b8e3619c29cec6f901124e72b0cc49508ad585e378865eac2b011c022865ea4eb154493a561387ba31dab08c6370e12129c475560f8e320ffab06d1e50a2d582e11c82c52b2d582604780b4abe30bb43bb95f0ac0f09141eb5599ab320dfab02c1630b71580e357876106f157c62a795f0823f047c0f6835e888f191c22354978b92525ab00c5c90bc630a2affc17f206d57f62218674abf7042453555f9aa363f02afbc481067d57d66a6867b1aa157ce38888eaabe31e2c7e155ef82c656baae0d23f25d215440b195c0abdb015402b8676abd707d4422c845103957a662d82c518e556be2a895aeabcf05749ea48b3916614aa0cfc15d033d070e0e18204815b020c06b81790159579601d803f0ae9578e16791e8abc3068c18b8861104d56ce31b95b2881310240cf486591822192aefd2d10ca557763d082ed1d921e2c719472988861dec31a84a50b8e1b6454688a711d6495439484c4abb7058c1ee823d06f957669828942abaf159c8d6440d874208ecacb83a1014a4d6420681a0abab0f6c9b750d582364352ae9d4a92b9157461d083dd047a573e0b195b92b9721fc1be55c98b8e4f4aae3d2e92ac9570e019844d28b157062dc86b106f956fe358837eab7b02340b955bb88a613daadcc1632ac90806100835c986b4ba491f8c34ab6f55949e681a29ef33de4ab243818aa2058c1c055b582c6)) (q (ReplayFast.packedGroup 6 0x2d1e3b78329239e3b1c5ec8d9707765d0c7914359922e5d34ba0941f1c0e0e6cb99827906b20f148e78b47191d278e4f18ebe968f1b1c31d86b70c7e53b4a828747168e3114ba88c032b4613c2ba8c63b18761b743bc96ab18292d1e363863b0d6e2d1c6918d170ef21b743d88937151a193421e84f1199a5aac67643599c0e5cccba08358ae9f08948e55733922e5d043b7973307ad5b0631d8d551b2e37541cf96c11e855d36ba6951d122d5d36a938e072e9605643c9574b8d7e1adca08874aae933dcc79f825b1d055d1e7a38f95061a3b32ba2c6bf0d6e1d3aba1c4231f215d06ba08e070f220114a9386bf0d6e1a6c34e874f00fa3e7c48b57418f2629fc70387910e8e53aaa0fc679283e1e4261fce59035630fab9fcf3d0c8e3e02b9ec045045601f22c6c63d0c7e1634237573b9e76191c7b15733aa5a0cb21acc76f05aa0b6413c91cb2e660d62b9bc6bf0d6e1d2aa0fd41f0cf2381c35b973900d25cdab9cce070d7e1adc6d387490c461e3ab9bce070cf25cd635f86b70e924c7c790541f8cf2299e70386bf0d6e2e145c087491e3a1e4498f8a66922f1dbc31e864106b6245ca0f5235a46a3c52b99c6c90d6e0a2c16a83fcae431b2435b828b05aa0b648e55711a99639a2b60ce6903ae3552a77ced929de3e82a45c49d2915539631d863d187e19ec61d4e079a421f5469097110c7a18ec70394db0f1a08d41b393150936125ca7286c70d6e0474b9997211c5e365cb608c451daa3b3c1d9873708863b2c7628e0523ce13c2b90d7110c7a18ec70383671a425c84a6d8235262a126c2488497023a5394aa5808926820b8c05b81b326723cc42128f86a6731cdca8b8f851e7a3e047628e812bea05042b380db097e074c99c57339fba3b5c39b96c11f125cc604482e2ae5f3f447e384bf1d195cb673b8ef3097e3bb29e7c57f279d539670397110c7618f498a849706ce08d43c694db1a4218eca72972b8faa39a2a72c63b1c4e02246a682e3059e3e247c0811d0ace3b12703d7212e22348431d86b706d20d9c3ea878f29ca381c73454e5a9ca5cac12a82cf05c63e3ab95c78f23b23f3cafa8b851702378aafac089268235042218d36a9cb18f433d94e51b2239b404493412bea37fc9298c3eae530ba41d48312ae4f3b142b38f80ae4b3f847c382cf2be95c8669087d92e2218ecb90954b06ce08d46908e551b0e1f54b0380892df60b8c16781d71e795c86b888d210c7618f4b908e551cb219ec3ea960701120d9caa596fb1b0e5c8e0eb8f54ae431f64690571f837225c2957c365255e4a8ab5fc63d0c7e5afab85c63d0c765c2c3c8571d859e3502afac63b0c7a57d251cca391e715c6e0d58f14882b1dbc15682ab06b1104e20a8f231e3e104c78d57198c76190413a971784560792a90d5211fcd5c5631581b6ae27075c6a957118f22536c3c9849d036625c2b87c2e90efa08ec0eb8fd7120a0c4ab86cf530c8e3f32b85c793093a4a9aaa6c0f52a995c1e31d863d04525c1ab84c49d0d3d5c1e990869eae0b3ae47e2829d1ee15c0e3ea8c42ae0312642a456ff83562e92b7ec63b0c7e3ce43c695a317cd57eeafd89a6a7574eac71656fb8fb2352a910d6fb0c36186491056fba35a18548d456f98faa38b2b60cd97188a042471752b18d7a1b143a545878292161a446c6370e124ac242bd6c104e222342eb8e1a9097212c42b56f78f0248f2b7ace670fb23952b03ce5f0fb239ba1c9d60707255bce3ea8b7cade31f4450a56ef94d61f4452d4b4196d21f445a042a38bae0a8a8f6c41123d95bb63bb96aaadd70b141678a3e9a77171469d53eba7d61ec2b74c32306e15b9e34d869d00f95b962a286292c194bd638b805700a212ac97a56e38e3657b2338c68f0ce15b860ad85b0ab1f0114ac744318d1a10c29bfc0b3016e1bbc047535781da4dfa050c057014129e61d59356921f129c4878a7925695b7e0a693bea40f481c874856724155b766ee87ed28615b6e385829eadb31dfcb4456d7821243c2962c4a72cbe4b1428043478e1608f41a347c18d561f022ddc5530b755b56246846e868f0a7c2108346a56b1e1c95a41ff8e3607fc33b563d8f120d1a75bc7811d6d4d6e1d3816326b51a9e31a963c899f058c2e5939a898f133c35384c6acaf24dc5469390875b0eb4372823b10fa24e42e881630f621d641bf4f9b8dbe1dd42e687b09c6b18d43d0823b2cad0a7e1f38f9b03e638d414f56d3845e07929e6c08f016116de25285cf0b6e4f3491356d184b639ea95ac70925695b3e05281d720815b363bf8109062d0bfe08d951505fd4e5e0db90b8a5f70f14ab982f1272e50e497d56cb811a00d2a5ec70f07ca1f02916c70908b618dc3fc922d256e22b4a5e8942ad9359f45f983bb1ba95b1e022804306595b1619487f5065d19ce1678c4688631c6cb0d84310ce5481611d95cea1cf439c2b592049b0b01346c252ef8e2a4bbab61c7630b695b062ee888cad7f124423652498c6a492233ac6df24aa174c33a516b8dde45aab25c7a12c955af62a18748a563129c95854c38556530ab5dc0a52d155ae613280d904c15ade16592f0ad6b174c2eb8c00a9532a3492a52498dc2492233ad4a90ce95ace38c82d51c6109663588258823f047c2c155f3847a57cab58c86d0b924aa2439c87306c95abe2a884430b8e15d2243c4a50b8e) (q (ReplayFast.packedGroup 6 0x224a08815711a22d4671481f31b4123463c686790c7618fc2cc95a308a11666b7e8ebe88a3104422883ff1f8111461ff951a85931a6c2bd86070f1a18f41ac8641046a081c35f863b0d6e18fc3a78e311ece1144b5f859916a24a3c1648b55178207cc6d68a8f1b4223446ce4bc18c7618fc34d857b0d7e38c422882350d6e1d3c31e83590c82081c3c68f672d7e16645a88e6516ea38a44688dfe96ab18ec31f869b0af61afc7188451046a1adc3a7863d06b21904103878d1ece5afc2cc8b511ada29146b08d6511a35b9c22181571f02168e2128f2a85933c347b68f571ec63d947618481009e05042b38d650b460b24b5b88d096a30d6431e805315222ddc5238dfb03e62ca47b68ee30afe3d922ccc63b0d3615ec35f82350d6e1d3c3649043251e1e3433c83590c7a1664a0b837128224c6c5478b751d56289c58a93810f12247c55745998af61afc71882350d6e1d3c364863d06b2190410382bb057a3d9c1b78c1b0b322d441fd86c90ede4b6c1cb4b518d6e0f5c30f87b48b331adcb05457b8c7a0d643208235040e19e435f86c90c761adc2cc8bc116a62d5c72a8da90af65b9c1b78c1b1b0e3bac6a582d505160af4aca8903284115ee31d863d262a126c23a8bc116a608d4a6d927716ae4b5c72e83591b52395472c8b5516a21e3432082070c661adc1b891ed2da6352c17182cf1f023e147ab8f871e7a3e24930864b03de1f5478d9607028a037c95d833f1b9615ecaee51ed9782022431c8e5e92ff18ec31e897e978316643c6863d06b2190411a82070d7e1b2431d8bc1057649845b7897f893625fa5e0d5030d361e348f682350d921afc31e83590c82081c2cc8747057a5c3c6fd8e1517815c3e0a6958700b52f06a81869b046a1b2435f859923da1d1c821863d06b2190410382bd251e1e349308bc11ace19e43b6876f23d603fc30180c5258201140208eab084a5c828f6c78d23d958ce6d38b84aa071e3431e863b262a4c7c8f6d26116dd359e78d86191f1116662cc835907fd166631e83590c8208d410385991cb235ac6d483e12a0516662cc836f0f1a18f41ac82350c76359c9308b6f09364c543a391ed15222a3c03e51ed87c23df42128f269c0f18e4b034d678b320dbc3c68a45148e359c5b78e070d361f646b84e07846a29326b3ca47148a56922ccc78d0c7a0d643208235040e19e41b8807929b63e7c0ab81531c0e2dbc5e087471bf657648f696331aca16646b351ed8f1a2f0433c83591b42368c2ccd6fd0b3210948f656338c7a07cc7148e3907c216647e055d99eda186478b4e079b0e39646b58bd11b512ac69c8965128290d66320863b06b202247038f1d03ca5c8c5589527122e4c8c3c88793029e04143a396e70d8e1dbc31d86b700825b1c5b48a2714d64ffc0eb8f1315ad2ac6b9186410c760d640448e071e3a079435b87b50d7e1b1c3b3836706d65d04aec87490f1e4c7c314931b2b0a561c16d81bb2eaa2ac4b198a6b134e075cb8d4ab186d6381c1ac86b70d7e1d2498f863b1e3a4c6cba0836706c20b0c3db839b15625cd4557970f14d52ac6537970f15615d5670383590d6e1afc3a487b50f1e18a45a98b572e695d0eac29264ae830dac70383590112289c51497392e695c8e70383590d6e1afc3a787b50c3e5c8ab9cca2714525b9ab91ce0706b21adc35f874b0d363c7404481b729d60d9c1b595852b0e4994987972316a62d5cb7357239c0e0d6435b86bf0e9653ac3c686790c8218ec0448f1d03ca2f04b7f9721adfa5d346a049e393c63af60c581791d795c1631d86412e2d3c4e7a78e7d097e3d22533ce8909823f221accf13170a0d6470386b72ea2299c789c3591e260d9ca7c56c18d921dbca6e941f872e5b22789d6c1283e3c4c1ac8e072e6e09e4b47958127aa0f4aa0fcf13283e381c35f876f0c761adc3208fb9076a0eec5ec832f24c61d2ab60c3592bb3381c34d836b046a5632a00ce851f5212fc7d74d3387460ee46994f438dba5aaa789cf1306b2507c703863b0d6e552c1b4836706d6500412a83cf2d820ee47dc8f430d365d4498d81d714dd500670383591e26552c36486b728020a2c16a95d92e0a2e14b7655d986b20d9ca0f8e070d7e1b1c3b686b70c7a1e34ba8874700a6014402b8a6f16ee291c55885170b2a37745798b292bb221eab82c3591c0e5ce4b76c6b700d25cd2a00c35906ce507c70386b714520f3c6aa975128023ee29d0c6e12dd93c4eba08f1306b20954ac0941f1c0e18ecaa5836706d64e845228a471ada355cb739722a7430d641b58369283e381c31d82c527423e3c34d931aa7430d641b3941f1c0e1adc75482c514de5d447c74f139c0e1adc0348c5f06b20d9c1ac97432e825c141a8941f1c0e1b2435b94f325360a2c1c382312dfe3c4c34d836b2b193c4e74b8ef927423c4ab82c359283e381c364876f0d6e3b441cc934d265253cc145972104620d7c0a6807d0d365c1463b574186b2381c36486b70aba5d0462f82d5078a53cc14557539d56289aba0c2552e821572ba8c36b28215d3673d8f1b04b63c52ba1c35924f60d641b5941f1e72381c35b806913ee5b9aba0c35906ce0f5a1acd74d06b253aab99c2991e2d5b467808f03083e3beaa82c41f2da23c5277ec22904092d1e77e8f0104b639e21acd74d2e82245c1ac8b4686133c5478f83091e45) (ReplayFast.packedGroup 6 0x4c6c03492c12e7602845bb86650c973f1c3238f4c8c933a2474885671ce918ce327832505921afc35b86330c461d22319c15b064a0b2435f86b70c8218fc3a4874b0f6e4c7c11895872b0a01a4b1980348afb0b2419283590d7e1adc3a4874b263e08c47b7857d01121edc19184bb1db63ce43c782310592056cba18e97031626ac4d3930a8afb0b2435b83250d7e1d2c1188749263e3f3c31d86410afa538c0f28f550c9e056c319931b170a28a432586491b4e0ee4a5f8adb2d562c62327c2c90f1d15f6164863d06b2190435b83250d7e1d2c11882071ee21d2498f8fcf0afa4a3c76d86331fca159c5a88d648c670b2435b86bf0e961d2498f8069261515f65488b7703e6291a25dd2610c5e1e3a192c2c906b21dbc3b3863b0c7a190425d925f29e60c84192822d03ca0224703878f0b5a16942be84370c663f3c76d856b0c3a3f9a319c63d0c9e18cca868f5a8c9f39ac3ea8e6c8c67193c31983bb1cdd18ce3ea86328c9f539462146338c7618f4b88457b84620b8a2afcbe71d7d149e19194f889770b242bd82310a4e2df45bf84bb1bc61e3a25dc5271cba18ec73382c90f1e056c0dd84bb03561d92293c57b0462149c3ea97312c0d149e3b7857b05921e3c2d687670c7a169421b815b06b2190411882070c761f5429387310abe3da47a78fd11f9219943238e648abf18ec35b863d0c524c6c3da94ca8a4f0b243c783590af608c47b785271eaa3ee48f383231db6188c74b8fcf0f1e16941ac86c70c6618ec35b84f11fc212fc6ce8e051bfa37946f492bb2bea192c2af95dd1b6515ee164878f0c9e0b243ed84250c7615ec7338765129239bc312863892931adcb8a87b48af71adc39b87d90af60b3cb9287b50c52352a3edc63b0d6e3e3cb9f8e672dea1f54398878f1cd23e1c31487b48c9f0b2431d80890f1e193c7c7973f2e56399a327c15b01121b2435b828b05920d842bd8b7f1cde18e42d685a50afa38ec2a7864f1b2a0db4ab64765a46a3ce2327c0891cde1e6c31d8e670eea0d646d7863d1cd61e2431982e70eca219cb448c428af710943ea87370e66581c7f0862f1e71149e16483590ede0e6c293832f0f1e3dbc0ad82310366159620d841d1e35149e35b839b0f6e149c11882270aca1b2435f82bd07361b243b796c9072e03bc9f645658d6e0e6c3db83590d921dbcb64855b87fe0e42293c35907361dbc0a983710d6e1edc36496c929320e5a164c6c90ede1adc2bd87b70a4e0b24a1c941e859308d43c682c929ae536c96b863b0c7a4c5499a83590af6149c3278fb31f5215842b2855b1f561adc3db876d0d921dbca1c952d072e1654774857f1c7236fc6d18e3d0f120bb41ed8fc28c9f1adc3db857c8a4f1adc2bd87b7046a0d6416494db06e20c0c31d863d262a126c23a94d725ae1e3432086790ede49ac0f2857d0a4e193c3ea83bb1885193e7d98fa90ace3b2a293c1cf0d6e1edc1ac863b0c7a39bc7348e6d1b621b543bd87890c9e239c44a889d122a4a5c0f785271eea166439b87da8a4f18f473686ff0c7639a436a8b8304aa3c3436386c90d6e0a3427882c31c0a1ce422194010a4e3f2c7678e890282065ca1e457b846a0d6416494db06e20c0c31d863d262a126c23a94d725ae1e3432082070cf21b1c35b839b06460c842bd82e323ce095404484f10afa2bcc4a487d51e263812579ce671cde380c4abc77b1e85252631d87d51cd238142218fcb1f923c3431d8e691c0a149c2218f631d9e05046c2457dadf238ba2bdc2c929ae08d4a6d92d70af60d641b88323064218ec31e9315266a126c3c6857d0fb61cdc7c485992df2389c7179339123f022471447db9fba3f2476a8f870ace5be4b8e80891c5d15f616494d7046a536c96b878d1c5a15f42ccd7271f1115f61648e2d0cf2109493d859888a313c42f743419cce5c4c6ca42c98af6181c3c6863d06b2190411a82070cf21c9c164897f08a20d6435f86c70eda18ec31e805300a2015c4ab8a9116d62ddc28b859515e62ca422d8e711fa23d947578fd51dde12140f780d50afa3d2c1a089490eea1f6a228c2c912fe1a6c393857b0f1a18f41ac8641046a081c2288f6d1ed2247c5268f171782054cb74841d1eb52f06303863b0c7e3b0cad18f630ace14bc5218eff083a12fc7ad968f1cfd247e7b486c70d6e011c02093ff15ae3d8c468c4bf1cfd1146164869b0c7a0d643208235040e1afc364863b0d6e23445e0845105aa5b4c48f82c11cb23d1c0ab8a4d06e25044547938107b62aba7a3c8d1178218ec32082c908a20b54b69891f0c7a0d6411a82070d7e1b241608e590cf23d1c20885989e8f19e458a8d411c4e3684b738eeb06de360a72cc04d059225fc2bd86070f1a18ec31f8ecd1e8e3f047df803b0282083c2428e591e4e037cad180672a36544a72cc78d1f821a6c11a9351149a546c58a491fa4f611445e0878d046a19e41ac863b0d6e18f472c8071151e2da45ba975300d22c541b88789123e4aec5574e598c7e18ec2bd8bc10f1a0b244bf86312b46114415682d506b25b9c1b78f9f07f61b1c3b6876f0ece1adc72c84f1227a0e1c3db85ee9cb31b243b784d3072e0f5c714d341016d11465e0869b0f1a08d433c83590c7618fc5228a4d2b4611446b24bc18d362d5611a928e88a311442cc48d18c7a0d6414982c90d3608d435b928f05b6)))) (q (q (ReplayFast.packedGroup 6 0x1d3a1a0c359022a1adc1cd87b7068236c22adc359022a2a3c54882c90ab63e4445b84231e461e4434e869b1499156e08a83590ab636c41ac8115145236a46b8808911261d1c1198a8f152218ec6d682c90f261a6c8ec8b6517722ca46ce84431b412ca6164879306b204545478d7104662a4404488930d362d948ec8a291b521d1cb8c876f15b62fa40aa81ab065a53b46bd4a299ae219e41ac863b022a36b40448d2f0dc24d046d28d9d1b425aec5f4455b85921e441ac8115151e2a4416482330fae36a46f1879286830eec5f44115822a156c1a08b6b14522ca46b987d71ad52ca66918da7116e1adc16a82c90f221e4cb8c876f2822055458cc32d07ad28a61a08115116e156c1cd8b6b059218ec31f87910f261d1c119869b0b5e568c56d8a2926352b6e36386b709e256140584a2985921e4433c8a291ae635844ab8d6494530b243c985af0f2208cc33c86b700d20b546f19739170a2c649d08ada916f0b24b85462b8c7a1904112820685a32f0478f411586b218ac45b8b2907f6156c31588b7022a0b445144a398c5e1e4a168c2c90ede0b4464786c90d7e0b241ac863b0c820f1462f8a391f4a2d44b698dd494730b241ac876f0c7619046a88a3916a25b4c5f8832d26ae2e0a6a8c2c906b235c43c98b5117e205642d2813117052fc636486bf06b22d4415e91e505921dbc31d86412da60cb482182cf2a0a0544b738d2097072fc47ab4a29859206dca7548b78cf235c2294d6ff1a1d0b46b638a6a83df2d446b841158c7a0d6432086c90d7e18ac08a82bd040e01dc0d98363059253a478f4115822a14a40f788b706c606dc17383410ab60e6c164863b1e3e348c3bc82d11a2d22de16494eb0cf20b240d985af0f2914a631e8d1c83df18ec68b83030682156c5b5862b022a2e0c1eb82b705ce0e6c164877d1aa207bc0db83631e3e348c168d6ff0dba28a461941ef86060b241b1860704aa1b2435b8f731f4a3d6460d81ef05165654a1084b70a6a13e47ce80e10a5222dc1684d518e4e0b243c894db036653aa5c1c11502ba0c0c1a0855b0d921dbc1cc83d0822b0c0c36486bf0c56410c16483590c7a19046a891cf17060af41038077022a0d8c7814b839aae3c1c15b8b829aaf010c320863f012603bc01a4d51860618ec3208d5700ee079c6a84d57860618ac1a0855b06b21afc364863d1aa2497c15d82c907a206cc1c396d09aa30c0c1a0855b05925d1c9fe8d4d870e0f42694d5b517492ca635f86c905762d447e24a6f84764c0a523c5a5026118ae5b5863b0d7e1adc320862b148e5b4c3a5948f16523e3a523cb6b0c5629bc1ac82c90ede0cb4523842107fe3df25f8c33d1dc9291e5228a4705923dcca4794eb02a25b9cb9b4a6f9a5218ec6b682c90c8207a45bb8d568c5718ac5b583590ab60b241e28d5706c60ffc7ca4a2982fa05dc9f5462b86b20b241fc8f9508423df21a0c55b06b202241a083c70c5628a41fc948f05be3df2514c62b0ab60d041e382c906b228a45378b510f2129be1ac86bf0d922bba514c0891b2118ae1a0808905921dbc31d86410f224c8c3c9869d2da60cb40aa95872ab50d060448b6b059218ec32081e91ade3cfc5378bf11bd228a41a086bf0d6e53ac3a7951f036d0d06044863b059219040f48f3f0d6e0d043da94eb0f2618acb7d4a29811218ec6a6863d1aa20b2432081e91e7e28a41a0867b11263e92514c08905ae35c416487471f3a289c51496e70d361e4c2d78a4d1b7e352a6f4c63b01120b2432081e914de2ddc6d14dd5ae92479415e4dbf8c363c7a6d1c63b1a2d36464498d7185921e425f8cd6d03ae34a2537cd6f14d629bc16480891ae24c8c3c887930d3a378c03e8d8702b253ac78f874717e135c631d82c91b1634b431e8d911b2a19ec1678fa511263dca6b7c363191d35760c58e7c96a318f43208229040d156e2ad82c91f220d8c1ac82c916a2323a61fc62b0f252d463b78f910c7a0ca4195925f16a1156e2ad8c3e9a6734cc1e083a71ba934ce62283a917e530fe61f808929622f641d88bb6987f30fc6cb83b3188930fe1dd83b517b12f167718ef90cca3bba5c1ceff1dba0cf4781455b86b218f4164876f0652497c5b586bf0d9218ec320855b00de01b40288a4703ca0af416a94f48ab70b243b7832b16d61b242ad839717061ea41d18d332d8235748b587d51ba52e0e3b786c916d6156c1cb83590c7a0b24194925f0d7e2f146ae8dd501125c14577455b9706156c5e2d62d011259f22adc76f06b21b245e2855b1ab92f16164876f2d8e0cac07792c101260d6431e832924be1afc36482bd2e0a02246914bc1aa0e3c5a5c1c2c90ede0caca6e83bb07722f145db916b2e052d469ab8b5096ef0d8c0eb8f3e96d718f432083590526082c5b583ff1ebd2dae31e81f31a392d46774833d1eb52ca631d863d1ade35c433d8d6c95e718647e5432580f201ec1b842c9864a041419282c9246d25264a48fd08fb71f6c79649499fc219947b447db9e2e199479c464f890612247e5463382a65ba22bec63d0c82533a192c6330afa0c9416483590d7e18ec35b863d0c821d243a5931f04625c6410387db0f6a12ec327815b0c524c6cb9d9235187e199432580a116a606ac4d347db85921e3c31e83590c820b2435b83250d7e1d2c11882070c665c643a4931f0afa18ec0ad95872b0a) (q (ReplayFast.packedGroup 6 0x3c24149808724f63cac09e87f3100e02f220cc6410c76498c7a483310462018c7b1800b1072203c08086bf0d921dbc7d4832f061e4f6c12a9265011a3c240738181021604d47769581121a0b02201c0e716510cc6005883900c63d8c061880f00a207d47a4927b1e5604f4198804101164b040718b651f520c3c0c6810a8663018c7b1800b1072030c0fa81f924f63cac09e8e570d8e1adc74484f106620954044841914ce17bc7e643319e92083c11882db28060b8c1498fbd1aa2235c1f1811483eb0144118800b1cae18ec320804529e607949318321060609547448fa9032e4aaca9981351e12553477640c39f9218ec32080e101aa036c7c08ead1d122d9493191e51f523d2412a93da80c707e47e482272396018c07080d51f020aac756406380c615f41a98eed026a0d3c7de88cd00764bc440e8d6d03e9018e11391cb052618ec3208063103a20241988f8105563ab4b4880c31d1213e427d92631f8e3d24b5f821b1f9d0cc62be834f1f7a18ec10b8f49253e0c842018fa880172064005806397e215f2005c10100763d8c026806300163bb409a833111fa1fbc4f98fc901b62f4c74449f380163bb407289f3103212642468a471f952f4e3b7863b0c82038406a80df1f023ab4795823124c62d940ab926a93e7002c776881901ca1dbc3b3863d13e63f2c6fd8437148f4fc47e349f380163bb440c815b124215e431185b091fb18f431f847503f20d443c68fcf08fa36347e3435188ea1dbc3b3863d1f9611ec6fd89f283f323f47e441e1819e5a42097c231055a0dc4a0183f7265255ca005c063029a0d447de800b1f0204bc74481f91d5a0ab45e9412f86a23ef4097800b1f02291c23a80750462053403180531ec60134420810100761dbc31d864124c63d2493581bd041e479c0fb96e71f9e19947e3848f091a3f2c7e4814103c21fba0fcc3511f7a002c7c08a4708ea05340318f63009a00ec06781310b523f2c0a081f8948f08c4b87400b80c605341a88fbd0d921afc1618a47057a04ac0148d6b1ec60844026803b00163cac09e8d590fdd002e0a680630d921afc1618a47057a04ac014800a9ad70384064850f1f91291e52380d901a635ac7444a479ec608441a88fbd029a018c026803b1ab21fbc09e81411e563f2c52381b89ab311d45e08fcf046a5c3a097c14d00c63d8c149812f1f020a647568bd3825600a406348fd890a543c3c68fca8b3b1afc3e24351825e07d62078f80825f05340318f63009a23f401d812f1f9207840fa8fcb028212140fcc3310fdd07d67e480e90f1a3f1c7e7950f0cca08543988686825f0534118897f263e1e3cac3858b025d078606f81b31e55018e7b18bd306a23ef4199884103ea018c09e81411e563f2c2ce955f1f8e00a40f0878d1f9d07860f086651d5a51fc0fd41f586a23ef41998841007618ec32083311ab23f3c5e089ff03ea06f47a4804529e608b40f28321269a3ea40fc8ead01a6033c6b941f980a618f431f954d1e120dd465986651f8e14542c9847283eb52540fc81f51d5a199414980cb0a2a3f1a6acc3511f7a0534199804d108208d4aa58f49037a52540fa8ead05260a5c0638f810032022cac28e8908ea35643f74d739d12498c7c043318c7619041078211042a3d247c08fcf2e32498c4bf83311d112f4e199881917a535c693d8f2a9adb08c431e8641040e2fc61a9833317a7550c77649ff809a08543f748cd809a012c7b183531dd90cc60808fa9066208c404f86b70f6e1074795815706ce53cc94d8f4905c6097418789ff28210cc67e48231119a3ea43b7841d1e56055c1b8926b0662563c5e9878d1f8e3f2c30a85a10af215fc0988eec97a708b45bb8fcf12fe3f24ac78bf096ef193c23e80a11f8d21be76783330c563d8c3b7863d06c221bc5c181f31e920cb41868bd2967f2ddc59f8d6d036535be3e881149adb0d846b0c1590f292cfe1198b3f00f201c40358a4c967f0d8435f86c70c7618f46b692a71ac21d1c02880572a4e3f247568517167e3f1a6b6c361264135aea9d8eac9ac318ec35b863d254e1e4ca088f190f69356606d80cf1f923ab4028888890df21bc21186111e5535460268f492a2e06f49884bf188f23f1a437c86f08463caa5e0c4750c9e11f42c6c58d1f8d21be1b08b8310de2dde19e8b7697071dbcb8c832b283921be767813f04263d240de830d03ea20fc437836496ef54747764b6b84f20b7a5b2c08b01612bce784958b15e52ca609e810a94535c64b828fa904aa064405349f3886e3f1a45bc213067a07d21acc41f1e550d061f18d588593034406e8ea483df5c1c3c8411586b207bc08a83d90d7e1b245148c7705822ca445b834105921dbc51c89f3191e0e641b1954d1dce0d0c7ac4b298d7e1b24548c05100aa0b02514c34107c2045245bc341022a0f8463b811507b20d6435f86c90c7a28a492f82bb116e5c12514c11507b20d6435f86c9145222dc0f782ba916f0b5445b4a2986b207bc164876f065a0ca4514811507b21afc36482bb058201446ab855a94530d0408a8a2914730f6c65c4a29811204541ec863b0c8259640f48c8f06820b246d18b7718bd249e3c8879302aa5b9a2adc92707a50d061ac8ca2822b0b241a0855b29d6045451494fc822b0d6408a8db106b2045416483410ab653ac35f86b70faa1f5c6d78da91472) (ReplayFast.packedGroup 6 0xcfa33fc4bb0d6e1b1c2768fcd0c5b1ed415844bb83f212ec3108f2a8b473c24ac580091d9e4e4ca1c8f988b1b0024a968ece897707e430e93931f320024767841d0a4e3ea2237c76d00a6015c2ca441f80a24e121b2c0091d9e06540c98fa91d125a3cabb8f81083e3e62185c4e10be107e60048ecf0d6e54ac79581f906161eda0fcc5ed03f209c47e640ed81da4b02198c5370c010aae35b85270f6d07e60fc8fcd0bda1adc1b284bb1e561edc04482ab00123b3c191833086cb07e47e6836508de3cac25dc0092a563b3a237c089034e11bc7448bb9091f138405b446f80123b3c0bc8af286cb0024767846f1d1254ac795819106c911be04480091d9e11bc795926500525212237cb2d00123b3ca6e8f0902f60d967d480091d9e0c2e293833083f307e4185845486b3176c2ee8dee861707e442b42b98d6e1ed2155cbaf0c7630843208bcd03d2075c7a441f98d6e16f43da412b80a2355a061cfc7001718f431f96d48013002c7cc812b1f020d640db80c300121b1c35b86210c4e3f3427682b88257030c004812b1d12062c0cc81f91e5504ae0058f990c7a19041858b3f1ec60894103812b122e0aac0a5849f1f910c2e06180091e56375c0c6968f1f5104ae095800b1f3204045c18f49061a030c09f803b0c7a190402a8225040e0ccc48b830b25e221c41b2430b808211d47cf807c82570134024880e8187002c7cc8101043a08647c08b831e91002625d8fc900163e6409f80091dda03942378e890616042c408812b107603840618f811ec6245c315430b80163e6431d864106060c341858f491f5209fc0f4446f80123bb407284bb1f92002c7cc813f0202036c095810b061a18b47a4412b81ca012c7e4800b1f3204fc01d863d0c7e2034408881725e211d4a8784791f8e11bc2bc812506660cf45a88f62801312ec7e4800b1f3204fc080803b00a61634247887110220aac0048ead00921fbc41c812b1e920c34a02810b1e12038c00881d9082a3a2412d8f8110de0d9220ac6410c7e0104b65412b89763f24155803b0b1a002c7cc813f00123ab402487ef1cae123c408805302021afc364863b0d6e190431f804517063e0409583030216038c00680e7006a3c240468e89014e0954b6991c31f9e1d347b182bd0e6a0a645e1412b801604045c18f8100923e6409f803b0c76190494f8c1b03d23d8c7e782550cfd002625d8fc90556123c408858d00a6002c7cc813f007618ec320812b1f0200247a480452a9a3c24073810b06060c2c94f8c1b03d23ea47b18fcf04aa09fc4ff8e891cae168a004c48f102204ac7c084bb1f920aac2c6805300163e6409f803b061a50140858f0900120044aa687ef008220e4744825b03b104ae029800b1f3204fc0808b831e920c34a02810b1e12038caa680712652105409542ab80163e6407080d501b6037c7c08ead1d123cac59f808b1ec60aac063448f89763f2441d848f01c203540618f81101f3ab47b1864f844a0aac8e5448f89763f242c6800b1f3204fc01d92f1009e3f1c327848f09221e52327c03b09763f242c6800b1f3204fc97880491d5a013c7e3863d0c7e1454236458d88ea121423c858d1f9518b65c184211f0112ee31684bb1e5518b60058f990c5a2cfc7b1862b122e052c24f462d9f02002c2108f988b47020c06c80a68977002c198c4231f3107d631d863d041a088410e8fcf1f021d1c24d869e817f07cc4b0406385160f32005c00b1f02018c2d140938dbe52aa031c0630c4e4982005c00b1ae202fc031818b031e3a245568fcc8017018c4bf8fcf017e002c40781010ede18ec32080931d12010404692632d1e3d247d4832f061e07d4795813d0216038c07292c100a63bb20fac6b72d1e2ab43dd897f0462055c1b88bd512ce5bb2049cd710976002c72b80931d5a0204053825500c608c4b828f4905b60a4c4bf8fcf04360cc4466880f007604f408580e51dda2f043f988072d21024e25d833100c625fc7e780bf0016203c02881f501263d2410d927b1e5604f4955810b04aa038c07292c11dda01c446c8bc10256530c14983331aa23d8a25dc063017e033c25d43318662035c6b8433180c602fc0058e570662029c04084bb9c2a3ab220cc2ad26510cc618194f31e92018c4bf8fcf0436233401d825503ae15ec39383310266056c327940a86630c0ca798f4900c608c412a897f0af61c9c0eb8fcf0436233401d863b0f1e2c9c795813d281626545bb40bf80c6002c72b8f0908323a240bf80bf1f0225fc1988fce817f036405f953286630cc479586790976018a198cf0908323a240bf80e700c6002c4078e57027a4a2c418810b04aa02fc7d483031f0208c44bf833088333c243168418919b0134466857d1ec518b6031800b101e4984317862d1f9630c47e6483181ce002c407818102160c0c18794f31e9110660318f0901ce002c4078f2b1bae04f4085830329e63d241878fa90b463e04118897f04f20cc616d8f6f27aa0f32031c0631f0249ec2d142b983060664784942b1d1107e615c8fcc817f18ec320825504b6506c7a440639ae20cc475684191d120204005883900c63d8c061804d03f23f2472b803b027a28a40c58f4901f6083c3f98831100e02fc28d81b088330cc47568231001620e40318f63018601340fc803b0c7619049318f49041e106413c968f05b6))) (q (ReplayFast.packedGroup 6 0x3bec00886c90ede3cc406a80e11d3a3c6c32791e516ca3c5c0448f23072e299c793835f06860dd46cc412f85923c543278f17037a017c3b783030652044c95188372902291c199812f1e4d101631d8d1481470104320863f083d004620280d9088a11cc24f848d001600447c28ee501b23e242bf82c91e3654ac06c80cf1d4a002421e8ec50b3230240bf80a31e0255ac27c92da8023127c239848d0016111420280cf0592002421e863b0c7a202c2cd8011066618ac9308edf1d3a3ccc79c8f170fb63cb41a1857f1e4e38dc156923526523b4c4f18c188023166c2228405019e0b24008864f24c23a72008c59b093e202c239848d00161114164805d00c2017c004860924c23ccc78b87db1e5a10a42bf84612ad2227c008955c8c13166c22282c924c23b7a2cdc49f101611cc3ca448d8eda12342ca449f88e6111420280d9019e036c16480090ede3cc47798eb11f0e3f743278f6924c23e7448b833d0372054476a8b83065a159c7a7830d1aed11ce239840501b60b2479884451f4d11ce2228fa70932101406c80cf0592002421e863b0c7a3a7478d805113e6202c32787db0f224c2c022876516b1111620284450c46036c16486251e6111163b6863d0c7e11142ca85f3266a11b2222c40505921114239859b0c12127c3138ede8c13189c799459b801210f436386b70c3e13d224fc60701b2033c164805d00c2002431d863d0c4e3a7478d8f2d1016193c214857f0fb611846f38e37112e110c465859a88e7111420280db0592002421e86c70d6e13c47988ef31fa23f742bf86211fba00247ef84c30ac2376a222c405019e036c31e863f001611cc28a8eb0880b10147468445059239ec004843d0d8e1adc07486210c4e3a4427a8e931d1e12f42b08cbc891b12346fd4445880a3a3431e863f093e002c2228472893f101474680e9059239ec31e863f25ce11b46fd84458a2a3a3c06a8e72880b101400484291cee0b2473d805d087a127c73986091d1e0384740864f1cfe25fc33f86070c42189474986491d2212f42bf844492ff39d473b8009087a1dbc0ab815917063a0c48b86491cfa0cb418695288cff0b240dc8e7a8c130b2473d8627036d127e1648e7b01aa034c7478e810c4e06ec40581571ac1101673b82c91cf610142bf8e910c4a0b24a958e7a880b002421484051d1e0b2473d815100ba002424f8e930c123e0c748449f82a25582202c2c91cf6054424f42c980c2002406b80d105921014a1f8e731016193c74b8e7f13e63a3421486650cfe39dc70a8e7901d625fc4ff846128de46224ffc9f31d1a15e42bf8e910c4612649be497f880a035c33f8e7700c250fc0688e730592193c73f880b1d2e27cc746866512fe002421480510ede18f473a89ff0afe3a4424c930b17063a0c19689171cfa0c3419e8d7893ff5544490467f81ae1014164943f10163a5c0688e730c9e39fc4f98e8d0cca25fc028954d0cfd25fe004863b0c7a01144ff8b588cff101406b82c901a239cc3278e7f287e202c74b89f31d1a1994364876f0c7a39e44bf8e85072e32cc1ba867e93ff191c73e497f880a035c16480d11ce6193c73f943f10163a5c4f98e8d0cca002431d863d2e3239f43238d108cff3a1c156935c880b0b2406f89ff0cfe2d940458faf12fe10147df4a67811625fa523c05f068652024ffc9ff059228a6405878e93ff03445ed85091d5e0024164880b1d72190431d92631d3e191c020863d09324d0c74c89ff1d4219945ad930b122e3a9c19e8daa93ff0154315930b122d1426284898293e7142c4c1464b801210f432586652e75260e31e863f0ca925fe15680c69017126c24b445d88521172090d5eb02410b2606e82c91016037c5ed8f8690e3035ca3993d910e1258676b818b1d2123f6747818b1da9233642e97191aba3b02438c1792b51200e40183531cc121be073953c9077303cb528c3890633c3c0bb8ed8905b3f8c0c78ed6901f203c0be817b1f6d205e04591e505aa031a076c05301d9203e78781951e09203631d863d0d3e1c9c521480b81ba035c7404803809e01347b2467f81be55222d1c76f0c7a19041028207056e0d6a085cf271e2a193c78b81bd01c6022c75f876d0d921dbc76f80ff06be0d0cb4794811e460cbc1c8880d106e0c3c9ed810b075635d22c6c63b0c82079411687908afb1cc448444bb9d8e259a24bc63b0c7a1d1c953435386a615f21a8c7af1e4507e63e58e0883eb01ac0da41b180a603d420a40c39d7e3cd40cc8e7a80cb01ac0d94009801247640048105092e1e3a004c0091d9e168c0fa8ead018612ec7e681f90c0e189431180e91e563f247e3817d01a211e403284fb1016200c45c882d0a6206c439881431f9e1e347cc41f5818612ec7e681f90c0e002476780511aae3c240fa858d1dda1894795813706a23a2453380ac86a307d435b84bb0d8e13b4aca41f58186188c0fc40c39f960024767952d1dda19fc06181f501c60d4440740c38af215fc061480f827607e430383658246208446a85a083eb12ec0048ecf2a5a19fc1a88eed1f963f340fc8607290a045c79580791bf6002c7e3857f03ea3c24075817d182e2a1c2e385c917ee4d0460e41f59f9612ec0048ecf2a5a3bb433f811700f237ec0058fc70afe054c7cc81f5290a3cac1a8813b00963f340fc860702560d94756898301a2) (q (ReplayFast.packedGroup 6 0x537c9c0827112ba117c5098a0114061dec3c283e305da0e02138c0fb014609c453e8b3113162a7492a9651119109c607d80a30b6a09c44ca8aa507c648122dac6e724aa5a2c47380a5247e25a4764896e8a131bac3da85bd1d56585407d80a314ee2c945078b1f163a1e141f186df0aa248f44c28ae1014a281433c968a860f1bac755961501f6153c1838a7d14262cc431a877b131657749298a9d25762962183c0a30f061bac3da85bd1d5658543e780fb094a240446e88a7060e25a45008a85092f1b9c97c430781f62404470930911b6218446e88a7094a1bac3db839b1d56028c01b83e325ee1aac3509301060e117c4a784878ef6121a183c6eb0f6e0e6c3da85bd2c2a03ec24b92bb060e29749f28994860f03ec051879d0ef64be4183449792de4be455243ef8eea1d4a07dc0a301f619fc582862b16163aac50686e10c6a0fbc53a80a30f3a1bac3da87b707361f4457f93410b6a2adc4be8afb014a1e5424b85088f2b01c4020804500e60c0c0eb836306e240f21f7c0a307de1f3c58543ef81460fbc380c7d115fd0fbe33f8b051bee29547558a0d03ae1c0458786eb0f6e1ed4020804526822adc4be80a50c4240941e6841107de3bc2380c7cb014519fe05180472c2a0ddc58787c7161519263e88b488c571f3c0514609808e2d8c1bb8b7888bf0114023845f06ee197c37a8a1e8b6b028c380870716162c1c30e85a38d1e1e3a284ca55153214247ae445f88be28622cdc2e9088d142652a83c71531127e55481bd143d0c1e038807300ea26544c5842f0c6a110c2a889010b8e5a6c46d88bd1b1e0c1c2ba449784761aca239c04b25d9118631a8d9e88bf3aac5af4455a18240d40bf9134888b1b8c97e40a3888a028a223d4d90b6911164e489d30e461f141f983f512b2172c222939b11c24c244df89bb07425752222c163137d107e86195ff226d0c268d095d7218502ee18d87b681472c5418480a32bf6107c513975301762df41e48b3d08532abc4d3961516d2010c00d8019008e058c0b990a508862b5c3ec934116a5107e58a95fb134e58545b48a6b00e2010c02281d724a62b5c9a08b53037606ac8584405877a058ca7d4309962a0104023807301465854b1c8b69144e269c1848b7d05c61f641678b5326822b5c1bac443014a413a184d639144e37dc54793810dd62abc3da85bd06122cf2051cb1517021ddc3ea80a316fa2da4ba980690dba0ee43768ad70bbe110c3d88937151a229c9cc82592886269a1a8c3c71eb90c262a88ec910fa1fa42da8163134d0b467fe90b902f24282165d1350ace4262164caa52c2a2aaa138ca852c2a2a2a0fbc2ef2d8d06f61e480ba825f1ddc3728a6e8147011cb0a8377014504ae31a92d510923f5a094c51d2425042e221922e81f71f2c58740ef82da4f5205dc2410df254da051d6f31701017e02a80510d9e1b0c160405d81f613ec45940158c8e0054223401184da4d2a005c00b00220b240db8ede80230b240058edf0022002421e86c70d6e189c77980d51d32565431084ec8017002c02f862700b9021e42b827108a9017e008805f001210f436386b709da02dcaca808905623f7c06a8eb480bf002c310805d836e002a02cd5311d4a03547c3400b80220b243b686c90ede18ec320800b00ba016479880d501c23a7478d808b0c9e028c8f2926316ca03fc12a8397025e53e4791891706120b446ba83af178d0166164805d1df603ac00587a900221db43b78059004600a407f9265010e3c6c07780bb09362d5416582c90022002c02e8efb01d601643b6876f01fe00a493287a9010e3c6c0698e9d01de3c5401180bb02163c5c0de89f31e5a095402f8f1f05a222dca408847106e207c951800506064fec79940bb8592002421e87650175042e24d8229251e168a077c0292a4a3cd413f835081770b2400880292a4a3cd431d80bb0bc6174470b40bb9e6a1ea431d883a810f00a4a928f351df6002421e863b0c82498c40580b10eca3c8c0c4883a80b30b2477d80110c7619040518e9d01a6021c78d926310163c5405d850900b102ee320863b24c6002421e880b0eca3bec315974f27aa32c45ce816319f9016600482c91e5a10a479c805900be00fc78b87db037a005c3ef88a11082117c05d81f680bb00441648009087a18ec31e864100ba3cc407784150146015402b8e9d01a63c6c931880b0eca1f6c5ad40ef8592017479880110c76190407781291d3a034c78d9263021504a6164805d1c2a3cc2085c009155a3cd475f856b087a18ecb47880b1e461d940cd8c0e80bb0044164805d00be18ec320810a80170044164805d00be18ec320812900163cc4085c0d501c23a7478d80a30256498c20c810a8017004409484d301120b24004843d0ede18ec5568f3506ea03bc75f856b00163894609819b1e4609fc3b2878d065a53b46c04375859218f420a80a300de015402b8b731d3a1f6c06984971e3504a600882c9001210f431d86b70c820dd409480a31d3a034c78d926310161d942028089016e13843da412986ea0b2477d8011001210f43b6876f005203fc932952501123cd4094800b0932107c3b2849703bb1e34a75400b80123ccc24685610016384c2bf8f2c82530b2401495251e6a4994044800904fe0774791812903123ccc2b08c12883f18ec61c8e450b8a188c72943758592) (ReplayFast.packedGroup 6 0x2c2c2fb834715be1514583846d0d3e147433d86c12436116c57b4129860a4d0401b80a300e604a45228ad716fa269c1488a2705ba0b1c1644291806e04a459e8b7d2c724f14afd842882530c149a09615014601cc03a85f7068e1a7c3c78597052204a4518927514690a46559927515c904a6039961500ea0d1c34f93410bee151418280470e220a4455f8b371666110c09443478bee028c00d801d003e01d438d930d0bea15642359271267e0d5433b42918aa20c149a0961500e601d434f878f0d82165c93a8acd15760a445644305ac2a2772129c77b04a50b26020804706e90a563cf86b284e31bac38a874a84af17dc2fa846a84a7171c6a440378a061f44051825704a609c401b8a37268228c2138c2570a0658543de8b4126822b1a129c2570a061c049a08ab6806f00dc3be850304ae0f9412993c50fa201c4021801b003209c44c781bb153e04243fd8b2b02e6108c0b1909884e300dc281825707ca094c37c87b707361ed42de93c526821f7c4ba8a950aa2058c2cd4257806e140cb0a87cf0146010c023807304ae28fc5af899f05c209c43be8a1f16164f1422181091552436421087fa84af1f4412b8aff006e1ef4281961516821df403881bb0fa2263c0518a370086011c22192530212285485e93c508461fec54f42578a0600dcb0a80a300e201cc03a825707ca3d1451d81f114664f1492989f884af140c37587b50b7a4a341cd80372c2a028c038807300ea095c51d81f1146628d43be9253021227e4b5793c51176570451742578a061bac3da80372c2a010c020801b0032011c12b898b16622bec084877d0886494c8008a13278a05cc54e90a50ff605e41b08c3f2179095e38785030dd61ed42de8037060658543ce84a504ae2c144be86350dbe1e5450693c507d62a6212bc4a50e1e140c375928d073612dc01b879d0146010c00e804700e61dfc12b93c511b2531410282c902120d1c221830521a20a5486c43478146236401b83030a06585450c82c50cfd0c1625286350dbe5abc460883285931c3c01b85032c2a1e744ae899504720b14095c6e10255095e2a880370efe12943878503251a0e6c37587b5060658543d1879d0036006403a83cd02e609ac12b8995133225bc31a86df0f0208f4174890684af007403980a3040a15443bf84a50e1e1f2c3ce80430082011402381092ba20b2465986350dbe110cb578781214a400486490d1117e22ec461817911d620d43f58295060a109a01bc5030f7a095c01b842f068e094cb1c8a510d565bba217c5030f9e287cb1c8a62868f00dc12b850301461bac1a389f9298a1c3c50d8a0d14261e0497b43478a064a341cd8037068e1b7c31a879d014658e49e28a2b12ca292c387823d0d6629621a3c5032c2a2974b1c8a18806f095c28196150f7a028c020825511b2094c13880371476265452e82c5068d094e28187cf04a62b349a0864884a7028c46c85030fa2010402386eb0f6a53142de825315822d149d4878115fe2cac1838ae684a716f428193410fbe59cc55b8ac90aa25bdc55940378a06028c038807300ea09c4946839b006e094c16281f1127e28ca129c0a304aa23640208045008e46dc338903a806f09c412b803704a5095e28180a307ca3d141a88a2a806f028c3e78037058a095c4a88a33090e28d2138c0a304aa236428187cf133e09c458542538146095446c85030f7a01c4020807300ea094c0f88a2b068f02949c08df707f24132129c503251a0e6c05182550dd65314038807300ea094c2178999270237dc3c0896f068e25a2129c2390e1e140c37586e10c6a028c12a88d90f461e740208019003a011cae180a51092413c8268e8125aa12e432384a120a2415439d86d1070a094a281c7cf0f96028c020804514822de438783e500d2182437686ef15a2288446c82c51342570c052884920762d340eb85030d991f7e2f38abe8f2b129405286e7047218d4919883314aa22a4b1146ab8bce21da350c4432dad0fae0b183ea8cff010c0208a5d132a2c145638109014a3fe2338c443014a25f2337c4c123e1140e0f68a650f3237dc5b881f3151509ae389868f1ec21e6433894c104d61e3c33786290a061344b5e462b85c20a2a2dac7130ce1142637686ef1411127e173846088bf17243bb86e325522402077c4430bbe03ba1c0c6ed00d10c1e2a8923c81771bac34780bb0f2103ee379865e81df4de46a7922e8147028c3e589ef01461f3c3e880fb0f7a01c40218041008a011cb0a80ef26821bdc5958b4916821ed43db85511d564ea43bd85bd07365bc457381bb131e1c34253929d11b61fa44308e35153e4aec52d81d7021242c40dec423063103beb0a80a30f9e03ec021801b0032011c0778b5f159a110c1838a1f093e06f4b1c899f14c6042459b817302c64292183c0fb01461f3c0778acd00e60954171899f04e358545af84430082011c92983b7014a24fc5319059209e0f1c20782571552573c59b40efac2a028c3e880fb1d561bac3da87b70b7a0e6c1388ac71582282431a877b157e15440778a710f0a0f8c91e8ab3140a19e47758a5127020e0454a40ef8036006407742718dd61edc755801b003209c4077cdf701de0f32138c6eb0f6a028c3e787d10f960c1c28482710bd50e0611d8e3284e31bac3db839b1d56585407d80a300e2169436087930cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4447688e711e248fc429837f04ca05fc60a4013874a08ec71381d70dc219e400996dd1aca01d4431884f04c2509c1618e2d0dd659da03ac2e91c4e1df4039c31306c21e42009c3a504760ba471381d70efa1b8458b8e2f00ea4de40399729062e028c110813f06fe21ec546884f245e5ae413284830332004a039c6e1162e01d49bc85bd0cf20e9411d81d710c62a34427922f04c2099421e82c30e66027c2618e2d1bca01cc3a889032cda14f4361955481471b847178b1700ea4de41d2823b05d2075c3be8b132e520c5c110813f01ce060c0868811014621ec546884f245e5ae408740a38816505203ac3a504760ba40eb877d0dc224dc49a892f151a213c430923f245e0984b5c82652e520c5c1bf8483043a05fc09f886e80e70e9411d81d70dc2218c4308a8d109e24d4917826104ca4de416184c324523792038c24d018a0272034c5770eae15ba023c1c503cd011600c807d261608cc3c8404380322224b4a40418dd21a5432d4037a6de21fc402401f8032014c539401d8eee1724954949680371bb4389853d0d221d2200cc0a30032007c01b8350803300dc0348df7003e1f5400d80a300320fdc00e8a1f0f8a0e0400d401d8036006400f806901460ee416287d5003a00dc6fb8a8903720b745b6403780d237dc051801907ee235c00d401d803e1f5400d801900d2028c5548df703ed006e01b80a3148a007451382c50035007600f801d0dc600dc0518a4500322abc1ee83a3047a01a4038804700e601d49b0931b0eea269c2f2930305da37dc547401d806e028c522801f008201140238ad700360b0c16682c516fa289c284828b0d9e13c429f84fe803701a46fb801f003200dc55783a30146291400e807304062a3c0dc87d516ea1e645be401980d237dc0348043008a48ec1e28019014626cc16289ae803301a40388043008a48ec0d980a3078a236400d801912b20d1c03480a30086011491d83c511b201044d989bb07c20fac7fc904d070e10a21f5c18b02f2435c1c3909c868f05b41a3401f803e27ba1a8c7d5147d01a61a8806887031ad41f54351803e1f544f7406980d227a2182c6cf09e10a0e33c873883e30b1ca174149861a459a034c069136d04a61f8840080d3007c01b80a3008e0ddc0948b8114822d8c46b877d00d21bbc51096dd2862075c1d88aab109a0fc44309419151504a600f803702522c540a4803700e601c403a804706ee4c6c00f80ef144e1bbc0344129808e0ddc09481f1160a0ed422f8b3083e304a4051801f00d21bbc0f88a3301de27e20f8c01f00d21bbc46b83b503e2283422f8a1283e30ed43bc96dd2862075c0778a99109a0fc4430941914e904a600f80690dda235c3bc804706ee028c2848a31158e0ed4b6e943103ae2a5442683f110c25064094414987022b5a094c01f070229c2031c7990d1e235c1a787908027004ca9e401f80c6028c039801f251a0b8200fc063003e028c0208045008e01d40f8842f2dd60c14141812908d60d443db8aa90dee0e7c2a58acd20963a6c8f04129808a018c0f880a3085e5bac18282830252007c3ec8a370f6e1ad437b87c515820f6452d814906a20b9454f946d131d11ae52d87d914c510be031928c83e3018c0208045050e07c49468a1e83e3007c0318041008a0a1c3ec8a1480c707c400f807100c606ec05183cb11b20f1c00d8019145e2a7c501896f03560b140b9834683e307c46fb806283e3018c1e38129014607c416ec3f7261907c60f8806301460f1c094961500e601d434f81f787ee235a0f8c06301460f2c46c839b025207dc1388df70f220d840f88a89147e2db414fc3db2c7907c6031812901460f2c46c827103ee007c03881bb2c2a01cc03a842f053e28ec51b8a3d03e219ec0d59186853f018c09481f7003e0a7c3ec8b44853f018c1e582dd0252028c46c8271073637dc382842f003e0a7c3ec8a80885f028cb7582cd13f110a60c58177202507de051801d00e64c34ad88203069e07da1f5c0a30082011403986c50e2a18aa1bac7b50df20f320dcc23d2db5018e094801f0f46028c038801d00e601d403181b90c7a1c6c98693bb07060dc499f879324fa16c20dcc063003e01c40dd80a302524f1446c96150f4601cc03a81b9070a0fc47b783710d3e1c54a7586eb0f6a1d3c135c9330da106e600e80730146081409496150f4601d446b87c50d3e1afc3c78f6f2b060bdc1af406380c6007c3d18075079a1be43da826b03710d1e02180411e5106e64eb87d913d1018e038801f0372006405180c70736010c020801b003a0114039820500c60f640b589bf136e25644d989d7124606ac91f8d431106274c0b19123224a426414c88f680c701cc05181290082011446b87c505c21ad4362806285bb028c11e823b13f104a601b8b15006e2cf401b801f16a60104023812915ae0b7457893a90fb22df216ec79f006e007c5a9961516d2028c522961d094e237447092492612289cb1c93c514d6377455741298aa200dc00f8b532c2a2da496c84430aa216fc3bd88dd11b62a3445e9255275e15b200fc03726820c1409486eb0f6a272400f8ad705222cf2164c1f325690a4630e89010f1e237433c94a8803f04a437587b5251a4d043d180a30032007c38a85f70c3e12d43a788d901123dfa094c3052682585401b801f00e601d40948b15156e) (ReplayFast.packedGroup 6 0x1a5497784c90b9a25520d1c5d1007200f401d8b090eee068c2638959154e287446192fb1056219c53081bd0349132647584c90b9b174401c803d00761ddc2638959118620ac43381a508461f2c18c8a25105e29a2272c99d129623ac27244cd956a2b2c4a984c7008240fc50381df10dd0ee63ea86e3099a229444a8927128a17341dc83b5077626745818a53221e282a2e6c6e3099a229c49b88a325d212942e687b10eae16ca2b9c22d06e113963e589a489931f2c58944c78eee17244ac934725e501a64f089ed00d213249a08039007a131c37c86f1140e285c3488a10898f26b43db87b50b7a4d04b1c93c513a20e6c01e803b098e25b44328962898f0e6c01c803d007e068c5498a490d221dfc551890b12b21b6445f8aa7114e010434a84c704ea593a0d1c0390076058c3ac8827034513260348039007a00ec50586f92c724f143da87b714a62a5c2de839b05d225ec57c81630eb25782034c06909920edc4bd44c992ea01a42728573161200e401e82cf04be2134428889511521944264457380d24d0499b85bd0ae513262648aeb0bee25fa272d341156901a64ba8069268222ac56582cf127e139455e493fa6820edc4b944e5a68200e401e803f04be213444a88bd09ca2b1437893370b7a25644b9877f0eb2293c95d8a92915700e401e803f0dce24fc2e386912b92229445588bd10a625643bf89850736097c13282cf04762a9c1e38a60930b00e401e925116ba264c16783b704bd24fe01e893f24a22cbca858988927f00e401e839b130a262c9cc893f11e2214c12f82cf1339262e4c59337165d262e1cd803d007e00ec2de8989153649041e388bd10c2295c3bf92d3062d26161cd86e704aa00e401e837304760994424923f1d920f349d28a7a92eb01a49a0960d251a16f41cd85732c1a16f49a0803d007e25d455e8551207e2b143bd86e10ca64b44af2497d87c648f24bad28d073600f44ba8989127e40fc59749758dce00e401f8bef2b9115ce01c803d007e00ec55a897b15f21b9c9e988ab1056214c0d2842504bd01a62d2806915ea15cc584861d2c1915ce9a08ab50dce00e401e803f059e15cc5819251073625ec57c825f11be4f4a2b9c65111ce1f3c44e8b132d5a17dc56e40698b4a165c01e803f007601a43bd86e10ca623bc46085730a9e154458d4069a68225d42d28597007a00fc01d8ac5164625f4b06928d0b7a0e6c0348993117a49024becb5d12fa25fe3e78b6692fb4d0456285f7165e2bac28e88ae92eb165c9a08039007a00fc01d933724a216f4314839b00d222fc453884f04be0b0cb5082cf007200fc565899d166a25be37393d292d3188c3a846518daa1942485c5e1007200fc9e9890b12b113963bd84e4899300e401f84a30db2147426449658d2a28b2266c039007e12942e684cc92bb17244ac486585d22192328c03d007e19ec32848658aa21dfcaf28865062d209e4138551117a57923acc7590eae00e401d8163034630d441249598aa257924a8c317120a09924a7d4f70466215a4a2c7770b921544af288bf114e00e401f86e32b91249e01e803f12471dd432948af8f0e116c38484a70aa622bc27e4917928a0d64720401980324a1247bc019124d03b600c80ec824f006409348ed80325b9a050c019014123ae00c969c91b300649c4444d80321132465c019282d220600c88809113006444448c980324e1a45bc01922d122ce00c9172914300647cb489f803244f244bc019258d220e00c8fb090ef0064790486f8032378a42bc0191499211e00c8dce90830064972483b80324b2a41bc019258120ce00c9276806b006401a407d803201f2337c8330cde47dc25f91f28cdf130c3374833a0a6414425e904e902f1ba40f248018e2a583a3fdc09b09691f7e3ba924c841308249b582290f2d1a8e3cd86a28ccf1c143334347868e478a00ac21b002910163be84048b0f0bc42c347c9807a3612354c6df2bf9096635482588f2b1e7caf947298b7e4ec2388c7772d611c06b0096828d9b1e9c9aa457d8a3215f21acc5c506b11b0e1f18a388d671754b5a46ab8ef65aba348c6df2ba50c563bf83148a870e942a144b38dbe54d222ec47708b9100e0bb840280e312cc03844678aaa119a33fc15302aa1e5a338c77b288519b63d095988ccf1b6ca1146498f3619b2315c09902d9182637696848bcb1bb4ad545c38b9e56da2cdc105250d148e38185228aef1df4770431585d20c522b7c77f27c5150e3be94fa8a131b6ca5b45038f3e1ca227fc6c7236912e61ed936e890f0c9ca66427784ee134a1e1d59b07460ee462643bf87860efc5ec42678776099a235c7d1169510d64fb805100ae180420089db0f921ed44f8442f93d61f344ed4407880e170c2df8b10880f2bf42ea8b3a88031ad435d851687d740dc8d48381897e46821a8c901295a49521a6d661120614dc25587170c7e18f40048657087a145c40b93a8868f006438c925f0d1e538cb4b91c281ef053407c834d01ed07260048e87097e3efa00dc6ed0b6a1e6431e80b91ec2530400d81c9086a1d1216ed06b019603242a48543012a1c64400429b80325692133c3b507722e9a126c0e527e1088625f8266821f199c20384fc821b00ec01c8ff2818b0554a3540a385360a648ea4075a116421414b908c8027389c0eb877d0dc20ba411d83a50026)) (q (ReplayFast.packedGroup 6 0x4fe0a1813e84df09bc1404a4182fe40ca51fc6fb09e528f60cc902894771b0c64883df194528e639182bc944b0fc49ef4a0f941e42fa0a4d0b5029245da507d18d061a45b2026c04f009a0124841434ba9aa510451242bf86961dcc36482be81c3283c0704a2f945e27fa09fc13f212204e485b4a379426330a507c0dd141d038650780e101b240ca51ac009050e3a047bb8f8f04ba3cf2519c4ab0a2d0afe15f91ca9463162433b434386720d0c8e6483781fe20da517c50f0a9128b61678c568ce70b343394a2b81ba037c8fc4a0981ba2822510ca21217d1a463488a08828704f40a1469181c21a42513c54b141d28963208772944342d439a90c4943b012c50e422580aa089403e4a1f809241ca50ec04920e104fe09f813d026a440a50dca0b01a92866ac280b4942f1f142ff48e3a506238c1fb4a158e624452508d0550e624142507ca0f01ae037c8284a0fa052036c8c049ff93fe41ec067902881ab283c06a8a10942714942908cba81ab036c06a8fe8942340cc067907c941f035c06f80d11fd928363ec87d51a19050e0a181372125282e028807c9413493c9239088940f460439891869407437c39890da940308ac118832c93ff035c0688fea93f71f543e78b8493f31f643ea8b4e93e71ae436584f293df1c849db49ed859a34924eec41b2199204639387cf1c0d1ffe09e89dc8d23034c83e44038e6627444e4840310221ffc3488737238127a610b932e93c3034c06c8fe893bb050409a910693af04dc0a2909493a70b3c16689fa93a31cdc83249c98e6e43da4e2c6ed2d0d2266025803b113126fe3d285fe93771adc36384f0936f45d4109918e9367187c26f8758924b0b440c88924935f02949e949ad830206147f942d19e820b42006c2990019269e64281ab17152696211842521a5268662b81ab170d267e8138ff3201640ac8128135067a084c18692ae928b42dc21090b491b320543f6d27b0f251dae7f5906d02fe41da2e0c36726390f9e82490d302fe45021cfc56b098606645fa431d86e20fc41e640bbac72267c1f382ef05ca02ec9a0831d17522f745f0823b073e0de46a38be2863b02ec18e86eb0f6a1edc18d9500863b02ec4cf9341176630445ff8ec910fa1fa44808c2481770c744cf87a105de17045f28c2f176202ec0208ec9185a30ac43c8c0d05ca1dec9bb8551183d17065d085c10fa22e922e0cb9905de2e344cf85c126123b245c345c191ae0c7402080bb0dd6267c3d082f305ea0bbc178876f0ed623844ad8b9d170e2e7c1fb86e104763b2443d9611172617e446c8b97054a17044818b90863b1dac3b78771063a0c7cb1c92511289142611d839f1d921fb428443e785de267c1f38ba507d22e321f3c2ef133e0f9c1ec936687cf2e241f38b8c933f0bc45c7499d8efe4f424ccc1570535049e0288126932b1b1c35f85169327556428a94828923015c2488b54889315fc0728448931f05642d8498b83ae3f5c75193989313428c896818b20311a26344922c930b04240eb90ca92ff32146578c571562341a4bdd19d098640ca4bac163196925ce6948cb892db07cc48741db867a076a4b1d15b0c3644d24aec17f02f242ea395cb9b29c232ba38ec4ab0e3a145a336c0a50db608ec25295b902c6237447088a7109e4c2426595970e5619b24acc5cb0445255602a822900f9088e174855102c630d411142fd82c60e9c7bd82fc92a71ee4234d2c30bd5119623484652631252e3bd877f1b15251617996d30f2123a63f688e8927f15fc1b2425d84ba191c62c4927924e1cdc399915e924f4514398914891570eac455492388b64b12009cd831a82004c6dc490b83ae322a477c6bd0d6a2a42472d5570405230e0b18553088d23063be82e90dbe495422188e7295648fc3588378917f22fc30c861b241d22fe8cc8615232d01ee03d80770b6122ae11d86e7052922a63238483281522962d984a519490ad615a906b0da11016084840485471dfc1514865a502470c59c485186ce1e42417c2e9073a0de2413d6c500ee08b4a35832a8cf719ec9c842278406089c11487908f83029408485e1200d1d6603c854a8eaf08bc11a832c8deb390c3eb8e4e88c30ba423041e38642078a348c25b251505a604781688cb7012c002847b25bd194609d847b0afe1682299c73701c214ca1b2c13b06c9173616782c51abd15c631d877288135b64084840889cb0d449d792748243237447093090cd9003e37a865a801b0844a318807017a00340078120899b12942e785b285fb058c17e44c98d1e3d84a6095ed0f221e3c263c49902b6010a22cc16314f10bf64a3887d06f61d8c17e43b98b6a1a3c22c878f0b2e16021bec3c92cc2240c11982da85fb111c1be875d0f81088e45d885f0efe042418a94a30ae1070eae595ae837b088c0e141a38de61e9c36892bd04a20bf401a406980d2068c4e841a58b4a40fa0d1c9e10faa068c0d28b5d133a13341dd85d1098d06960d183b9037a19e40d294bf0e2a1322266c03d007e1b7449143b9877213263e5803d007e26945b383bb0ba21b743ba8653098f353c3ef43b98bee27120dec7cb094e06f41dc8b130bea2bd21dcc7770b9215449348958837b00f44a188f5259a2394436943b160506961dc8ac50dba1dd449388ef1182257455a41a383460eec27241a389ca0ee426681a30a7e) (q (ReplayFast.packedGroup 6 0xb8449280c70f4a13bc37b87910bfa1c842558fa309e2462c28b44ef80f61c9c17080c70bfa1cd42f687210956127427784af2c511cd62f68adc8897281c493844b02ee1cd2351c7770d452b7e27b947b0df628fc14587b5095a50dc56ec087029d227e3b7876d113d29ae53583d695af1e94a49953b055a2492568d7331d392b361399264945f278451749299252107c0be81931fe1267e6a19433133d278606e89e095970144a49808b106d2b26a9d8a58941306640cd90168d2328243484abd97560edc6954ab7a10213ec8e24a9d8f722a7255ac425156d105e20e841722ed18b6170827d80da0112063c0c704fa18743dc881504fa17dc311861d0c5a2a461588a91156a10748d4462d84fa187406387b9018e205413e87a50c4618742d7862d0b5a17dc55e462d8c5a29f255ec2b114c61e94564946b157a1cdc7c54ac98562298c785804511c509f62f5827c94af1f0c368427d818e1ee453a85fd0e42031c3dc82b10e4e2aec40a87a514c6565405980b714b203140478a7d04fa295a563c2ad01952a96a3e873714fb29f45524a638322298c8c94a158faa2732508c73714292746508873313a12b16399911e94070d6420f4403880646a24e4ca030e662722457cb9315222e645cb88af173d2b060598285011d04de09b8ef683df1f54a3c40c7818e2b040f787a50e4e2afc562497f8fb225fa562c1550f4a0314b85832304620dc49dc83d09583055430e852715574c8c2d841ef83de188c5554abf8f6a1adc0624aab8e4e2aea337cf8b0e663f9a0f7c0c702aa1e9455585f703de18b6a3586b70c5a3f7a0f7c7a502aa1c9c08e81170a4e51ac1938029218e1adc36486bf23b207bc06483350f6a0af4337828b0562319c62782c71f152aae06387a515552abe19187908cdf1cdc3374aab80f624940624a9d9446053e0a78aae88071cdc8c2439f9f161cdc7ef40c78b2e031c2fb86250c4618742d685af153a4cdca5388e3157a2aac1cf840317322e545c8927517392af6785804495572acc5488aab083d2ade50391810f1a2ada471c8e3155629f45cc8b950b8e2e4253ec40314fa42fa555ca91155617842e58cc0953b031c30e8625153a0e6c1588ab3083e2ad65cc8b951722117c5d14ab384f202da555cccf0a3a32f254ec0c70562187431186250bee238e55a8a9d1521031e393807b018e0b8c13d92cf1419031e2f580c6863b1c843d285131f4624ac471414f8e6e2aca063cfa70e4e2aec2fe96490e4201ec55e87b5266e053c37c94a7016e295c1cf84031556145418e948b056e2a2c06383cd00564ee41014aab816e1c9c55d84f915560b3c5c34abd9f4e1c9c55d8a2314ae2ad255dc4990a95295e54e8a56954f1c8c9ce49258e4e18f431d97091211053eaaf814f124a561c24e8908953f0b3c5534403953e2a921cfd1a9217e40cc1cf919c863b1ed437c80b70d6a1f1499b94a700f6281c4938791155e056c18e83030642100c5088a03073e47c255bc42123192ad68d4842523ed2ace39891fc955f47dc399922295574144337917b21112aa64b88908954f1f6462b43e7827e183421483e72af243f2545c3c70b822a2a54dc2df25c20f4a4d6c72707ae0f4cb13869305e218f454d473594061cd44e4441f935a107a552d15d21ea05dc8d44aa39b6e3b5254fc18f02fa42a23b5c7d917351836214876b220218348934a9d8e6e51f254dc9090eae1a7a225c927140e2a6c0bb873321ed028e03e95870d3e0094180857080eb028c03a844b23dd2426484857d0e663e1a0a1c1430e6651f254dd14521b605dc8c04a998822108c8ed4a97a1ea418c0bf915c940f46ac5034195831e06540be90a0863f0c7c9a44a95823255fc0149265150d26861e183d32bc62682284cb8f170e14245c643058d7a0c12545c3f716720bbcb2a4569a3b22a22257c4f7005a12bc2b44a65895e02720c8c19114ca416c0bc9150833b06240ce900e832305ec0ca8190947b28f45458193031e3fe2549c16f05a129ce025911c885329cc21481791ff12a465c9851d17212a3e0bb818b20392a2e829818b21b92a2635b86c709d92a1e35b86c709e9245e1338bb507622f5a225c29d238d0d661ac844b122d2a163d2949c889b03f422648378ede1db441b4a81830244da53ec183226529ee037806b0b6128de5098a370a3a3352006c33d001929de027804b220929d65cd87d31745292e13d8f7e935b24a48568179200d24960a78a4a85a3249416889ad2c424262539c429213929c680a818b213d29be1d083bb196d299e0bb817920110c3618689a693c7278c5338e7a94d70f4445092bc94cf3af473a81771cf129960c9817d202d06460c8902094c740dc0c2913694c340cc0cc91a894bb1f545d14a5b9e6a3c8c0c48efa8147028c03a4a5981d2265252bcb910a4a2e6a52ad003032643d2529c3bb076a2f2251ed185147a42d2528c1ab13b50a3e35b86c9051d293e136827d0da1293635b86c90519292e3d2959c866b0cd40594a49a1ca05dc8a74a47948e29240c6819521f52926906818f21d5291e8ca90c5033646ba522c6bb26e1288635a9644850329141408a211fe606748614a45948a06440c68195200d2916ac4818f03263ff2510c19b2afa40da140d02d2afa42e20a1c1430502458c0bb90fa8503063c0be90ae8287288489c8183235d) (ReplayFast.packedGroup 6 0x22362c281428cd727d433589e489ef183427b405d88f2017224bc5e1092d0bce9b582f2902b1e7cb0844c98dd613221a3c055068d19c61d993e4896304f44eb41e3845a078a007c699001d119e25884668a13178433840438932010a201d3412dc9043e384810e80bb036c02e414f8f3e22320a1c80902dd03ee50680fb25ba100c3c689ff029e142440a942b028627ba284c9ff01f6100c3c6897b13de053a219c7d90f9e343a07dc1b729d603ec21987a5018910ce07d881108071e8c55f440182fa05e474940fb8b0a03ec40a8a0908020234a238171131e49b4043832d08061dcca7789a68803282407d8589141a205496e87b52b2a100447141758112514207dc433141205d4511858501f606dc0b784030a1220220bac9f30f6a0ae43d18a090b0a16242008a1501fa20240ba4a1594123e9c552876a93e71ed435a8a0905721e8c2198601252223643e2838302de238a4d6c3e107ba3242219d2dd141213dc4f985690b522b7c4d683d70ee210cc1964a0f90fe4d62504c9ff140716a439389e10a9127fe2d4872725ba152a440c37502de0274440430d9f423cd476c830d1ea51cd6047873493df2e545cc85bf173527862fc8810809f013c53949dd8f4603124e8d0f322b205fc8304407880e2c045a785c91659263e3d187b50d6e1dca404c7a7271907864908819103a395c40480ab058e078219bc339066e443239ac73524c925ee4bd814e8c1b4cdc24a860d2c3125ee4e4819913a1034606880dd21150faea10953b2b2a47942559666863b0fac18e897a85a742d4073912683370b4c03e4195931e066c0ca90c302f642b20cac195031242620cdc98f03360634540498f931e42e40ca90e8931f066c8c9817722a10bce8f1820b05e60ca2494cfb702f63c3a1c0c381206d107e20f8929131e403c0cc9098931f061c0c18ff283bf077c53090be83bf29540c5818f20c5003e0ef800e915f41bc7f7817f20f120de0c18a08906746bc21291fc8e63108c8ff441793ba105a2f4c2b51f450dd61ba83d0886752cc21985e88c5b1cdc55a45e9a86e1e4227fc9e113fd00368158fe9201600348134417882e4332271ca7102f205dc7fd44c1895e1cdc21444af895e42a45479132895f12bc5478179200512be52090be889b197c95340fb836e280c53a40c781f6562c063438da5c20b7a18ec4c1097a40c2103c20712560812113cac5222103ee06380fb0c461874113831d011a15a4542431d818e50ac113c0c702de03ec2d6861d0c46031c3d2802f1b6a297c11384f70ad212bc2269510844f0c743c692e101f6031c312861d071a00bc8d882272b6217dc1408597115d0e3606387a5070e0e2c3e286bf27950c76063816f018e55bc51280fb0c4a188c2fb831d0e46187435a87b528b61f0c54881ef1de90c7607d87c50c4a031c3d2872702de0c74b8594ea863b03f41c640fb863a1264b7080c701f61c9c18e84990a921c843e2854b09c6539c3d284ff0f22197c2f4863d00f61a7a27fc4990a921c843e28f750f2208bc27f45e98a96138ca33838f2b4113fe9b1808d24ca297ca078a8481f71c9c18e97010e422aec24c898f018e05bc3e28387258617b407d40a3adc6028a18ed649063a031c3d28727093a16c4a6d80fd02de0e361c693c70ee50c7603d84ff26da17a406385fd2c921c843d28791063a056c97080a12a76145a2f4c1b7018e13fcb249363258617a496185ec8bd301ec9b68727147e0b8c50a8a0689ff13fc03d96490f86031c3d285fd0c5a17a43db8791063a1aec0ad92e101424ca428b462d8e4e2a740b792e105c114265df8a7489ff59249b180c6863b1e4427f815b0142145c20c8175121203f207dc28114e9031e063831d0c46187407d87a50ad20312112c7d513e105260a48737141d066e0cd8195030644aa07dc0c7063a1894311861d0a1203ec9a08a5c81f716bc2d693410f4a1c9c53e8aa50e623dd4112862d0e461f1415288371342291c119883301f6522a4d0c279153520de8ec84d68c1b13dc37b933709e612b42294509863a031c30e93410c4a0f9e52e841f0faa340c2e58cea863b031c18e83e709c2138c3da8a0c815f02bc41b873487cf0c7424c85b102b61c9c03d80c707ce2684a3243e78f4a29ec18e84990b62055439397010a1e4d0c44f964902b6031c255872109f2263c93c807b145e27bc3c8860d25c224aca4883d30dee1ed436884db0566522c32f81cf0a122a7c1f349ef85a21daa306c7a514f612642d88155113e1c9cb80964902b604cc4c7807b14d61dac27c8a0d07960f1c33989ef06661832535c4ab0e4213e43d28a6b0dee1b441c289ef06661dac3068fb50fb2108439591288e6b1bec13986d089df46f439891b8885310a4794431d89de1c8c3e2807b018e0c740ad80a10e6a2b5c2fe89258956377a39ac31d02b616c424a80c709ee17b437b96250bf90c76277872300f6031c3d287271342249418e8a0d0dee17f4047949124c90c7603d8727018e13bc4d089250e461f1497087350dee1e442fe831d0956377c8c584f093431e94b8582e3292217f239ac7a500f6249427792e11f4e031c2fe85ed010e52444d0840289df3e9c03d87a50e4e0b8449284ef0f1a0314225876a89df01ec39382e1124a031c3d284ef141a4b0c37b87b50bfa1364390808f159a1b42277c07b0e4e)))) (q (q (ReplayFast.packedGroup 6 0x92414a85ab04d60d546718cfb0e2a567c4ed8d07029e094c6614355852a09ac38a82490b56117c3a589db282109ae124800d1a15092614a87a5049209c414a824904d60f1c2fc800d0b2e066e0cd8ce884d7092414a87a504d609c646b8383252109ae006843b04920a5400685970bf2503413587d71c1e364c1518c4084d71f5c7254249852a16ac226824904d61c54b0689cb029e17aa135c249001a33a2124c295089a17e43d285ab0b52119c38a82712b3e4a4433c82e506aa09ac12489d519fa053c33a8cc084d71c54375874f2c1a235c1ec87a5073612b4470930906f208dc13544ad8aa2587496c89c7029e32ea1aac7152b3e165c4e0814f06aa32b2233c2950f4a17e4006929105ca32d4680839b0aa216fc23387230f8a0f6422381631741119e23383dd18e5119e66c8c732c3a21fcb3f444d852a16ac225871508be1f5c226445f8b0a1c5446b87a50b561af437783cf29424a441fb831b208623b43c8444d8e9627c4476444b801a1f5c68f443b8fae38aa169c3df07ca3192159c7d119c50a5611482b304520a543e882f4852b0b4c1cd82b30dea165c2a8843b1cbe1ddc2e4844b1c16240c14a444b8b921ddc2a8929d0e22236c36e88bd1caa15b421e837688771f5c69143e78f96386a124c6eb13aa09246694355994a49d465842f58f963432169ce230fae38bc159d60d0bd6240c30042af8f0a25f2152c4d10e9d0a566fc86e30f6224d445e856d087a110c1bb8e5484fb0db403e42498e2e23b43a5422ba7ae20a443c8861084615ba114c229001a1f446854229801a3482113c6391cb5088e22f8cbb198a077e36e871083372e846458cd9054634020a7c8ed245105262f192730fbe3162077cbb717b2300c0778c3a824f1b7462c40fb8dba345a051ccc90a363362006c0fb01461adc00685a90b56049c9678009087a09f456d41278e4e028c31d800d0c7a16a49538fa701f6002421e9719024e2acc2f88a231fce3f7c7498f352e1a12fc6f981ab17f9049e004843d0d8e1adc2f684ec81f71c9c24c85490bf21c9c00680a310162044044857b0f21028e05185f901f600347d381270f4603140a48ab30b0a050c20f80148293077c07dc1270b7a003405180fb0e4e0e6c2d485ab039616242f5892505be0f2c1e480150fb21f3c7218e231b96088c6c340a3801a052455981270c023e9c3d180c5014616242c280fb0b5216ac0e5929102861ed4306841f0d6a1aec35e87c508760e0c4ad888082931c9c00681270c02028c3d180fb0dee05249e684f681471c9c00681270c0217ac3d180c5252216140a197150b7a162407d85790b5216ac09f827907960f2405187912c3608c41b8892b029d028e3938233044e24ac051819a844f1c9c170414f8ed612bc39787d90b3e32bc6848ce319f631c4395823d029d04fe3d987a305be08349708723079a1f1418d80ff027e1e4426a844c841b08ac18f41e1847a0a520efd2dd024d076e82282a682e305c427941cb80a20112093c9e1024d05263918148824f17b40068fa701f61c9c30089a10f4a03140e587c528b6049a0e5c5ed26c60f9a0b8c4ad2b7505265b5945a827f0abc1548676824f17c43d280c5146e077c53a40fb8e4e003424c85490a9612ac50187a30a1a292c171806d01f503fe15282af0da103ee2d58042801b03ec00680ff12121c9c24c9469131e29fc09f86bf024e4d8c3e2413f8e4e278cb8085f90029049e3e7811481ff003439394db093a5c7a006c1b70019025635c86cb09e1022e2128a98802b1f643e78c32801b00342f580fa801b005424e85ab012a0034393808b0d3e049c07d84d109be1c9c24e869f0bda1e8c07f412792aa4b8a045c88d01f602543939455002a13e4114822f00da049c24e9469096e1e342c5808b09fe1dac2148fb5059e267a07fc58925221804986871b29161b440e583550566501a04ac0150b56127404a80ff0b16003400a8727093a025434f80fb024e16ac33c813f09b2282c2f687a30b124a4438e8601261a5b8c38d83d9070602bca44948b12fe0acc54540958b160054114822f041a03ec093878d027e02543b58171029218b488082d322ee076c8b84171884a108c4d28177228102560468094827f03ec093888d02e1049e4ee85ec801b162c44682490f46031407d8015044e1a642d581270e4e1274a3484b70f1a15e43b58429084a350c87e8955027e13fc00681e1128909262f680fa844f1bcc00a869901f6089c273865f04fe17b43d1831f2521089e00a86990b56127407d80ff0bda1e8c062817189821daa07fd585012b05c4a4e408b8a22136c23384df095617b43d185071f460254a4886cd049222dc01a83cd05ea03fa00ac1b70b16223407d898f0b5215e400a808b0e4e281ca34844b2052449c85a89211032207472b889b044e13fc513970109b613e4285917d08ba45fa225c44b0e6644e2225c4ef01b2112a277c7332071112e39387332072431449088191cae089eae284b71575022e88587332201005607d898f0e4e16a400a946911c5005607d8579044e112c4e48921103e206441e888f124e037406f8a2b01c21a44aca91e501161a5c93684b704aa47c400a84ee924f089c2bc897b124d263e55793fa91c71dac214898f11c61ccc533498f831605e439990ae92f71f6447c48e38e66408a113ca11044d) (ReplayFast.packedGroup 6 0x230a267c71d099d047e3b8854d08b61e1c46292b7023d1b6e36d876089931c4c264481f88f214b22edc5db0b8a37c20f0c70503c11cd638b84ab0f464a340448a4b12050f063749086877f1cd41df83c11a5920661bb8c589023204440c819302fa404a40cd14702f2414a408d127230a061c8144795aac61e540c9817d20291e563ca91288fcb1f94870918f0316415a3f2d68d031e064c7fd4795830e40aa3c2c5cd1a691c8e373863704721c2c3914667814a1294333478383e60f84173836310d5127e3c5849e8ec308e4916468988b61a223adc3bb0fbd1d561f0870b26f51cb639684cc8e6b365c1de8d548e5f08ecacb884925d248fc797472dac3e570a336c4a511560eac2dd42c78b9619b2131c6db058e08e41314723a95e570a38ec8e1261220ac46d8861074e102217ec3df05f919b61d5866c8387172c0e14709acd6237c95f45bb8eaa16ea37ac78325ed00de0b180368d5f5194444403787b600da26fc3db02c6137a340c27d0f25193611d88e92b2d0d061f28340853b0a749c745bb8ebe1d6c3b086af0b71160ea3b864c8b0323d43f287de8a470e84aed451f8dea12e2280c5d112d913f692b95da847f116c38487870c6e154c25385bb11ba236c4589305118a140427e8523128616042c1872d0a3e1a047a58795102a201c11f80bc87bb48fc1ee96032c9519de1ed965c83fb1c7c0fe86768deb21fc2dd46f38a3a12ba35dc3e10d75047e08f92b48dcb213cae145b7884a16da222c77908890df61be928c8d9753441af46bbab86212c9bd46b988b6043a357c7a10d5d16ee0b185ba8d33154cb38469786ea1ee22ecc2ed0efe19c4925885e853f0a7c21081b889db153ca2244e389c6176226fc553006d024605b926509be522426b86ed012213b2125c24b2cd11a468d4915d02f2418a33ac8311e69197ea788f228c931c6416a94488c730f249fc440985d210249eb462d8792513a306c27d07ad101e4c4895d205e05dc7ff413d827a101a2ecd0b7205605fc89445d588423eea275c4eb158202da275c4eb0e69174e6e886eb0df20b7a2dfc4b10ffe43022d5c009087a26ea2d4c9ad18ca0f6c631458d80f215222bdc2e30af6517a22fc45f0746294a051ca13014515be30c856e838b0714b8b45858b0a2c442c285d315a516162ea85d9157106a62d3802d035115be30a91328a37186479a45059a1a174467d44ef89de481a27fc6d70c9113de8168187225513ce03b93be89df439c2b0856321c511f6244847d2439137e26f80b681df03bc62244dfa69651321f4c3e91a41136e62283bf176d0fa664f83e9196913566998bd881df03bc60a41278dca049a268c6191fc5130ea168bca897b44248d2857f235911863d08460895b0bbc1b396552745119e6548cb10886329222fd679196d0f3e1e7922084fb0dbc13e444d86de0db421a444b91da1e3a21dc69d06da1e5a21ac53d00f9101e10d88a8806b090c01a43ed8c26182c8cc43cf8c1e184c30591a6871b519498942279022089a1c4c3890baa17646f043899c02174c71540bb8e2e14dc05d8902812b0254a4695a086f33cdc0bc8e9486ab51343a7430da1de45540bf905c860f37e42e78e428603002426184bd1d1d04be23e848324210366097918501b240da097c0dd01ae414a082c009090611dc7ed4025804a0414010812f0112499401185ab022e3e9c16bc023004205b44f1895a84930fb43c08306826b2c045a18443158504160978025057216a401286bf0b5617ac0828045029d04160068d0b0b5600942d48105025e06ec0448009007e18f431f800d177a1f4408a85f908da162c7968a7700163b7c23b8971131e163479c8ebf0eca3c5409a821b281508a672884431be904be01280090c760e6c097822904922d3c5808b430dba110c56192f515d21c4459642a3836e0c32124c025025e16a42d580452e9508a62f68025010e06dc1148f3483373f7c30d8f34825f00342258d0a81771a1428b4025804a09244ed85ab0b520112012c12f01760094b0687a70bd6066c948838311ae180213dc27107ad02ee0978025049216ac2d4859704f617e4a0680bb07ad09ee2f68025025e09242d585a90c021c5ca0683d704f609c49448505086909ae3e8958c84531f5c4e6420d8aa2594a0cdc7a710264bd41c488b2827f1f2c675412f804a04bc1e4824905be4b8400687d11a4104be012800d0b2e04bc1e2826b0bf2066a097c02504920e341354025849216ac2d4800d0b2e08a409f85f9025e0094b1c80bb84e2272c4ad89b9138e0a8c4ea40258f4a4a44b0685bd0bf2235c2c583d90b5616a41cd820d05ae24acac3807d004a270418080bb139626c44e389d50476070e0b181c2841b083402087a5018a235c54583cc825f04fc12485ab0b5204bc13883318fae27c2097c229027e235c12485ab0b0a0f643d285a907360f3ca50929107ee0b9416b807d1382101c4e589f1025e26c209fc229066200342fc8597027e0f2c0cd413f8f4a09242d482df079a1c8c3e2858925220aa418d87910466522c99b813f0bd50cc611487a5049200340628fa707a609e42f6816f083e2e82114c22906aa583412485ab0b52072c2f583310b12180438b8a3286ab1f4411482490b5616a41e982d92b190a5616b807c84e30b6403e426b8fa2381a124c2950f4a0924138826a8493)) (q (ReplayFast.packedGroup 6 0x39ec7988f1b2e9a12fc39b93c0822323f4a9f81111d8a062c7404111801200fc10887f32bee1ff474882211ea10006401833301c21afc35b80c313c6002421e86cb0eda02542f792bb070e00fc3b7876709620d7c2ca82bf0c0a4fb427c80e30222000475f8f331e2a2f9c4f44111801210f47728f891f0a16649e7400191fa002421e84912e5e3c4c25f972d042e0004748405982ee002421e80590222187431193fb2b162a24200411180b227fc3c98059015f05dc364876f0a4e0e5a02cc009087a1afc31d86b700b2187407485af0b5a188c3da8a891e1656540228a5905621d3c7ef8fd91d6a0e7c27d811080b3247c4fa817513e6187c36481770ede0e5c3c983990f1e08d40048607007e1afc31d86b70c7a0e443a785dd262a11d499a8803015e02dcaca957304fe0164486832509620d3c10887f3100e109477d8f1728123a72057c7930c761e3c31e86bf0d6e1b243b7839707320e443a79315266a200c23a94d7046a190425b80af060655cc19093a523ca4994a6780590052084498b8009007e12c446287f3116a14ca057c6bf0d8e1d9c1eb890d015d0e4635f86b70162479c13c802129ee18320bac391268205d21c8c9f511560234a9281b10962002c3c9878f046a002421e81770c0e1afc364876f0d6e18f4320863f0bde12dc448839114be24fc26982771ed6106412a923b0aba1c9ca7b82d52ea20ffc2fa8657103e3c8c46f8ebf1e2a3c5c18787c8903f3aec0058009007e263c4068fd51ea23acc7b6820f103d20360058009111e20340d7c567035d263e76a818d1f5d157611a863b0c7a4c54170855d064924fe4fa88ab001217bc44884b7011a54940d8878f0d7e1adc3a7865f29b6306cac78303127e3afc7968f33131e3b7a49fc4251eee063476248c580123bcc7e88fdd131e3b52448c4b713ea22ac0469525036212c43c9878f02ee181c35f876d0c761adc31e83872d1e49b43e2874f262a535c23a9335082a200c2ca80e30c0a13e4248800b1dca3e247c28f870a5715fc46244918016002401f84911ea23f7410b848a8923002c004803f092214ac24588c5116a085c0d7889126ea3d32248cef3127e3f42200d573016d05de503861d0f261e3c20086070d6e05dc4f7952d02a6045c76985270052038c3db865f2cc6124423a8a6f1f663ba449f8faa8cbf1b24571417782de10044fa818102ee09e448f83d282ef05bc4fa81810802247c0bb41818cbe53c477d81811d7d05de0bb8a088423085c1088f3a82ef281c30e878f0d7e187c35b874f29ae536c0b7840113ea1b1c3b383d107a64e9405781310bea05da504c5ef140d05de1e893a507f628ec7938f0702ee3b32503c16f080227d4004843d0d7e1adc31e87b513e603a42d285af0b5a188c5448f0b2b2a0ac40228a59073e3f643a78cf519b2116c68c49f38d6e1ed435f863b0c7a1e3c3188793093608d440593151c623c2c158928f0ce922ae35f863b0c7a1e3c31887930936202ca158e31262910064fa816f030e18742004185aa7222ac73d81851df510064f187931da61adc29387b713e622aa0c3c4011cf63cd40c38efa9407030c4ffd58b28721e4a4fac6250fd927ce14783c28e5f0eac39749ef804601ac08b49e580224dfa4f0c4e126fd2776061968f12f9275e27885f08803100478781931cf1273668783df195d263e9b9945726e9207e27d881e8d0b19ccaf445138a261c5c28786850e9d028e051898e93931cf4b5449bba1da465c0bb9152854b1e9438a86ed054a1b424d6c179208d269e64f9681196920a6833882922c10d5638a8354871f1e9c1c78a56934b28841438a452572079a42ed36d0bd51b2e42e8e7b1e46065c75f435b8d960d6a04dc09b02d9030e5df80c293431cf43a1862a92c74db428b456f8ade258a4cfc6ef0e2a551a2edc029023512062ed91ac88ef11dc2408fd4906f20dc7fe81872141263e51b8d0a801b00340634989a75212ac92180ba92ff1c5438b860092fb021c33a459d8b3a49ba2eecec51e3605dc78045938b26265407b45058a0a17142ee8d02911f1214993888e8c2b460c30a918092f71ecc04a85ea92db0f34168495d870e0f324aac5a50f2525163db80250f2523a680d90a7031644c222ac8e908a9249e5688f1a8c9b0eac3264925895e185430d845491eb1af474545db82f2419a2dfc7a3016e02249bf43078bb60c1a1a1d47102350cde1a18337222d02562d58809012912c625885be91c745948b8820f22cd22064718f92850b09cc14286d08333416c44091508307534c0cc818703063fea0ccd0150332427a27bc0091db23cd4787852f1fc5067613c91e728be0b8a0c8ca630322067427b47ff8ffe175c2e28e188fff387c2e58e3e8b7f1ffc2df813b212123a6474900502f242aa474c18b02ee407a471c8e31fee05e484d48e3831605dc808417b82f622c246fc8df234e12048ce48df890a11fc8cf48c5890a14ac992888e916329248c848abaa723c8a454d4f9023a4fec54193f686830f7c1a04243848622da0bdc8a902f6063485448a9a266060485f488f890a1682446c3a1157900460089488910305fc874486b8e2a1bb43d2819505a21364047952525de1d3c34e8a4f05b5212e203840f085120f621084e28f071e243c148318aa61cb2414c17f21f11e0e38587828ec3450c020471385d2) (q (ReplayFast.packedGroup 6 0xcbc0c682d50d7e1adca7b87270f6e17bc25b81b1046a18f431f935327de297c071975107fe17d432b81c9083a083a0e4c1c91e463ecc4068fae841f3ccc6de8ebe8147181c04a820f0ede18ec32080a324c60cbc36483970d6e1edc22f420f80123c8c7d98ecb0a5e3c12051c6c9012a1dbc1cb86070d7e083caa58b51014617dc3e283f7284228e2107c6c90d6e0254144876f072e1edc1e188551e45028e35f86c915de04541fc83410145081e3b380550c9e0d4c44f41c9aa7e55120d7c2b109ed06761b48367015d02563c98095033a55dc1558391031506763c981af06de4e9404a878f0c0e1afc35b819d268202241e38ab311260b5c0b794f7052a17043e28a3b014506be000878f0f2602540c68235033a4d040448ab3079a0b5c0e481150bee235c97080cb035d072604a819d26822acc16b808900021e3c3c9818d0e4e08d4103836b2b26083c0e482110822085e004843d0abd08461f18be0841f0ab40d74207812a06749a08ab305ae1afc35b80010f1e1e4c0c694f70e4e08d45058295035e2e241f281c9801210f47e095f91f7e07245218f26835f1d9c9b1890d113d067635b8793012a002421e86310d8e0e44228418d846a536c44982e126260224495818581d2045204ac0010f261afc35b874f012a0c8c1908009087a18c430386c70d920614278828b0bde0f1c0b78b87168e5d342128f890a5e3b120c2c001123e045e52e8ba081d31f3c3e58c40814700040048fc11d9a0c4478340958d7e1adc3a7878f0f26536ca6f80010d7e028c04480950799028e35f83d1012b4eec08a807f8f9e2e82000c07f000206da03fc07f014603a40c280e90146025403f800102ee562c08b4181801210f431d863d1e6a3c8c3ed87650f5e398a08bc80f14b503a603f8001004a028c03f8155012a12640ce40a3812a028c365800103022ab435b87bb010e3edc79a818d1db1030e40587908147028c15c807f0002025424c802501465b84061876f12fa474419680870545028e07489e300fe000401286bf014503a60008177012b01fc04a879101d2045c9fd8323030b562c0c2411781d202543c8807f02aa0004004843d0d8e061c08b8029035d074e4a4861b0fb503a603f8001001210f436386b701d2009436581810f6e02340d7c5ed066903a600086bf01d21b2c05189e281d302543c8807f000203a403f800102de17f42ff92e1159103a635f86b70e92060455191e70afa06bc52c807b01d106be35f86c90ece54ec565835323d60aea074d1e70d7e1b2431e86410c06508410382bd1a1631cc5de8926812b03a404a419d800216c2074c07f02aa12743c680010d7e1dbc31d86b70c7a03a44f785b1008a00943a7832902eb08bcb8440e9a7f601fa04ac07f00021afc04a86cb13c60094051d363142d025603f878d0ede18ec320809500fe03a43c680010eda1adc0ba858b128a3e3405185ed0ad1028e03f849d00021afc35b8f0b2b2a011452c874f2856028c5514175983601fc0008009087a1afc364863b0d6e18f403d97090e9e05d43da8a8912fa2774aa0945082eb1afc0ba834d0bf905d62df85f080ff1e4c0ba807e82233c547918e7b04ba3ce203fc79300fe50e43c9807f0222149c0c2418b8f1e08d43198323261e008c0a986b7015e4cb49ea941105c1044603f8001030e044429380871252296a088c07f0222061e35b808906860c8c3db407f8f2601fc0bac00124c102563ab832d02ea0caa03fc63d031601fc0618187036212346e4942b09a602543c78793263e202c0d78009087a18ec3c7863d0f264c544e2823509a6022435f819d03a61f120d7c0010d921adc1448c1b04fa06bc305851a835f002458081af1641074e4798d4d06de561a0cec0010c05062e03f80c3030e002421e808d0d8e0cd20c3c095018600040048675030225f42b080892c1a06743ff85dd059e34ec69e407f80021afc31d863d00fe05dc36589e326c617ac3c78793263e1f144058235262a007c481848d0bf505de1858089091d05d613f81e480ff0004004843d0eda1adc03f85ed01121edc269897a80ff1e3c3c98235022205d44f1808923ca0604000876d0d921dbc31e864100fe5afc30085950b3a081c02d890d005217040588a3880ff1e3c5b78793022205d42bc89e3011247940048aa308fe19040c0807f000200fc3b3863b09f226542c984650bd6002c2588727096e223c4ec8d0718ae37340e98f5082eb278c04491e5000218f431f8657132a17f2088c0010bd902be45083d6812b20b4799407f84fe078a02cc76f0c761904b698b18800327d402c80010c3a280c0c34001800227fc3c980af00031e3c02c817713ea181c004843d0d7e1db435b863d0c7e1b2c06189e3070e187c3e280950bde022400088930e4e53dc03f96bf0be6195a03fc9e30f261e3c11a8009100601fc7cf96df06a6286c2bc81111cf63cc475f8f33097e0504447411191fa54fc4668961001211fc01f833f111e083c468407f80121db400584b10b2a181427c89950c9e01fc73d8f311e5a3ccc76f84bf0a5501fe0058009007e23f4466847f0a62373445a820f119e3db477186511ec9000635b80c313c6002421e86cb0eda02542f792bb0f1e190431d80892da61e4c11a86bf0c7a1d3c07094db262a537c23a933510060004b6f835301ea15e40b6807f0222) (ReplayFast.packedGroup 6 0x89a05fc08d00ba002421e80950c462a2204ac0590826016436486b700ba038c270828d011a18ec3c68095017e109451a40e380b202343b780e301da0ca435f863b0d6e18f43a781750f2103b6071808d000218f4320815b0f1a5d141b3836d1212533c61e80a10c3a074c61740e380b2104ca79808d0f1a2424ba280ad8002028c04ec63b186e061c6174089a716310202ec0590d6e1edc000814d021e023402e86b700b21edc31485f080bb017448486bf0d6e1d3c00080c280bb1afc35b874f011a12744b84059811a002421e876700b20224071815500ba2a24543880b04f22abc54a405d8112038c046815500b200941cd863b0d6e1ed402e809d00860cc40bb409d80ba016435b87b50112038c559809d0f222abcabb8a23239e3cd40cd80ac813b023402e80590d6e1ed43c68a23031a3cd202ec08d01c60554044805d1016010c557966480bb038c046958b02aa02242d681cb0d920414363809d01da016430386b70f6a18f431f80252d32000402e82b1015b04dc05640e3811201640468025001210f40718569150e202c0c28790833b01ec171418589325b8429f91e681c70164044808d004a000435b87b5030a29ec0ce879102b6010c071419d80b2061435b87b50112000440580e381c62acc0cd86b306022fd20c2c059011a0614044418d88463e820c5c111018e27ea09ec009007e3d4c76c813d1fcd06162d685af0d6e1ed4b8c80010d7e1dbc08b8043030a09ec3a4878d0659061635b87b5004a00040a94117801218ec08b41538186031c0c241058b5a16bc13c8045004202d2057c63b0c7a01544cd864b132d0226046808909320414012814d2dc21e42044c0af0d6e1afc0a6874d00b2002421e8a89020a1ed44848088815f1adc35f814d0e9a041402c952100b23f9c004843d0c761e440cd80af2e1a3942044c3890112387a0a6c1dd01190446004863b161a2b3c2218b60820b02343118104821f1adc35f874b01860ac4337410580b21adc04685ad0002002421e86bf0e9e2a2455480c3801218ec6088c3708862ffa02cc08d004a01640aa852701462aaa012c5a50049016608280590186043a02cc10500b21e42044c0090c7608a202cc08d020a022402c80a30299022635f863b0d6e18f45c1822f0e9e5c2202cc0a3021e08cc082876f065a01642f68089079a4b8416d4059811a028c012810f020a1dbc196805901120f3404482330d921dbc1cc940314b2181202cc009087a1b1c35b805904f2275a087d4eb020b0234000863b0c7a18fc0ad878d015e043c0888629093200640128aed2d3204140a9804300a6266c4cb899100161f6c5e2864b035a226476d41538c521e3435f86b70e96054c35f93630f8a35ba088c08d0f1a02bc00086bf0c761adc3a480a302a6061c0888c36830f002421e87650542191c3f3417796422d3c5a18b2d07de2b0a087c08d021e18a401284992dc1054e0008152821f028c31e863f011a0094b4c878d0d7e1adc3a480af0002043c8f3820702a6074c3ec8c3c82a730bc088c00d0029043e046878d0d7e1adc3a48001001210f431d8909185e30dc5de876481471874046c793014606340519439011902b60048f351fbe3c3c74984bf015902fe14780090c760442046c001011a02fc5b7810f0d921dbc1cb86b70f6e028c769828f001210f436386b709e22fec6989400821f2dbc004843d0d8e1adc05f84f101463b4c04680010c760c8c5e78bfb18563c4c0eb8bb10112062a05fc0a3011a2dbc0a98001030e26442258c2f000229d2057c009087a1db43b3863b045a0c841a540a3815e028c0468001033a02fc10b8c0c817f000408740af82ee02bc0518aad00021adc320878f101606bc04487b703c602fa0bbc0a3011a000435b81af0f6e05dc087c10f181906be04685ec815f06bc057819d833a3ccc3058f34833b184c26840af835e1adc05787b702ef022404680a302ee000432081e30f1e202c6b38425017f085cba68bac815f02342f884b7014605dc364876f015e0e5c05f83c31452293205fc0091e463ecc7658f051d0a159c43840af811a17c40518177035e000435f86c90c7618f4320878f263e202c11a9315033a02bca67844d2bb2266c82180bf12d506be0468001181a085c051810f801210f43c7880b021d05362f685eb0112134c2d5410f884a1662051cb6f0145038e004863b2c6a3032051c08d00022e6a04ac009087a1adc320822d1c4102363c98095035e023204ac08d001210f430f80e300021b1c31d86b70c7a1e3c98f810f11561ed44058235262a05341b784f5015e3d9c4508983014602547d58fb31d963ba4277844881c71e4c04680e3035f054c087c519000218ec35b863d0f1e4c7c33c880b046a4c547b3853f1196266c237898712f225dc3c3845b0946043a0c6c78f02a627bc14d40e381c61e4a08bc9971302110c4bb40e3811a181c31d86b70c7a1e3c98f93150a7e187c3da81ae812b11dc004408d811a1e4a02ec009087a3cc473d831d1e5a017474e408d811a054c35b80950f6e1e3c00086b713de504408b40a3801218ec13384c31872110c600408d811a1adc04a87b70c62002421e86c708a102363c780950c0e1afc35b80a3011a09dc3a794d7082a038c2b2800100123ecc6de8eca811b028c0b7863101460254046865f09a6000430380090ede))))) (q (q (q (ReplayFast.packedGroup 6 0x262134c0012c61099e000949084bb0004a12422f8002204a114c0010d25023e000808e84430004283421780020a9a108c0012afd03f600080fc841f0004ac84207800251aa102c0010e89078e000949283bb0004a5041db80020d5a0e9c0012911072e0008fa28393000494c41af800249f20c2c00125210606000928882ef0004315414980021b4209bc0010ee5028e0518b9901462e8c0a480a30bde16f42fb8137172a2e4c43687e9127200243ea87df174223ac5ce41378bea17dc0cf8137172a2e5c5c98b8d10da1f5446e8ba1260a1bb4a6081848293028c5d187cb029100462f980108293028c5d240e3976e4de45ec401180021bb430280e30956204c38b8903017649fc00891df0609038e00086ed0c0a262438b80111205028e0518d030146038c2f785bd0bee17d46778cd307761f5468086ed11d64bbca608cfd0cf2060467f40a381c616f4051814919d632dc0b1939b11c24c240bb41498f3e33ac2fb85f519b6129c95288dd11b621840d68ceb194219c4646800119424c1467b92e10d2631d49e482c92ae6346c62e843124923452051c0e30bde16f405181ad02de0004537892b029217dc3d293a507a206bc43587f50f2506be3ea8cd9196a322caf781630e3905266548c6b02c613f2051c0a301c617bc53785bd0bea17dc0d781c910da1c443f486d71272072c38a8e3111ae23ac1fb82d50291072e65a8c9f0cee33d20e4ccd1194e19dc64a41af9952325c0b192570971028e07185ef0b7a17dc2fa92e1014606bc43688dd0fd24c1449c81c9003610c43ea875b1a2507260e488eb25de19e40e58c6d193221d467941cb92860eec3ef8d10839307243ea8cf483931f546398c9f059234620d7c00119a2325463483bb0f161a8c0d78693279255cc62892730faa24dc66c885b0dda53043aa8cd68147337c6678c9718d6154c1dd929d11ba1fa498289390592028c2188ce6835f32541738c7e835b0fc412782f707e217d449593b9261a37ac1ad84f30409067e49593bb27720fc417b871b005e37aca6881ca81f70eec38840e38392340c0e480fb035a16f407185f319d6336c65b819f0aa20abc0b1871d19424e94646419f99d64a9466d40e3839203ec0d685ef0b7a17cc67580c319b6154495286ed298206bc15788e10fd2346c0718c8d194220ac4a38eb702120bdc1ec8411033e0e4a0e5cefd0f2d07263e580fa81eb03d42ca41c585e2514c32e40fb81f6348a0d8c6ed298103ee68281ad0be633b466e80c30776069407d8710835f1e3c3c9869b04f9026e04d93ef09e106b600085ef0c0a030c37680b912061c5ca6080111311066e00087a72c81062e00087170d7a1b3c0c5418d82c619b2088c0a512dd030e06187cf0221061e08d811d0062061a0c5c5130a2d061e03c844e830b0b245cf41818b02250a0bbc523097231d44958ca082eb00cc01584b482a70eecab8414d85de0d7209fc0010dde18acab9413da72a229209dcc45180630a45ec8bf309aa34a42224137a5c22e2209ac00103b5045e94e84cd197504565c583b51745044668f87cb1a41043e00087f4820b0f7c5c740f787c62e32074c0e92e063112076c7d51889038e1dd9574815f33340578cec8187348c3ea8d20817f0c9498a409d813a105a057cd1712ae348a056c13f19d9028e67287df19d5027600080f6812b25544a2408d8e8e1aba02ec269038901661d38958808704ec32d40198932100a005c47b089100265378ba307462e3a000c009000206dc312800080131e4c93d800180b200243b78001065627bc0054001801601ac011811900ba5074004800b00b2000425d400b80ba00243c8808d093a0164005876f06560ca40aa973c8017002c02e80092e160164000941d11ee3b1c35b87b717ae1f5c5e7400b80ba00243c8823310de0232004c05d00b2023400086b702b61edc0048043003202343118009801202343c686bf0d6e1d240058ed300b21edc0008a75013902265bd87d716950026046878d0d7e1adc3a48089001210f454480590f6e056c02e85a50b5a062c02240898016023402e823111a60164046800b1da61adc3db805d04621e3400086bf0e9227bc056886f14e9002e02c86b7011a1edc3c6815b00ba0004004843d0d7e1b1c3b7863b0c82002c1979263011213d408b80430e92030c53a80590d6e1edc04680010b4a054a044c05d0c76190402c876f00160cbc93186b7011a056c0008009087a1b1c04484f10086002421e86c70d6e13c431486b70f6e00664c887d71345002e02c86b7011a1edc02e82310f1a056c0008009087a507404a800b1512028424c8019008606043118991015e184c7f3400b812a0174a0e80590d6e02343db82310f1a056c004863b0142200c05184990032010c00f81810016188c2a581350e4e161409e40a3811a1e3435f86b70e92017402c87b70462056c98982e11256089c046878d0d7e1adc3a4805d0462025402c87b7110627ec088409581120174046815b2626016435b87b70462002421e86c7012a13c494d862900860b6c49581151b4e362204ac05d0d6e02340ad931300b21edc118878d0d7e13843a482e11256028c113408980b21adc04687b70c3a17c202ec0590826023435b86bf0f1a1d2c02e8009087a0254544849900b21eec00080bf0a92038c2fc80c70111038e35b86bf0e96) (ReplayFast.packedGroup 6 0x58c1d085bb022e07846354117925617d464b84df19bd037e1c980170bce4f141cf81ad25c2037c08b812b17122fe46058baf179a2f8c11c82c50762262c3c18c210d16308a095d3c5073e33846608c551906326c63795c3120a19c208bc393002e037c97081ad0bce4f141cf811717122e545c88b8717162e3411c82c507621e0c4c58b9f0d162e7208bc393002e179c9e285f525c206b41cf85bd0256045c0a28c7d038a32fc46d965f0bee32ea0a2c551028a063426641458e5a3182095cc6b197a314c4188cde81bf037c5cc85e7278a4b8406f8b89035a0e7c3cf8ba117222e1c5c58b8d0ce61c14252823907621e0c0958b9f08622e7206fc1ad0bce4f141cf80df19c2330462a8c83193619c4431884f25c2570c63740df8bce4f141cf85bd01be045c1db8145199231f416781c5109a221446d939b02ba4b849dc8c671926098c1f0836302f2109a0e2c8610ce2324c2fa819e828b0edc05281450212170c0ae92e1277224040c6c8dd11b6213c43095c30ce2318a0a2c3b719160b3c0a2815f91ba24020a2c0a5094a229c4278111092e097c21e83a3190d045e9e2839f189e48e46248109189e22f443086ab0ce2316462586f108064ee206fcce9197a314c64085f725c2333c3848c6a802f0e4c0e2801701be2e641c981c5002e037c2f38ba5172a2e4408289010fd2251c75b84c9173d037e06f8d05195a33843ce81172c72320c3bf82e907be132467f86370f02051443c88611b1e0c542a7836112aa33ba0a2d28d2c72320c37587a3105e377411b8c6f0c921c6416a939d06ae1d84b1d828a827b0f7c17483a7021208aa08bccad18aa045c1e6928c822f179c6608ce104760eac26493a519fe326c8df829f10f631bc42785090e32565c67e82c32b3d037e2f385bd01be045cb1c815f027a058c0a28161899e31f20a2c1632c7256e446d88e10fd221844159309128e0f7c1d095d108120dec630875d2cea593463f413d82be154463d814511b604f20a2c8bd028a26720afcca9197a320425282fc822f045c0af8ca5189e058c9cd83df141d057e08b855102be06340b08400831b56e447093090319058601b93a51895057e08b855102be237409e415f989a229c0888145887a0ddc2334117995232f462981630b6e1cba06fc5bd197225cc6768ccd2aca104c6768973199a55944709309105623744278cb9081a317a00bc393038a179c00b8b99278a4e045ca8b9117162e1c48088dd151a042c81f8b9c802f0e4c0e282c70bce0ef400b8cc1278a4e046418c5524a640fc67e4017838a0e4c16383bd2702179c2de8551002e31f43bf938118fa4f1462786eb01be045c2d98a0512ca128433c8cc5054e3aa463340df8992331c3c0879d0dd6236c3f493e1128e324c75b94bd06020f64633824f04ee225c9ea4017858e4f149c085bd0802181c94684c9073601a420c80a50212170c0b0815f24a61dfc25285510e4e24048d9820d11ba236c4708485114e4c14430882b022219ac17593f5087a10fc00b814501be0ddc3f088b911aa344440385310b421cb438380bd12451066252879d19121c8c6308719094a154448091b311ba146445383c1092e321a200c5511892042448088db117a2674355843d10310ef61c985e7197a33841c985e7278a16f49c08c8118a60ef437380a50dd61e8c264841919ce1cb463587190576129420092b288334e04640854d0ec6154c1808cdf192e0694360836319ca19e42bb44018e3223743f488a7128e132c75b851907c6104420594f7192e21dc81542c78bce0b1c6018c2908023052201cdb5005e4b22200d03f09ca30ea163d3c5270233b46668c8f18be494c68b8965034a18120e2c393038a0b1c03f82c7080616f42f382c70802154420c8cc912ea32d4b3880370e3a327c9d28c8a88331f3c163cba50bce33342de8d0519da348465c8973058e56e462f84138e3a58e464741c5838a01fc20944158f9e3092209cba5038b0e4c0e285e7199a179c1fcc7cf19910e7e1e3943507f107161cf81c508071f3c68041c5873e0e4c0e2839307920f1c1cd84010f9e322c62d8109014a170c0ae8551099a1cb446d8c7310c24f543388c9e87f349441fc41c5a4a24f140e284010f9e344c645925318b510063e78ce8873f0e4c682839f1a410fe6a2593e8873f1b649e28ced12022374453884f073e0e6c1e38c5f191e0b3c0529253135e097c68b83ef887a0e8e0e79616873f4f146769251038a1ab462f41c5a74a07120c6c18d0f7e11621cccdb50ff50e4e30f80a2872332dc6658ceb191a230468a438f8f0e1ae2102c24b04090e266038c0517be57c45f5436d82c632da000c001071d0d7e00089a086af00044f04355800251d21a9c00113c90d3600089c882d300040b442a580020a921a5c00106a90d060008988866b00044cf4331800221aa142c00105090cb600084ea81230004048431d8002174a05dc00101750c460008a4e86170004a4f430180024eca07fc00101fd050e000814285cf000440442dd8002567216bc0012a8d0b2600085e8857f000452542bb8002582215cc001150909be000826e856b000415a42af8002209a0d1c00103450aae00084d6854f000436642a380025a9a150c00105b90a6e000926e818b0004062428f80024dfa144c001279909ee00093f684ef000497540998002)) (q (ReplayFast.packedGroup 6 0x189c34082d70322079c08d813b050e04140f083c309dd03be2d2809d8fda18c202dc097009a17bc2d28145286a01342d285f3012e1a6c34e868f01721d1c3a0873b0d020b5c4d2809d005a00a4128809908da0e5c1ca87710f26016c2ca409d8b4a01342f785f3012e1a6c34788b701ea05c431381910e8e01340d285f5013a03ba0b8c5a5012e051634d869d026b215c31840f59b6a05b423680f4813b025c45b85a50d361a3c33c80b90c4e02743c9887701ee34e45cf4093809a069434d84570d1e19e42fa80b9013617cc0a286212c1a3f4c0498e4f1c8e30a470e83bb12ad024e1f38135012607e209ac7cb1c91024e04987cb1c89024e36f87810c6e1c3425186790ef6495422188e7012624f444e92d51d6e246c334823707b213ec0f6908f019624c43a18134828b025c2d2822b0136025c34d81a50bea169402687470c3e58343c9845716aa05c40a28e1a82e30c2406ac4252679026e2de960d009a0ac204bc679034a01344e189cb13aa0d444ef40658dda12ac38b8903011e0c44932404d809a004429f934106320ddc051404d862a1a6c2d785a50022013402289030c09013600885a525ea1812008c53f062a1a7400887151c62013419a806b11ae026c34d8679036202e4ba18a5f06a61924136863107ee0aac0629573051207a2026c7150dda019415d401181360c5434a853f03624d0430485bd02e2004402686210a7e028c97a89ef012e26044b5899b131a25e44d582491711025e29f805101aa014c25892f5096e1c9c303860514be15e41ab404d813614fc0d883150022596c0b886950c121a6c33c80690dda4d0425b80b90e4e181c38a88d70bea17dc04b862108e2035402680a307ee014c013802300d627bc52f84b10ab208a4a6f81e908aa12bc44084e3090a084c99541e9971225ac4cd8bd112cd00460b883150d2a18242de809b0a7e4d04b59801111ae17d497085f707b218840b783c307a6028c4f789f105a2049c1c489810e222632008c7191c6205c418a86950c1214fc9a084b701721c9c30380110c42028c0298051004627bc25880d506be0b1c22a84af111e15e43024171862a1a54172409b813607a418a86950a7e4d040b882e5014505c631081e9062a1a6c34a853f0dda05c204dc06503d20c5434a809b0f260b9630e8608813701440f4853f01aa4bd4011802700a60c5434a86ed268212dc05c87270c0e1e341b3827b2b46026c25882e50af217d4163835788aa223c25741e986ae4bd49a080b903d21e4c17285f506ef27c41b1c7cb13ed0b9601180270ab2083c46b860483d30d5c97a80550046009c0298319062a1a5433c853f03624d0405c85a50f1a0314a88835d05ca0bdc6e195bd03d21874144c53f0dda54bc0ca82891c6107a64d189871336265c4c089790eea07a21abc3150a7e0c6434e83348147028c3184335a682220c43780a286330c5434d869d00ca215a163c2c713450c5636096610a7e4bbc30242c78f9626aa154c025276a49443c882df04665c2415482c685fb1f5c5d142eb8e1607cc42c42dd8b4a031a163c71b14610aeea7f92930c4e253c3a4429d9f3e0b72148c479097e222c22e4283a2f24a3416f427781fa05da131c537036106f60aa81bd167108363c3820c84bf0b3c627422b802e18c2066c3af24ae08ec1d6837f0fd25b0a04bd34f012e03320f0cbed03c2303a106c45b0c6e1e842a984a7123a504c48388ad053a1a920f4c6370f0e13b44a141e197962ac45d6408b81160784205840f22ed07860458822838b108c3ca40b583d200ac05a4035848e00d20c6c7cb19b9058630e801682874f240a140ff81fe1d3a0afc3e307ca356a0a2c7cb1c3904ae20a8c28812f025c0a441178e0e1bd206fc5cd13da1e1200bc1170726179c66081170726005c06f811119c217d467784c90bee23ac3c78cff19a633f433c89430ef61b7c2218582822f0e4c2f381171722045c00b839301be04445ca88eb05222e7208bc3930bce005c06f811102de045c65281630bea32fc3d1812b099217dc3c78793021e331ca2e8cbb08b623a208bc393002e037c08885bd02be058c08b85510289045e2fa8cdf022e1a6463588e12612148a0afcca911d60a44658412b866a02da088c111173204442f38cc1022216f46808cad19c21b641d0812b0bee24ac6698c6f0e06128c28e82cd07ba228c48884c50d521ce421e933119f904ae6568ce107421e840b785e70f4617d464d85f70f26043c67783db19a6153c3c5861f0a3a17644dd88b1095e320c94187b32c720aea088c5e702222e440888ba1171e1b6409585f712562e4c5c487030a3a0b349d28b8b073a0f7448882830f1d04ae36c8b95094a1e7c2de8b8d0bea17dc3c78b9717261e2c148965f173a23743468689173d04462f385bd0222329465e816302c258e4627823b074217dc9d28cbb19260f6c0e141118b7a04ac2a8811102c60516ae895b9006e2374470871d109e20ac984840d028a58e4630892b18f10516625892b188d04462de812b0aa2179c65a8111189a58e463d83b3028a17dc4958ca718ca1c0c28e82cd0efe042436c878f0f2619e41b08739122a225445e886124aa267418c83ef1961051663d85f5192232ac338885f25d2597c2fb8ca682230edc167815f014a229c427811104be10f41d18466825712946748ca90db2) (q (ReplayFast.packedGroup 6 0x17d4058405393e200844ad802302da03344ea80890c46187c4e7837700a6017c0b189c08377009c4f541698f9a563200cca5f003201ac0dd8627003102c63e3958c8033006401382368033089405880190223009c4f5895b004201b4550926505c626c4167881081631e8c112802712b601ac011802100da01bc08c824b13d60f3437c8019083e02c4139816928fa4a0c16689b507ea1f3cac64019804e27ac035806d00de1f3c3ec958d000217dc00c81108497256c168819509c23c2a112c22500d601b4037958d0493009c3e789ea844b009c035806d03fe1f0c4f5822527d20dc400642138426009c2358b7e8113009c0444241a6821512029c05700a645848ac857f21fd05ae062832a829b116c8e940cd92b6178c4e54027819a0d8c01340cd819a08ac01340cdadc6009c3d4895b00ae008c01085f50bee05b40b589e7139e271c4e089d508b60ebc2e88163229a03344d88241028e05341e8416b8bee17d4b71802703fe017c0a3c95b137a279c4e789c7136a14044ea402793e2051cb0680270bce27044ad85bd13aa272c4e181630aa22014ae888dd11c226d4427882b2612090420689b0804f4a3402b85b52c1a256c0118147004205ac03581b300aa009c03789c113aa279c5288163224a44c433291390d2a114c89789ef0bd6272c97a82cb03f300942fe4147a702297c0a3806b0046256c08c81b3004218e493281f91095051e03586eb00da4a341c1814706e202543d18023004e156409b41478046009c180814700b615620a3c92d028d091e1e483968483090416a87192085090e3e8800080bf0fcc02f4237844a27aa044c9f9011108ae3eb800084271f643e78b56841f17e44e341ff87e207fa02fc05f11de09a2106c26b000107e6036824b03f20b6a0a6c05500a605320ffc2f71da107f602b805112c617f20fcc05500a21c6416041a58f460694b06414d86ce0532006c72711b21e4c3e282dd018e0034154841683d31f6464241e78df60524123824283c3083c3c941bd83fa07fc1fb41b1847a08320d2c64929c6097424d89328317477c0c541758c4205820b8c145079901c60478070827b0f6c65a413ba6d21ed202cc2ad0639000667d8b9b000216f428285cf25ba330a000c13d00021cac6578cfb00b22e6c4958c710a4621f43f4939b19c50006000843300b20bdc49583f1261a5924127835b0b220c0202cc00108663274000872717361e9402c8d0d02e232bc0db93c525c2315c5168c7105be04ec684871b261a33ec0ba8cc325864b741cf827b070a25740e9842882eb1e7c1db86670ebe1cb20b8c0591a1a32741b98b9b19f61cac25c887d0fd2499c66192dd19c616f49cd413d8866000209dc0010e0a08e41678b9b0d761e0c661962f190901663ea800180b2315c09d8d0f0f4a342c4ed88eb1a0e05c49468d0d027a000464e892d125632bc63896dd190a0a7425640019a162e6c0b8928d1a1a04f46788001195e19dc6714001836e342c5cd8171251a343409e8cf10f160ccc09d8d0f11ae0f6402c8c570f4a4b846388239058a05d4376936d00360004684833105d603149a241759a162e6c0b8928d1a1a04ec68789db11d6341c02c8c57076e330c1ac95c312761f7a0b8c13b1a1e342c5cd88d700b2315c38a8171195e4eec1c292e1193a31c40ba8d0d07ae1e6c09e822919e215343c581a51a12006c1dc8cc30dca231a0d2c05918ae0b1411c813b1a1e276c68588eb1a0e1b8446b83d90e2a1e945cd870b1ad21aec2508cc30dda05220bac05918ae04ec6878d0b25c231c416282390e2a4eec64e84c9270234243c18c8482e3342c09d8d0f00b20dcc1e983cd099205c464e892b026905c66858b9b00b20dcc1e9960d0b7a1bac1e6813b1a1e235c1ec8c57076e1e941768171026e0c6c04a8cf1118633ea0b8c5bd06e6153467d872b088d016602c8cfb19e204ec68789db1a1623ac68386ef0f4a2e6c2fe81711a1a0eec3ba875319860194131834082e304ec6878d0b11ae0f645cd928d2c1a4f14b1c839b0b7a32bc3898c8480b32e6c67d813d1a1a4f14b1c8caf190a0164671413d9a1604ec6878cfb0af2167c4ed88eb1a0e2e6c1dd86dd0e22338a09dcd0b02760bd45cd928d2c1a4f141e585bd195e3214671872b027904ee68582f5027632bc3de8147ac1a17ac0a2c60109560a8c1be413b85ea58342de83730f7a27345cd8c57075608ec671872b2c5633ea09ac7a511ae0fdc1b382ef10a24e9434d81db030a0d740de85b0822b126c49983550b1a26cc286814881f712140a387f081eb00942d8409d8a1e0a8200ec3b50039025e2ef938280b7016c36040938c4e1d4202dc05b009a17d40498df1013a1f2c6f74093812e1694049805b009a332c3e5804d0bea016c0d28dfd013a381436e8de5180617cc07d8dd8813b025c2d2809280b7025c2d2805b01275834310801680b7169402685ef00b6024c04e40efa74a2002049c04d012616942f980970d361a740d280b90e8e1d0439d868105ae0f5c1228181051605d40f34093812e1a6c2d2868107a1016e02685ef0b4a1a6c04b869d026a016c2d2809701de05bc02685ef0be60ac4049869b0cf206942fa85190c4e1a0405981910276041408a839104462e52077c029005605bc02685ef034a1a6c22b80970d3a19e42fa85a5017203bc3a387410e76) (ReplayFast.packedGroup 6 0x2b5469b8db30dc2075c17483a50476101405080731fae5ae4132821f0206020c05481070ffa0c5c2a1884310c6217c0b28a8d247e20d4329941508821f843fb8345052e0892039c3a505d2075c33c877d109a21840394103880a08ec1d282e903ae1b842a8877d0fe61f8c3fe883f02be040c1098265109a212444a886108c248fc189837f282a059c19d96dd044a194c0e084410fb9089633181fa8427101404180a882bf08ec1d282e903ae1b843be854312a2059c05440a18aa21224241867d0d0602846ff8e030b9213247024083874a020c254815e83b3190c085801300ce5a7c08580670c86004c0ec8bb68217019c3be8213182a300c5db81d7021612cc478815d10a6219c1d8943128322e249ea8be88427019c6668ced03b3494c62f41cd999a0d4467641bfacae4de2033cd7f00ce07320a0c5510b8e110c35581410ad9019e30386df1b06171c22184a514d229b4480835124ea5a6c46e88db0436122445388bd098a572435580db02821fbc033883911fe06fc2818dcd102a1a1a0dfc1bf04b207620e6cd871b061ca46bf415f8aa208ec174854306fe21ec43e8a8d0fd248bc2b585b880d7433c1098ce92c1a16f49e284c900d633843d181cd009a016c65e8225046e1fa44a38ce71d6e0f640af824f05ee0a741ad422580fe32f41128237a566154c66f422591c21fa4415894719ce3adc1f1841118a6325caf39226839b0acc035cced0426338497093c500d64d042fa8cbd039a074e0ba960c839b304469f8d631c221cb2035c21319d201664a993c525c21e8c49687150992583405988d70bd64d8c1c2838300b20df415281d314ca04dc2fe925d255a07340354213a78a1f3c67687d919c60e7c0dac727268217dc46c85f505ba005c0cf87930f1e0c940da420f89560a9a032c0650c0106d6a6f854502ae18c20bdc1b500f205ea02cc6eb00b20b243a741ff896e07fa106d341002907fe08b9341004107a61fe93bc822f1f3c66640a18ef6577c2b6407b8b6a1a3c2d187910b1201ec1b780a0820b132409a40f78d8a1af40e5407f80fe07a45d1407f80222e94121807f17322e542f38b9100222e940ff84c9020a4a3402d8b9f172e1c1c37a80f707ca2e240a193d480ff00445d2960d00fd04160088ba5020a132402d8b9f022e2e5a0ffc01100fe2e920fec011174a090c0088ba526822e443e78ba10992016c9c08b9f172e04145ca87070dea2e620f4c0110f962e920c5d5730f4a1bbc090c0990571004600881e9174100465ca8121000202cc0088b99173a13945c8412185fa04840f4960d174104860fe85eb172a07fc5ce877b0b7a07a45d087150f8a07f437587a517321e7c2a88065172617f495288dd11b62a3404a87b7099200945cf878f0cf21a6c0f38b8b27c24e445c68b8706d6051c0904065845e14dc032818b060907fe0f480b3174107f60f48ba126822e545cc8b9104a62e740fac175266d07a63b58b9514ba17d40638b99268223645c8801709ca4cdc5ce41e7a51a1bac1b792cf0b82053c09041c983924c3a00cc01903cd05d600c8174814700640514035803200d200bc019002d058600c81608377006426341b580321a020d1c0191331023600c808c82f700642254173803209f20b4c0190869053e00c8294828f006413841218032053a022c0190089046600c81a28223006485940cd80322d5205dc01911d902ce00c88ea816300644654089803255b203ec019111101be00c858680db0064464406b803222da02fc0191165015e00c887680ab0064423405380322102028c0191075008e00c807c803700643d2801b0a7a14dc29f82f10bfa0614340401b8dda1c543a787490466006c1e288d707e60b6a00dc01905e21bb438a87a500360a6c464855702ed006e17893070e2a4eec376804d00364db41798022804f01941a040238f4a1e642fe88fb086e02ea010c7d9000100660358051004e27ac000806d00de05a40358051036a014c4e7802713d6000400c80572dc6031c4f38021138e148422d91a30c324862010c95b00a60144000806b036a006401389eb018e26fc01180210e4207f40b680b3138614943c9810f095d01460298019004e256c035805700aa0144036806f049227ac4a689cf2b1a5b8c2fb89e713aa271c11f845b1382017c0ff8147136a26f44f881f3278a475c17089d3156d014e00c802712b601ac011802100a627ac04489c7016205b44f793410166270c0d986f2811317cc029c05312b627bc0fa802700d60154011802100da01bc4f580011396175c0b689d50aa2084cb71805f03fe279c4da89bd0c6e1e240f988812e864f14ab989f109fe26e2029c06b00da01bc10680230042256c0b996e313de07d400c802713d600044f389d51382272c37f85c502c61544107929d0a42129c090817b215245744d881090bda0f2c0f44019804e014c00c806f0a9217e4035806d13d60224ac640538032014c013806f0be6090200cc0cd0c4e06ec029806b004600840b680190222046200cc0190042256c011816d0376033420f8f0b0a6a18120ddc61f019b01ac036806f00325634013842e81131f34000401980325924013805300de17dc120405392b602240dd894d13e2014c05889cf06ee5b8c2fb89e7138e051c4ea823f03fe2702058c5f513f5014e4f881bb011201ac036806f00a6)))) (q (q (ReplayFast.packedGroup 6 0x1e67018dd3188600dc6d74071a94a124c3a84049a74a0314432402d82ae00b2021c61f022900e604c807080331da400c4031846602ec171402d82b25a8a014c33701c500160b788370331000e001800503c60fac3d387a512e61f2c019400580063c440f1400380521844001802903220014191914b084644da002c0290bb600a408d800300523c4401880f301e200148ab82110ae21372002c0032b9a457489b800522c2185c014902101ae54b487f80c909f214548ac857f052100169fd8028800700a402481910a4e000c02480f700520de400283cf0001001604e8079040d000e024879506f200a401c80fb009202f45638811043a0364014952d010204e407580cb01920a4c15b802d01820cf43118481000604040d486550af21984092884503f5000e0218005000657aa01cc5f30a2a0124076879500520de4a9680810272143c34885f709f2012c303810108f2040c2bf8481020e108c3ca8191206e00e406d8381091602a44db410782aa1af435a84952cf6166a081c049005254b4040813901d602f41ec847919f233bc091881d1136569c231842b085a250475b4101a34a05e483040fb818a18c2076c0490f2a03b402480bd158e1752076c04906f202f407b80ed0c6103de0248379018a00a2076c511056a03dc11040e992ea3402054c219043a02a4243881081c7475419b911b067a4802067cc4d02c6315205ec0bd005241740bc8611233503064d69174817b012401481910816149c3ca40a9a2de05e48204081a01a05e48844061804a1e4a024c611005100ce1b68d02805300a420f951d006606cca9181591052020420f81b302b220a40db8627152e1214014951d0066181c07583648067425c0bf900c8053107c0d9841f036e04cc20f814b21fe42b4810803301ca02a4092882111aa056441481570306065c0cc8061009200a2054c41f02b220a40a590ff00f202062bc857f13262742024c077043a08648a380492275018630380610b4100a6099841f029643fc856902100660394092881d0102012c0ac8829032e066401c84732aa6121423d89fd22ba2744835850b0b4e47248ef95ad06ea032c01580290e3e0462040c41f02ae060c8569021032e066403b80812276012421084e881030c0c20f814b21fe012c0ac882902ae060c09990ad204200cc01c8f11043202a454b80db10e603ea024c275063e0b8cac9960d0ab500ce080809f02fe038c080809f083e49ec0bf809f0202060c20f80e92a3a43fc19e913f115e0ccca9181d1036606dc0ac88290092201c3138032809305fc19e913f019e0124199809f020200ec40d8c27124209340604033813e2a5c4578081019e02f49f9829313a2080c1ff803304ad0306060916281d303a404f810124f6107a074c09f02020c34080809f083e05fc0c183392a3a43fa071c41f066607440d9927b0296060c87f833d067244fc18682b711c903064e88579246102ae1108e0c8153143c31392e70541029e23485ec81471c6410b874a8143126c011409194020b8a042c953034a1a6c0f383cc810700040d5807e80e7030405540678f4a0484ab9406591b20b7400b403d802e18c200ec2792696479cac087190121001e3218013000e007403f8ced0b9625cc0b7804d007a1e8c032403dad9217b4b49401d800e004c026801d000e004c321803d0bda1794300403d800e0514009401d8f4e001c0098245045e1804003804d002500569fd95190145001e69087d51a46004c9a08007007a019c0ff8dd31cba310c9d58245079206ac1d982ff272d001e00e8007044e1e8ca4782df00ce33b413d8015021206dc29490b4800f004c9a08c5f003a019c676870100e604241df82df291e0f5c00390d480e72e246218c4509b6038c49d81f0802b0054621401d8026007403993410dee083c3004073807a004c00e81ff1ba5007601e8cb900ce33b40398d230dba0074074815d27aa172436e933b126a4f9c651401d99ba129c00e40739a4601cc0338ced0aa2190c4a580130f3e17240419379037e24dc49a8679151a021433d93e11b5d02166518d1d093e4eb467c40838b92083c36987a704ce15443cf8d531a5e020c49a849f1a8a17cc3e98d4a81074cec07140738336004a033cd9500261f646c3934100cd00f6676801300e6172c0b18c8f1a420ba41d3803d125e1f7c0ff8d2280e7004c621820d01d9019e3ea8d96807b4ba491f95bf0151004e6768ccd0b8e110c2a8803d00ce004c5f9899d12e6571c45d4013999a171c22184a50aa2004c033877d048a020c46e88db0fd22a3445e8939273202142ba830f1f3601cc622408392023332039c3c90df24a8201ec1cd00ce01cc3238083117600f46f28c03010b15442e5899c807b020c45d88a3039a01cc323806703aa191401e82e9002609543be84a519da15442e395c9133a1aac0a0856d098a036c187848913521fbc72b9533014e02147bc408399da019ca5c923f25d23794601935b0d6202a2039c0730d62020c97480a11bca300c054c5510b965812050d69b19d9020e03388e701064e64676407380ce01cc2a88cbd182a058c9ad887d0fd2499a039c07300ce239c0419399182a59c443f935a8107217c1748de518060e9cb66407380ce48fc9ad8c0300ce48fc9ad969b1829004e0e680670efa190c31a879f0216004c2a881d915b2) (q (ReplayFast.packedGroup 6 0x91412340d3803e07a44b987d10e55034637c93c302dd033e009860081930c6c3c940c18f460a7205ec01312a502d63d1827a813b04f464f40778026020a032c7d11a4d007e169801e80bf018c09a405991b2004c14181f90c29012602c801380fe074c024801300be00340da80a8809305d49a080491991017e032801380fe074c9a08077013a07d402f801326820fe2058c71901fd02760ba960d19c202a4095809d001a58343d3827b00924d0405885cb1bda06d43e7949a8163003402493c5266e4d04b068c4f18fa332466282cf0212261495690dc813b000404e960d001a042402492dd0fb235f204ec00d0c5a58343d381b7013a4b843dc813b00924b7413d82df01be4d8c05b8428813b020c0db960d0f4e22a486187ff25ba0272037c06f0612467c2b190bc815702ac042d60d010a17aa055d60d251a1bac30381b702de3c742f58047004a02542b7836b02d1028e4958104810b011c1fb9283251a1bac0128095010a1e3a03ec7d112e501de0ba800c80df0c242b0856b218101b69df80771e4901a625b806880731c9401c405f82ea012202ec02300ba23d4178839700da51243d380fd00bd01b6011805d11ea4964077802305e21d443d3878d02d5017603682f100461e9c03783970d8a0f0402e810f065101be4ff806d85e20cbc011806d072e1b141e0805c80db05ec03682f10f4e0612036c2f10f4e4f2409b405fa9320bc43d3816d286a0abc40b80988047008c1b7936502260bc4194805f0cfe008c1b7936502261e9c39d813e80bf01dc3d3867f0e821cec34a81e502ee521a011c0a30876028c17887a702d202c4011805f00da01bc09b855500fa02ac19793a7035e38544bf85b524be0af41ff85f90f1e1fec1aa40ab8f4e081a03ec07d0f1d008e05880230a7217f2051c2f10932028c195832f02b608b401140a38f4e0312040c15300fd01c62cb803e80d317ac024404f8f4e1bdc9619649070a0522023c7a50992020201fc0030f2d00ee06782cf01d1001e72680071ccd007eb098cb8802f055c2b94013802637f2005c793000749ec05c803d00061d0439d8277007a000c39d804d01720a3c2a08017016a1a54249869d003e1a3c29d805b28ba1d1c3a0960d02e6026c20f803b07ae245c874920b22324824277800a80771a5434e803b07a20a1c023963e80771a5412281812c8610e40e381368007000c118803b007a013405c853b02de0e64102403b816a00f400b80030e7e02e4026828f083e01fa001c03d0a82015c00b80b500b600fc70a94bb0136000c958966f007600f405c804d0c0e12c40278069235a46148d79109043e03946de91a100e2030437480d9014602aa034c09b0192026c026860700d210948a3406981ce14bc034912123fa485c06e95ad11f215fc90f40698912109488991f306ca56b42bf91f4809f430c21290dc807f02d401e854100ae005c01d80bd009d00ee04d804d007600fc03490f12b5a16d205ec03d0a82015c02d94ba809f005c04d8833002e026c027821f043608548dd8347238d013e04d801701a612c401e804d00b6181c39380bd01a203040278dc90cc2257c24484832429034e0258a1e809f005c06884b10c0e013c09780c901aa4cba064c42523f5030639395ad00e2013c321847d281502f625891ad143a461483f848901a60cfc99784bd2b5a0c2205ac0b9021d02963c68968810317f4013c6ed004d01e6946960d0bd61cd40b84049aa1212dc05b8049034e01e425b800d266e108c3f294c7010202d405284932c320f3c3188000814b029462c86a11891029605287c120be110c64340b598a63204b678ce4810317840c7819318a6320467281d71fe901e603c8049034e0034a7c81c480f30034a8a404980f2236402480a5010200346248c530212545486140818092027c25b800d083e061c02480a5266e020462c40a9801a1a5a040d63718a5012625b960d0092020405b9036810302dca5a81b720a61ccc39b906920c618bc0d18792809312dc00693370092316c4858d128093012405b81d103d64102024d037016a45ba006c7b9078e1ed4375800d196a1ed43758aa1001a316c024800d03fa1ed437587b9078e4b74550816f1992058c05285cf016e4082024c00d0f6a1bac680400d8f9e01240fe87b9078e2a840b780cf001a02a40fe80798bc2173c670400d80922a8403c800d18bd01e63998737084210948b1915d2296068c89b4049859e02a40fe87b50dd61ee41e38aa1266e1e8c0b7800d010201244b980bd1b8a366c2e786c322a900360fe80790f6a1bac35a92dd1542003205ec64d194502a605492dd022d02a603c92dd1542097c0fe87b50dd61ad4006c7b90bea031c46c800d064602dc2bd8a3c80f301e45cd87d90f6a1bac03c92dd266e30dc5ff8b9b18221ca4612409d8f9e0c1a040c7a307f60ff4177836710a24e94062932303b61d5c100869e80f3000404087b50dd61ee41e392dd15424cdc3d1809d07f601e41778367274a031459c829d2ca902760db87b50dd64b7455087b9013a1e4c1e783230a8e02dc2fc8143083d027604087b925ba2a843d180c526c606dc05b841e80f3009403093a5063604dc2a687d927ba1f4403c40818f6a1ad43e28aa1266e1e8c02481b70f6a1bac3dc83c725ba000401083e9177a466c1f6860f004a465c3ac84990b61) (ReplayFast.packedGroup 6 0x174403a8c728023004446b954e8023235c00780170bee4c342fa8019193e1f1437e8011196a31cc01a8d011a32336467a801f252a322a00fc3a90ef20ba40d84011802e05bc2fa812d02ea005ca3280f903ba007c0ca80108033003c00b930d0bee0b0c01a879b0666269c65a8c731a02346466c823d0372129c3d68d68802f4c342fa88d702ea093ca3282df269a006464f801700fd006698685f505ee4ee49df835a802f5194199803524b604c41c680290ba23402007c5f50e4e031ca30807900324d342fa80c7033e003c0458175064a1e3c39380cd0faa01ac02480611f59003e2fa80c70032067c3e286c50d6a003c03c934d0516005c3c9400f8bea031c39387c50d6a01e4986802d0cb2003c3c98157011100b601681b2803317d406387930bea4c340ba80c700fa18c46e4816f0bee1e9400c93a506d6007c108819500fd006610485a90faa006402c407d8bea031c3f6406d8bea5b7c986806d025101e62fb85f5261a1f5402b80778096016401c802700a61e7c25386da803300e400c814d00ad01c633c8070800f001c0404033800e00ca00ac007002901ce00380ae80df001c0564009800e0022035c00703dd01a600383c280cb001c0434061800e55ea02fc00707a501660038cf680af001c66d4053800e31d2028c0071941013e00385ec8097001c6814049800e33aa021c0071a4500ee0038cb68073001c68d4035800e347a018c00707a900be0038c8c8057001c6654027800e3172012c0071a29007e00383d0803b0b4403f4019800e559a009c0070185003600380010fae1f446914007801a433c003400d91b205bc0068013014e02a2006c01d0032009c009800d006a489407a8007004e00640648090803b001c19187a3018a1e4a006c01d001a004c3ec80770e56449a00ec00d004e01fc009801d1b8e38fc0b18083224d0076006802700fe06ac0749126801b0074003802700fe0064006848f003e1cdc212803b2265007e00c8007001a123c04f8007001a16f4013807f0032004c3d1841b084a1084207803b225644a40d0801f06362094974923f14f237046e38bbb0ade06146dd401d8026020c013801900fe00ec003900f003a009412d9123064e0c8441e40258026008400fc0270032316a00ec027003201fc01d841b2255001e00f8007002601fc0db8019003a02d416883cd25c2009400f8007002601fc0db802700321a14214401d8026254c05a807f0032004c1e68025003e001c0db80cf083e10a43d9801d041e17aa00ec0270032004c00e4025803e001c009807f036e009c00c87a3244a0094989802b0bfe22a403082d080570064013801305be001c03f81b70f464b841e6827b1525009600c8013004e489416f801f000e01fc0db87a327aa08444b6401f803e00bc0b78077004e006400987a325c20b7c07e9429017a0e6c1c3838b05ce5924986813b030a1e4c2fc80010b221e3c1ad94df00861a1402c401f80261e8c2ff80fd02da18044a98061004a491401880990072143400c802700260b7c0db8077003d0076032948e800f004c03f81b700ee009c00c801d000e22341e6816f22f200ec89540078026001c2ff85fd0e42006405b936d009d001e00c8343002602f401280310f6a17ac27380072c2e5164015926c803f00043428614800f02f4012801300320f341a180310f6a17ac26c878f0f46007c19684d3004e001c9dc871b017d001e01380130092090c0034049802610ca018c01900260f3403581b700ee1bc437b87b3294e01ba00fc01900261e8c05b92650dee023c04a96470bfd007601380190f46489405b80310dee4b0c00e8797012a007a013c049251a0f1c009802711ae028c042402780921324946960d0dd6004c3d180cf11f605cc03080270bd5012600c8013251a0f3402480790c01011e495805e806b006497f401f8032004c0ce4019803e006400985fe803f00640099639278a1a5c00f885d154d007e00c80130bfa4f1400c80132c7201fcb2483f7018205bc03b87a30d2e09ec9da88d909f21c8403485eb26da0a1413782bf021a43f4025801f0f261e3c258845506d60da41a780a111c612bc07084c1090a14b200fc07f278a58e40b787a30d2e09ec9da8721002600642f5936d050a236415f842900d213e4b2483f7003e01dc37c8255018e072c0749075201e108403984e305320d3c440401f8032004cb1c93c50d2e011c2f5401980fe03449da963900321dc405a8077002606dc37c83c9003e000401a80510bf2004c01280950f1e15bc11a858d0141014600980010156235a01ac01300021e8c3ec80e9004a235c0f08084803f0f24009801f04f2180400f83eb002606dc028939f01a5007e00981b7019e01442038a3b006a007a028c3fd07f600d6b3382f905f6014a00cc0132c7201f406a93c50d2e155c2f5858f006a1c6c9868019037a014201ad63900fa004c000807f278a1e8c13d86f9012a4ed401280d5036e035c2ab8555006a1e3c34b85eb02de015ca6f8043124a09fc13c84e706964d7c98a40d78f1e05bc00981b70d36126c2b787d901d103563d1813680fb1be400992cf01a2035400987a300fa0ff4133860080fb034403e80d500ee004c0db86f90f461edc04a802506d60da43c780cf04ce028400f81e9117e1caa03ec0d500ee004c0db83fb1476000403e912c81ab))) (q (ReplayFast.packedGroup 5 0x1343e5802d007e19e434a8072805b01343e58ccd0dc6016c67c82c30136165c2d785ad00de051c0a78777012e153c0168c77126e24d411c884f117a09842b681cf0886010468b4039806e235c2fb8383070a00e401f85af0b5a011201cc04d00b602e41a68439026d00de04d802f005205d400b80268067495447392e91202012a017c969007d00a63c68002804f17548c7842523b9008600d802900c2006c01a802f0052014c01b80270472006c01a8705018e008400785f70f1e1e4c1ec805700960d8403b879f094e00cc3468519004a00f435381a7110e001c2134037803600d401082dd0f1e006c01a80210bea016402585530bee015c253800f0f860f6416e802900a61e4c1b082350066146428e803d0056055c37d8037007608f40354037835a019c1b840338cf2006c01a80210bee015c02584a70bea016400783d90052014c382838f00721a3401286d50e72244c48c92cd0fd6597ca64807f031205f4213402f8bea0082014c0290bee00a402585f500b2003c1fa8051002200ec02b851f00fd00a600d80210069006e01b804b006601642a9806d003600ec3cf80b3005224ac012802f00a60ba43be8ddd10f256cc0318038806f012c01980590aa601b42fe801b007601440248053008e00dc01540478a6e011a024c01b052607da019c5f900ae006c01d804b00da02cc0128033005e00a402882ed0f3e0004024807b0aa258743bd9333007100ce46b83d9003600ec025806d05d20e7402480650aa2111c019807e8037013c00d802e809f01fc181806d00ca012400087a50106042402781b721860474a7c80c525c219fc8c783cf011a175200dd2e100a601fc0258715003608a40c5802b0a9a1cb4013406d809202cc026804b004a00ac1a8807124e901ae025806b007500de01b807e80d701fc00480332455015e02b818d00da01ac000406d8fae015a035c05700d6336400c804d0166333c1118cd280d71f5402b40478f4a235c376936d016100b6629802d0f96317c62a80190b921ddc09387b1125e4ba44368c510bee08aa016c7cb18be02cc3ea8c5a805324b4023401f85b221a420b4019877601fa00bc625001500461f9800fa6ce003c46b80350022006400b930d049e0bdc036835a803305bc008c5f70bea4c3400780170f8a235c0ba80192772004437e87a5003e3404639807503da346467a890f19b1007e3d58d01196a1e6c6398d1919b233d411e8637094e007c3fc8c8b023e0c2a00cc5f70195005e2fb80cb261a003c46b8175006a004400b809d18e600643d7841b23dd006664f8d19053e32d200bd30d001e235c6808175006a0044127807f0416) (q (ReplayFast.packedGroup 4 0x4c0048cf5006a327c33b8cb50bee015c0088019001634642188d1303be3402005ccb5002231cc67a81f3121e3402004c013001e0f6403f8035003206b42fb892b196a015c639823d03863402003c0350bc601fa002c0130007005c001809b005e00a40b080268007000c0038005007e16bc2d68147029e00c442883f7001e00aa002c0170006001c34d8747007a16bc0a3805e8007002c001803f0b5e06ca001c0030016001c02680b90e7a02ec147815100fe00240ba80048017000c005803f0e8e00f2005c003000e013404d805b017216bc30e85ad028e053c03491930822108c90191ff07ee08c40dd83670692286409b801527920072001c00b082e0294001400b8126001c04d80290012008a003c01f0052001c00d8792800f007c014869d0d36009420b80070dde091414681110015001e00f8029004a026c003802382ea47a421091fe803f009402680b9007e187400d875100aa29fc011801f082e072403f80b70501006e30e85af004a026c015801b125a006402e862526261cc48c9402b8b5e16b40a7804d00b601bc0158019005900ae021802b00660162012c04d00b600dc01c803b008600ac02c8025007e16bc2d6806f029e00ce02983e50e1e1bd402540258076013401580390cf21a54012803300dd00ee01c80370736) (ReplayFast.packedGroup 1 0x287d50fae000c000400580420012001c003000d0016002800c800f33a401a87d7000200d400387cb0bea3482003c07f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37302 : (runProg 6 (evenMask 217) (s37302,get4 s37302 0) p37302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h72 h78 h79 h96 h106 h109 h111 h122 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37302 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z6740,(R u1 Z5 1)⟩,⟨Z961,Z4130,Z7701,Z961⟩,⟨(R Z1605 u79 79),(R Z4847 u78 78),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z5703,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3613,Z6959,(R u1 Z176 1)⟩,⟨Z1120,Z4342,Z1120,Z1120⟩,⟨(R u4 Z1833 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z5982,Z2673,Z2673⟩⟩,⟨⟨Z440,Z3800,Z7190,Z440⟩,⟨Z1282,(R Z4564 u106 106),Z1282,Z1282⟩,⟨(R Z2003 u47 47),(R (R (R Z5032 u15 15) u79 79) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z6246,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z658,(R (R Z4012 u78 78) u106 106),Z7428,Z658⟩,⟨Z1473,Z4730,Z1473,Z1473⟩,⟨(R Z2210 u47 47),(R Z5380 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3010 57),Z6462,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3430,Z6775,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4182,Z7833,(R u4 Z990 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z4877 u78 78) u109 109),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u111 Z2484 111),(R Z5772 u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z242,Z3651,Z7058,Z242⟩,⟨Z1153,Z4396,Z1153,Z1153⟩,⟨Z1871,(R (R Z4964 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6050,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3839,Z7288,(R Z514 u15 15)⟩,⟨Z1325,Z4596,Z1325,Z1325⟩,⟨Z2038,(R (R Z5053 u15 15) u79 79),Z2038,Z2038⟩,⟨(R u117 Z2846 117),Z6308,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z676,(R Z4042 u78 78),Z7464,Z676⟩,⟨(R u32 Z1503 32),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2267 u60 60),(R Z5472 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6518,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,Z6802,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z4246,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1720,(R Z4899 u78 78),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5821 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z304,Z3713,Z7077,Z304⟩,⟨Z1181,Z4486,Z1181,Z1181⟩,⟨Z1939,(R (R (R Z4994 u15 15) u79 79) u109 109),Z1939,Z1939⟩,⟨(R u117 Z2743 117),Z6114,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3882,Z7332,(R u4 Z561 4)⟩,⟨Z1355,Z4650,Z1355,Z1355⟩,⟨Z2073,(R Z5156 u106 106),Z2073,Z2073⟩,⟨Z2897,Z6360,Z2897,Z2897⟩⟩,⟨⟨Z833,(R (R Z4068 u15 15) u79 79),Z7555,Z833⟩,⟨Z1519,(R Z4778 u78 78),Z1519,Z1519⟩,⟨Z2350,(R Z5562 u109 109),Z2350,Z2350⟩,⟨(R Z3237 u47 47),Z6582,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,Z6865,(R u4 Z154 4)⟩,⟨Z1098,Z4297,Z1098,Z1098⟩,⟨Z1789,(R (R Z4921 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2613,Z5853,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z353 4),Z3741,Z7124,(R u4 Z353 4)⟩,⟨(R (R Z1233 u72 72) u96 96),Z4518,(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1965,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6176,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z608,(R Z3984 u78 78),Z7388,Z608⟩,⟨Z1394,Z4680,Z1394,Z1394⟩,⟨Z2147,Z5257,Z2147,Z2147⟩,⟨(R u57 Z2927 57),Z6416,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z908,(R (R Z4101 u15 15) u79 79),Z7644,Z908⟩,⟨(R u32 Z1558 32),(R (R Z4803 u78 78) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2366,(R Z5668 u106 106),Z2366,Z2366⟩,⟨Z3321,Z6666,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,Z6746,(R u1 Z9 1)⟩,⟨Z968,Z4142,Z7750,Z968⟩,⟨(R u32 Z1612 32),(R (R Z4859 u78 78) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2465,(R Z5730 u109 109),Z2465,Z2465⟩⟩,⟨⟨(R u1 Z188 1),Z3619,Z6976,(R u1 Z188 1)⟩,⟨Z1124,Z4354,Z1124,Z1124⟩,⟨(R u4 Z1838 4),(R (R Z4947 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2692 u60 60),Z5998,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z459,Z3806,Z7198,Z459⟩,⟨Z1299,(R Z4573 u106 106),Z1299,Z1299⟩,⟨(R u111 Z2008 111),(R (R Z5037 u15 15) u79 79),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2818 53),Z6262,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z662,(R (R Z4017 u78 78) u109 109),Z7434,Z662⟩,⟨Z1478,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1478,Z1478⟩,⟨(R u111 Z2220 111),Z5406,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3014 57),Z6474,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z6781,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4188,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u1 Z1663 1),(R (R Z4882 u78 78) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z5782 u106 106),Z2491,Z2491⟩⟩,⟨⟨Z250,Z3677,Z7062,Z250⟩,⟨Z1160,Z4406,Z1160,Z1160⟩,⟨(R u53 Z1891 53),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2725 53),Z6060,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z535,Z3861,Z7296,Z535⟩,⟨(R Z1336 u122 122),Z4620,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2051,Z5072,Z2051,Z2051⟩,⟨Z2865,Z6316,Z2865,Z2865⟩⟩,⟨⟨(R u32 Z772 32),(R Z4047 u78 78),Z7475,(R u32 Z772 32)⟩,⟨Z1507,(R Z4753 u78 78),Z1507,Z1507⟩,⟨(R u124 Z2276 124),Z5493,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3158,Z6538,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3527,Z6818,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z4257,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1736,(R (R Z4905 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2579,(R Z5830 u109 109),Z2579,Z2579⟩⟩,⟨⟨(R (R Z329 u72 72) u79 79),Z3722,Z7087,(R (R Z329 u72 72) u79 79)⟩,⟨(R u32 Z1187 32),Z4494,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1947,(R (R Z4998 u15 15) u79 79),Z1947,Z1947⟩,⟨(R u117 Z2748 117),Z6128,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3889,Z7341,(R u68 Z574 68)⟩,⟨Z1368,Z4658,Z1368,Z1368⟩,⟨(R Z2081 u72 72),Z5176,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z2906 u128 128),Z6370,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7579,(R u65 Z849 65)⟩,⟨Z1535,(R Z4785 u78 78),Z1535,Z1535⟩,⟨Z2354,Z5570,Z2354,Z2354⟩,⟨(R u64 Z3267 64),Z6606,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3575,Z6879,(R u68 Z159 68)⟩,⟨Z1103,Z4309,Z1103,Z1103⟩,⟨Z1808,(R (R Z4926 u15 15) u79 79),Z1808,Z1808⟩,⟨Z2635,Z5862,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z396 1),Z3776,Z7133,(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z4528,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1969,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1969,Z1969⟩,⟨(R u117 Z2780 117),Z6194,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z621 u15 15),(R Z3990 u78 78),Z7401,(R Z621 u15 15)⟩,⟨(R u124 Z1429 124),Z4690,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2152,Z5294,Z2152,Z2152⟩,⟨(R u121 Z2940 121),Z6426,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z915,(R (R Z4106 u15 15) u79 79),Z7648,Z915⟩,⟨Z1566,(R Z4812 u78 78),Z1566,Z1566⟩,⟨(R (R Z2395 u106 106) u109 109),Z5679,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3337,Z6716,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z6766,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4157 u109 109),Z7799,(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z4864 u78 78) u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2469,(R Z5757 u106 106),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z208 65),Z3635,Z7038,(R u65 Z208 65)⟩,⟨Z1128,Z4368,Z1128,Z1128⟩,⟨(R u68 Z1854 68),(R (R Z4952 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6010,Z2698,Z2698⟩⟩,⟨⟨Z466,Z3826,Z7232,Z466⟩,⟨Z1308,(R Z4584 u106 106),Z1308,Z1308⟩,⟨Z2013,(R (R Z5042 u15 15) u79 79),Z2013,Z2013⟩,⟨(R u53 Z2822 53),Z6280,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z666,(R Z4024 u78 78),Z7447,Z666⟩,⟨Z1495,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1495,Z1495⟩,⟨(R u111 Z2228 111),Z5411,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6494,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z6785,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z4206,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R Z4887 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),(R Z5794 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z3684,Z7068,(R (R Z275 u72 72) u78 78)⟩,⟨Z1165,Z4420,Z1165,Z1165⟩,⟨(R u117 Z1909 117),(R (R Z4973 u15 15) u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z6078,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3874,Z7300,(R Z544 u79 79)⟩,⟨(R Z1340 u122 122),(R Z4626 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2055,Z5108,Z2055,Z2055⟩,⟨(R u64 Z2876 64),Z6326,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4052 u15 15) u79 79),Z7490,(R Z780 u15 15)⟩,⟨(R u32 Z1511 32),(R Z4761 u78 78),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2290 u106 106),Z5508,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3183,Z6548,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3533,Z6823,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z4266,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1761,(R (R Z4910 u15 15) u79 79),Z1761,Z1761⟩,⟨Z2583,Z5839,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z339 4),Z3729,Z7099,(R u4 Z339 4)⟩,⟨Z1205,Z4506,Z1205,Z1205⟩,⟨Z1952,(R (R Z5003 u15 15) u79 79),Z1952,Z1952⟩,⟨(R u117 Z2752 117),Z6140,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3907,Z7358,(R u68 Z583 68)⟩,⟨Z1373,Z4669,Z1373,Z1373⟩,⟨(R u57 Z2089 57),Z5186,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2910 u128 128),Z6382,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z869,(R (R (R Z4089 u15 15) u79 79) u109 109),Z7597,Z869⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4793 u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2358,Z5579,Z2358,Z2358⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6630,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3585,Z6902,(R u68 Z165 68)⟩,⟨Z1108,Z4322,Z1108,Z1108⟩,⟨Z1816,(R (R Z4930 u15 15) u79 79),Z1816,Z1816⟩,⟨(R Z2660 u123 123),Z5927,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),Z3783,Z7148,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z4550,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1973,(R (R Z5022 u15 15) u79 79),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6208,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z3996 u78 78),Z7411,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1441 u96 96),Z4702,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2159,Z5309,Z2159,Z2159⟩,⟨(R u121 Z2944 121),Z6442,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z930,(R (R Z4116 u15 15) u79 79),Z7661,Z930⟩,⟨Z1592,(R Z4821 u78 78),Z1592,Z1592⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5686 u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3352,Z6732,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,Z6770,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4166,Z7818,(R u4 Z984 4)⟩,⟨(R u32 Z1620 32),(R Z4871 u78 78),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2473 64),(R (R Z5764 u106 106) u109 109),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3644,Z7053,(R u65 Z218 65)⟩,⟨Z1135,(R Z4382 u106 106),Z1135,Z1135⟩,⟨(R u68 Z1862 68),(R (R Z4957 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2707 124),Z6034,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z490 u106 106),Z3832,Z7253,(R Z490 u106 106)⟩,⟨Z1314,(R Z4588 u106 106),Z1314,Z1314⟩,⟨Z2030,(R (R Z5047 u15 15) u79 79),Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6300,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z670,(R Z4030 u78 78),Z7456,Z670⟩,⟨Z1499,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),Z1499,Z1499⟩,⟨Z2243,Z5429,Z2243,Z2243⟩,⟨Z3105,Z6502,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3489,Z6791,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z4228,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1703 65),(R Z4892 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5810,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z281,Z3696,Z7072,Z281⟩,⟨Z1174,(R Z4476 u106 106),Z1174,Z1174⟩,⟨Z1925,(R (R Z4978 u15 15) u79 79),Z1925,Z1925⟩,⟨(R u117 Z2739 117),Z6094,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3878,Z7305,(R u4 Z554 4)⟩,⟨Z1347,(R Z4642 u109 109),Z1347,Z1347⟩,⟨Z2062,Z5146,Z2062,Z2062⟩,⟨Z2882,Z6342,Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R (R Z4060 u15 15) u79 79),Z7506,(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u32 Z1515 32),(R Z4768 u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2320,(R Z5550 u106 106),Z2320,Z2320⟩,⟨(R (R Z3207 u122 122) u128 128),Z6562,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3539,Z6840,(R u4 Z144 4)⟩,⟨Z1082,(R Z4282 u109 109),Z1082,Z1082⟩,⟨Z1765,(R (R Z4915 u15 15) u79 79),Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z5846,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),Z3735,Z7110,(R u4 Z346 4)⟩,⟨Z1221,Z4511,Z1221,Z1221⟩,⟨Z1959,(R (R Z5008 u15 15) u79 79),Z1959,Z1959⟩,⟨(R u53 Z2756 53),Z6154,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z3974 u15 15) u78 78) u79 79),Z7379,(R u68 Z590 68)⟩,⟨(R Z1389 u123 123),Z4674,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5208,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2918 57),Z6406,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z885,(R (R Z4095 u15 15) u79 79),Z7633,Z885⟩,⟨Z1553,(R Z4798 u78 78),Z1553,Z1553⟩,⟨Z2362,Z5662,Z2362,Z2362⟩,⟨(R u64 (R u32 Z3284 32) 64),Z6638,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,Z6928,(R u68 Z172 68)⟩,⟨Z1116,Z4336,Z1116,Z1116⟩,⟨(R u4 Z1825 4),(R (R Z4937 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z5966,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),Z3789,Z7163,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z4557 u106 106) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1977,(R (R Z5028 u15 15) u79 79),Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6226,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z654,(R Z4008 u78 78),Z7424,Z654⟩,⟨Z1469,Z4714,Z1469,Z1469⟩,⟨Z2189,Z5322,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6455,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z941,Z4122,Z7676,Z941⟩,⟨(R Z1601 u96 96),(R (R Z4841 u78 78) u109 109),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2444 111),Z5692,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3359,Z6736,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z6742,(R u1 Z6 1)⟩,⟨Z964,Z4134,Z7737,Z964⟩,⟨(R u32 Z1608 32),(R Z4848 u78 78),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5704,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3614,Z6964,(R u1 Z180 1)⟩,⟨Z1121,Z4344,Z1121,Z1121⟩,⟨(R u4 Z1834 4),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z5986,Z2678,Z2678⟩⟩,⟨⟨Z450,Z3801,Z7191,Z450⟩,⟨Z1288,(R Z4565 u106 106),Z1288,Z1288⟩,⟨Z2004,(R (R (R Z5034 u15 15) u79 79) u109 109),Z2004,Z2004⟩,⟨(R u53 Z2809 53),Z6250,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z659,(R Z4013 u78 78),Z7429,Z659⟩,⟨Z1474,Z4731,Z1474,Z1474⟩,⟨(R Z2215 u47 47),(R Z5381 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z6464,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,Z6777,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4184,Z7838,(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z4878 u78 78) u109 109),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u111 Z2485 111),(R Z5773 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z243,Z3671,Z7059,Z243⟩,⟨Z1156,Z4397,Z1156,Z1156⟩,⟨(R u53 Z1874 53),(R (R Z4965 u15 15) u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),Z6052,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3840,Z7293,(R Z515 u15 15)⟩,⟨Z1326,Z4597,Z1326,Z1326⟩,⟨Z2040,(R (R Z5056 u15 15) u79 79),Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6310,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z677,(R Z4044 u78 78),Z7468,Z677⟩,⟨(R u32 Z1504 32),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2268 u60 60),Z5480,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6520,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3501,Z6806,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z4248,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1729,(R Z4900 u78 78),Z1729,Z1729⟩,⟨Z2560,(R Z5822 u109 109),Z2560,Z2560⟩⟩,⟨⟨(R Z306 u15 15),Z3715,Z7078,(R Z306 u15 15)⟩,⟨Z1182,Z4488,Z1182,Z1182⟩,⟨Z1942,(R (R Z4995 u15 15) u79 79),Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z6118,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3883,Z7333,(R u4 Z563 4)⟩,⟨Z1358,Z4652,Z1358,Z1358⟩,⟨(R Z2078 u72 72),Z5163,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z2898,Z6362,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4076 u15 15) u79 79),Z7568,(R u65 Z840 65)⟩,⟨Z1520,(R Z4780 u78 78),Z1520,Z1520⟩,⟨Z2351,(R Z5564 u109 109),Z2351,Z2351⟩,⟨(R u111 Z3257 111),Z6588,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,Z6870,(R u4 Z155 4)⟩,⟨Z1100,Z4298,Z1100,Z1100⟩,⟨Z1790,(R (R Z4922 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2622,Z5855,Z2622,Z2622⟩⟩,⟨⟨Z387,Z3756,Z7129,Z387⟩,⟨(R (R Z1234 u72 72) u96 96),Z4520,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z1966,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6182,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z609,(R Z3985 u78 78),Z7393,Z609⟩,⟨(R u32 Z1395 32),Z4686,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2149,(R Z5273 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2928 57),Z6418,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z911,(R (R Z4102 u15 15) u79 79),Z7645,Z911⟩,⟨(R u32 Z1560 32),(R (R Z4805 u78 78) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2367,(R Z5670 u106 106),Z2367,Z2367⟩,⟨Z3327,Z6674,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,Z6749,(R u1 Z11 1)⟩,⟨Z969,(R Z4149 u106 106),Z7759,Z969⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u64 Z2466 64),Z5737,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3620,Z6978,(R u65 Z202 65)⟩,⟨Z1125,Z4362,Z1125,Z1125⟩,⟨(R u68 Z1848 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z6000,Z2693,Z2693⟩⟩,⟨⟨Z461,Z3808,Z7200,Z461⟩,⟨Z1300,(R Z4574 u106 106),Z1300,Z1300⟩,⟨Z2010,(R (R Z5038 u15 15) u79 79),Z2010,Z2010⟩,⟨(R u53 Z2819 53),Z6270,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z663,(R (R Z4018 u78 78) u109 109),Z7435,Z663⟩,⟨Z1479,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1479,Z1479⟩,⟨(R u111 Z2222 111),Z5407,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3015 57),Z6478,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z6782,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4190,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u1 Z1672 1),(R Z4883 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,(R Z5784 u106 106),Z2493,Z2493⟩⟩,⟨⟨Z251,Z3679,Z7063,Z251⟩,⟨Z1161,Z4414,Z1161,Z1161⟩,⟨(R u117 Z1900 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),Z6064,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3866,Z7297,(R Z540 u79 79)⟩,⟨(R Z1337 u122 122),(R Z4622 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2052,Z5074,Z2052,Z2052⟩,⟨Z2869,Z6318,Z2869,Z2869⟩⟩,⟨⟨(R u32 Z774 32),(R Z4048 u78 78),Z7477,(R u32 Z774 32)⟩,⟨Z1508,(R Z4754 u78 78),Z1508,Z1508⟩,⟨(R u124 Z2278 124),Z5494,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u64 Z3172 64),Z6542,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3528,Z6819,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z4258,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1738,(R (R Z4906 u15 15) u79 79),Z1738,Z1738⟩,⟨Z2580,(R Z5833 u109 109),Z2580,Z2580⟩⟩,⟨⟨(R (R Z332 u72 72) u79 79),Z3725,Z7091,(R (R Z332 u72 72) u79 79)⟩,⟨(R u32 Z1190 32),Z4497,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1948,(R (R Z5000 u15 15) u79 79),Z1948,Z1948⟩,⟨(R u117 Z2749 117),Z6130,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3894 u78 78),Z7349,(R u68 Z577 68)⟩,⟨Z1369,Z4660,Z1369,Z1369⟩,⟨(R Z2082 u72 72),Z5177,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2907 u128 128),Z6372,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7580,(R u65 Z851 65)⟩,⟨Z1544,(R (R Z4789 u78 78) u106 106),Z1544,Z1544⟩,⟨Z2355,Z5571,Z2355,Z2355⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6610,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,Z6886,(R u68 Z161 68)⟩,⟨Z1104,Z4310,Z1104,Z1104⟩,⟨Z1813,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1813,Z1813⟩,⟨Z2639,Z5865,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3778,Z7135,(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z4529,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1970,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1970,Z1970⟩,⟨(R u117 Z2781 117),Z6196,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z3992 u78 78),Z7402,(R (R Z646 u78 78) u79 79)⟩,⟨(R u124 Z1430 124),Z4692,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2154,Z5297,Z2154,Z2154⟩,⟨(R u121 Z2941 121),Z6428,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z916,(R (R Z4108 u15 15) u79 79),Z7650,Z916⟩,⟨Z1568,(R Z4815 u78 78),Z1568,Z1568⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5680 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3339,Z6719,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,Z6767,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4158 u109 109),Z7806,(R u4 Z978 4)⟩,⟨(R u32 Z1617 32),(R (R Z4866 u78 78) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2470 64),(R Z5759 u106 106),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3637,Z7042,(R u65 Z212 65)⟩,⟨Z1129,Z4373,Z1129,Z1129⟩,⟨(R u68 Z1857 68),(R (R Z4954 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,Z6014,Z2699,Z2699⟩⟩,⟨⟨Z469,Z3827,Z7234,Z469⟩,⟨Z1310,(R Z4585 u106 106),Z1310,Z1310⟩,⟨(R u111 Z2018 111),(R (R Z5043 u15 15) u79 79),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2833 117),Z6286,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z667,(R Z4025 u78 78),Z7449,Z667⟩,⟨Z1496,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1496,Z1496⟩,⟨(R u111 Z2233 111),Z5413,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6496,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3477,Z6787,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4214 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1694 65),(R Z4888 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z5800,Z2507,Z2507⟩⟩,⟨⟨(R (R Z276 u72 72) u78 78),Z3690,Z7069,(R (R Z276 u72 72) u78 78)⟩,⟨Z1166,Z4470,Z1166,Z1166⟩,⟨(R u117 Z1913 117),(R (R Z4974 u15 15) u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6082,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z546,Z3875,Z7301,Z546⟩,⟨Z1341,(R Z4630 u109 109),Z1341,Z1341⟩,⟨Z2056,Z5114,Z2056,Z2056⟩,⟨(R u64 Z2877 64),Z6330,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),(R (R Z4054 u15 15) u79 79),Z7492,(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1512 32),(R Z4764 u78 78),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2316 u47 47),Z5531,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3204,Z6550,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3534,Z6825,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,(R Z4273 u106 106),Z1070,Z1070⟩,⟨(R Z1762 u106 106),(R (R (R Z4911 u15 15) u79 79) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,Z5841,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z340 4),Z3730,Z7107,(R u4 Z340 4)⟩,⟨Z1209,Z4508,Z1209,Z1209⟩,⟨Z1954,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1954,Z1954⟩,⟨Z2753,Z6142,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z586 68),Z3926,Z7364,(R u68 Z586 68)⟩,⟨Z1375,Z4670,Z1375,Z1375⟩,⟨(R u57 Z2095 57),Z5189,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2911 u128 128),Z6386,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z877,(R (R (R Z4090 u15 15) u79 79) u109 109),Z7598,Z877⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4794 u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2359,Z5583,Z2359,Z2359⟩,⟨(R u64 Z3278 64),Z6632,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3586,Z6913,(R u68 Z166 68)⟩,⟨Z1110,Z4328,Z1110,Z1110⟩,⟨Z1817,(R (R Z4933 u15 15) u79 79),Z1817,Z1817⟩,⟨(R Z2661 u123 123),Z5954,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z3784,Z7154,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z4552,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1974,(R (R Z5024 u15 15) u79 79),Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6210,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4001 u78 78),Z7412,(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,Z4704,Z1447,Z1447⟩,⟨Z2160,Z5312,Z2160,Z2160⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6450,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z935,(R (R Z4118 u15 15) u79 79),Z7663,Z935⟩,⟨Z1594,(R Z4825 u78 78),Z1594,Z1594⟩,⟨(R u111 Z2432 111),Z5687,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3353,Z6733,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,Z6772,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4170,Z7821,(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z4872 u78 78),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2474 64),(R (R Z5766 u106 106) u109 109),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3645,Z7055,(R u65 Z219 65)⟩,⟨Z1137,(R Z4389 u109 109),Z1137,Z1137⟩,⟨(R u68 Z1863 68),(R (R (R Z4958 u15 15) u79 79) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2709 124),Z6036,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3833,Z7261,(R (R Z491 u78 78) u106 106)⟩,⟨Z1315,(R Z4589 u109 109),Z1315,Z1315⟩,⟨Z2032,(R (R Z5049 u15 15) u79 79),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6302,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z671,(R Z4032 u78 78),Z7457,Z671⟩,⟨Z1500,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1500,Z1500⟩,⟨Z2264,Z5430,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6508,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,Z6794,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4230,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1706,(R Z4893 u78 78),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5813,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z291,Z3707,Z7073,Z291⟩,⟨Z1177,Z4478,Z1177,Z1177⟩,⟨Z1931,(R (R Z4991 u15 15) u79 79),Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z6102,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3879,Z7316,(R u4 Z555 4)⟩,⟨Z1348,(R Z4644 u109 109),Z1348,Z1348⟩,⟨Z2064,(R (R Z5149 u106 106) u109 109),Z2064,Z2064⟩,⟨Z2891,Z6350,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R (R Z4062 u15 15) u79 79),Z7508,(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨(R u32 Z1516 32),(R Z4769 u78 78),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2321 u47 47),Z5555,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3208 u128 128),Z6564,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3540,Z6844,(R u4 Z150 4)⟩,⟨Z1088,Z4286,Z1088,Z1088⟩,⟨Z1782,(R (R Z4917 u15 15) u79 79),Z1782,Z1782⟩,⟨(R Z2608 u122 122),Z5848,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u4 Z347 4),Z3737,Z7112,(R u4 Z347 4)⟩,⟨(R (R Z1229 u72 72) u96 96),Z4512,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1961,(R (R Z5010 u15 15) u79 79),Z1961,Z1961⟩,⟨(R u53 Z2757 53),Z6162,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7383,(R u68 Z592 68)⟩,⟨(R Z1390 u123 123),Z4676,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2138,(R Z5212 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2920 57),Z6410,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z887,(R (R Z4096 u15 15) u79 79),Z7634,Z887⟩,⟨(R u32 Z1554 32),(R Z4799 u78 78),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2363,(R Z5663 u106 106),Z2363,Z2363⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6646,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3594,Z6934,(R u68 Z173 68)⟩,⟨Z1117,(R Z4337 u109 109),Z1117,Z1117⟩,⟨(R u4 Z1827 4),(R (R Z4938 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z5970,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z430 65),Z3792,Z7168,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z4558 u106 106) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1984,(R (R (R Z5029 u15 15) u79 79) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2789 117),Z6234,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z655,(R (R Z4009 u78 78) u106 106),Z7425,Z655⟩,⟨Z1470,Z4716,Z1470,Z1470⟩,⟨Z2191,Z5326,Z2191,Z2191⟩,⟨(R u57 Z2954 57),Z6456,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z942,Z4124,Z7678,Z942⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z4842 u78 78),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u111 (R Z2448 u109 109) 111),Z5696,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3373,Z6737,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z6743,(R u1 Z7 1)⟩,⟨Z966,Z4136,Z7743,Z966⟩,⟨(R u32 Z1609 32),(R (R Z4849 u78 78) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z5707,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩⟩,⟨⟨(R u1 Z181 1),Z3616,Z6967,(R u1 Z181 1)⟩,⟨Z1122,Z4346,Z1122,Z1122⟩,⟨(R u4 Z1836 4),(R (R Z4945 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2690 u60 60),Z5990,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z452,Z3803,Z7195,Z452⟩,⟨Z1290,(R Z4566 u106 106),Z1290,Z1290⟩,⟨(R u111 Z2005 111),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2810 53),Z6254,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z660,(R Z4014 u78 78),Z7430,Z660⟩,⟨Z1475,Z4732,Z1475,Z1475⟩,⟨(R u111 Z2216 111),Z5388,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3012 57),Z6466,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3451,Z6779,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4185,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z4879 u78 78) u109 109),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u111 Z2487 111),(R Z5777 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z248,Z3674,Z7060,Z248⟩,⟨Z1157,Z4398,Z1157,Z1157⟩,⟨(R u53 Z1879 53),(R (R Z4967 u15 15) u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2723 53),Z6054,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z517,Z3841,Z7294,Z517⟩,⟨Z1328,Z4598,Z1328,Z1328⟩,⟨Z2044,Z5061,Z2044,Z2044⟩,⟨(R u117 Z2848 117),Z6312,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z678,(R Z4045 u78 78),Z7470,Z678⟩,⟨Z1505,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1505,Z1505⟩,⟨(R u124 Z2274 124),(R Z5487 u109 109),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6526,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3503,Z6807,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z4250,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1734,(R Z4903 u78 78),Z1734,Z1734⟩,⟨Z2573,(R Z5826 u109 109),Z2573,Z2573⟩⟩,⟨⟨Z323,Z3719,Z7080,Z323⟩,⟨(R u32 Z1184 32),Z4489,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1945,(R (R Z4996 u15 15) u79 79),Z1945,Z1945⟩,⟨(R u117 Z2745 117),Z6122,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3884,Z7337,(R u4 Z564 4)⟩,⟨Z1359,Z4654,Z1359,Z1359⟩,⟨(R Z2079 u72 72),Z5164,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z2901,Z6364,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4077 u15 15) u79 79),Z7571,(R u65 Z843 65)⟩,⟨Z1531,(R Z4783 u78 78),Z1531,Z1531⟩,⟨Z2352,(R Z5565 u109 109),Z2352,Z2352⟩,⟨(R (R Z3259 u123 123) u128 128),Z6594,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3569,Z6872,(R u4 Z157 4)⟩,⟨Z1101,Z4306,Z1101,Z1101⟩,⟨Z1796,(R (R Z4923 u15 15) u79 79),Z1796,Z1796⟩,⟨Z2623,Z5856,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3763,Z7131,(R u1 Z389 1)⟩,⟨Z1235,(R Z4522 u109 109),Z1235,Z1235⟩,⟨Z1967,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1967,Z1967⟩,⟨(R u53 Z2762 53),Z6186,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z618,(R Z3986 u78 78),Z7398,Z618⟩,⟨(R Z1418 u60 60),Z4688,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2150,(R Z5276 u106 106),Z2150,Z2150⟩,⟨(R u57 Z2929 57),Z6422,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z913,(R (R Z4103 u15 15) u79 79),Z7646,Z913⟩,⟨(R u32 Z1562 32),(R Z4806 u78 78),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2368,(R Z5671 u106 106),Z2368,Z2368⟩,⟨Z3331,Z6682,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z6760,(R u1 Z12 1)⟩,⟨Z970,(R Z4150 u106 106),Z7764,Z970⟩,⟨(R u32 Z1614 32),(R (R Z4861 u78 78) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2467,Z5739,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z206 65),Z3632,Z7005,(R u65 Z206 65)⟩,⟨Z1126,Z4364,Z1126,Z1126⟩,⟨(R u68 Z1851 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2694 124),Z6002,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z462,Z3809,Z7223,Z462⟩,⟨Z1302,(R Z4576 u106 106),Z1302,Z1302⟩,⟨(R u111 Z2011 111),(R (R Z5040 u15 15) u79 79),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z664,(R (R Z4020 u78 78) u109 109),Z7438,Z664⟩,⟨Z1485,(R (R (R Z4736 u15 15) u78 78) u79 79),Z1485,Z1485⟩,⟨Z2224,Z5408,Z2224,Z2224⟩,⟨(R u124 Z3098 124),Z6480,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,Z6783,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4194,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1674 1),(R Z4884 u78 78),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,(R Z5785 u106 106),Z2495,Z2495⟩⟩,⟨⟨Z254,Z3682,Z7064,Z254⟩,⟨Z1163,Z4416,Z1163,Z1163⟩,⟨(R u117 Z1903 117),(R (R (R Z4971 u15 15) u79 79) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),Z6070,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3868,Z7298,(R Z541 u79 79)⟩,⟨(R Z1338 u122 122),(R Z4624 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2053,Z5087,Z2053,Z2053⟩,⟨Z2871,Z6322,Z2871,Z2871⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4049 u15 15) u79 79),Z7479,(R u32 Z777 32)⟩,⟨Z1509,(R (R Z4758 u78 78) u106 106),Z1509,Z1509⟩,⟨(R u124 Z2285 124),Z5498,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3173 64),Z6544,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3530,Z6820,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z4260,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1744,(R (R Z4907 u15 15) u79 79),Z1744,Z1744⟩,⟨Z2581,(R Z5834 u109 109),Z2581,Z2581⟩⟩,⟨⟨(R Z333 u79 79),Z3726,Z7095,(R Z333 u79 79)⟩,⟨(R u32 Z1191 32),Z4498,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1949,(R (R Z5001 u15 15) u79 79),Z1949,Z1949⟩,⟨(R u117 Z2750 117),Z6134,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3898 u15 15) u79 79),Z7355,(R u68 Z580 68)⟩,⟨Z1370,Z4666,Z1370,Z1370⟩,⟨Z2083,Z5182,Z2083,Z2083⟩,⟨Z2908,Z6374,Z2908,Z2908⟩⟩,⟨⟨Z859,(R (R Z4086 u15 15) u79 79),Z7584,Z859⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4791 u78 78) u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2356,Z5575,Z2356,Z2356⟩,⟨(R u64 Z3272 64),Z6614,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3579,Z6889,(R u68 Z162 68)⟩,⟨Z1105,Z4311,Z1105,Z1105⟩,⟨Z1814,(R (R Z4928 u15 15) u79 79),Z1814,Z1814⟩,⟨Z2649,Z5868,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z415 65),Z3780,Z7139,(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z4546,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1971,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z6202,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z3993 u78 78),Z7405,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u124 Z1435 124),Z4694,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2157,Z5302,Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z6430,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z917,(R (R Z4113 u15 15) u79 79),Z7655,Z917⟩,⟨Z1571,(R (R Z4816 u78 78) u106 106),Z1571,Z1571⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5683 u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3420,Z6768,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4162,Z7808,(R u4 Z980 4)⟩,⟨(R u32 Z1618 32),(R (R Z4867 u78 78) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2471 64),(R (R Z5761 u106 106) u109 109),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3641,Z7048,(R u65 Z213 65)⟩,⟨Z1130,Z4374,Z1130,Z1130⟩,⟨(R u68 Z1859 68),(R (R Z4955 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2703 124),Z6016,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z487 u78 78),Z3828,Z7236,(R Z487 u78 78)⟩,⟨Z1311,(R Z4586 u106 106),Z1311,Z1311⟩,⟨(R u111 Z2021 111),(R (R Z5045 u15 15) u79 79),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2834 117),Z6294,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z668,(R Z4026 u78 78),Z7451,Z668⟩,⟨Z1497,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z1497,Z1497⟩,⟨(R Z2239 u123 123),Z5414,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6498,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3481,Z6788,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4222 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1698 65),(R Z4889 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5801,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z277 u72 72),Z3691,Z7070,(R Z277 u72 72)⟩,⟨Z1169,(R Z4473 u106 106),Z1169,Z1169⟩,⟨(R Z1919 u109 109),(R (R Z4975 u15 15) u79 79),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2737 117),Z6086,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3876,Z7302,(R u4 Z548 4)⟩,⟨Z1344,(R Z4633 u109 109),Z1344,Z1344⟩,⟨Z2058,Z5134,Z2058,Z2058⟩,⟨Z2878,Z6334,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R (R Z4056 u15 15) u79 79),Z7502,(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨(R u32 Z1513 32),(R Z4766 u78 78),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2318 u47 47),Z5540,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6552,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,Z6827,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R Z4274 u106 106),Z1076,Z1076⟩,⟨(R Z1763 u106 106),(R (R (R Z4913 u15 15) u79 79) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,Z5842,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z341 4),Z3732,Z7108,(R u4 Z341 4)⟩,⟨Z1212,Z4509,Z1212,Z1212⟩,⟨Z1955,(R (R Z5005 u15 15) u79 79),Z1955,Z1955⟩,⟨(R u53 Z2754 53),Z6146,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3934 u106 106),Z7366,(R u68 Z587 68)⟩,⟨Z1378,Z4671,Z1378,Z1378⟩,⟨(R u121 Z2123 121),Z5192,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z6394,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z879,(R (R (R Z4092 u15 15) u79 79) u109 109),Z7601,Z879⟩,⟨(R Z1551 u78 78),(R Z4795 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2360,Z5586,Z2360,Z2360⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6634,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3589,Z6917,(R u68 Z167 68)⟩,⟨Z1113,(R Z4330 u106 106),Z1113,Z1113⟩,⟨Z1818,(R (R Z4935 u15 15) u79 79),Z1818,Z1818⟩,⟨(R Z2663 u123 123),Z5958,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z3786,Z7159,(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z4553 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1975,(R (R Z5025 u15 15) u79 79),Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6212,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4002 u78 78),Z7419,(R (R Z651 u79 79) u109 109)⟩,⟨Z1450,Z4706,Z1450,Z1450⟩,⟨Z2161,Z5313,Z2161,Z2161⟩,⟨(R u57 Z2951 57),Z6453,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z938,(R (R Z4119 u15 15) u79 79),Z7669,Z938⟩,⟨Z1597,(R (R Z4839 u78 78) u106 106),Z1597,Z1597⟩,⟨(R u111 Z2433 111),Z5689,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3355,Z6734,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z6773,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4173,Z7823,(R u4 Z987 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z4874 u78 78),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u111 Z2481 111),(R (R Z5767 u106 106) u109 109),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z225,Z3647,Z7056,Z225⟩,⟨Z1146,(R Z4390 u109 109),Z1146,Z1146⟩,⟨(R u68 Z1864 68),(R (R Z4959 u15 15) u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2710 124),Z6042,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3835,Z7274,(R (R Z492 u78 78) u106 106)⟩,⟨Z1316,(R Z4590 u109 109),Z1316,Z1316⟩,⟨Z2033,(R (R Z5050 u15 15) u79 79),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6304,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z672,(R Z4033 u78 78),Z7462,Z672⟩,⟨(R u32 Z1501 32),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2265 u60 60),Z5453,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6510,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z6795,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z4234,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1712,(R Z4894 u78 78),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5816,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z302 u15 15),Z3710,Z7074,(R Z302 u15 15)⟩,⟨Z1178,(R Z4481 u109 109),Z1178,Z1178⟩,⟨Z1935,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z6106,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3880,Z7321,(R u4 Z557 4)⟩,⟨Z1349,(R Z4646 u109 109),Z1349,Z1349⟩,⟨Z2068,(R Z5150 u106 106),Z2068,Z2068⟩,⟨Z2892,Z6354,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4064 u15 15) u79 79),Z7510,(R u1 Z814 1)⟩,⟨Z1517,(R Z4770 u78 78),Z1517,Z1517⟩,⟨Z2348,Z5557,Z2348,Z2348⟩,⟨Z3211,Z6570,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3550,Z6852,(R u4 Z152 4)⟩,⟨Z1093,Z4290,Z1093,Z1093⟩,⟨Z1787,(R (R Z4919 u15 15) u79 79),Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z5849,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u4 Z351 4),Z3738,Z7114,(R u4 Z351 4)⟩,⟨(R Z1231 u72 72),(R Z4513 u106 106),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z1963,(R (R Z5011 u15 15) u79 79),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6170,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z599,(R Z3978 u78 78),Z7384,Z599⟩,⟨(R Z1391 u123 123),Z4677,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2140,Z5234,Z2140,Z2140⟩,⟨(R u57 Z2922 57),Z6412,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z901,(R (R Z4098 u15 15) u79 79),Z7639,Z901⟩,⟨(R u32 Z1555 32),(R Z4801 u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2364,(R (R Z5664 u106 106) u109 109),Z2364,Z2364⟩,⟨Z3317,Z6654,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),Z3595,Z6940,(R (R u68 Z174 68) u72 72)⟩,⟨Z1118,(R Z4338 u109 109),Z1118,Z1118⟩,⟨(R u4 Z1828 4),(R (R Z4940 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,Z5974,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),Z3794,Z7173,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z4560 u106 106) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1998 u47 47),(R (R (R Z5030 u15 15) u79 79) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2806,Z6238,Z2806,Z2806⟩⟩,⟨⟨Z656,(R (R Z4010 u78 78) u106 106),Z7426,Z656⟩,⟨Z1471,Z4718,Z1471,Z1471⟩,⟨Z2193,Z5359,Z2193,Z2193⟩,⟨(R u57 Z2955 57),Z6458,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z956,Z4126,Z7683,Z956⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z4843 u78 78),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z5697,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3375,Z6738,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z6744,(R u1 Z8 1)⟩,⟨Z967,Z4141,Z7744,Z967⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z4850 u78 78),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2454,(R Z5713 u106 106),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z186 1),Z3617,Z6972,(R u1 Z186 1)⟩,⟨Z1123,Z4352,Z1123,Z1123⟩,⟨(R u4 Z1837 4),(R (R Z4946 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u60 60),Z5994,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z456,Z3805,Z7197,Z456⟩,⟨Z1296,(R Z4570 u106 106),Z1296,Z1296⟩,⟨Z2007,(R (R Z5036 u15 15) u79 79),Z2007,Z2007⟩,⟨(R u53 Z2817 53),Z6258,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z661,(R Z4016 u78 78),Z7432,Z661⟩,⟨Z1476,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1476,Z1476⟩,⟨Z2219,Z5402,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z6470,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3454,Z6780,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4186,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u32 Z1627 32),(R (R Z4881 u78 78) u109 109),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u111 Z2489 111),(R Z5778 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z249,Z3675,Z7061,Z249⟩,⟨Z1158,Z4405,Z1158,Z1158⟩,⟨(R u53 Z1885 53),(R (R Z4968 u15 15) u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z6058,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z523,Z3854,Z7295,Z523⟩,⟨Z1331,Z4616,Z1331,Z1331⟩,⟨Z2046,Z5066,Z2046,Z2046⟩,⟨Z2859,Z6314,Z2859,Z2859⟩⟩,⟨⟨Z758,(R Z4046 u78 78),Z7474,Z758⟩,⟨Z1506,(R Z4752 u78 78),Z1506,Z1506⟩,⟨Z2275,Z5492,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6536,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,Z6814,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z4252,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1735,(R (R Z4904 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2576,(R Z5827 u109 109),Z2576,Z2576⟩⟩,⟨⟨(R (R Z328 u72 72) u79 79),Z3721,Z7086,(R (R Z328 u72 72) u79 79)⟩,⟨Z1186,Z4490,Z1186,Z1186⟩,⟨Z1946,(R (R Z4997 u15 15) u79 79),Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z6126,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3885,Z7339,(R u4 Z566 4)⟩,⟨Z1363,Z4656,Z1363,Z1363⟩,⟨(R Z2080 u72 72),Z5174,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z2904,Z6366,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4080 u15 15) u79 79),Z7574,(R u65 Z845 65)⟩,⟨Z1533,(R Z4784 u78 78),Z1533,Z1533⟩,⟨Z2353,Z5568,Z2353,Z2353⟩,⟨(R u64 Z3266 64),Z6602,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,Z6874,(R u4 Z158 4)⟩,⟨Z1102,Z4308,Z1102,Z1102⟩,⟨Z1802,(R (R Z4925 u15 15) u79 79),Z1802,Z1802⟩,⟨Z2634,Z5859,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3775,Z7132,(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z4526,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1968,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z6190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z619,(R Z3988 u78 78),Z7399,Z619⟩,⟨(R u124 Z1424 124),Z4689,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2151,Z5284,Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6424,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z914,(R (R Z4104 u15 15) u79 79),Z7647,Z914⟩,⟨Z1564,(R Z4807 u78 78),Z1564,Z1564⟩,⟨Z2388,Z5675,Z2388,Z2388⟩,⟨Z3333,Z6694,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,Z6764,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4154,Z7782,(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z4862 u78 78) u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2468 64),Z5748,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3633,Z7012,(R u65 Z207 65)⟩,⟨Z1127,Z4366,Z1127,Z1127⟩,⟨(R u68 Z1853 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2697 124),Z6006,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z464,Z3823,Z7228,Z464⟩,⟨Z1305,(R Z4582 u106 106),Z1305,Z1305⟩,⟨(R u111 Z2012 111),(R (R Z5041 u15 15) u79 79),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2821 53),Z6278,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z665,(R Z4022 u78 78),Z7440,Z665⟩,⟨Z1487,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1487,Z1487⟩,⟨(R u111 Z2226 111),Z5410,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6486,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,Z6784,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z4198,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u1 Z1677 1),(R Z4885 u78 78),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2498,(R Z5788 u106 106),Z2498,Z2498⟩⟩,⟨⟨Z264,Z3683,Z7066,Z264⟩,⟨Z1164,Z4418,Z1164,Z1164⟩,⟨(R u117 Z1907 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6074,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z543,Z3873,Z7299,Z543⟩,⟨(R Z1339 u122 122),(R Z4625 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2054,Z5101,Z2054,Z2054⟩,⟨(R u64 Z2873 64),Z6324,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4050 u15 15) u79 79),Z7484,(R u32 Z778 32)⟩,⟨Z1510,(R (R Z4760 u78 78) u109 109),Z1510,Z1510⟩,⟨(R u124 Z2287 124),Z5505,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 Z3174 64),Z6546,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3531,Z6821,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z4265,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1760 u106 106),(R (R Z4909 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,(R Z5837 u109 109),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z335 4),Z3727,Z7096,(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),Z4500,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1950,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1950,Z1950⟩,⟨(R u117 Z2751 117),Z6138,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3903,Z7356,(R u68 Z581 68)⟩,⟨Z1372,Z4668,Z1372,Z1372⟩,⟨(R u57 Z2086 57),Z5185,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2909 u128 128),Z6378,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z864,(R (R Z4088 u15 15) u79 79),Z7586,Z864⟩,⟨(R Z1548 u96 96),(R Z4792 u78 78),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2357,Z5576,Z2357,Z2357⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6622,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3581,Z6897,(R u68 Z163 68)⟩,⟨Z1107,Z4312,Z1107,Z1107⟩,⟨Z1815,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1815,Z1815⟩,⟨Z2658,Z5871,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z3782,Z7141,(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z4548,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1972,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z6206,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z3994 u78 78),Z7407,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u124 Z1436 124),Z4696,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2158,Z5306,Z2158,Z2158⟩,⟨(R u121 Z2943 121),Z6436,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z926,(R (R Z4114 u15 15) u79 79),Z7656,Z926⟩,⟨Z1590,(R Z4820 u78 78),Z1590,Z1590⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5685 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3351,Z6727,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z6769,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4165,Z7813,(R u4 Z982 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z4868 u78 78) u109 109),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2472,(R (R Z5762 u106 106) u109 109),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z214 65),Z3642,Z7049,(R u65 Z214 65)⟩,⟨Z1134,(R Z4381 u106 106),Z1134,Z1134⟩,⟨(R u68 Z1860 68),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2706 124),Z6022,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3830,Z7244,(R (R Z488 u78 78) u106 106)⟩,⟨Z1313,(R Z4587 u106 106),Z1313,Z1313⟩,⟨Z2026,(R (R Z5046 u15 15) u79 79),Z2026,Z2026⟩,⟨(R u117 Z2835 117),Z6298,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z669,(R Z4028 u78 78),Z7455,Z669⟩,⟨Z1498,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1498,Z1498⟩,⟨Z2242,Z5417,Z2242,Z2242⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6500,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z6789,Z35⟩,⟨Z1023,Z4226,Z1023,Z1023⟩,⟨(R u65 Z1700 65),(R Z4890 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5802,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z280 u72 72) u78 78),Z3694,Z7071,(R (R Z280 u72 72) u78 78)⟩,⟨Z1172,(R Z4474 u106 106),Z1172,Z1172⟩,⟨Z1924,(R (R Z4977 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6088,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3877,Z7303,(R u4 Z551 4)⟩,⟨Z1346,(R Z4634 u109 109),Z1346,Z1346⟩,⟨Z2059,Z5137,Z2059,Z2059⟩,⟨(R u64 Z2879 64),Z6336,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R (R Z4058 u15 15) u79 79),Z7504,(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1514 32),(R Z4767 u78 78),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2319 u47 47),(R Z5545 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6554,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,Z6835,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,(R Z4281 u109 109),Z1077,Z1077⟩,⟨(R Z1764 u106 106),(R (R Z4914 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z5845,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z345 4),Z3733,Z7109,(R u4 Z345 4)⟩,⟨Z1215,Z4510,Z1215,Z1215⟩,⟨Z1957,(R (R Z5007 u15 15) u79 79),Z1957,Z1957⟩,⟨(R u53 Z2755 53),Z6150,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3970,Z7373,(R u68 Z589 68)⟩,⟨Z1379,Z4672,Z1379,Z1379⟩,⟨(R u121 Z2125 121),Z5207,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6402,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z882,(R (R Z4094 u15 15) u79 79),Z7612,Z882⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4797 u78 78),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2361,Z5659,Z2361,Z2361⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6636,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,Z6920,(R u68 Z171 68)⟩,⟨Z1114,Z4334,Z1114,Z1114⟩,⟨(R u4 Z1822 4),(R (R Z4936 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2665 u123 123),Z5962,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z3787,Z7161,(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z4554 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1976,(R (R Z5027 u15 15) u79 79),Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z6218,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z653,(R Z4004 u78 78),Z7423,Z653⟩,⟨Z1464,Z4708,Z1464,Z1464⟩,⟨Z2162,(R Z5317 u106 106),Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z6454,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z940,(R (R Z4120 u15 15) u79 79),Z7674,Z940⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z4840 u78 78),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u111 Z2435 111),Z5691,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,Z6774,(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4174,Z7828,(R u4 Z989 4)⟩,⟨(R u32 Z1623 32),(R (R Z4876 u78 78) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2482 111),(R Z5770 u106 106),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨Z228,Z3649,Z7057,Z228⟩,⟨Z1151,Z4394,Z1151,Z1151⟩,⟨Z1865,(R (R Z4962 u15 15) u79 79),Z1865,Z1865⟩,⟨Z2715,Z6046,Z2715,Z2715⟩⟩,⟨⟨Z493,Z3837,Z7281,Z493⟩,⟨Z1319,Z4594,Z1319,Z1319⟩,⟨Z2036,(R (R Z5052 u15 15) u79 79),Z2036,Z2036⟩,⟨(R u117 Z2845 117),Z6306,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z675,(R Z4034 u78 78),Z7463,Z675⟩,⟨(R u32 Z1502 32),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2266 u60 60),Z5462,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6512,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,Z6797,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z4238,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1717,(R Z4897 u78 78),Z1717,Z1717⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5819 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z303 u15 15),Z3712,Z7076,(R Z303 u15 15)⟩,⟨Z1179,(R Z4482 u109 109),Z1179,Z1179⟩,⟨Z1937,(R (R Z4993 u15 15) u79 79),Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z6110,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3881,Z7328,(R u4 Z560 4)⟩,⟨Z1351,(R Z4648 u109 109),Z1351,Z1351⟩,⟨Z2070,(R Z5153 u106 106),Z2070,Z2070⟩,⟨Z2895,Z6358,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4066 u15 15) u79 79),Z7512,(R u1 Z817 1)⟩,⟨Z1518,(R Z4777 u78 78),Z1518,Z1518⟩,⟨Z2349,Z5558,Z2349,Z2349⟩,⟨(R u64 Z3220 64),Z6578,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3563,Z6859,(R u4 Z153 4)⟩,⟨Z1097,Z4294,Z1097,Z1097⟩,⟨Z1788,(R (R Z4920 u15 15) u79 79),Z1788,Z1788⟩,⟨(R Z2611 u122 122),Z5852,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u4 Z352 4),Z3739,Z7116,(R u4 Z352 4)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z4514 u106 106),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z1964,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2759 53),Z6174,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z606,(R Z3982 u78 78),Z7386,Z606⟩,⟨(R Z1393 u123 123),Z4678,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2145,Z5254,Z2145,Z2145⟩,⟨(R u57 Z2926 57),Z6414,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z903,(R (R Z4100 u15 15) u79 79),Z7643,Z903⟩,⟨(R u32 Z1557 32),(R Z4802 u78 78),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2365,(R Z5665 u106 106),Z2365,Z2365⟩,⟨Z3319,Z6658,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z175,Z3596,Z6942,Z175⟩,⟨Z1119,(R Z4340 u109 109),Z1119,Z1119⟩,⟨(R u4 Z1831 4),(R (R Z4941 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,Z5978,Z2670,Z2670⟩⟩,⟨⟨Z436,Z3799,Z7184,Z436⟩,⟨(R u121 Z1280 121),(R Z4562 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2001 u47 47),(R (R (R Z5031 u15 15) u79 79) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),Z6242,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z657,(R (R Z4011 u78 78) u106 106),Z7427,Z657⟩,⟨Z1472,Z4720,Z1472,Z1472⟩,⟨Z2198,Z5362,Z2198,Z2198⟩,⟨(R u57 Z2956 57),Z6460,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z958,Z4128,Z7693,Z958⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z4845 u78 78),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z5701,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3376,Z6739,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37302 ok37302)
