import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s35905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7674584203072756809742) (lf 90117)) (node (lf 15369412773) (lf 1008918475777507404) (lf 108864805060676) (lf 15369412773)) (node (lf 963883583311200390) (lf 139650057355316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 9298185957018279116896) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756688309946728580) (lf 3342681) (lf 96766955749396) (lf 756688309946728580)) (node (lf 1062946280492531852) (lf 1035953267681312868) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 122609439662223) (lf 126456320278586) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 120956211978260) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3506559) (lf 14899429402) (lf 12013707411)) (node (lf 33538930286629) (lf 1116994970222805020) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 7896134307331279798330) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056371) (lf 138003608813606) (lf 2056371) (lf 2056371))) (node (node (lf 33537050976269) (lf 1080962875541815348) (lf 999907980068044838) (lf 33537050976269)) (node (lf 139100906021045) (lf 138550143057966) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587343) (lf 8265105228598277226574) (lf 17114587343) (lf 17114587343)) (node (lf 208915598770236) (lf 6493893502061884063756) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 1204359) (lf 3309881) (lf 999900281875922958) (lf 1204359)) (node (lf 1384489) (lf 1080977169327194190) (lf 14765654096) (lf 1384489)) (node (lf 5302231115) (lf 9150503893848021368884) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621465828) (lf 9372081021903331885156) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 122060555845652) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 1144040758250029158) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 131955220676686) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 138003474464790) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966046916740) (lf 112159246352412) (lf 101165807632416) (lf 98966046916740)) (node (lf 103915996881045) (lf 117653516222492) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 8855401027962940342330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 124809469427768) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966546583) (lf 688133) (lf 104465416306736) (lf 14966546583)) (node (lf 140200551866543) (lf 927837186387722286) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 9298239990318203011150) (lf 123709890961569) (lf 123709890961569)) (node (lf 1148555360443547838) (lf 5903651734897633214476) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1351813) (lf 3162439) (lf 990910674807488526) (lf 1351813)) (node (lf 12416524453) (lf 131948912214021) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 1144013269855010868) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958125) (lf 1022418279878557708) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 990896381692985366) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 1144052852273938439) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 132505178579089) (lf 136353804124246) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 1022420480244023328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410069) (lf 139646432673797) (lf 122060555943968) (lf 3825410069)) (node (lf 16711622837) (lf 1035953265466703900) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 9372062984415078187066) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 15235317828) (lf 16712130775) (lf 16712130775))) (node (node (lf 53328528777233) (lf 16643981319) (lf 114361557975096) (lf 53328528777233)) (node (lf 104466222547104) (lf 8265105211006091182126) (lf 104466222547104) (lf 104466222547104)) (node (lf 57731139018789) (lf 1144037459110920276) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 999895883695128588) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598021) (lf 3293521) (lf 6789122476433113088020) (lf 598021)) (node (lf 11879669925) (lf 1117010363385823239) (lf 11879669925) (lf 11879669925)) (node (lf 1695823) (lf 8855473082258443518004) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 124809334865934) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 3473785) (lf 90170288537626) (lf 10805715085)) (node (lf 1466419) (lf 13690830876) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 138553901154406) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974899) (lf 1022435873675477028) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 7674701308757696561188) (lf 1269787)) (node (lf 103916399648923) (lf 6862999539014284247086) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218701) (lf 9298122895628379537484) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905641238713) (lf 124809335472216) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422855203) (lf 963872583899070522) (lf 14765490236) (lf 3422855203)) (node (lf 97926681079912863791333380) (lf 9298194936729743179822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 8486511197877514797142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 14899314700) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 7305658328797149446158) (lf 155659)) (node (lf 10846892702916925472774) (lf 1135019265209892940) (lf 8560226106682844512324) (lf 10846892702916925472774)) (node (lf 8486466157489704943750) (lf 7896044232040197341236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 9372026976508780085344) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812062219) (lf 3473755) (lf 7010609506107596963860) (lf 1812062219)) (node (lf 1433647) (lf 1117018060839911524) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 139650460008506) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 1044959918052671508) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 113258757996549) (lf 7231862355198526914592) (lf 14161207443)) (node (lf 33538661720085) (lf 1080976068271767580) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 9150512904345811009594) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 1022418282294476848) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797015) (lf 1135006071070359604) (lf 118758396592166) (lf 10805797015)) (node (lf 2072765) (lf 837765193840148526) (lf 2072765) (lf 2072765)) (node (lf 193520556769360) (lf 9298122896727891165262) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548161054703804) (lf 78074720927756) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335435) (lf 3473723) (lf 999902480899211278) (lf 1335435)) (node (lf 7046766631) (lf 1135020364721520718) (lf 14765719640) (lf 7046766631)) (node (lf 614411) (lf 7896134304032744914996) (lf 614411) (lf 614411)) (node (lf 1117024664621449384) (lf 9372063008604333998182) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13758505101) (lf 3408231) (lf 84672461881366) (lf 13758505101)) (node (lf 131403519221903) (lf 1135039056553410672) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 14362001492) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 16845553686) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 9060384796) (lf 103364830920736) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 131948912214044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 8412724206189379584058) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 972880880249536572) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819030159) (lf 15033491552) (lf 990906279042613296) (lf 12819030159)) (node (lf 12819341489) (lf 8855364992568851546158) (lf 12819341489) (lf 12819341489)) (node (lf 8302034753247350751392) (lf 9372081009808703979598) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195139) (lf 6493974566855176880140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3342663) (lf 14899331086) (lf 319495)) (node (lf 15637881001) (lf 138546787287047) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 8855401024664405458996) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 1022435872064864268) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3506545) (lf 108861718052886) (lf 3288473615)) (node (lf 11879702673) (lf 1008901980485435420) (lf 11879702673) (lf 11879702673)) (node (lf 1080978823360118928) (lf 126458870415456) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1085498367919587536) (lf 124809335013408) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5973155865) (lf 11678031918) (lf 7674593222366639472676) (lf 5973155865)) (node (lf 1116994424494424216) (lf 1144039658134208540) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 9150512914241415659596) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 124809469542470) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471455658000) (lf 16912539772) (lf 14765457464) (lf 1297089471455658000)) (node (lf 4765294659) (lf 9371909855430677545006) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 1135032458745249876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260687) (lf 7010609501709550452748) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3424597) (lf 990879888884105236) (lf 598041)) (node (lf 12684976269) (lf 1144031961552699397) (lf 12684976269) (lf 12684976269)) (node (lf 12322920481182758551566) (lf 9150666023434607001652) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693645) (lf 9530269710) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 3375485) (lf 990893083426488346) (lf 14027071633)) (node (lf 3959840803) (lf 15033171996) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 139654083887216) (lf 1761367) (lf 1761367)) (node (lf 13651122103079349665842) (lf 1044959919126413348) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12550627475) (lf 1144009971924451374) (lf 118758262374436) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 8855247898978539700270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 9298194953222417596492) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933496) (lf 15235481688) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 1080966172666970117) (lf 990900782423916606) (lf 11476983971)) (node (lf 1026932878448541828) (lf 9298276001523035996206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440925) (lf 8559955861018387841038) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 8560036925811680657422) (lf 548883)) (node (lf 127004935774371) (lf 113255335444485) (lf 118760409858116) (lf 127004935774371)) (node (lf 7047028807) (lf 9150422829054728552500) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 8855473108646722584676) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3375457) (lf 103364025614356) (lf 11476770955)) (node (lf 26941189316623) (lf 1080990363332509798) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1022405086409916438) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 95666571690012) (lf 8560036935707285307424) (lf 1220629)) (node (lf 101716973740181) (lf 113255335444508) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1008908577555513402) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 138003608895536) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805764239) (lf 1144013269854748679) (lf 127554489745446) (lf 10805764239)) (node (lf 174826577149998) (lf 9297996778346138517550) (lf 174826577149998) (lf 174826577149998)) (node (lf 1585320401054597152) (lf 9150593980134220103758) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089087) (lf 6936642381429482881036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3350935) (lf 8560145012202737745934) (lf 1597603)) (node (lf 3825606697) (lf 1144027564110495822) (lf 15571058792) (lf 3825606697)) (node (lf 13893198019) (lf 9298086853637220974644) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 9372081032898448162936) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 87970996813846) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 1144046255808168048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 16107044948) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 124809334964250) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642899) (lf 125353386082332) (lf 990899680899006496) (lf 14429642899)) (node (lf 1515577) (lf 1008923970718318620) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 8486529196882861523002) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 124809469460540) (lf 8523817079) (lf 8523817079))) (node (node (lf 855771900466610318) (lf 15435874309) (lf 122060556075056) (lf 855771900466610318)) (node (lf 12819243169) (lf 963865983540953134) (lf 12819243169) (lf 12819243169)) (node (lf 1013430876934635680) (lf 1080981565829988436) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 990879888347234316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3490125) (lf 990874391325884436) (lf 1368199)) (node (lf 1433771) (lf 1008923970718318599) (lf 1433771) (lf 1433771)) (node (lf 121509793800333) (lf 8486511179185817124916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 15234859020) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3473779) (lf 122060555862038) (lf 5435957261)) (node (lf 16174686383) (lf 98961684070428) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 139653010145376) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 16845635616) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563877015) (lf 927837189676056622) (lf 999895885305741348) (lf 14563877015)) (node (lf 34638576050203) (lf 1144040757645852700) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006220952) (lf 1035940071327039564) (lf 136354006220952) (lf 136354006220952)) (node (lf 13872496543863466164312) (lf 1022435876628267088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813465) (lf 17046757502) (lf 999903583497863228) (lf 15100813465)) (node (lf 13624729795) (lf 9371954891426951331886) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1135033558256894036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 999903580276637708) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3408215) (lf 7674584206371291693076) (lf 1253511)) (node (lf 12685025421) (lf 1026943869403299936) (lf 12685025421) (lf 12685025421)) (node (lf 122609573945543) (lf 9372062981116543303732) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 1022401787740766228) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 3473789) (lf 103364428267546) (lf 1543675923)) (node (lf 12148170915) (lf 16643981340) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788998) (lf 7600977394952135344186) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007251) (lf 1022418281623388198) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 837768495797583924) (lf 990888686185218086) (lf 18143888236557)) (node (lf 33539064504349) (lf 102266258800686) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 9372081008709192351820) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121530463204868280) (lf 1802339) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 55528894308389) (lf 1116994971229945914) (lf 990910678028714046) (lf 55528894308389)) (node (lf 56630687948871) (lf 113261777895476) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 9371981935014948159574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244321) (lf 82472901722126) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 999895883829346318) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1026933973664432206) (lf 14765572166) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 918833285667848244) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 9298240002412830916708) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3490145) (lf 108861583835156) (lf 11476885643)) (node (lf 34637770711055) (lf 1135033558256893959) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 117661569302606) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 1022425977131155478) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980840614172431630340) (lf 1089564) (lf 96767761055776) (lf 83418980840614172431630340)) (node (lf 134702859493557) (lf 1080977167783411740) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191327264458147414166) (lf 1135009369000935482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 1022420481854636088) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966595727) (lf 12483354682) (lf 990895283926171696) (lf 14966595727)) (node (lf 1564847) (lf 7896125293534955274286) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 8855473096552094679118) (lf 123710025179345) (lf 123710025179345)) (node (lf 210015244632126) (lf 999880490532110348) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 303109) (lf 3227973) (lf 990900779202691086) (lf 303109)) (node (lf 11879653543) (lf 125351037140997) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 1026919677798547508) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 1022401787203895308) (lf 811083) (lf 811083))) (node (node (lf 11745239183) (lf 3506539) (lf 990893083158052886) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 1144050653250650117) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 123159664394326) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 1022407286104293408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 136348502523932) (lf 8560226086891635212320) (lf 2214797335)) (node (lf 1405189058262794264) (lf 1026943867054456860) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769417) (lf 9298194943326812946490) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 1022431477373730878) (lf 8523800663) (lf 8523800663))) (node (node (lf 999903581619536014) (lf 16107217008) (lf 7674692312553558081592) (lf 999903581619536014)) (node (lf 12416589985) (lf 1080959575597416494) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 1035951066443415636) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 990883186882166796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335879) (lf 3457359) (lf 7674539170375017906196) (lf 335879)) (node (lf 11745452195) (lf 1035945571099918422) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 8855464075059188760628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 1022413881966198798) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3375481) (lf 6936696432321592819738) (lf 9731956877)) (node (lf 1974449) (lf 1116991671687872540) (lf 1974449) (lf 1974449)) (node (lf 14430134419) (lf 138553766936676) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1022420480512458788) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 1026916381478387758) (lf 101166076067876) (lf 12416458905)) (node (lf 11584834534455803985946) (lf 1135043453861691420) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 23220338714) (lf 1144026463994544204) (lf 23220338714) (lf 23220338714)) (node (lf 136905775456473) (lf 1044959922079203408) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813465) (lf 927843783054671879) (lf 114361826410556) (lf 15100813465)) (node (lf 55531042021443) (lf 9298185929530488422446) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1144046255204073556) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 990910674673270796) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3178841) (lf 990883187419037716) (lf 1384581)) (node (lf 15906152589) (lf 1117015861816655968) (lf 15906152589) (lf 15906152589)) (node (lf 122609573945487) (lf 12482936890) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941733) (lf 1022420479438716948) (lf 1941733) (lf 1941733))) (node (node (lf 3422740499) (lf 3383707) (lf 114359544709146) (lf 3422740499)) (node (lf 837768498751226002) (lf 102260219002908) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110882003) (lf 9150503897146556252218) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 1022431475763118118) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 98965106884660) (lf 990895283255083046) (lf 33537051025421)) (node (lf 12685107381) (lf 123156980039726) (lf 12685107381) (lf 12685107381)) (node (lf 17114603743) (lf 1080977167783460942) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 1859806) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927599102173188) (lf 1144016568860000314) (lf 127556100358206) (lf 10773348927599102173188)) (node (lf 118211393151171) (lf 126455917625396) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 9298276023513268551766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260709) (lf 6493974567954688507918) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 999889286759481358) (lf 155653)) (node (lf 8412526037914533249156) (lf 1026932874152804428) (lf 7969930296323065118788) (lf 8412526037914533249156)) (node (lf 1035941177349128326) (lf 7527109350565335220276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 8855473106447699329120) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3359067) (lf 7674674278363839266836) (lf 1138699)) (node (lf 1062952877965000844) (lf 1080989262411497479) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405532684431) (lf 131953878499386) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 124809334915092) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 3539327) (lf 127553684439066) (lf 14161191059)) (node (lf 33538930286613) (lf 1144016568389681180) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 8265069188806141919290) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 1044959919260631078) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438799962132) (lf 1116991672560844852) (lf 108862791794726) (lf 10478020867438799962132)) (node (lf 16980091067) (lf 139649654702126) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621446862) (lf 8486466157483194499150) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1711436585663037500) (lf 7674485122781442850828) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335431) (lf 3359035) (lf 8560117990604973473806) (lf 1335431)) (node (lf 2751782949) (lf 1117005965339246597) (lf 14899871824) (lf 2751782949)) (node (lf 630859) (lf 9298077846437966217268) (lf 630859) (lf 630859)) (node (lf 1080992019110461608) (lf 9298240003512342544486) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887797105876965343236) (lf 3457381) (lf 14765162516) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 1135039055815114757) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 136353267253326) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 124809469149206) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966248267908) (lf 113258757996572) (lf 7010609512704666730528) (lf 98966248267908)) (node (lf 134702322458773) (lf 123151745450012) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 9150548933142830039098) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 1044959920468590648) (lf 16712114405) (lf 16712114405))) (node (node (lf 12819062927) (lf 1089620) (lf 7674728336952530599984) (lf 12819062927)) (node (lf 17114325179) (lf 7896134300734210031662) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 9372026966613175435342) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555359906676926) (lf 6936669403027247153164) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1613957) (lf 3211591) (lf 118756785979406) (lf 1613957)) (node (lf 15637749925) (lf 131950455947348) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 8265105214304626065460) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 1022420478901846028) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3441009) (lf 104463671476246) (lf 1187857)) (node (lf 11216124826914795094032) (lf 1144052852877934716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 138552827412566) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 1022425977802244128) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893717) (lf 139646903238684) (lf 14765260832) (lf 5972893717)) (node (lf 136901614280873) (lf 1080989262411497500) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 9372080998813587701818) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114783975) (lf 1022431477910601798) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297054836503805968) (lf 16644104312) (lf 990910677626060856) (lf 1297054836503805968)) (node (lf 104465954111648) (lf 8855401021365870575662) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076773038304280644) (lf 1035953265466703956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 96766418878476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3342673) (lf 6936696429023057936404) (lf 204817)) (node (lf 12685025451) (lf 1117010364392734806) (lf 12685025451) (lf 12685025451)) (node (lf 44535523106831) (lf 9150620987438333214772) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 124809469083662) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 3506553) (lf 990888685379911706) (lf 11879456909)) (node (lf 3959857203) (lf 13825064988) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 139653412798566) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811091) (lf 124809335046180) (lf 811091) (lf 811091))) (node (node (lf 1946378259) (lf 1116988374160179246) (lf 990899681167441956) (lf 1946378259)) (node (lf 103916399583387) (lf 7600869301964008489006) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 9371909871923351961676) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 122060287008856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11208532131) (lf 1008908580172857402) (lf 14899707964) (lf 11208532131)) (node (lf 125907840311491) (lf 9371981913024715604014) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 8855446079352376918102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293463) (lf 127552744914956) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 7674593210272011567118) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1135019264605519879) (lf 114362363281476) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 8264979113515059462196) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 9298276029010826690656) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3490139) (lf 7674692292762348781588) (lf 2885804043)) (node (lf 26941189349415) (lf 1117018059967332359) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 13690896460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 15234924564) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 9060384773) (lf 90170691190816) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1117004865827602460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 9298086856935755857978) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 1022431476434206768) (lf 2007157) (lf 2007157))) (node (node (lf 10805797007) (lf 1135006071204577332) (lf 122060555993126) (lf 10805797007)) (node (lf 16980091061) (lf 7896044228741662457902) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769312) (lf 9371909873022863589454) (lf 193520556769312) (lf 193520556769312)) (node (lf 1139548161054572732) (lf 5682263784414951669772) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597579) (lf 3506491) (lf 8560136005003482988558) (lf 1597579)) (node (lf 3288670245) (lf 1135020364117164039) (lf 14899937368) (lf 3288670245)) (node (lf 13893214411) (lf 8265069185507607035956) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 9372081023002843512934) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 3424615) (lf 6789122477532624715798) (lf 918813498284261508)) (node (lf 96218744414351) (lf 1144046255204073477) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 15033172052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 1022405086678351898) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1252047977019793414) (lf 117656804573212) (lf 990896382364074016) (lf 1252047977019793414)) (node (lf 9002839869819446395028) (lf 136347495596060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 8855446063959214129210) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 1022435875286089788) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966513807) (lf 15301640197) (lf 8560226095687728234544) (lf 14966513807)) (node (lf 12819341473) (lf 9150512897748741242926) (lf 12819341473) (lf 12819341473)) (node (lf 1013431976714764448) (lf 1008923970718318676) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3416479) (lf 6936696424625011425292) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3375437) (lf 127552879132686) (lf 581639)) (node (lf 1400875) (lf 138547525812308) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 9150548929844295155764) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 124809334849548) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3359091) (lf 990906277297782806) (lf 5435957263)) (node (lf 16174686383) (lf 1116988373152940060) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898670224) (lf 131956428636256) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 124809469231136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893333) (lf 11678048302) (lf 91270471270436) (lf 10268893333)) (node (lf 34638710399003) (lf 1080990361923141660) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 9298086866831360507980) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440295513) (lf 1044959921408114758) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1297089471455625232) (lf 17046683653) (lf 14899675192) (lf 1297089471455625232)) (node (lf 13356277955) (lf 8412724199592309817390) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1144039658134208596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293455) (lf 990895281510252556) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598057) (lf 3490133) (lf 999887088138846228) (lf 598057)) (node (lf 12685025445) (lf 1144031961552699399) (lf 12685025445) (lf 12685025445)) (node (lf 12322920480632667160590) (lf 9298239976024551850036) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501005) (lf 15234875406) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3391869) (lf 101165404979226) (lf 14027202705)) (node (lf 3959840787) (lf 15301640220) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 138555109113976) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 15235055652) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 12080021509) (lf 14765293604) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 9150395804158429397038) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16913244364) (lf 9371981929517390020684) (lf 16913244364) (lf 16913244364)) (node (lf 1121531563521802424) (lf 16846094424) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 1080966174076698682) (lf 108864402407486) (lf 12013854883)) (node (lf 125358017388676) (lf 9372062977818008420398) (lf 125358017388676) (lf 125358017388676)) (node (lf 135805189808295) (lf 9150611998930776129622) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522845) (lf 81373390077966) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3162419) (lf 91268994875406) (lf 548899)) (node (lf 127005338443943) (lf 113258758045774) (lf 14765555780) (lf 127005338443943)) (node (lf 5436416069) (lf 9297996781644673400884) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 9150621013826612281444) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624254603) (lf 3408225) (lf 990896381558767636) (lf 13624254603)) (node (lf 34637904994319) (lf 1080990363466727526) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 138552156323916) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 1022407285433204758) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801187861) (lf 98959536390149) (lf 91270202834976) (lf 46732801187861)) (node (lf 99517816152213) (lf 1008919572671741980) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 1026922976333430842) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 1044959919931719728) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819112087) (lf 1144013270459334708) (lf 990893084902883376) (lf 12819112087)) (node (lf 12819325103) (lf 9371783754641110941742) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212121) (lf 9298167932724164952142) (lf 123710025212121) (lf 123710025212121)) (node (lf 210015244697710) (lf 7010429357724455305228) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 104463134605326) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 117653516222469) (lf 15571075176) (lf 7046832169)) (node (lf 13893197963) (lf 9371873829932193398836) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 1022395190134030348) (lf 909411) (lf 909411))) (node (node (lf 9961593089371192508422) (lf 3359083) (lf 90170020102166) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 1135043453861691397) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595533) (lf 16643981396) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 124809469181978) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963853893275631750) (lf 126452897726492) (lf 8560172043696106668064) (lf 963853893275631750)) (node (lf 66524279119897) (lf 1080981565829988380) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287332377) (lf 9150611983537613340730) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 1044959920737026108) (lf 8121147495) (lf 8121147495))) (node (node (lf 999887088542466190) (lf 15436128358) (lf 14765391920) (lf 999887088542466190)) (node (lf 12685090993) (lf 1008901980485746734) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 1117010363385823316) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 999887087601975308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3359055) (lf 82473304375316) (lf 1630343)) (node (lf 1400995) (lf 1008923973335646294) (lf 1400995) (lf 1400995)) (node (lf 130306960629901) (lf 9298167918430513791028) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 1022405085873045518) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3506547) (lf 14765178902) (lf 3288604689)) (node (lf 1450153) (lf 1008905279020367900) (lf 1450153) (lf 1450153)) (node (lf 696403) (lf 126459138850916) (lf 696403) (lf 696403)) (node (lf 1085497268139327664) (lf 1022408385884373028) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805780629) (lf 95666437783598) (lf 96768029491236) (lf 10805780629)) (node (lf 32439015923739) (lf 1117024657037197340) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570648) (lf 1080976068271833164) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 120960238510160) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319057) (lf 918836587625283642) (lf 104466221613116) (lf 1319057)) (node (lf 14161600707) (lf 8486529190285791756334) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1144040757645852756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 104463000387596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3424599) (lf 990882087907393556) (lf 1384583)) (node (lf 15906349233) (lf 1035951068658057312) (lf 15906349233) (lf 15906349233)) (node (lf 131405666967751) (lf 9372080995515052818484) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974509) (lf 1022405086275698708) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 3506557) (lf 990896381961420826) (lf 1812111379)) (node (lf 12148170899) (lf 16912449564) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788950) (lf 7896125300132025040954) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007219) (lf 1022424878693253158) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 927840484519739397) (lf 999895885439959078) (lf 33537319477275)) (node (lf 68723570860085) (lf 113261375242286) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321431) (lf 963883575726997582) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 1859804) (lf 2072827) (lf 2072827))) (node (node (lf 10773132748219717271556) (lf 1135009369000722437) (lf 118760007204926) (lf 10773132748219717271556)) (node (lf 98530627489893313900199942) (lf 12080283700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 9150666042126304673878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 990876589946519566) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 8560081961807954444302) (lf 1335429)) (node (lf 1035920284480454790) (lf 1035941172919189582) (lf 14899789894) (lf 1035920284480454790)) (node (lf 7047094345) (lf 7896125296833490157620) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 9372026978707803340900) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3514795) (lf 114359142055956) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 123159127523406) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 1022431474689376278) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 229383) (lf 6936804522011184791584) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1117005965339246620) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1144016568389894202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 1022425979412856888) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966841505) (lf 13691297868) (lf 999902483180912688) (lf 14966841505)) (node (lf 17114325167) (lf 8265060175009817395246) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 9150621001731984375886) (lf 123710025179297) (lf 123710025179297)) (node (lf 1720444884563640382) (lf 81373255860236) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 565253) (lf 3260741) (lf 108861181181966) (lf 565253)) (node (lf 12416524455) (lf 125351037140999) (lf 12416524455) (lf 12416524455)) (node (lf 12248998395249496195084) (lf 1080962874132299828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811051) (lf 1022405085738827788) (lf 811051) (lf 811051))) (node (node (lf 13892722831) (lf 3539307) (lf 101165136543766) (lf 13892722831)) (node (lf 1450033) (lf 1144050653720461432) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 125358687682646) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 1022408385615937568) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 138546786828293) (lf 114359947362336) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 1080987063388209180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 9298239979323086733370) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798679) (lf 138003474792510) (lf 7986798679) (lf 7986798679))) (node (node (lf 999903581216882830) (lf 16107044871) (lf 990895284463042616) (lf 999903581216882830)) (node (lf 855787295642878112) (lf 1116988373153251374) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1859779) (lf 1080987063388209236) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 91268860657676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598023) (lf 3490127) (lf 990876590349172756) (lf 598023)) (node (lf 12550791339) (lf 1080981567239487574) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132620) (lf 9150611980239078457396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 1022425976594284558) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3408249) (lf 7674566195271317061658) (lf 10805715087)) (node (lf 16174686353) (lf 1135006070465789980) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 139653278580836) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 1022425978070679588) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 1035923580733145134) (lf 7674692301558441803812) (lf 14563942553)) (node (lf 11584825526706189451290) (lf 1144050653250650140) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 23220273178) (lf 8486466156383682871372) (lf 23220273178) (lf 23220273178)) (node (lf 136905775456441) (lf 13959454800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813457) (lf 927843786880041018) (lf 990910677894496316) (lf 15100813457)) (node (lf 55531042054213) (lf 9371972905825460846638) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1135043453861691476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 118756651761676) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3211609) (lf 91269397528596) (lf 1253521)) (node (lf 15906349197) (lf 1117015860944044039) (lf 15906349197) (lf 15906349197)) (node (lf 131405666967695) (lf 117660227125306) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1022425976996937748) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422773267) (lf 3408255) (lf 118757591285786) (lf 3422773267)) (node (lf 1482805) (lf 1008908577555300380) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 9298077849736501100602) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 1022435873809694758) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 963869285364187188) (lf 103365233573926) (lf 18143888187405)) (node (lf 1548475) (lf 125356003328046) (lf 1548475) (lf 1548475)) (node (lf 140202699579599) (lf 1117005965339295822) (lf 140202699579599) (lf 140202699579599)) (node (lf 208915598835820) (lf 2056414) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12148056227) (lf 1144016568994218042) (lf 990900782826569796) (lf 12148056227)) (node (lf 127007486173379) (lf 131953475846196) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 9372062999808240975958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 7674566188674247294990) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 8560027918612425900046) (lf 548869)) (node (lf 1368103) (lf 1035940073407561804) (lf 990906280384790596) (lf 1368103)) (node (lf 1035945575395639430) (lf 7600896326860307644468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 9298194964217533874272) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1006739467) (lf 3391835) (lf 990893083023835156) (lf 1006739467)) (node (lf 1062952877562298508) (lf 1080989263955099748) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8781650092566125297862) (lf 136351925076026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 138003474448404) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 8925708295) (lf 6789140497428692369440) (lf 10403111059)) (node (lf 31339638464533) (lf 927853678659469340) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 8412643141396086767674) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 15235072038) (lf 1859763) (lf 1859763))) (node (node (lf 10478020865789331144716) (lf 1116991671687872519) (lf 990906278371524646) (lf 10478020865789331144716)) (node (lf 1548469) (lf 7527109347266800336942) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 8855401038958056620110) (lf 1843297) (lf 1843297)) (node (lf 1711436585663037500) (lf 990869992742436876) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597575) (lf 3391803) (lf 101164599672846) (lf 1597575)) (node (lf 3288670247) (lf 1117005965339246599) (lf 127557308317776) (lf 3288670247)) (node (lf 647243) (lf 9371864822732938641460) (lf 647243) (lf 647243)) (node (lf 1117020816129425576) (lf 9372026979807314968678) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797112474236461060) (lf 3506533) (lf 14899380244) (lf 9887797112474236461060)) (node (lf 131403519221927) (lf 1135039056419192944) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395921) (lf 138552290541646) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 1044959918186889238) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 5637373957) (lf 7674692299359418548256) (lf 1237015)) (node (lf 6936804533563976614036) (lf 125351037141020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 9298122885732774887482) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 15235219512) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966546575) (lf 14362001415) (lf 107763951239216) (lf 14966546575)) (node (lf 17114325167) (lf 8265069182209072152622) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 9298276019115222040654) (lf 123709622460577) (lf 123709622460577)) (node (lf 9408965512754617893054) (lf 990876589812301836) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122887) (lf 3260743) (lf 122060555796494) (lf 122887)) (node (lf 12416589993) (lf 136347495596037) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 8412679166894570913844) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 1022425976460066828) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3457393) (lf 107762206408726) (lf 1140973581)) (node (lf 1369155862660448272) (lf 11677319196) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1080987069898670284) (lf 139652339056726) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 1022431475360464928) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825475609) (lf 139646432673799) (lf 14899478560) (lf 3825475609)) (node (lf 16711622825) (lf 1117018059967332380) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 927853679062138956) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 1022435875957178438) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756950164750401552) (lf 16912449541) (lf 118759604551736) (lf 10625756950164750401552)) (node (lf 103366442483872) (lf 9150548926545760272430) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280612) (lf 1080989262411497556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 990893082486964236) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3375445) (lf 7010483405318030360596) (lf 335889)) (node (lf 11879669901) (lf 1135024762163740679) (lf 11879669901) (lf 11879669901)) (node (lf 12322920481182758551622) (lf 9298194940028278063156) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194637) (lf 138003608616974) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 3187075) (lf 999895884634652698) (lf 14026940557)) (node (lf 3557187619) (lf 688156) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 136355548954736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811059) (lf 138003474579492) (lf 811059) (lf 811059))) (node (node (lf 3959660571) (lf 1135002772535476270) (lf 8560172045895129923620) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 810743596075876398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15034196172) (lf 8412724216084984234060) (lf 15034196172) (lf 15034196172)) (node (lf 136904835801273) (lf 124809469689944) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 1026922978548154426) (lf 127555966140476) (lf 11476967587)) (node (lf 112163408068740) (lf 9298239972726016966702) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777063) (lf 9298167937122211463254) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326231) (lf 990873291411587086) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 990883187016384526) (lf 548875)) (node (lf 10847144904496058220550) (lf 1135019265344110668) (lf 990910678431367236) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 8412553066105004310580) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 9372063005305799114848) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3539291) (lf 990895282047123476) (lf 9597722763)) (node (lf 26941189349391) (lf 1144039658604183652) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 117661435084876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 16845537300) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 136348368306183) (lf 6789149504627947126816) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 1135019264605519900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 9371873833230728282170) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 124809335144496) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819112091) (lf 1144013269854748677) (lf 14765309990) (lf 12819112091)) (node (lf 1564735) (lf 8855274920576303972398) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 8412724217184495861838) (lf 193520556703776) (lf 193520556703776)) (node (lf 1139548160517701820) (lf 5903624713299868942348) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3522875) (lf 103363622961166) (lf 1335443)) (node (lf 3825541157) (lf 1135020364855738446) (lf 127557845188696) (lf 3825541157)) (node (lf 13758980291) (lf 8855364995867386429492) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 9298276037806919712880) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3457383) (lf 7305631311597431685142) (lf 1171471)) (node (lf 131404458745999) (lf 1144046255673950320) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901283135817486237712) (lf 15301640276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 1022420479841370138) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 123154362794012) (lf 104464342564896) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 138546787287068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 9298167921729048674362) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 124809335242812) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14966841495) (lf 15301910628) (lf 114361021104176) (lf 14966841495)) (node (lf 12819308721) (lf 9298086850338686091310) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976714698912) (lf 1026938369496236116) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3440973) (lf 5903633724897170210836) (lf 1171591)) (node (lf 3959808043) (lf 139646903238740) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 9298122882434240004148) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 124809469067276) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3391859) (lf 114359276273686) (lf 2214731789)) (node (lf 11879702697) (lf 1135002771930857500) (lf 11879702697) (lf 11879702697)) (node (lf 1080987069898653840) (lf 136354475212896) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8892402629997261095088) (lf 1044959918857977888) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780631) (lf 837765197128482862) (lf 7674638258362913259556) (lf 10805780631)) (node (lf 33539064422427) (lf 1117019159478976540) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354476007638) (lf 963882476215369804) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440164409) (lf 15235334214) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10625756950164750401552) (lf 17046741118) (lf 7674701321951836094524) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 8486511175887282241582) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 1080990361923141716) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326223) (lf 103363488743436) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3539285) (lf 87970862596116) (lf 79791760605869320014184452)) (node (lf 11879620749) (lf 1144031962157006934) (lf 11879620749) (lf 11879620749)) (node (lf 114912858300615) (lf 9372026952319524274228) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 16845488142) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674692296060883664922) (lf 7674638256168252850316)) (node (lf 11289668610479358230546) (lf 15435874332) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 47834326425623) (lf 139654620758136) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056437) (lf 16845668388) (lf 2056437) (lf 2056437))) (node (node (lf 102264984453258) (lf 12080685108) (lf 14899511332) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 9297969756748374245422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295948) (lf 9298239989218691383372) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 15235530972) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8338730055520019054755) (lf 1080966174210916410) (lf 990906279982137406) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 9371972927815693402198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178785) (lf 5903633721598635327502) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7674638246268285353998) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 963883579015348302) (lf 14899773508) (lf 127005338427555)) (node (lf 5973286981) (lf 9371783757939645825076) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 9298194966416557129828) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403045515) (lf 3440993) (lf 104463537258516) (lf 10403045515)) (node (lf 25841409253391) (lf 1117019160351539302) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 139651667968076) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 1022408384944848918) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 98965106622492) (lf 7674638256163890004000) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 1026933971449659420) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1080966172667183162) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 15235153968) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966595735) (lf 12482723845) (lf 999900284157624368) (lf 14966595735)) (node (lf 1564859) (lf 7600977388355065577518) (lf 1564859) (lf 1564859)) (node (lf 123710025212113) (lf 9150611994532729618510) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884563640382) (lf 7231790286609372577804) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 106501) (lf 3178821) (lf 999906878945787918) (lf 106501)) (node (lf 7046897705) (lf 123154228576340) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 963869282075836468) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 1022398488668962828) (lf 909387) (lf 909387))) (node (node (lf 9961593105863934074886) (lf 3391851) (lf 91269531746326) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 1135043454465704056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858316945) (lf 16912449620) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 15234973722) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 131950321729564) (lf 107762877497376) (lf 1253401)) (node (lf 1405154423310975000) (lf 1117010363385823260) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526426865737) (lf 9298185936127558189114) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 15235252284) (lf 8121147479) (lf 8121147479))) (node (node (lf 999903581619568790) (lf 15436144742) (lf 14899609648) (lf 999903581619568790)) (node (lf 12685090977) (lf 1026916379263664174) (lf 12685090977) (lf 12685090977)) (node (lf 843875) (lf 1135024762163740756) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 87970325725196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 139271) (lf 3408207) (lf 5903651739295679725588) (lf 139271)) (node (lf 1532075) (lf 1026938369496236039) (lf 1532075) (lf 1532075)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 1022407284896333838) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3539315) (lf 14899396630) (lf 5436088337)) (node (lf 16174686377) (lf 1026919677798285340) (lf 16174686377) (lf 16174686377)) (node (lf 712787) (lf 131956697071716) (lf 712787) (lf 712787)) (node (lf 974965) (lf 1022413883442593828) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 95666572001326) (lf 7674674287159932289060) (lf 12416393365)) (node (lf 11584834534455804051498) (lf 1135039055815114780) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136354476007576) (lf 1117004865827668044) (lf 136354476007576) (lf 136354476007576)) (node (lf 13872496543863466033208) (lf 124809335406672) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 927843783054671877) (lf 107764756545596) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 8855464071760653877294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1117024657037197396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 108861046964236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3473751) (lf 8560027921910960783380) (lf 1187973)) (node (lf 15906250893) (lf 1080987064797626464) (lf 15906250893) (lf 15906250893)) (node (lf 114912858267791) (lf 112162668904506) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 1022407285298987028) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422724115) (lf 3539325) (lf 104463939911706) (lf 3422724115)) (node (lf 12550824099) (lf 17046683676) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 8265060181606887161914) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056439) (lf 1022425978204897318) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 927840484519739399) (lf 96768163708966) (lf 15944730714125)) (node (lf 68723570860061) (lf 11677630510) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862863) (lf 1008919572671791182) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089211) (lf 2056412) (lf 2089211) (lf 2089211))) (node (node (lf 10773348921001831055364) (lf 1135009369605242938) (lf 14765506622) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 117659824472116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 9298239994716249522262) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 999883789201260558) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 96766553096206) (lf 1597573)) (node (lf 1035923583082487942) (lf 1080977167783411717) (lf 8560262142076933308496) (lf 1035923583082487942)) (node (lf 7047159881) (lf 8265060178308352278580) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 9298276031209849946212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3375461) (lf 990910675210141716) (lf 1155085)) (node (lf 97318524510375) (lf 1144040757645852677) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412305) (lf 125358150811726) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 1022435872735952918) (lf 16175194287) (lf 16175194287))) (node (node (lf 83572884127876) (lf 1105948) (lf 990893083829141536) (lf 83572884127876)) (node (lf 134702591025317) (lf 1135020364117164060) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 8265105217603160948794) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 1022431476971077688) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111055) (lf 13691314252) (lf 103365904662576) (lf 10403111055)) (node (lf 2089151) (lf 9298077843139431333934) (lf 2089151) (lf 2089151)) (node (lf 123710025113761) (lf 9371981930616901648462) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555360443678942) (lf 990874390789013516) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1155205) (lf 3293509) (lf 990906276760911886) (lf 1155205)) (node (lf 15637749927) (lf 125353386082388) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 1116991671688134708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 1022407284762116108) (lf 614443) (lf 614443))) (node (node (lf 13892706443) (lf 3285391) (lf 990895282181341206) (lf 13892706443)) (node (lf 62125695688745) (lf 1144052852273938437) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 126458199326806) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 1022413883174158368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 138547391594524) (lf 990910676015448096) (lf 5972893719)) (node (lf 12416622761) (lf 1135030259721961500) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 9372026955618059157562) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 15235268670) (lf 17114800375) (lf 17114800375))) (node (node (lf 1318945) (lf 16107233392) (lf 103366441533496) (lf 1318945)) (node (lf 104466222612656) (lf 1135002771931168814) (lf 104466222612656) (lf 104466222612656)) (node (lf 1859747) (lf 1117015860944044116) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 7674638245168773726220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 139269) (lf 3244369) (lf 84672327663636) (lf 139269)) (node (lf 12550758563) (lf 1080981567373705302) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 9298185932829023305780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 936826794463068174) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3424633) (lf 990879889286758426) (lf 11879456911)) (node (lf 16174686377) (lf 1144013269854748700) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 131956831289446) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 936838889090973732) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 1035923580867362862) (lf 990895283120865316) (lf 14564139161)) (node (lf 11584834533905444192282) (lf 1144052852273938460) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 190221015138330) (lf 8855401037858544992332) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905775325369) (lf 15235416144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1335331) (lf 102260219002885) (lf 999917877149237308) (lf 1335331)) (node (lf 55531042086981) (lf 8855473078959908634670) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1144050653250650196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 122060555780108) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3227993) (lf 990888684977258516) (lf 1384593)) (node (lf 846773498378748044) (lf 1135030259721961477) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122609439695047) (lf 123157785346106) (lf 122609439695047) (lf 122609439695047)) (node (lf 2072813) (lf 1022431474555158548) (lf 2072813) (lf 2072813))) (node (node (lf 10134659219) (lf 3441023) (lf 122060555894810) (lf 10134659219)) (node (lf 31339638579237) (lf 1026922976333217820) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 9371864826031473524794) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056419) (lf 124809335062566) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477269) (lf 1026919680013271092) (lf 990896382766727206) (lf 33537319477269)) (node (lf 16980091067) (lf 131953073193006) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 1135020364117213262) (lf 14967038159) (lf 14967038159)) (node (lf 1711436585663037500) (lf 15571116136) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12148088997) (lf 927853678659469317) (lf 999907982081310788) (lf 12148088997)) (node (lf 127008023044291) (lf 136351522422836) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 9372081014206750490710) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 990879888481452046) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90169483231246) (lf 90119)) (node (lf 56628003282983) (lf 1117004865827602437) (lf 999913479639531588) (lf 56628003282983)) (node (lf 1035945575865442438) (lf 837768492375031860) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738601) (lf 9298240000213807661152) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812045835) (lf 3440987) (lf 101165002326036) (lf 1812045835)) (node (lf 1062952877964951692) (lf 1117018059967332357) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8191291231262545068174) (lf 138550948364346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 124809469132820) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 1105925) (lf 6936714450018637217824) (lf 12013723795)) (node (lf 64325255864341) (lf 1008918473160097820) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 8855364999165921312826) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 16845684774) (lf 1728691) (lf 1728691))) (node (node (lf 10478020867438799912972) (lf 1135006070465789957) (lf 114360350015526) (lf 10478020867438799912972)) (node (lf 16980091061) (lf 7600896323561772761134) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 9150548944137946316878) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703836) (lf 999877191997177868) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1204363) (lf 3440955) (lf 990895281644470286) (lf 1204363)) (node (lf 3825541159) (lf 1117005966346223694) (lf 122060556402776) (lf 3825541159)) (node (lf 614467) (lf 927840484922605620) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 9298276032309361573990) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13758472331) (lf 3359079) (lf 127553281785876) (lf 13758472331)) (node (lf 105015240155279) (lf 1135039055815114759) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 139651802185806) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 15234940950) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252013892092182534) (lf 5637373959) (lf 990895282852429856) (lf 1252013892092182534)) (node (lf 9002857885867424759972) (lf 126450682986524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 9371909862027747311674) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 1022431477239513148) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966841499) (lf 14362402902) (lf 108863462883376) (lf 14966841499)) (node (lf 12819341497) (lf 8486430111093989425198) (lf 12819341497) (lf 12819341497)) (node (lf 1013431976714764496) (lf 9372062995410194464846) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162371) (lf 84671790792716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3293511) (lf 14765113358) (lf 188423)) (node (lf 15637815465) (lf 136347495596039) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 8486466143189543338036) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 1022431474018287628) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3482023) (lf 990900779739562006) (lf 2214731791)) (node (lf 1450159) (lf 95663149137948) (lf 1450159) (lf 1450159)) (node (lf 1008921229322190992) (lf 125359358771296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132506789224625) (lf 1022435873407041568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972959257) (lf 810743599364210734) (lf 127554087092256) (lf 5972959257)) (node (lf 16711622809) (lf 1135032458745249820) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 7896134317226884448332) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 124809335324742) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455658008) (lf 16912523388) (lf 122060556140600) (lf 1297089471455658008)) (node (lf 1597507) (lf 9298122879135705120814) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1117018059967332436) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 101164465455116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3391829) (lf 7674566191972782178324) (lf 598033)) (node (lf 11476967565) (lf 1135024762902249558) (lf 11476967565) (lf 11476967565)) (node (lf 100949364581849158054887438) (lf 9371981916323250487348) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501029) (lf 1044959917650018318) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 3219847) (lf 96767358402586) (lf 11879587985)) (node (lf 3557187603) (lf 14362001436) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486509076) (lf 138554572243056) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 679987) (lf 124809469263908) (lf 679987) (lf 679987))) (node (node (lf 3959644171) (lf 1144009971790233646) (lf 114360215797796) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 7896017207143898185774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913268957) (lf 9298167931624653324364) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521933528) (lf 1044959922616074328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013838499) (lf 1026922978682372154) (lf 999906882167013438) (lf 12013838499)) (node (lf 125357547602052) (lf 9372026949020989390894) (lf 125357547602052) (lf 125357547602052)) (node (lf 128108608413863) (lf 9371954913417183887446) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375389) (lf 999880490666328078) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 999890386271125518) (lf 286739)) (node (lf 10847144907794660253702) (lf 1144026464464650316) (lf 8560262135479863541828) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 8855274923874838855732) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 9372081019704308629600) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 3318163) (lf 8560136008302017871892) (lf 10403029131)) (node (lf 34637904994343) (lf 1144039658738401380) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 131955086458956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1022401787874983958) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 95666437472284) (lf 990883188224344096) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1144026463994478620) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 963872580610719802) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131109) (lf 124809469362224) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966595739) (lf 1144013270325116980) (lf 14899527718) (lf 14966595739)) (node (lf 69823216705583) (lf 9150422825756193669166) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 8855446074954330406990) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3309887) (lf 990896381156114446) (lf 1597587)) (node (lf 7046766629) (lf 1144027563976278094) (lf 1818844) (lf 7046766629)) (node (lf 13758980235) (lf 9150512901047276126260) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 9372081028500401651824) (lf 893003) (lf 893003))) (node (node (lf 43433863553039) (lf 3228009) (lf 990879889018322966) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 1144046255204073479) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 15435874388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722695761) (lf 1022431474957811738) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429659287) (lf 125353251864604) (lf 7674728328156437577760) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 139646433132572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 9371954898024021098554) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 138003474776124) (lf 2023543) (lf 2023543))) (node (node (lf 14966841487) (lf 15301640199) (lf 118759067680816) (lf 14966841487)) (node (lf 12819308705) (lf 9371873826633658515502) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976446263456) (lf 1035945568885194836) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3383707) (lf 7674566187574735667212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3457357) (lf 6789077440436839301140) (lf 1237127)) (node (lf 3959775243) (lf 139647037456468) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 9371909858729212428340) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 1044959917515800588) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3424627) (lf 990910675344359446) (lf 3288473613)) (node (lf 11879702673) (lf 12080021532) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 15235022880) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393367) (lf 918829990421299246) (lf 990888686051000356) (lf 12416393367)) (node (lf 34638576115739) (lf 1135033558256893980) (lf 34638576115739) (lf 34638576115739)) (node (lf 123159866687640) (lf 1008918473160163404) (lf 123159866687640) (lf 123159866687640)) (node (lf 66527500640313) (lf 16845946950) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319065) (lf 17046683655) (lf 990896384243122236) (lf 1319065)) (node (lf 14161584323) (lf 8855446057362144362542) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1117019159478976596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 990896381021896716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187975) (lf 3359063) (lf 7231862348601457147924) (lf 1187975)) (node (lf 15906250917) (lf 1026943869269082208) (lf 15906250917) (lf 15906250917)) (node (lf 114912858300559) (lf 9298276004821570879540) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 1022399588717477908) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 3441021) (lf 990895282449776666) (lf 1204243)) (node (lf 12550840499) (lf 16107044892) (lf 12550840499) (lf 12550840499)) (node (lf 65426780905495) (lf 139654889193596) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007267) (lf 1022413883576811558) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 837768495663366196) (lf 127554355527716) (lf 18143888236565)) (node (lf 1548349) (lf 9371756733043346669614) (lf 1548349) (lf 1548349)) (node (lf 123710025162959) (lf 9372062994310682837068) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531562716496056) (lf 127558584336488) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 1116994971095728186) (lf 114361960628286) (lf 1351717)) (node (lf 56630687899719) (lf 102266661453876) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 9298194958719975735382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 6124994650483552600078) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 990888684574605326) (lf 1138821)) (node (lf 783718705347707014) (lf 1008919575154917454) (lf 127556503011396) (lf 783718705347707014)) (node (lf 7047028805) (lf 7600977391653600460852) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 9371981942711529554020) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3473761) (lf 990899680093700116) (lf 13624270987)) (node (lf 34637770743823) (lf 1135033558861054054) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412361) (lf 13825114190) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 1022418280549646358) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980732527781374738436) (lf 229381) (lf 990888685782564896) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 1035941170838618140) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 1116994970223018042) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 16845766704) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819112079) (lf 12483338298) (lf 101166881374256) (lf 12819112079)) (node (lf 17114325179) (lf 918829987132964910) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 9298185947122674466894) (lf 123710025212065) (lf 123710025212065)) (node (lf 210015244697662) (lf 990873291277369356) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 172037) (lf 3195205) (lf 107761669537806) (lf 172037)) (node (lf 11342766245) (lf 123151745449991) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1008905279020630068) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1022399588180606988) (lf 909355) (lf 909355))) (node (node (lf 9961593105863866925062) (lf 3457387) (lf 96767089967126) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 1135043453861691399) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353743) (lf 17046683732) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 16845586458) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 136348368306204) (lf 108862389141536) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1135024762163740700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865689) (lf 9371972912422530613306) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 16845865020) (lf 8523800679) (lf 8523800679))) (node (node (lf 999903581619568782) (lf 16107044869) (lf 127555160834096) (lf 999903581619568782)) (node (lf 12685025441) (lf 1035923578652622894) (lf 12685025441) (lf 12685025441)) (node (lf 1876195) (lf 1144031961552699476) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 90169349013516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204807) (lf 3440975) (lf 6936669407425293664276) (lf 204807)) (node (lf 1400971) (lf 1026938371845161046) (lf 1400971) (lf 1400971)) (node (lf 8117504253868195217548) (lf 8486529193584326639668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 1022408384407977998) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3252619) (lf 127553416003606) (lf 5436219409)) (node (lf 1450129) (lf 1080962874132037660) (lf 1450129) (lf 1450129)) (node (lf 14430134467) (lf 136354743648356) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 1022418281489170468) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 990893084097576996) (lf 14563877013)) (node (lf 11584834534455804051482) (lf 1144046255204073500) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 23220338762) (lf 1135019264605585484) (lf 23220338762) (lf 23220338762)) (node (lf 13872496542763149099064) (lf 124809469624400) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1843361) (lf 927843786745823290) (lf 108864268189756) (lf 1843361)) (node (lf 1613893) (lf 9150611976940543574062) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1135039055815114836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 114358605185036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3490135) (lf 90169885884436) (lf 1253509)) (node (lf 12684927117) (lf 1080987064931844192) (lf 12684927117) (lf 12684927117)) (node (lf 131406606508239) (lf 113262180548666) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676941) (lf 1022418280415428628) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 3359103) (lf 108861986488346) (lf 1812127763)) (node (lf 12550824083) (lf 927843783054671900) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 8855355991966666555450) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 936839988602601510) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025429) (lf 98961684070405) (lf 101166210285606) (lf 33537051025429)) (node (lf 68723570810909) (lf 117659421818926) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321423) (lf 1026933971449708622) (lf 15101321423) (lf 15101321423)) (node (lf 2056379) (lf 127558584352872) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1135009369739460666) (lf 14899724350) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 123157382692916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 9372026971011221946454) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195173) (lf 84671925010446) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 7674674275065304383502) (lf 1138823)) (node (lf 1035923583015338118) (lf 1080977169192976462) (lf 122060556337232) (lf 1035923583015338118)) (node (lf 1663051) (lf 8855355988668131672116) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 9372063007504822370404) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887580933094851559428) (lf 3391845) (lf 118757188632596) (lf 9887580933094851559428)) (node (lf 97318524510351) (lf 1144040757645852679) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 126457662455886) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 124809334931478) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 102263641554972) (lf 8560118000500578123808) (lf 810731505810817156)) (node (lf 134702591025301) (lf 1144027563506122780) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 8412679170193105797178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 138003474743352) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819062935) (lf 13825531982) (lf 990896383437815856) (lf 12819062935)) (node (lf 12819325103) (lf 9371864819434403758126) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 9150666037728258162766) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678910) (lf 82472767504396) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1220741) (lf 3342661) (lf 114358739402766) (lf 1220741)) (node (lf 11879653541) (lf 126452897726548) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 1135006070466052148) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164704931299370) (lf 1022408384273760268) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13892968591) (lf 3375473) (lf 103364159832086) (lf 13892968591)) (node (lf 62125695688721) (lf 1144052852743716988) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556881) (lf 131955757547606) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 1022418281220735008) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797333) (lf 138547525812252) (lf 118757993938976) (lf 2214797333)) (node (lf 12416622745) (lf 1144037459110920220) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 9298276008120105762874) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 1022425980218163268) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528777241) (lf 16644087928) (lf 990906279579484216) (lf 53328528777241)) (node (lf 104466222612640) (lf 1144009971320127534) (lf 104466222612640) (lf 104466222612640)) (node (lf 1876069) (lf 1135030259721961556) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 990888684440387596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204805) (lf 3260753) (lf 6051252713483388846100) (lf 204805)) (node (lf 12550758539) (lf 1117010363385823237) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 9371972909123995729972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1022431474152505358) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3449251) (lf 87971265249306) (lf 14026940559)) (node (lf 16174686353) (lf 12482723868) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 136354877866086) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 1022431475628900388) (lf 974931) (lf 974931))) (node (node (lf 7969822190145161576596) (lf 1080959577006932014) (lf 103365099356196) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 98967723868206) (lf 105016045559963) (lf 105016045559963)) (node (lf 190221015138330) (lf 9150548943038434689100) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905641238745) (lf 120960775381080) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 102263641767994) (lf 118759872987196) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 9150620984139798331438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1144052852273938516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 14765096972) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384601) (lf 3277145) (lf 999895884231999508) (lf 1384601)) (node (lf 1062952877965000868) (lf 1035953267547095140) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131406606491847) (lf 125356808634426) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941709) (lf 1022435872601735188) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 3473791) (lf 14765211674) (lf 10403094675)) (node (lf 31339638579221) (lf 1080966172666970140) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 927843783457488954) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 124809469280294) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 1026919677798285319) (lf 104464745218086) (lf 33537319477261)) (node (lf 12685107381) (lf 136351119769646) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 1144027563506171982) (lf 17114587351) (lf 17114587351)) (node (lf 208915598835772) (lf 5903597691702104670220) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 15369314469) (lf 112155823800325) (lf 8560181070686570725444) (lf 15369314469)) (node (lf 127008023109831) (lf 138550545711156) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 8486529217773582450784) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211559) (lf 87970459942926) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p35905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d639d84f110ea17729edc8e70f794f660ad93d781ce02029eac38f17014f4e32682d90d954f463de88e70fb94f3e2b18f74a79b160c7bd53cb90ca138a537ca6f14e202029e4c06d03ea4f1e3fb87b2a78b150c3dbc06d0f6e21fa9e1c7b511ae21729e0c3b30d954efe02682b8951f2a345478080a77b037c04053bb82ba0202445c73909aa1564445889b105624041ac86370f354ee616f82dd01014ede165869d05694ed609d814909e54ece91e87170c5e1dea2afc359275e157a9d8c2f705ea10ba1d0c7750d4e0e829d7c82d106622329d6c7750e861a7c3cf53ab8b1a4a069408882a6e74dcc3cf487391be21ca9d4c15d048a4e9e0758080a543059495053a5906620b29d1c2c705614e8616382b4915b231c456523f8af248fa9cfc3ff0bd923de47b8823273b1e549cdc6e106a94e66449858aa72f4a24474539586fa49ee3bb927aa72723b4449539187e23d329c7c8e910a723e442952ef8b6a4bba9c6c7370d161e4a9c5c3f10bb94c6644c9318a4f749ec1b247898cde1e229c4c4b309114e1e2158454a70b10949c1d36f0ab54e06212926b89aa155a3c5c7770f161e34379926aa6ff1fcc9bec7b700d9207646b881c9043223c410537b89aa13ca9bcc5e70c494dde33886c8a6eb1ebc3c953738df60d929b8c6850f254dbe0b09276a6db1a7436748b7916e18fa9b5c6990f394da63a2879ca6cf0fc490d53658e2e30f23d5c7ab11d54d8e24a86b88f5f23dc47d87af0f5623a444292e9a5d24d863178780a6bf108c91e5305884619ac982535d84b619729adc0bf09154cc644c931911061e4c3d786d526614d6647c8882a633156c2ac863526314d5e449858ca6ab1a443cc53538d321e8a44cc8f711f61ebc3d588e9110a4d4a3d6c7ad11314d4e2ad85590c5e4d4636c877aa69f15a4917534d8a4a13ca98ac7772629201e97088068a3f1ddc3a283970f41146628f86f90a314d2e34d865ca69310cc2188032a68f1dec97b93458e6e1a2c3ca45e18b6a17829a1c5b90d420ffc3a385f2a68310ac96047858e2e1e121d0c3a10f3d4cfe11e82370ba14cf62dc85bd043122ce3d788b30c7d4cee3c193398c7e23a447c88b2a66f0b441e053358ce644cc13f82cb04314cce3d6888aa66323a43bd532f8cd64cb6994877b265723a43d7888311ee4972994c4250d221b5436c8793264f49fc2ab532591da2212991c6630d0a4c1c3c9442f885e10b401953218f2649fe93f8884a63f1b543bd531d8cfa09fa98dd2f311f94c6636f8792a62f16ec2de8032a62b0e541b653138e721e4a988c8f1109f231c427530f8ac219ec3c6530d8d6e4c2e47588ed11814b0633f92c0a6131c543bd530788464c1647d87ab110a23dc3d788e90ef61b642ab53038d0a1e52980c5b70e4e19d42e852ff91d21ebc47b8792a5fb44b484a817b1fa54bee0f5821ea5f3096c15a52f7a5c223da97ac6510c9a0dec1b252f391be22aa45ac8b50c7d4bc61c4929ca5df0fc42f04875915a231c43a52ed8c7e222446388b6a4df49bc3cd52eb82ca49c2974c5570db21dfa973c6310c7a1ae41468468a5cb155c21e888311f2212a971c88325c323e44744809918e202296fc2170d46086a96ec051042e1a8c00352db867201b440f87b7917a1eda2f2c3cb08050a9602885e5054a0862197c041046e078c1014325864a1bcc19742a180a208e41508216a5b304fc0798115038e4b5e3e892d591ce1fba969c0cd0385040e08181010e114b461778364a59f00fc3928122a59b1bec3838516a59700fc0aa8080a56b179c95a52c98b7217a432e513980a60f442158400a26708e411b827ea25f44bc899841322714b1e33b86710c454b1623e83d1080144be20d8417225d4b0e2048407080a11c41e58454881311f420452c18eee095432e52bf8d424af6215865ca56b014495a52bb80a208ec040411b81fe046a95cc23106694ade07f815502354ad610d803108094ace23884caa563014c04052afa28e1acc89d52ad815619fc13f52ab875e0ee48d047f791ce1fda003c23700a2078c10d4001801a001c000806d07e61ec4420c8e510814aa63ba873d25454a9e3d788e90f054a96411882b0f5e1eb4474888b0ab2156c36c862f0f054a8e353839b0f3d4a861ad929f8dce157294ec7730cea1c9c3c4529b868a0d1c0405299a52e1e0c47487af1046232c1aa863b0dd14a5e31686310dd20d5494ac8cf11be209a949c0fd02414a4603d854ea51f214431f87ad11714a36268852509e14a2e354848ea51323e4411528786ba4a169288794a50749642c4528191f2224293fc7ab11f549f62498421087949ee3798788a4f3124c2c65277872a49d63bb825506f60da2939c67d07120a0a938c38f0d2609343cc926fa4a20d62936c11309c549ae3248364a4d319ec2b2526785de0cb2932c1b5054e06ca931c5250b1149862db85cea4bf1f7c46b87c6a4bb1a4421287930dbe155a92dc3410651496691c8890a4af1c84929c77324a549563909246a4a719f43c4525191f620964768824a49f0b8c1aa524d8ee61e22925c4930b11492639492478ee619f43c7524584fe0eb41935243910622143d787ab11d223ec920c77b0c561e4a45ac8ed116948fe3ba839d0f4548f62698556a4770f2c39183e6a47323e447b52378f5a2402204c3d1081148d621083f108c9) (ReplayFast.packedGroup 6 0x20023efc8d70fbd1f4e46b87d2902f20cc40b47eb90661faa43bc89b10ed21ae44d886a90a3226c42848b7918e22da458c8c71189228646f88dc902b237c40a486991be21a241fc8df114120c6418883e910320c444048639062218a424c8311091223e44788b0905f223c4174811911e2042402c88f10091fee44787fa802b239c00a483791ce20da176c8e505d91e9e47287a68ffb23943fe46e991aa1ba245cc8d30dd1204e46886e88f77232c374463f917618fa3dcc8b90c7d0bb640982ec80db1eec03647b38f7201b23d8c7b300d91ea63d8806c802b1ea400a545f87ba19a438d843f013a0a140f785c6a4df0e3c3498165049a49ba442c8fb11da22142ae45c58b6617122e3c5b30b8d513e029944e85b719cc16d54278eea509a9ffc77527fd4fee2dc93faa86f12cca1b540b8ce2502a4abc77312ad517612893b6a6a71dd49a947898ee61e229b5c77526d54da63ba9368a5f7014497d42a584720a9296ec23725b94b7e02892dea67f16dc99f45e580a61792987c773261d516e3489312a5a31ddc968440980a61022962c05325894ade01f92b6a56b08f495a411b807e046a951c7752545085e02882168433014410c421b80a2086a10fc051043d101602984048807014c201440180a61002203c053080d1e863ba87a08f3f1dd43cf47a38eea1e8a3cec7750f391e963ba87a4843b014410e436d8eee0db2055c03d015507b62de81ec87ab16ec1ea4121807e048208ec03f0239030602680c08be716e42f95293807e4a4a099c04f0265047e01f811e824700fc09145d18b6e17422eac5b70ba917c62dc85f08bdf16e42f745ed8b7217b2101c04104050f9602183e487d3010c1f443e780860f9a1f5c04307d50d963bb836486cf1ddc1b343698eee0da21b5c77706d5174e2db85d28baf16dc2eb478f8ee61e3a3c6c7730f191e1e3b98786a85f0104a1745cf8cda173a99ec051267948ee021923a8f4f1e9c00a47b580da1ed446b880d058951661c283c4a8af01b408a87d10f6551568db91af0e9e465a1e9c4050b760f4c38454538caa097c12e8709246f135c26c803290f744a48ec858723bd216e0a1803b10f51e6e34884690f3648dc42d545184a2037c07282b3000e0a02a27c46d07a2100aa26c6ef0dee1d9aa25c04d00a20acaa24c7230c361d9a9cfc7410d3616e430b939ea88f014c28c54458b7a19541018280a88716cc2da8e1485b70b6c25d5441a31e0a44824517fa0660a448bf543fa1ce05c47e1543d8e82146c378876a8ee31a4c3458be08edf1dbc3758770a87705bc0bd8fa4a86f1a6c215848aa867152428c542f80e6008c101542d8b62063c2d3540d9fea3f9c0ba8f86a8171a6c25986ce89771a6c25d86cea813502ca04482d905a20cca06541392861e0e3c1882391d223e4411816506b5502601f80412812255c4e3942d0086173ca1b942f284e504c4a3897d12de263c3338715049a50caa09c957285e271ca1b9412a8670e3ca1954138086173c4d6941312914e4e2c888eba72623aaa09d427285a504c4cb838f1399504e3338719284e50b401e804128261a4c16c828104964364a168996a873075c1e1542f938e50bca1bc03d00820dbca1ac2d9050d50ce34990d8a85f50b4a1754318de213f43b5542f92da0e3402185cf0e32265c4d68949249e199c95354138086173ca098a8ca85b010401e9428a8571c54333877ca83b16e4a0e542985b2095414054278e7a4ffaa12d15f21220c148de5423884a48f2a10c1751d55507e34d84b70919493e126924ea83b185c39f93fa84c7098c32e541ba0da3ed40ba90dea8331a6c25b86cea82f185ca0ac6970d954b8626a8558a1b31df447bd2e111ed216646388589f573e8c7d5817521b13e8e0b7817b1f45504e333871913f2259c12682e328230d54953d2a7104521ee26f887aa81f0be4384540d92064d12a05c03d00820b2c1288280a8130d04a03c38506494a5694a86e8a80b088c7815403853e0a9c1b654018d3612dc36453ff8d321e7a9fec03d00821b2c3288280a7f71a5c2f753f98afe4daa441c88311f222442c453df8d3a0b4436545cf8b6e173a9e9c8fb104a0d52455c8ab11be215a2e7c7230c36173a4abc957007a01049e9865927be1b1c14048a3918e228a9efc64d27bd4fde2bb85aea7eb1a2c2ee53f38396217c45e87f2a7e3235c3da806ca7874f0c03649578c9a255c9efc2d90d9d4f1e03693c703e54f7645088df11dd4f5e0a78080a79f13fc28381b8a79b072c9ef85409ed721e43edc8e50fb53d3e2a580809e0322b44444e6582b24f5a466c8ed119a1ba24abd3d31e021bd43768e650ed61b1c4ab929a9e0f0714754d3dd0fbd255e7b58f170dfe1bd432c864d009e013402880531d5239b478382b31e9e147414884eb12ad21ee9e6811710f61f4647387d0a79b10542a14f118fe20732732ce651e03130c26093ce8f97204444787ca9ccb1b1c30f93cd0b324fb40268e651e0201443268659009a0acc9f88f109e03014478053cda79e12cc9e6864d009a196402882b31e2e39b478393f18522252a9f7c0f102514f363ba80810a924f3296ac1c30f7b4b543de53ed8a964fae2618080a7d3321c9ead3d519dd4f9e1718bfea7cb1c74467c8df119e1ba243ec8d710f94f8e3f687c391ca1f0a9f0c1c527bf21f49eec8d70fe1)) (q (ReplayFast.packedGroup 6 0x1cc43cb4df3ab6e36c42988df2ab6f14b42928dd4ab6b1c843b355b38e721e5aad8c66b0f0156be2c5886f112156b636f86350aad56ae48088f30f321e5c315931eab53341c2498cf6ab4f19441b654ef8a4653baac1c7312b055696350874707fe17b2ad1c7970c6e1b841ae55a186e6493aacfd3551a0d56761bd951aab371c5c3bf55998e524932a97c39706fa54b4a97924cab2f1ca41c3924caa9f553c1ad559584a20a0aac9c251056956462698558ab1f0f742e3545385de514c968558d884a1a54235558b86c21c22ac4cda107fe388aac3d27f0ab556169a4865cab071dec97b8796ab03219c47d553586ea0594a9a557fa8a60daaa7dc4d329f555f62a29566aaf712c4abcc42b2a131a84a8445f18e4617c2abbc6390aad55d64338870a5eb0e5c3d087a30df64bd2ab9c73d0f4155c60468032aadf14b43aa556d8d262f72445c165111555ae39f955caa970e4caa5556987260b1c1e055678e825572a67c719299d4916100924506c955961df83c1068e4b9aab1c73d2ab9558629484f2aabf14a4270555d8e4a0d043b5555b8ca25412aacc7192aaf490c98c555584021742aa9c7470bdd55461778366aa9f18f42ad425f84be0da2aa6c5f50bdd552e12d9504aa930ddcaa3c7190efd5516316877aaa871c3438b8dd4aa831eec474553fa6b2156a9bfd37f038554f603f8554a69b13449a6553b8e1a520a92dc72524b554e632d8282aa6f13542698db0aa6b4a941ab5533aa6631ac1b88d3aaa670ddc1ba8c0eaa6308ec10e552f8c82192446f552d8dd61bcc3cf865106c954ae971855aaa5301ec26654c989a25322a93c2012a4b19e42eb5523872e5432a90c71729064b8c9af551f85c60d6aa8ec6a90cb9546e12a8364aa330bbc3845517845a4b6aa8ac7170a4a1dfc475858aaa2721a445088cf09c60bfc3aa5511883608d49e1d3c3095953ee39894faaa1f1eac3bd53098cce4c22a86c2552a09542e0fd827ea9e3134ca7845f18e7e17c2a84c3ff0909541ea7a858aaa0b0de496855038c2a1d9aa80c3cf07c953fe3a1869f0f3953f626a873929f71c3497fd2430aae18bc31a92ff0ef553e638f88cea9e31c5ca4992430aae23eca7854f786821da2a7ac89311221eac91c9240a9e748e42ab94f18c6a1e4aa77c5f50ecd53b601482f8a9d717d41f685ec8be318542f854e3a66615622f8c5ed0be21904351933f29c6085aa74d2f70ef9539e089837709ca1df4a72c86b11e5538e0f185d0a9c30f2c20054dfa906124ca34d46911e553063868735295614a491e83ed110e53042f654dd8e1e135429494ba859f158416754db919e221c2ab54d58e2a5352a6cd13b226e118c7ff54d7847a085aa6ac66728f1534e188811ea9a3137c85254cf86ee1df2a66c7172905532e1ef883100d9532629484f0a98f19d43938786a98b2394a61c75111362362a60c8a10bea1d42a5fd13f226e13ac85854bda66622e2a46c675291952ee1ee949ca9731eac46d54b788424ceaa5ac4b90b5d52ce1248622a96314949ccd493273152be33e948684b30ad415b8259043552b69928556a9571354294923d295313c44398886902320443d954a782aa047aa52d4950ab5528e8a3913f0e9e4482a50c7b310220b0aa4fc5f927df19a49f7549da8624d7aa4dc4b10ac216b2a4cc201064d525e47d932526bd4b6696c9232a187430c27591f2a92b4b8c3be5493a64a1eac9d954918252523e3ed87a8a91b1c9c930548b84a21972167c67b0f0d0b3616782cd01010e6e1cd86a70f455226270886b1149521e1c4924ca90b15943c354838cd61deaa40c745254551fe971877e91ab124c46a5477849a51daa3ec70d28f719aca339479a5c61deaa3bc3750efa51d69cb8358a8c31094a30923ca8e7216444454718cf64932a37c6a526d151b6296922aa8d714c42c454698f5a1622a33c4d528cb108c2ab54638d4a15d43ce546191122164234533b849a0dd499d545184624b6aa22c2470c4550d62128556a5cf0b5c973543189c250a64348886a8071c442988750a7f3035c3da53f590220b129f7c3dd0b854e2e2968750a6e709341ae5335848e189a983c73d0d4a1e7242bc85710e613c2243c64f090d4b9e1698080a5b3472c3a7922aa5870f2c20252ad828a4b6a950c5290ea148d634a92e685930b24a284fa38b6e511243ac5b510e9399621192a091f3014499a48ed82de4b62473c03d2559239639d938a91bf1dd49b948dd8cc64c1a46bc05325852356346923491a71be4a1848d18eee500a465c17d1f45231e02393ee918b16d49fa48bd8eea4fe245dc673286922be3399428914f091473245c38b66170a08ac037022917762da85dc83eb00e40fa41f7807207da0f9c03903e50f8601d83e087bf00ec1ef40a3806a028a04fc035013d028601a80a0814b00d40524129808e04a2095c0470255049e0238126823300dc08c40b1808a02c2059c045016502de02280b6816b011405a420b8092082a106c04904190826024820883f300e40fc420f8092083a08bc037022d0fd602583f487ef012c1fb43f380960fca2efc5b50bbd219e4768866913f23b444f47bb91f21eea44dc8f9114d21be47c886e907722f441d4803917a200a3fcc8bd0ff1203e45e880e8f9322f43e4485f917a217a422c8bd108920e646b88ae9067235c41c480191ae) (q (ReplayFast.packedGroup 6 0x40ec306c511209104263f787d10229016682180492026012c81d8a550bb2179c2f5971b00b2412a02dc7f1039501667358e6d2cfe58540249013009640ec02a805700b6016408490250e9e291c099814b1fd6072c26f87f1206e20e41e5860d0b7e0f9a084c14f2cda04cc17981090e11295682180492026012c81d92c3206e5c7c00392b5200e175482585c1147629542948a8aae3f4ad4b8f814f0edd5c7e09992b5005a1dbc528c23b043528de82180492026012c81d8a51146e14a453d971b258640dc26f8feb2e3b03f40a58132ae37179c2f58766ac2b0124809804b207639b473585850b0e40fc82484712c2a14449628407005e00c42f385e9026601fc03d82172566131c33886cb053a5c22afec4d52bf95c66101832f048617ba12ec2f504ba0d92b8bc5f329ae17b2b8ac5d704864982b89c67f05095c460ab811aad4b1c3cb5256d78e7a5b5ab87c0e901d60f02b86c0e301d61162b85c5312d371cc4b4d858aae131b14360865cae0f013c02681baae0b13542ae570391361df20ecc5af03b2076cb80d29b0102187c3b756ff885612cca8456fd8d2e185c36453998a624e62b7dc66f2b330e04acc56f991b21d52b7bc73925ff135497f56f5a9d21e4ab79c4d52dd549ee12a927a8da74ee4368c6d30c821b42b78c671097a1b22472c5b511c95bbe37d959caddb1c843c456eb8ef64b8ca1a56e9910650d2940d28128d55b9e39a852d2dcb1decb71d4b90ea14f2611793c8a98b1a1c2da85fb2989226e44d88e8adc323c445886b4adbf131491156dd87fe1d1c28b4f11a7e23c42b6dc5f50d6953463008750a57f16e495f5215a42a534491556d98d4a5b5e1cb879eadab23f44508750ada748e49c656d1870a0c9a44fc89f0b895b3e44f8750ad9b0e2433e878cad971d4cb64c8a111855b1e30996c58d2e1b220e8c1d10a8e16ba9b4c69926d15b0e2b894fea96b22dc40941d583aa52d2b60c8a311115afe2e18439114b214445256bd85fe1eeab5dc85908c95ae6a1a96b7a66623cc3c056b5a5c61562b59c8950b115ac6342866509461ad2b57c67b2b2d5ab62bb85aca70f12c49c356ab8df60c9ab54c6630f015a86b5088fea9330bbc933832702aa0472922c6fb06d52e26100867904fd2b2e3318b8915965a8c3c0877b06de1c2c386871529322e3c5eb82ef04aa19e492255ffabfe23f2b53c6010b8a227c3a956a58c02170aa4cc70d0e322daa565cb890cc61dec3868aca913f227c46d4b89a932198cb478b89158e5a8e1ba8780ad4322c435b54998cc65a3c3c0877b0e161c5438c8bb516ca0bbc1b7834129315a7e331877aad3b1c641b9877cad3749643c956998cc65a5e38c877aad2b10acb49c67f08a95a462ed9230aaab19e4aaa54538eee514ab47c7170ef55a3630f940901015a2e26284cd01be123ab44c4cb0c2e101a083c10702125a1e3af87590e1104b60168027025a539ab42c29904115a0e06381c2ad0304ccb3fc109020e1c22b3ec42b0d52591a3e6c8490f9959ee10a96798d460ac2b3bc4df2ceb03c408c445f8c82193c22c445788be191c22b445388a6111c32e5673822a0cd441087d6ace3102c1e481172c8a0f7ab37c1530239082e2ed820aacdb053cb35c23b06914af61f383e50cee4af2b34c7db024d599e01a80d10f515996324865b08b5598e016802902d9598636186bf0cb9597e079816f022d597618d811eac771d9431285d70eca58ecb2dc66d0c494b1e2f392c7257a100ab2cc8490fc9123626f83c907bd121e243848cacaf1a7c3d256558b0e48aa9e4c0490072077c9e4820b0ffa1fd43d4860303e91f061ef88310f81594e07584ccaca301ec2a9564f889a1332b26c0e50995592e093800f04115926320864f08b5591e33f948aac8b20c43ec564382b6154ab20c6b324654f2601c85fd0bee4f22b1fc07d099558f62fb83e0ac771d9431356038cc6580ab1cc41127e158de323865b04fd58d6394878eac671114227865cac6308b401c804702764df2b17c4eb025158b623a80c0ac57112c072802b015558a6085808f06c205b2b13c5cb07cd58960858708ac4703c408b562183ce080a191c243005a040c19185c90405587e11b8216ac3b141c099561b89d2153ab0cc0ff0239585e3b28348ac2b11c42888400ac27023c055561187964b0c30a83e6ac1f021405980a12c1b4f6c3e2560b822a574c094539d916e20a447f939cac134f4c3ca5607812203940555605847e080ab01d30d0ef5580609c95f301ee1f1c3ef8128abff22843a955fd8e6a14b427855fb8c561e52afcc7bb11b157de07b8126abeb03240639114abe7022405955f181aa032c7fc4f459e8a3bec2ed8f668c231ecc4478610abdf57bc638871f1bb957be3888713188157b6a5c877ea9cf48dc28d531b8e32539a462c737268a4c6c46255eb8df61c1c28d55e9914223f2af3c1df03e557969619260abc71e6492c858cabc3055c091436984aa0da2aefc37d295e0954379836aabbb4bdc3c055db8a4a044caecc4d109c5575e8e983af2379575608a95d38fa21f72ae8d2692499573e3498794ab9b1ca41c082ef249a19241b555cb82260c2aae4c4931ab956be29295af2699571e117937cab8b1c343bf55c386ce0da437d86510f3d5706292858aab7f19a4ac755bd884610faaddc11309c956e63498bceab6f) (ReplayFast.packedGroup 6 0x2aabb3c0e52ecd60262d0828782b6155213ec27d0c920a1ac03c129300b59641fb580385f60462c00d25f024d5ffe0ad97a4ac2f0574b0b410982120712bfecea903955fee0ba97ec8b9b173410157f988a202aabfbc15d0eca1542ba4d74903855fd607080aaa5af045496b81c2afe70f2c1f257f18896131abf7c0d1086e0282bf6c087014115ee3a2857b2f415fae20683f29e0f04e47838128afd3092404057e7827608d4bf2c1272fc70ce4bf0c8210fc55f7e323848eafbb021406280b2afb7186cbecc66d0d955f5e0828132afab023406c80aaafa703f428a57d18d4a1e8abe7c08f11cd5f3607f9790ac73012cb1c57cb8032008404057c9802e007c04052cfa59e047218ec10302390c3e18e830f0e115f1e023937eaf8b03a426357c3879a0fa2be0c8cd11521782bdfc00901415ef608f92cfa59e040abddc04b0792532abdcc30f04050c7e08f8311063e1c22bdbc6a10bdd5ed618b94a6acbf04fcb2f57b3862e4adabd8c09101261972bd7c1510a06153abd6c5cb07d15eae14c80b0af53118c0594ead852202c257ec0371d592b5657e8ad506e62d1abd3c3c90bb60fd2051c085086e028abd2c03d01c20202237c46f08f61972bd1c40b07920fcc1ef883710855e8635287a4af3f1c343be546f8af651baa00c38b24910aa63369400853f0a7c154865caf3b01fc2f38626af37089c19a45c98b920cbabccc7b310420cd2bcbc80504195e5603e83e70062080aae3c039027a011c20e95c6af2700ac060579182ae04720fbc22303be07da002c84526fa00141f9537981a64de2bc7c4cb098e19c422e578d89025382bc5c03b082a4df2bc4c44907c95e1e04480b09f170c7cb3648cb91963e2c0b98f90af0b1ca43938202a90f19f437794869c87390c0bf81731c715e0e32a85b70b7a5ba4055807d01c65e06101827eaeff13ac7525601818e5802b74c6552efd3c6626996e89cef5dac76b8f19061239da72fc0c71cbd5dfe14296050505593e26f964eaefb39cc0a18ec69b8717ec6e1577b886e034405257658606050408a5405826e03c40934c5b8b6e16e462b8c5b0bf63162774d765280a3ba2bbcc3092bcd39fe0a3813f1cfd3ab69be87d5022d390e75681711c855dde020803d05095dd60669773810e027ab02c5b70b7a5812bb8c1570aa95dbe06b80c91cbd5db61b88d1498d3052c07e811c98c731a4631576baed639e41808e74aed70c0c1828ed8aed3037c0469767889a02aabb2c22f04523b4a9e3c1df278d5d8ebb1817d02e639c2bb1ce7902de3ab2723c0cd01aa391ab9ed73d1b653c4e7898e4302f639e2789c17d1e255d8600f806f01555d7e13f975d86365d1abadc08d01813c4e0bf8e349ddf3bbc78982251e053bbe11982291ddd3d967ab85871ec939ee36394b29cdf39ec2758e6eaeb322dc414835aaeaf3df4b8fc5b70b725c7abaac1530245371e6e385f71b9d5d4e0948f6b0a795cde07f8120ae3f5c7cb9b97518bf618045a04c698bee31a2ba7c0c526f95d363e180b0ae971ef40e25749acd21fb2ba3c5b70b7a2a2aba2c02701555d0e09c8128ae83012c0238e98ae7f034c3da573d8b6e16e46d785f91b595cee37b87030b7216ec28e851b08e2100ab9ccf7d1ed21d3c79257378b6e16e45a585f916855cd62dc85bd04355cce1ad863d0ab95cc62db85bd0486080ab97d42909c55cb67a084df1ed15cae2db85bb07cd3e8e03a807d01ca03ac7d1488f911e1ecab94c29129415c9e9ed809eae4b3da47ae85871d9d5c8e16a82490d95295601f8a54ae433ba474483051e455c7e2db85b916a72d145a985f7169959b60aa8122ac9f16dc2dc8b29164e17dc592561d81ca112c266482d871e20b492756159c9605ec741555581ca593a9bcd3f100b5204640882c09cdb03942634a8b8482080a53dcf491eca13ac7514a5581fe023c98b4a478b6e16e403f8622947739440bd8e8a946f10942ad49858d8e25fe07584ca921b1a143988794920b1cacaaa4059808e01647f847b78f6e14f241cc6410c920ad2306c3050bd3047c7f542f983d60be22e6c67924c114560a8961c8a1b08f49bc414d87960f9a02cc04b207618342869043009640ec0249013256a412c02c8133029a052c0a78feb204a1dbc3a78a4714c2137c2929037208e29ec1e594e107ca15dc22485ae80b30164025903b005e00b407e84051fd614542e6872b07ce40dc26f8a4714761d3c2e09025063a401a2e6c0590092404cb3690250e9e291c4c284df060a40dc80385cd07cd1456025903b0092404c2f486eb0e4a48ec3919719206e401c26f85c114751436025903b0092404c95a904b00b20544099855101fa1c9491d87630e463fac81b9025065e401c18285c112fd01660249013009640ec7368e6b00b205442838133005e59fc2f5840480b3012c81d860d0092404c286823b047a1dbc812904320961d3c52380591ffe29840eb8525146d14367358e6d009640ec024901300b23ffc0a68515204a1434099802d2cfe17ac10d450d8092404c0a6804b207639b4735850d03d6086c0c4971b1fee59b40e983b506224aec8168feb02ee241228ac0591ffe074c02c8fff029a0124809804b207639b47358515043600b40f5850d0265145682180492026012c81d804f0bce5c6c825874f121a0202286c50d0a2a1c2202cc0590096)))) (q (q (ReplayFast.packedGroup 6 0x638c2128351307164d60b298e2b2671d4426d96a4b2634a249ac84d302ca641ac97c16f09c564b602880530be564ae32d8280b25364844ac48038412200c3f058df8d06637ac93c423087964962fa89051a65648e34185fb0e66177ac90c6790ba55d2e04380cd02e25d2ac8fc67724c15756aea8126b23b03cc09f8108b23700dc01d84e4b23317ec3998752aa9b16d4aa6410382060482a07c02f0062503ac8bc4953085645645688e4b2271ccc2ee59118d2e6192c87c8a52b79643643588b8b2170594c7f9909a75e0d62950c7112541641e2ae863d06b143a638890e8aabf1344aaf59058d0e63dac81c3dd2d496406047816cb1ff0594c6c5733a6b24a24b9952a18e6a4a82c7ed62502d963ee03f8628b1f3198430086b4905f20bc3f158f7892a1ad2c7ad88331b163ce2ae8639119d63c60ba84e4aa9b1cec4674809901222c414d86b7040a55320fdc2f103f50d762698689049a1994c6c98eb0dba1b941ae58ef8a52138a1aec887111a233c9d2863b06b963ae21198ea83f7094c0fd58ed808200f413e55618e6a5582c75d2ed31b163a68468fcb02f6449ac73c181224d63960aa961886ff0954177837f06d5638e26998e1884a15729b1c68726c5637e2fd86b6b1bb38b470cce190bf2388ac6dc6011c4d438e83e90e302ea3efac6cc4d331ad517e451884f28bd5a9e33096a6b1af108c2ae58d5af6202aac69c42b26b56346320864f08a9633e38d86610c02134c1ee84230b865b042ae5835b06a0daac66c73f0bdd632e0368863095563260f785d18e4618542f885d10baa0f2c33b83e4a1d31cd429487549f8b421487481751f89631e0ab811e87fb014c1fe8032b18b4bb42ae58c38bee38aac60c5fb1c2d62fe269855cb17b0a0cbea9592b177013c02681b8b1735c543139260b16f4cfc10c58b589a62332c59c62f0ab960be388982eb16315dc05f81b6b15f1cc439c8db2a6b71aa49ad4e6584b60e7c1b6463f884618fc45b93a511123992993d31309aa4c9ac56c729295d1e3e2b0878eb1570b64c54c6730d9d5aae37596aaaa17094ca8540bb8176121ac53c7311965629633387150b8954ae211952b261107ee0fd81ecb14712fc04058a18ce6095413f589fabfe2432b50c6850cc2243430096a0b13b34540b28b28b1371cf43cf58998d3a0944165867305620cbc13f589784a219cc32e54a588465292c4ac6890d263762c49c78d248e624632086eb0f3d4a7e349824d071e22dc4148889253e0d72b65d6cb0d6d49ee33e927aa9d353a43ca5397ad3a4e5cad0587f83ae0e641e04dc38c02370abe0c5b52f814b1e11e92c6aaff1ddcabf587b8de65672b44c5992d115eee20597ba863f055418f400580960012b39c1412ce5531639d94c4a9571cd4a5543d380a60f4a972c42325c961d60a498749e0f03dc783582b8e6260aa756c0891d595e0e3219782825b01dc0965683828a5a0ab1dc2492c75579633b95e4a93b134ca4e54bb8e3652ea476c03711d960ee122983aaf53032cbd457a7882e5e9ab17c13d2c5d028e06580a2aef3088cbbc57238ce65c8ab07c0c52c1d1236207848cacef04f4b3b420b8452082a0e8c57303a107562bb81d4aad30decab458678e8661fabe2c15130f55ee61219866af5f0904bdc57758b325ebab0bc2492c2d5d362d297c4abcf088caf34fa38c863e8ab52c6612d495ba632196e8ad8f05c4bba565d82aa5972472c68d11c957d633696c6abe3032cafa48c781ae57c2405c137118d0b0e06482c32e9a202ac47c1532c3101660228058aeb70364bad56578e86595aa93c72b2a4d255e3228956a5bb078c96e588d8d5202fc15c585185e66142c45c2cb2b2962269d288f50efd4dae39e936ab10f05942ad48bd8e8a22f2c42c39d27fd620e9d7835ab10349fc3ca587f8afe595a9ddc245277561f61238628b0f714240994f8b82aa3e2ac10c3e530420f9ac3cc41901ae1ea23c7c67b0f1d61de23884069f173e2c18e58758e9e0ce2c39c047027a4fc2c38c2290b82077c0fa586f8e461742c36c57d0a3161ae323848ab0d31aa424458678b96080ac32c6730d99618e08e812303fa5f2ac30c6510cb6123ac2fc7bd25a56176072844d2c255a2623884ff2d12154a00cc15700320472c2dc6410ca209fac2cc80f0fe5615e06f80c0b0ab091c9d340998136026432e585381d21332c05c0e5301561461788032ac3f078cb0f578987965e22c27c479309b037c263584b8d3610ac338865cb09319ac2118438b08f1d149ff55198eee5462c22c2f105e64d22c21c4210871610698586b8b07f1c84167583d8de21be43b548d38a321d044698516b07709041da827cb00357cc07b9800856f1f0c3ed80b30012049a157c2b70ca20abac1cc5b50d0622ca6c0c5790afe3602c1bc6f30f1d60d6324878eb067240c3cc58318c2e1dba2e3c8f11146171ac17c73b0a525312c16c6632d3960ae38696f4ac4704dcb115829a6fa21fc2a043cd87ca5fcc1e68484b04f1f1cbc357b788025edc2025625821a5892c12c085018a0282c11c2fb2ea9608633b85d0b03f099c32e581d802607d2c0dc3c92fd560660ef8208b02f58cc05558158076104c9be4019804200640ab8080ae975d2c05058138b0e072abd4c0892f5160460b8803501aa5f1e09c97c6b01f1d743b18102b01b11d4200580b8896) (q (ReplayFast.packedGroup 6 0x68dad22c2d904fa616cd225a4784a209fad22c27f2c0e62aad21c0bf07320b1c3549592b48314b42c45a3f873250e2d1ec2510d3a0b2c1585a1f897a687ad1dc399056168e62fd88e4b46f19bca0c58d782ca635ad1ac7db2e8568ce1ff8520b3e31a6ccf85a318ce64f7ad17c49b0b1130b63488c2cb45b19bc9ef58f382ca63cad15c6910f2968663499a18b4530e640da5a27a12241b40b9817f20ba584c7cd42b384a20acad12c6470c9e1b2ad11c37116d9688603e807b0691687e338936cb43b0984137865cb43705e47da5a198d222eb2d0bc5f50da1685635b86b530f21d42c3fc2c730fd684e1e282a1077d684625e86d0b41f15ccd079a11097a151c2b585aab4230b749f59a0f83a24ee2d06c69d3155682e168987eb3e706cc0da83992eb5203640682c0aaf715bcabd46598cb20ad21f1c677085e00cc1f18454839307241c499f2839367cc574926917ee044c0e48cd12a5e31f40b2837133a107260e487310e9a0e5463e594b8e22652acf9c1c9073a67cac99c8a10e2216ccc995269870e1ca4acb9269248d68260888324b26764cc4675a078d2e1d1c30985ecb4074bdc984430b82260dc418559c18d2e6704309874705424feab67c0213405360633986ca8af71a5cce043f98e220f74b6741c99b020724667952f19a21cc4388874909a6667466586852b3a0b84cbe41c983921c441fc8bf715d2044caa488ef10d263bc65c857b0e8a326c9ff8ccb0cc651e2d02d359284563be38898eea7431a9c9d05a0380e2047a965c24525956806177832d01fe5262cffd32509a6157431c98b4b3fb0cfc19e93b90102130436743f9aa1a36021eac3f907a967ee027804d036167d6cb787929b03360463e99f519a24eb4664873315d21d345fb83872b2e49a4c49548b8d52522acfcc74532c567d663e99f519962ba40b2959133ef4ccc48099e0b3eb1d246c0999d8cde565c1c482d907820ef40ac834932ff0904c2d9722b2e323f4cf05847b2fe6782bf5c8412fd560e621086b529d611926c0c71132e231f4cf98ccf308e332c331877b11de23a445093591b0233242fd98392542326c2bd8cb8b08f4d4c9d69847199232e42c08c9b084a6672cf9cccf039353ec66841c7838e018c0e459f189664ddacf7c12f0aa967b69ef99eb855e08f412c550faa1e236acf4c14f0265670633699c0aaef23bc47488cf26b255dac99c7110c0264cab67c6012d9e5a926c0c4d32cae1a7c3a1999f286a3602accd73702420bdc1b352d187024b443249598b3cf1a44cbf8794a93f1c44a4f59e5847a0872cf1c5fb0bb967863989370b3bf4b84ceed27f2625676e3429312b3b30594ac859d785b2502acbec79311fa65f447d59d5a4a22432ce9c5b90c423df2ce8d0912e6e43c2ca5c4d13295673e04797f4b39b0b8c186536d85a24db2ce4c7353391672e17187312c130e3c349824d2c11672638884d10a521eec9e542fd8b8a0bf43a959c789c650a42ab59c58c0216cc398871111fe23f445188a13266233aac7c6692b1e4fbc0f785f530b61b2ace1c66f0f195ff606997fcb383184c36559bf8d2a10844595937884a64da94ac2d907811d3626981130e220b8c0b283710e9a157431e8639252a0d6acdec0bf037166ee754812ab373194414159b78cda4982cdac673050166ce47799b190d2138aafdd5fb0ef566be1f183d4b35b1c4429b83330ea966ae3488792b35319cc14145e18d161782cd3c38f2b9d6696ccf8886a8eb51d43bf554d85c65532cd1c2e31bff09341ad48b98c0237fa3a6c2e30e22221c446933310d220549d284e306160d6c3a6863b117166861ba877eb33f1cd429484d110e6228427894eb254162261b99888b33b0fc4a55599b85c65504b4e5999a5c65642ccbc661116d66568ef91e50e9e46f2cc9c66f0f0d66462da868d2671663e3e480b0b31b010401f832cb3170ffc3a386a12e2d6626990935eb30f184cad2598585d60ba43d387f503e5660e999935eb1e30f74c785981a14648a426f9212b17b094433982cb317965fe93f9422b2fb233c99295768d9b1a6c25986ccb2f723a4cbcd239121965be349996eb2ef49fca1a59758226428aa74c68529d165ce0dc81b5012a0302cb8c56723e965be3488ba4b1136224927596d8d3a4d72cb5d1df23aa137c84858978d3a625acb4c6f10a41659e8e4966d214565968a190a302f63f7acb1c57f0f4151e6a3c94228abf05942af4d818b023602cb0c4b308561162cafd3091a51575607881372ba965761d297a18b025e8204cc09931f93e860c08fa0b2b70f5ca9343fd87fa5c5a940c49b2502508acacc69f0bd9522e33e948729154a3e9479842b2af22c444b59558cea175aca9c5812cad5226298871132061804a4488a30dbe23843a85951808601042eb54898e220f74a449902a977134ca5d58ef89a263bac8ec16f323955862689560b29f078c140594d8b6a1a3421288b6b29714a4950993bb27613823a5c8690e2e16cc9f783dd119e1d2c27059498bea1b3240bc77f102e23d2ca3c26d064963c6474935931b2134c477886911e2213cc7895bcb28b1074c1458d38aee634aaa6c71709a25532ca1c5c107c1650620d93f0b27f241469b593d87ba610a4c7c113131d64ee2fa83d724c1634e25898d2b2731cfc2f654b78cd61a54a5b59378d2a22dac1cd3590cc6) (ReplayFast.packedGroup 6 0x508a9d0c16106fd4c46392872919d538b634287989c17126cb4788eb24c5375698899169b874fbc9ee877c9b7b14948d74d9f8cce5baa6c8d7eb0b661c9439486eb1b2238c46ed8e2d073a5e84aff86611b4a382c343849b084a508c4448859116e11a412580ad2a0a34fc12693a117d13646bf5872b0e4a1c2c375866735ea0e74bd095ff1b2237546bd8dbd26125bac47884d5116236ccd3c9a6f1b85364639297eb0dd60e74bd09afd0cce1c2c2698d912dd6367ad7fd9151111364626986eb2bfe0e74bd097eb0cce1c9417d870b261223c447788e911e6228c458886926b21eb4d7f8d91360615fcac88d870a4a52c493184e3325e0354d82c0f325af04fc96b5b03afd61c94394870b0dd61e94b2b86410c9e1a046cd85f70b866c0635a83d709226b12d7fd7eb09a6199c38596eab5fb1bacaff87290ac61bac1ce97a12bfe1314392870b35fa37546aa8d7b092a487ca3d857f1b656bf6bf5872529aa4d7ca118d48b5eb1c94676533787f65c5a18cc39906324cdaaffc39d2bfd5fae392872b19ae5fac3958cacb5df1bacc4257ebafd61cc4d775a6b82c26baabf5daf52fd669aca7f54c18e161baca60999f0c5e23bc3bd5a6bb4d607242bc97eab5cf198cb475a5191d61dfacf7da5133de68cad35c4d30a626b9c17d870b27326bf447788e910d24d642719a6b02de5642d7ec72b35ce14c49cc84d30e16566c9d9888710d2138c0be8aeab4d7134ca4993b32b224d7c2ab889311de109c2c4886909c2138c20980f3027e69ac1f05aebb1b24b8ca6657eb8e56336a47bc693049a0e3c1ba88f73341178602580490bc1543e34787330b6a134c33185fb35d66bb43bd96032a1e0124103853711e223bc14588ad116264dc45b88691142177435a842732365facd0a5afb806e00ec2735999b3325a3ad7adaf535ce1cacd7d94fb1c2d6bee39994f119b56bd6d7a81c9247e6becd7a857903916bee39587250d32188466a8cd335f317ec9195af78b1616240a280d52f316bd6d7a872b0dd6621466a5af58a626b9c395870b35da334ad79c37906cd54b61cb83792a596bc6353879e86330c641689438b41f0de4d0783c0b5df53c4d735aed8e66198c2fd96e4b5d7198cc91889b0ef56696cd29422b5d3207c19a5ae78e561ca466c5ae5872a5432c40d88125c16b8e1d195ff8af21e826e3c7312bfe67825d7c6870d122eba6e2cdc51baa17e46e64dc39b86371a6bbcd791af618046bb4d358bf617dc70e488f9a6a52ec67d460f911e183ad70d9e109464a0ad6fd35f2d8256facd4c2d933516b7698295ab0f2e4ccc36f9464a75319b430d97db28921b249d48768b5b7108c9935ad98d0a4c9ad6bc6a5247d4c1e2c09306a4db1c7c9365ad5a4721e4c31a926ab5a7126c331858911d61dead68c39d284d6b3e1ce9572b59b10943489326b5971cc43c9572fa846044c269972eb5930e243c45ac78e4252bad62c56708a96b0e3989988b57f6afc63b5ac1847207a414e8216b57f569463d550f8e22198ca8792a0b57b1cf43d253c784464f1ab25c7df1002592ad5dc08501616ae63908786b56f46bc84084df23496ad689a913f09be41b2d59c15302356ac63ea811891c714a446d88e3264a219c3d6959131de05bc2c554df8a5a537aa8ec25b2a396abec5293dd26116a663389a98b55b108c45b597f85aa65face9c5b733a565b63bb996cb3431c5ccd05943882e650ac73c17b31cd61d611a98749d5b0324756412d80e204b2b41c1732d056aae39c9a2aab7f1c6cadf45e18e6e1782cb0c67132c14fbe38d93eea4f70e0c93d57af8cde565a0f3c1e72f5d6aa69588081009a121aab2c37b2ac9544e3899512b52f0cf4d4b5aa78bea17e42f68e2ab48f0b1cd235aa58bea17e42f68e24b54717e470d5aa1b2e603740dc5a9b8af20e74d4d5a9f8266009c08280c1036d6a7634b95a50d961b2416f84c6a66f0e6499b5a9b8f421e8c3758641249965663a1995888b712f422d8457085a0f9ad4cc4bd0d9d18ee443888d119e4e9431d835ab52f090c1925a958d4e48fad49c69931556a462b39228b51f08fc1e25a8d8d3248fad45c729059d31662fd85f918b158d633d9634b5134c949355a878096011c27a5a7190d22284ca55527b4e24c225c4c67532a1080616c83852a4e08045c4985b1176095cc0598aab5030f74d405a858c26174ad41c07b098d69c62fc9a70a51702fc9455635870e58d2947c421251d6a062499842b4ff1984b64c60129a25b24d3c5a7d80f61322d3dc8930b1169e6343849b0d6969de1c4930eb4eb1244a355a738cea565ad38d4b9280569be1ce9866b27719d439385310e2221a4450993ab4db0f5c2fa948cb2c71d141ce9962abdb57b43aa5a6b90621f6408a593bb276500aafcc5b32bf25342d34c57126d1582e078960ab4cf09341aa53638cca4d8ac7cc687093663e2d19c747346569961298216b4c714b46da5a618dc65192d2fc49b0d7169766ab96b11bad696e34286b4b0cb696cc3255fb91b623643d592392bf5696e2488588ab0b1a6cac25753827a5d4a24fc49f08c969662d9866934a5695e34b98aab4ab0b643399418b4a71a4c12688b6b4a315f4b6e5a4f86e243c2a68c70f29a1522e3b9948aad5b12dcb565497a92e1e52cbbd97734556936197857b000d692e2129886b48b19ccd225a4985b2))) (q (ReplayFast.packedGroup 6 0x38acd2b80130e5232ccbf586011c5e12f46b884b71b52377c33484910dd617d42fc8e2b27f61a5c55f8ac30ce668c4365823927d664f409a872900262fb434a84210dd632ccbf586011c5e17d42fc8e2b27f629241f68ddf157a2b04303860505f62134425883f10a656fc23380af0f661fec0f981dd042d29262fc86011c5e38ac34b9aa6941752e4bcf485f8026325428bd7eb0e161bac28b866710be0e74c3397a11a9a5bcc6a2485f8a2e5fac333869f19661c2ca7f857f0b0251e4a608d468f6f17d41f699588bc30dbc1b343d98ad65ab20c1d90327ba5332034c60131ed004e1ec8013153232cc2f087312fd61c2c984924311d248e4cf087930d221a4c03495e92a96627498c4069b3ae687c5d040139966178439897eb00261a44524401399661784bf59b150bc25fac9848cb30e621784474923911e61eb447788a111e2228c54c83d9086a5fac17d870b00d213a450580132add01a69c68a990e4a1bc43db8caf33de32a202bc1c10305004e256801300d2015c02f853b35ed12b6303822d3149004e33383351036207c3fb883710be12b43a898a50b8614e41ef801303e512b6302874f0b12162c06a84ac953332cca7d85e094cb6b1446d4a2ba7e612ba2f0c5e114131ca465a45e195361c2c39497eb19660f6421a8a091546161426987310e561bac54b889d10ca22fc46c991b154e4a843a885350a6e324ccf086610d0a1ad435b88ff0b8a08ac06b88ad095621749f885e114562a64abd8a6499271ca46734aa78c0238646d086a12af6634c6fa8be5333e1a4c47e93129547134c39881c909b64c4454b8aa71546219444888d909c61384a35858b28060f6c06a813f1b212a6e1ec8a09086a6c6254bd35929e528263488cb30e624c84a1147a7897a19c439586ef0dda10ac2bb941930961a6c242826532c11e46a11927f33550f666a98cb329f60f643c883190e522e046a987a719665fac39494dd19251e9e6a983d90f22075c65997eb0e5235b43d3838d190e271c4e49a0f19851e9e39497eb1966354c6b686930e621e9ca4b8d608f4f1ca4bf58cb31aa61cc4349879511fe2a5c3c883d914121e9a54bc8a3293e324a3d3c1d71a722a5c54d87a694131e446a983d903ae1ca43758697325a35e450487a719f535e665987310d261e5447f88a32b1d35b634987310b660e3c6498cc30f2a19a447f88a334a6527c9f7842119c217d4ad28ca49aa70f643c8831919661cc4bf58729196a2dd43498a49b4061e4a3d3c395341d1e46bf587250e521bc43d38791196a4c244749239271a1edccf78cae8f231e9c1ec8a4919661ca46df8db50a5a355c392854d0e621e4438586eb0ac6489ca3384230b06221c993869b10e6228434595fd0ea253ac6e84a498f4e1c2cb7b8ca894174bfc6d547b799661cc43c98691192d1e9e659873129e232cc26d97eb2976145e3948c9287b332ccbf5872907b2145c3d384db0f6e52ec6b647b79bae1e9e65885178e520f6465997eb0e16678433086012622371c47f88fb0292228c3d585c5045a136c4588601261269743db44db8a6207221ecccb32fd61ca4385858503ae145ccf086610d0a18049888dc711fe23ec0a488a311624c94b5285c50d6a1adc01d822d1aa61edcce293ef07b2136c0f08a0b0aae1564c3c842901f61e9a3dbc6850cc2180445886b50d6e035c45196a5082a00ec6ab8a4935b61eda6a9ccb3362a5faa28bccb30e625fac28b8dd71aa64c14997952b0f2e1e4c6bc8161071a62c4af44dd7a9f632ca28bccb30e625fac39486f10dd6375c6b694bb29ba66242918df50d161a442b995890a2d6c663948c9333ae3292b78c6972de16c5e4779308970f1a443498b86b4b31084d2c5b15b4066782d62c7ab261157a6342869317714c4639899e12bd253426c8c607278532ce98897eb1b226b146599309362723a49ac9b0f82ca4c62659db0f36261c946595b13a6225fac98488e926b21bcc1ca9af302c25642cf7c57d33dd6c1e3499b06b61f1c946425ac58e4a2bc2d40c6672d1d22964529a809b234c443929b0f1bba5fac333968f1b226c3c3929b151ade19c46ee9b130b0a1ca44749359362e0f5ca118da7096610acd6255d98a4a5762d8bc725361e1c2c6ee931111e2228cbf586670b8617d447493591b226c546b799f12846369ad8ac725361e3774a909310b6271c9466683851b22075c187c72b0e4a1bc437786ed0dd619cc16c98ed078a0c3c19e833f273a616c9f586cb325a1892ac7d7eb0e1619cc16c83852b1d0c660eb8318a7371e643cb863727356c461269936b61f6bbc6c8460f87ba19a43075961829a6582d86c4d307ba13929cec67330b61b3a947c69108424e72307c493251d10fe21184d30cd20f742d99adf26be52ec44488871146213c45b886927de10fc21c868b09ca08bc20d80d10286183ac87c3dd321e56fad85c3852c6d6c0e2928df8aa130e3c5e24dd58cc20f746ea94cc9b231c9467293112fd63644984950911e136466c8872526225fac98488e92472629c9b85509a6225fac333870b28f222c4d859b0309224c446c887252fd64c244749359247a107ca7887373612337c660857d2a116c2e6c8872526221a14a7887372fd6199c385947936121ad42fa9b031982569466f5b098e7253c2d83c38f0f316c0e3928ca2b5fb4cb46515af5a5da) (q (ReplayFast.packedGroup 6 0x38663489aca92e3279c4b889f70e2a0c3c4ef4e0d80e215524b8c9e71b8e148c4ef871b2846134c443886909c6247c089926912e1375e2fb8c809ba71a7c3a1992c9b8f371c2bb89da9b8f15e42b989fb359a27826dac425264d364630b99389af30ddc4524d758a2a141c01784009adb08ec10b4d6b809e014c2904a219442287c0194d61858e0a026a9c67f270d2ece1ee8bb29aa302ac33997b09a9f038c07596649a9b68841dd4d4585de6bca69cc16124e932ce2de821f1dfd22de34988b6995f0e5493d4c9382c2677a5d9c113212d2e5e212938128e611aa560c37726e92a9e0bd8fc8954720a436d9a66953f1354c704a9d822666c23d3c73b0f4d2a6e26994f885f316e43a383ff0d4268cc38485f32cfe0be205ec433017a123a54cc1652a3d29962d9999694934a9c1ad44418dc61b5c36e86e5253110ee220862f087528262dc85b70c4922de86c88b70db64f4a45bc7950daa4362452c6630ef91ee62d9866908421ee2426d3592472156c2ac86350dbe1e523d3c68d25dd1d2e39b96f48e571c7c089830c8e5309541ca83648e4b023c01946078dce1b7c1c7928526e5181626d8e0d0a4a37ea28bc1b5012a06e20eec013008200fc19540af86ea64c2034c4f126f60fd4b2c81268027004c1ce86eb310a32cc03495ff039202bcbd087350a525fac395872905f61c2c0ee851711b64c9430286612d923292302d4231b41145e39a85292542534470c8da107b71a7ccd241dd89a21cd42948667350223c447788f3114621a443988a10f5a0f6cd7d9a87254243a43039af6815f5fac6598069109a145c05780130e161bacc4281c906a669bc66e860103b9145e6598069109a136c0e480af00265fac39486eb0c0a3294c429a6f19ce145cd3f460f8b66183a302c0af28de004a28bc73319c102be0578cbf0a2e01a465997eb0e16180442681dd870a077228bc7291985107e02493c687b70f6c30285c285db1a649bb4069815e01a465840afb5de004a034c0af00261baccae8a09196601a4bf586010cce4c2447888b134f21c2cb738013015e52046b94069afd632cc3008a09261223c445198a503de01a44268013015e1a9c38586ef0dda59f4b238d750d0e580c15d9b0a80d321346a780af141232ccbf5866700261bac98488f1116201a4cae8d74815f2824659884d2fd6199c05785b30e521c2c176841f1a2235d45d9824d0d12145c6a7930908464ce228bc42b0d121804333930911e2228c458867f36025a9220fc70b2fd632cc0578a09109a0bb430086670026107c67f96e728de343a20fc70b2fd632cc0578a09109a0bb4300866700261c94378841f261223c447788a3115a22c445096a50eae1e9c35a84a3172e145c6a897a30e95107e38587292fd632cc0578a09109a0bb430086670b661c94378867f0ace4c2447888ef114622c445096a50eae0f5c3d386b50922115420f842b116e09345d047a78d061a245db8ba133de2ec2176c6010cce0bb43d39a7885db199c2d98d1117660bb4591484d80261bacaff40afaa5a004e0578013196d1e9ed6288c08eaf1cd49c540698d0e01a23a5c7330d1e177229bc669114a4fba256c67331150d4e39995268633159c917430f8cce51e20eec4db0392199cb4788f111de228c43488a1314a500c3ab81ef0dbe0cc4d0484e281f7011482040afafd602bc3a58667196603ecb4788f1114662940f7870b09b623bc4508757066221a43a886df09c60444a0340fb80261ca467780fb03ba1e9cbf58667002616cc385831935ca32245c18ca715ea0bb621286952675078647794cc83bb5fac33380af00261c2c0ee836f1b8632520eec1d7061e03ea0c1c5af097a15aa07dc01319d21d2cbf58a652fd61d2cd8b97eb0e964c2438597eb015e1d2c333883f0b8a32ccb52803b03ba21340c1801311e223a49ac8a4932661d4c0f084ad109a0774bf58cb30e96060c33380af002616cc17d870b139e325407d8ca72af6634c671950f170503ee3a8853711621a1c21298e3342a22dc07d835305d9292647493590dbe1ccc6718c952af6329c212855d02c20dfc57a885f82ca3222426c1dd2fd61d2c33380af002632cc392870b0de2072426d968f11e26bb44589a7919c667bc65341dd83ba004c662474b80261ca467741dd80261ca467797eb196602bc53292a0815f004c38597eb196602bc0ee874b10be54ac38597eb1966004c05781dd0e96217ca90816106fe346c0b28b2e8e97181c2fc860505f635ac54f8a9d1ba60f742698667299a6bac47888ef31e2228c42788690e966124ade9b0d09c203ec068814328ad0776bf580af0cce32cc2fc86010bea004c2d986eb109a077466e8dd91c126a0447888ef11d221cc9ac94231492368cd5295a507da57f46fb41ddafd632cc2fc801319c617d4bf580af0cce004c65b968f11d24d64a1181dd194d21362fa884d2de232ccbf58601002633a2524c6a10d46368c5f398e3362205841bf8d3c90a746942e09152909b02bcbf58cb30bf2004c6e994d5109a508c6ce484dafd632cc2fc80130c02675c712484b8e6a53223d9d13f02fe3f6a0eec67109665b12057ccb300261ca46ef80af09b60724bf586011c5e17e471586970bea07746d4942329764d6442f88910ce269d436441ddab4a67c46fe94dd1ae102be3948cb32fd618040098e2f0bf2) (ReplayFast.packedGroup 6 0x3a4b4645c3a9e6192c32a86430b864e243658a0928af090c13f45c38b72338c2db8cdb19da17e4ce98f3d075633b4a7986ad28ae2824110951f06de16dc66d870f0b72338c2fc89cb139e0b7c78a8f251d9e3da40698145290e33bc333942b11e2228c2e184150f69547e1b785b919c61ccc2db8cdb0e1e17e4291875111b61eaca15948719dd53ce16f94f329f30b64a6054f385b24e262dc8ce30b6e336c9c48ceca9831bdc2db85b90dde51143b453bf8b7216f411c821a873f5304028864b0caa0e7c9df94c18e0a53029f9c5b90b7a08f410d53c78fda070a710ce2106ee0dc46a14e2196ba0dcc5814dd79d2a3a942ed8e9897c7192c32a9a3a85bf0b7c7be8be305be192c32a86431bae38829e0c3412e8e09fa6ebcdd705b233a2710c5b70b7a1b2ca79834506825e026ebd3c706824fcc2de85b7068a080c377864317c6493471086550e0a16e453683ad06ca4f041b98dd71a6d4f0679a8be385be3df479f94f9074e0ecc16f93c117c6543e78295271e792f8e2db85b917c62f9c2fb8bdaa9f3192c32a83b3074e0ac2a75d4eb1d8553ce9e385b70b723394d518e24a9d73aec2ed8ecca99353247be45c78cce1c542e393089e7f16e42de8a509db73cfc2e08eda9ceb3b8426f8e74a9933c142ed8f4ca98339ec7324e218b6e16e471053a3862e59b29c8cf7d1e8217047754e7b82d205ac98b4aa18e365302536c6550c8609fa16fc2df0b6e16e4a5944c399de30041b98c8885bf53ac3b286430dde130c73d8a6d068e0b7ca64951e94db1bdc32586530e0616e4027804d00a62a84244851d14624e445364fa3834e0daa261c9d129d63e8c32586430d9e130c4e6929a9f4753e43258fa30caa16e42de824904364e8a73dc5b70b7239ea7d1d4eb0eca16e42db94f906820d1c66894f32966543c7d1952b1e793e8e4b38fa2aa5716dc2dc94b30d8e549e1478f14aa3f4934b46550f8b7216f4124821b1e0953e6a7586550c860d041d683a72e6209faa79d4eb06825cc43b286550c865c941da83b904fd3e8e4b48fa32e0153ae1248a08a8435084738c17b02e239c2a6ac24714115326325864307661b3a9e0c64b0c864f02a61c6550c860b6413f54c18cce370aa5cd72d1d15282e5058752a93f08f410c5421a84239caa35c23926793b5611682311da9515e32586430d95514e37b86ef0ed5507e11880d305893c6e77885db1e353bce76985c11de50b5616582d526793886c618e20a7e716dc2dc93f2a7f70c14b3953f398be17dc6334d9d8d061a1c6ce53dd847a4cf29e9c5b70b7201f431153c78b724f1c30085f71c514f1e2db85b93182387a9c5c6b31e294e262fc99d28bbf1ccc38785f92986177a9c3c5b70b7208f4311515d86060c148ae498f931e250a9bbc5452b694dae6398b5d0226377a9b4c6490ca21b2a9b3c013331a514a99dc5710f414ce6bfe880aa6432d445ad85fb16ad4c46066813f02f6070a982c7310f214c06331932ca5ff072466652ef831e48ba953c55925c6566a942d1432452161c910527f8c8261aa51ac1c91469490e398871109b62a5cb7c4dc789b61d524fbc66b0e1a17ecb70948293b7187c04049d3a28605ec0b890a32c3243fa273c6eb0de235aa267c9f7099e278c273806f00a601344e9983f0e42371c4ed90971fb713242cf99929b8f1c84243859f1b8d274e03889d30aa1371e3c389e78c825f7a4e9c9f1099e278c27389df13a6490c4ed49d39fb627dc26789e309ce014c0268523090e507c6e3859f13da274ca6383f913cd490e4f88fdb24861e444fd524393e201cc6e99a691902189cd7c89ec93ef490c026805309ce133c4f189f71b8e425c4ed5243899e278c2cf84e7245d371e258848693ef371c4fb521b8e1a6bb26e3cdc713da274c26789e309ce01bc029804d2436276c243859f245d486e23084950992488a6e3c4cf13c6139c90d8dc713f5486e4e9804d00a6139c26789e3283e4cbc4ed5097a446486c23190489b8f0134029941f13b6374c9b48c8126ce2782267c58509ce01bc029804d0a46133c4fd924313da371c84b89db0996436624d92229b8f27b42c2806f00a601344e984cd0946121c4ed90d90b11133e2c280710a9e139c6e389f7099e19ec3b98585003e0134027927f1ad61bc438198fd037606cc1d5924ca4ff01c4934c7410aa9133e4e984e7009e148c934889311224364992923913b651949c684cf34663202934c053009a16249258491090e276a84bc6a50856123a6e3d09713a6139c029804d0a4649a44ed84870856124424785890d4a1a844488dc713f549a62c284e700a6148c21290d90b12126c4f6924313f61a44993932d13c2199c4f39a0719021cdca7889dea48701c49b58554a1b31094029804f112622449929239286a49ac92e84cf13c227ec3a28520a12f139c029804d0a46436424389db0926425a86cc5230922425ed3d93250f56519436c94829b8f5b4c64044e789ce371c820c0710a9d139e273857d13b5383634d8053009a10ac9c449718c2a320248fc7273591139e48f89f709ce1c5c4ef491f92e238346e389e30a46277c78c8491093627b430d93010da209ac94e44e79c1a25c46e389e30a46247cd6989ed0b9e0f5c4ef9a0510ca224447484e70b1605f43bf4e0d9b8e38327edc7310e6627ec6e98c809f933f5c87c81752135))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0ee8e59009a23443eb84cb0ffe1fd403c80172e6a2f8c06047ff8dee1c0cb2187f9833214823fac64b0c86276c36547d783ba394406780c51cb211e478741dd8a7a045472880c503ba234473541dd87721f5c36393bf03ba1fd47338e5b0bb6395a0eed3bf0e0a16dc020803f03ba1fe43ff8f1b12fa0edcbb547f98e0a077401f80412e4225b23ebc6c70b720ee43eb89b30feb0134363815b0dee1c0c37793d90ed2590c290967f08f258fa3ebcf410b6e16e473389b519a626cc2e093d9047e395229ec0551d9d04567288055022a0a9c2d2859f1d910a9e0688f5c822b1bdc38181150a3a146c2b78f30822b394402a93f3022a14f43eb82a71d22168c74f47d79d8e168c7b0453d9e820f5c329864308ba168c76742a78b0a033c062805500c6019c7a085b70b7207d47298ebd1d861b1c15183c909d653ac1fb8d5b1bd221041ee88790a7907d62d18f72822b394406880551d8a3d542cb8f5680ab019c7a080cd018e3c5402a8e471c661b1c1518e4f1c7e234472283c90bb6045471b87d71c7203dc0fa82a707ee5964ba142a791a2391427484eb1c9a39242cc81570a9d07d602a80cd022a38dc0338e47018e38cc78a82a31c7e1b1c72788d11c8a176c0fa8f410792013406187050b721bbc71a82a709d639249dd93871c820cac71e830517f11f5e0d28e4c854f601440541f59e8216dc2dc804114fe170471e411580aa03340638e330356393202acf1501aa018c7a083d70b721bbc01e826d00aa397c1388edf009a02341518f27262e3be407781f50b823d643fa87f91d5e0a9ca8f81151cfa1f5c184882111da5e6c0d58f1d2c763d923fcc26d1dbe2954bbc8e7c854f035402a8f151e8209b476f81f50b823d6472f804d007a023498b82711e4e030c38186550e0a3abc1b5810f02e60a9ca878f38854f091c01e86f70e0616e42dd82a72d8a06bc20292b102ae146a3fac0d500aa3c541368edf1cbe013401e808d262e03bc13880630fea1fe43ea81152cd23a6a08acf27007a04520fac0d51e2a09b402a8edf1cbe0a8c77c804d007a023498b80ef04e23c9c03181f50fea1fe43ea8d311d360456ac4951f2ec639f418481149a63018cb3441f583be01940fa4055818e015473548d188ea3cc202ac05530ba06947b647ff9e820f5c76d85db1de50156026803d011a4c5c78a82a30d8e09b402a80c30e0a3b8c69880c1051223447738f310ffe3bfc77547ff81de3d042dc8e8f1d263a5474c8dd703be0f241058c811d661ffa798c5b90b76100a77fcee7011a3c5401e951f03563d24743808d1e821704026803d262e03bc1518eff061209c47984f4984e25d8a77fc063022a1f543fc81f71dfd3b9e78a86c71ef934c6771804d007a023498b80ef1e2a1b1c136846108f211d46984eb39e8200ec0ef8167002934c63828f15054601547a0803b0caa16dc2dc8eff1dce3acc7518f491eee077c1e485c10bb65e9c42181a9002a0db40b38d309dc73c54046804d007a4c5c13680ef2ece3b8a77ec3c907e53b8e78a82a300c601940618ee31dfa077cbd180c10512200e4018126af4711e47b64f1581a63c52bc0c40d26f95dfe208937c9ddf3bbc1368ee8ae5b1ec49ed970382e25fb2052c7bd01495c06758816f1d055be675881731e59547e027951e839b0734b78d85905815b4e0a381391d393bd602580491de94cf6110933d1dd1397e06a8e5ead93072461b56c58c96194cbad81af09093d2e7b3977f1e95318e32a86432d1a0a0a62dc5b918b6318c6e1860118c15ab607b9752ad4b165c7bc538ba7163df2b46c5bd0b76013404680330e061c140c8818b021d318e2dc8c6318b559fe02693b8acfb1b24bab560b826e582a48ace7712290b0e04282c2a88b532452c46c78b6e16e43639444ac1b3d842758e9e89cb134427255b5ae723394ac7cf7d27163d727a0d72b1e81535632585b70c8616e431094d50d9d562602781050e4955eeb06809eaae31bdc381804f00a61472ab7c0f70251552e0269570aa5b0ed4a29552b85260b0aa93c44d0ad9547e07e9316aa1f0d2c56f54f3889a521c2b453f38b7216ec20253dd8a7a136c2a047258b7a16ec01e8724854708e4151933c83e71fbc3fb87d1028208b41828115001e07ca9c4c2332c714e1e38286ef04d60ca4b0245c3844e082216ac64b0c860b542e193dd0d95170e2e1864327be08f450445c38dee1bbc79f85c2a5b71bdc37793870ed1370e2fc85f719c9170e9f9876885bf53cc2e1838d0b7216f416f821f2a1e2e0a16fc2df0b860e3437b864b0caa190c37782b127e61da436593888b87521ca7985c32a3e0dbc16f86f70dde1dac3b485b919c616dc66d864b0c8633bc333871525b61b3c6e18c952e06549a6e1c6f70dde0b7c3b485b719b633bc38a86670bea370c65b55278bea274425984c1194e5a34472854919894b6e2db8cdb0e2a199ca7985c32a3e0dbc37b86ef05be1da43b585f50e9216e467189cb139e192c32986430b7633a431182212a4e54ac96d8cd10a8a32dc1f38cc5080a370c64a84550b261df424288f1322a329a96dcf151e4a3b3c7ae80d3028a129c96d552b8b72338c34185b719b6199c2fa84912dc250aaa93d4f30b86547c1d58f3caa3f1bdc37782df0ed21dac4e885b70caa190c2dc924d078a056ca8f94570c45547e32586430d9e) (ReplayFast.packedGroup 6 0x6b1c17d8946921f6b1c17d838900ee00fc03c890f212122be51a8a789013202453f406780ce40d241fc73d2bfd20a61c49a9a901318042fc8a908b8b1a7c3a194ff0ae21004b8b455f884a6bd226ec38f049a157a0fac94d358e07d44a98983071219f4bbb825513de13741b8893689bb13744a69ac703ea0e2433e977704aa27bc1c78b89151222bc67286610ca2092cc7682bb12a6260c34988bb249e1cbc39b882910122a520fac94d03ea0df433e8ede83eb25344a985c503ea0aec4ac45c58e6222bc26e89eb130222ec1b8893483eb25345c4873112a6137448c838903ea27944be88bb06e224ba0fac079115e25345c487490c521cc426e8693007e1c3c33086012d421adcb65838f118625bc41f81f50b89254ec56894d9232271a4a3c07700f2243e4a38349121d251e01f804106020c0c83b490f807e01048ac8309210d22ee1719608915f00f402088bb12320e2433988af28122ad2457c919007a010448788af13e9243e398836f09ba2464b0482e3070a262226ec4dd1ab62464c56896489bb24646ad8965128e13744af866f12a6253448749539ab6251c01f8ebf12a6266c8484ebf9ab624641c4896489bb356c26e8952929b356c1b783712eee09544a64959871263b226ecd5b128e356c48c89651712256433086850d5a1c7401f803d008201e41c4827d05766b1c4b0862909ba1cc430096cb03eb0c040fa44dd9ab624644b28b8912b21984356871d0b6600fc020804300f2258431487310c025a9c2e2907522ca227426e96bc9337044c487494986e622da48ccd5b12923be44cd89189d5f17d4b01499b807a010412a837b2e25246677f8919071a268c4cd9a6b24e9246648c8ebf1346266c4df997b2999246677f8eaf133625b438c8ebf0cc60104b4f934711d226cc4d192390ba24c0c4d686df07ba4c6c48c4f0b9ab6252277fcd5b12923be64cb8ebf0cc622dc1ba8918916f0e3c45b4ee786f609f2771c4a324413afe75f89a29b231a5c6c84edf84aa5dda45bc24d116d3b6e01e804111753afe4dc8ebf0ef23b0e33994089ac319b46b04ebfa9f626fa759c38f2b413abe01f804100260de49334d618082010cd424d5b9ab600f40208d609ab7356c4d1952113353aa69b88ea5a5ee5a7a74fc03f280d175e39185d69d3b004ca7b45d78082010c33b85d69d371a1435b4e998cde6ae2722c0410086391274bc71b087d3a4e0b8816f1f353a3e33d93949cfb1a1473ac6632de93586128867f1ac139be91c8e189ab7356c4e34e6b8d226622733c0472921399601e80431fc6485c21b92249cbf492c72dd2591c31396636f93709caf48e4cf04a7f8bf629fa505c70d06120c145054e558cda175a729c5b327c9367e26a8d9e9c9f1354b5c4e4d89aa198cb5c4e498cd65292723d1050612446a705c6631c15356e1c48d5a9c8b1c8ca924e419f22418c0b890569c7f02fcc30988c93cb27945c489f49c7b26b45c489c69c6f1ccc2fd94029c671c34b734deb810a0314abd9aba9bd3100c2904dd789b66bb25c4c7271711356e128867d2eed34c6028804d0cb6193c15c4c63879201b4424961b07e52f8e2e0981d328523b611e85e70c452346b7881ca90f305a417b8e64908f037c23a979308051ffe01a80452e9d1fe696f9593042d1fd606598148f3b5784009831c8edb04e4ba447539d52070a29ed2ff16450a9e39b94f083eb0c1484741dd896e62aa033d20708c647f2031c53d00ce07d429e806302b6019c3ce87530dee1c0c2aa854f29f2077446887f880c71e743a980670a7a018c37b87050dde5cec9f987f51ec23d1cb0687ff04da1b1c193876d1ede5d54153973c8fff14f43ce87f500c6030c0ee86430caa09fc01e8c6302a6618a3fac79d0a7a018c1388f0d019239840cc8f6c8f3b521c033952700c51d4e033853d00c6521c3a985a32a4d1d4e29e8063007a195432183b5077209fcbae968d03bb3c340648e6080cf14f403180670f3a07743a987d7807a5a323cecf4107ae194c32184552faa3d540658e6083bb0774a43856a83bb019c29e80631e820f5c37b864b0e061c1437781dd04da0cac3eb85610b42165c3b5851b0f3a0b7c1db8e77297230d461e94fd187d1f5e0ee853d0ace0a8e32186ef076e49320eec0670a7a018c01e968d0545019e29e87050dde0774baa96d100c614f40ee80670186009ca4386430ca63d041eb80ab08aa1bdc32585b70b721bbc13685670b42165cd4c876b0c425ce4672938b1ead019e0a987050dde019c08f82a304da0edc19341dd8a7a018c0ee80670ea70ee4151d76f1cb2032c78541ddaeba14f403180c30caa009c1da83b911cd045639887172bf61d4a033c03d0b7a16ecaa540639ca2018c06780c51cb2015475e81991e1d018e3eb8e51018a015403182a30772394a031c7d703ba1b1c08a973b27e60154031806700ca3d043fa83b91d8e3aeca758ec3079213ac1fb9807108e003cbcb47f58fae01541dc8e908faf077436381152e764fcc72880c500aa1bdc2dc86ef0eda4efc3ff87d71d3a3a9474b8dd70fe91ffe37b86ef0eda3afc2dc8ec71d9a53ac3fac74f19bd1f5e9df86f70d8e1bbc3b6973b27e616e4b9c8cdf19823d142758a7b0332396a153cf410b6e39d426f84db1d1239bc2e08dea83bb0a9c72841159ca203447ae81151ca2033c06280c30a7a)) (q (ReplayFast.packedGroup 6 0xecbdd49d7802652624e6c665322d091e00b824727b1172600985c8938f0354bc049bf886e25424dcc37528e926ce38f95da935b0f7490249a38dd61bc428e499b828e05143aa4997a6be5b049f748d5a8ce51cc46a4989b5ce4bdcced480d81a60a3c4c4880c931f05dcbb24989851e0894b25432b80260caa4c1d3e127b92606009929292fb19c46c8941d0b72255ca0b96fd358244e4b8446198c3250524b7c017253525b600b97e892cf0894023813d083a4f24a5043f3806a5cb2006c7c9108a02cc00683f292cb19843318cd892c30504182833492bf0554a69495b882600ec06a81450f6120be0ab85550a9e1d8c3ae8765301e0c7cb2e84d730410e46093882f072125661f895fc915701f431342158bba22ac23240bd802e1aa43a383ff0be64a2c05e8215269248dc098852092a71c3438c936492a30334b81494f8826106c8ff494d806e00d47c6479d82ae1e724a3c735128714b4a68493d8d0e22c442c8495307124de210868708c924d619c8919afc204aa487c293052245f2457d017201a0a3c81748098946519c9ac8891348119b61639593055e4b74c2d464f802e1c049d8935c8baf42440bd8fcc8bab00ac017816c8ba705c496945c581be58b22dfc41507bd119e09e813b238511760be9764803b05c400e4109828603542c3817d02110d4e00982f306590a1609e81288433128c24a8d0283eb20ac9d2933311ea4d842ae40798cfa09f414181e5040501de00b80812776091c3b44075802e03acc2a93bb0ed1019e336861b30dd010e00b804f27ad01060658463016900f638b9495317d007601a80cd2f8d005e0fa8017139a010c1c280170026663437d803d008200741d6879f0c8219441424043802e010474f403f8e1a580a00ec017070a63b200dc3532095005e00e807712da243c6ad803f008224dc22e93ad08ce006c03a801712ca253c4ad866300ce258439990a7141645ba00dc04100861754c4885d2802f119c00d80791ab601dc22e93ad04320d4c00b446780ee11749d685bf00f2175c3114353a3f20a648c8407580ee11749d68937003a16fc404807500ce2a542fb8a8880cf117403b83530b7e019a03aca050bee280a00bc45d002e01d46ad8353018240c400d80791ab601dc22e93ad0432005c03a8353018225b401f8041202240147f4828f06120c1480d902b0766408a22ec39d00ed019e03a803d008655ccc4d86410c9e117c22e8595099500761a9801d0b7e287c03384a3142e01dc2e2846706a616fc03b85c50baf010402180791c8a19e431385d288cf0d4c00e8a1b0b7e287c03a8435099201e43118a190bee3992033c90f06a60074514866b12da1c642df8d5b12a201d421a84c900ee005c060801b00f2019c15d98ed06de0dec4eb82e3049a50441c68293051e4eb44574067803a0d4c4878a2912da019c46087ab08cd019e00e83531ab625442df8a1f0d12243c514866b0d7100766ad85bf003a257c24a8687121e2594335842100ea0d4c21a84c900ee25b400d804100f2175c23388f110b222c423286b507da17d403399590432256c2ed91488baf010c90544678cd65a5a033cd5b0082010c2fa85c13251007603b896d0b7e243c2338aa50e32175c2498a7512320e3449a801d0ae251ec52d401d80ea16fc1a98435099201dc00b8d5b018200f400e80432cae100c03384371f0d24d61c6807706a6356c00d801d00f2118c14c85792cae086420191809233119c2df85d7092629d44878aa50cd601dc4b6803d00864e5c4f5857907463f4421b91e68baf16fc03a8353086a132400b8d5b018240fc23385bf121e2a94335896d0e3201d41a984350992175c14b8f5b337e23a4a4145d78b7e243c552866b00ea0d4c21a84c900ee25b49cb89eb074624d41bb837b2399119e03a85bf06a610d42648077002e356c0608041092a119c2eb8edd200224641ce916092331994149829726c666fc45f45d7807e426c4b68305238225b418491d9121e00f41da893d1fae05ec89d44678cca25b438c877b092a199434a842100ea16fc1a98435099201dc00b8d5b0182006c03c88f111d2216445886b90d6a17d42eb84671cba0fb4cdf9959051622be10c900a8baf12543328d5b003601e41468291337e085c77b407783ea25b42df8aad06a628bc48c88e9149a4a244878abf0cc601dc03a803f008201e445789471576253450785d7151e250c4c784d32636170483b494d921e07d455f8dd51c8a2a324a3c1f50082010c2fa860132422a32457c90f03ea2afc38c8d5b12ce1a24b0188af13f20b8c1b9824d06b605944a1491983ea16fc556890f157e25b438c8d791285208e411969c86a707d44e6858106a61a941ce9abd137d22be15d803d00823b9a1a9c7490d4a16fc020804300f224641ce923f2f42654c37586270baa22bc4d689b306a6268a49bc5bf1371246648789c68b8b356c00d801d0b8916fe48c8edb06f616fc4b68edb06de07d44d68e3d137e27344cb866d1ac2654438c82e3134626cc37584d30e664ffc1c692988b7f16fc785896d1db607d44fc824d05c6243c0fa8abf0cce1c741b794128b7f16fc03c867305b24ff4312892f8e86621248ccec3121f0e2492b890f071200fc0208919064a25b248cd8ad00ee01e41a4490f871201dc020807905f66b1c487891922be0c141a491bc9233) (q (ReplayFast.packedGroup 6 0x242a21fd6cd087e6b1c41544438dce0d5a21fc9012b6e38b4672882b109a10fc9a285851b66373c3a38795071209442214795887e2404adb8bbb0d26629c3ca482b920256dc415890b91e61e5c3cc86d50c561dec675482b920238b4479882b109a4d543cb87990daa18ac3bd846d19cd213648095b2905724043cc890111e618ac3f4931f0f2d1fa648085f3a68a338221fc585087e159a236ccc3273e329221fc4d312021e5c36a87990c6a155c443886932361ce4397935510561fa42368e2d2b6e5bb421f95b70be510fe21f890b02ca2bc2415c9012b6e38b4672934519ba1cfc9aa87970f321ce43408693325a24945be47e98fd211841b789012b6e4d14415939b0f2e1ce4426897712763202426ce2d12ee320a3f4c36f120238b441587e912ee4e6cacf47e986de2404adb934510564e6c9aa87970e7225dc640884d1a1111b62c285670fd211b41be896a92ef16141c1856692d72404adb9345190238b49aa87970e72320c49dcc85109b185cd5f47e988da2404adb87e9109a219426995b71c5a4d543cb87990daa1cbc39c862b3236666421f8c871217320cb768c84887f1a04c9686930c6e16143bb85671216096c21f89259942244e05e8cbe887f5bb43378ca31982270495f9987192210fc66b490b96fa5bb45bf47e992024d142c287e90f321a1466e96ed0acd1fa648085f3a68a337a236c9011056568c4808798888719bc92680130b721fa434b929d05b262acb1b927308860cbc736846d0be52426c8498e291bb0524bcc485d82ca26e240bc11106620ca23f4c7730d2e19bc32e47e78cde1b3a2f0d25f2fb9171e2c499570d69150ea338165310513960e981cf010112ae01a8039007600dc8398f8f08a241ba1a7c397284d0c361cb955b2dad06161bd8995358e0e14186836f030a244c38c8817054d0616d638385061a0dbc0b28035006e06143f48815054e25aa186c36f006a00e401b893b13e6261c1718165030a1fa440a87e7061907864d9871f03c10aa633195dd33b50a9e38c8a8683c31344c8640618e2e3754a72969e80bb28bc02e89c480bf07544b7405d83c2017441f89ca80bb26c42e381e1054e26ac02e87371212017c4fe8061143a4dc447d87ab35ce2842030c61b342236442a58f3880bf24249918067143901760f085c71356017438b82a913621a2c39b85b500be134c6ea886510d24d6491c87bb11de48f4ac8879505c218bc0b0834f071a1df42f089e880bf26c439b937111fa21a438b8dd480bb07844d885c7054e26ac154868b0e6e01742a5854512162904331937111fe22c402f80610bea18743b28e9b1c8a0aec0ed83c506de4dd2030c4b10cee1c8c01b95e530de15dc05d98632149017e46e89fe80bb0aa439b8a4126e223fc47d88b1264a1eac46e86630b0a017402f8061007200ec27285f534b612ac42e887d0a8648442e5916889cb1dbc1a089770e322492154c61b05510a9e2e382a713ba28e2153c9b103c20a9ca2d89a111fa21a427242a7940e0a9c5194a078a8a1d04abe9449136e4e3475287170e3225da0f0c9b103c2297ccb18a071571277638b89dd1ba9281e5228737145e53c455941e1945e2acc52281e1144613944eeda0510c9139638b84e483c329145178ab303c2281c25887171baa21a44779b092d3e2ae4d498ce483c3291438b84e510d20782272c03b006e13922e3ca2f0b8e27120ecc4bd03b124963be892506ea533c4ee897706fe55f40b092e11465171e01c803b0b8d2a1e01c803706e66732517dac7145e69dc5034a2fb58e4bc45438035007228bc5224f458dce0d6a3f3c6db0db200d401b8165030a5ccc3f34dd589a6646a033c2d900ce186c0ff86d11baa3bdc79cc3470edd3cc609d8aad2fc24ae2793c3032ce53c7610f80310805215e39d83f10d1a109426a885708c93c6e09e814320a1005e00b93bc873f005c1cf4e7b802e39ea4edc01713b53c5600b93a88da7005c3694f0b802e6aa277fc0172b090ff600b83fc87c7005c1f14efd802e67f277cc01731453bde00b93ea9dcf005cc224edf802e614276ec0172775076600b81d89db7005cc2a4ec3802e55fa75fc01729cd3a7e00b95649ccb005c91b42cd802e0b3272ec01725cd391600b8f4e9c7b005c9ec48a7802e229a6eac01727d9364600b93b89af3005c9a4442f802e10ba6b0c017262d356e00b92ba9967005c9584033802e00ca040c01701012f8e3498a8c975f102c6314b8996fe0e3c6424abf843a54c411e876e957751fc2ac4ab5802e4e9a556c13b024d2a962c29242940b00e450249c78096271a2e9c1450ba51db607b876c952b08bc5f14a9185de4d9a20fc039083d1c6e334993c861f1c6c1874a8f839232aa546c73931012a2638b947894ff593c7a0482fae5620ba05ec57d017924de24a893694f31ddca8e47f5808a1fd253ac7191af1296e2dc8cb28c0f1a4c3034a4d8e22557a51ac71b361928be334990e94536b1ccce430b8e3e0c2a4c7c0f3131d287e2058efc8447088cc0c47458e8a4cea1eac4d707a9286e3428bae94330314d5d4a1780265462193c013064d0cb6009832c8653004c194472d80261cb2507c04721a9282e16c837b31412816171998488b719c422d4a03ae564af224fc687093d27e60099a0086170b8c18549f58e3e572a4f7c719311127ae398989e93cb) (ReplayFast.packedGroup 6 0x4fc0e153478192033c7bf533baaf65f72991c14f2fad4c7e15e937ea62f02cc3e193c6a5cf063cc3052df80965dfa966c0e509994af607b8f30a577003c2e152b18cf249863919260a5374f7c1688838a533202cae99622a51700eca65528389d629623f4c33d0fd149ce02380d72921464e321865308b11f3623197a90f9a287a8bbc0d10f524fc43e187bf2fba124c050431380260c4c384514fa29e464c1159156a29f08b4118914ea23f45dc1129196a21b08a411a910ca2234444113911ea4cf070c9f180b0a4bf08d4ca052598472085a92bcc09189e0e3c5b3524b826e5014923d7e10669097e12f8032954b134c55248cb90b605fc46552438e8e147291ed58735953eae1ca825c9f1b0e24c3f4e4182ee05e47c6485b9f563902005c29100151f06149800a8023216c26f800900221f0291bd01d08c6469a912cf8908c63f5290bcfeb08c64262908c22d0462454a441c52d11064e0221dc3d70875482e319997c87b70bbc1ed8ade9dcf04bc0af467589361a1c2128465271e5a7a1edc67507b6482c37d8ee69187230cd3c4ee7abfe0e349ff97a133f24eb45788ae715d214b4773520b8df61bcca7b43db8cea0e3437d83db241657fc1a0956322fa0e141df520b871a1e962bf957287b70e3437d97a10e0e1bcc1ed857f30ce1e94320869924164b3429081512bfe1552905c6210bca62e21edc38d27fe5e845718af115ce2b9457783db305e2bb21edd7a107b62b8a773cae315d22bbc5738aed0936215a72dc341077d19d633a8af315ea0e3c5628ee715c219ac72d4ee795ea0e3c5628ee715de1a7448e82f105e61c14380842f2c8d3b9e33a8af515e6198c1c78ac51cb74cb4d218ae292871ce4573467595ea0e3c56283870cea61fc574467595ea5ebc5779ac715e20e1c1c78ac50de619d42c28af51286136c5724943b3c224043d6891d1cb6162457184911dce4d6a33acaef15ea6b1c578873133c223f443488a124162b9c4a18aeb0cea652c572520b95ea6b1c5788aef33c223fc42c8685071e2b141c6857d15c6126c2128469015a19b2188c311256d481e26a94a9270115d62ba97d09e933d2470c4f158e463c5253cd48f024d0e7e1cf8a7888731994458884f087269b435a52058e3e56ea8ffc15901d225b2327c7050c9d47f625184230d7223049929a611169005e0268016a3cf03dc20c96ad09b624928e1c235006e0504b1c51918ca6192c24441ff889603940a9980b2ec2020401581ff07d1460622896128b970394bf842a583c60a9402885cb343a10bcbe1517d82b6153a8b7c9b329ca55228b4d61f047a26c272dce5b345d4596ced95812bb1458615d83c2a2b3149494199daa293152c1669a3e843705941ad93af25c107ae0f5821aa27305bc852512385c6300288dc16d33f5150e1268542a20b1cdc39c8cbca207161c87c50fd85c631f2785c0bb1e15057e0e7815ea13f03740405023ac4a408a28bc51702d9423e89091c50b0e4702844c587213d30b63428c2c9fbb3f7487e8175214141d621586a109112dd61c78b74a0df5c1c0dd81b501b60202835c051047a0202832d0a502de451282bc3eb23a940d642793250f5a244a818c68520571ce4a4b5023a9da05b280dd5d1248d404634486870d062e9a7d6c18102fe41aa25cc4b901012a9e3238641009a014c2474a45948a3eb4891818120c92916553817d14894036b2a9222a017128c2498b1896272cec5838495162540161a096ab064a1e74aae500187ba2224443884f10d256f40c08a349fd3165c8f14fd18df60d927c9c0f12fcd086610c95a91a55086610c8cf5093633c27c8d0e721f21acc8814f8f817e20e27c3c16d2e0d22766688c7d071e2de238ec16533bd0d5638e82e30cd24fbc1ee889d2d7e4a2431e83549edf05944264f6daf925f2c0b64f6580fe153a7addaab268a32f27abc62f0ab53d16412932502ca621c2ac863d1e893d3e17198b48703004c177838130693d2648087ad24f13ce61b888ba9d371c7cb974e45839e074c4ed4dd5a14657849144aa7954e4222489c4230cca128c489855a9b8f075c66fc5730b553246291921a95372a6c4434b7f873a4eb255dc24d071e0d62475c58d11d61e0255cd6bb11112a460be8fb485ef0bdc0b48366950f1c446e34a45a0ca05fc7c94a418c7e1b94c7a4a39848609241954a2f99fa34dc38a947a943b19acb5b9466940f3a94ced49ff85c6394a309c613336d242e29687570bf6242a4fec4710b0527a634586852ad927761e783e6938b0944d3249c1819a05c43b649b981e64fea4d8c32705e2085a4d0c0f12ec9265622583e4930f03941338977af62605a4b5c035019e4df249dc13d081e13ac9ee4925827a15047b58284922716340b89926921703543aa8751133654422e3c6870936171a319c6350c66536a3e0d7ef086e1f02426d4e3087d20aecc1843e8dab1b5436f8aba8f330de45484797887e1e5c3cc93332b59200e4cb94ef2975002e112964b0f8e02c4004800b10051fa61de823f064d10fe4808797120210fc3cc47958e7e18543918768887f1a444808e2d2b5610fc650879512024d1471695ab087e3374adb8ce50e7e1a04c96873912251e564808e2d2b5610fc3498b7c88db11d4c26443f92021e643f48795087e240434887970e7211b23f4c43f0fd11e5621f89012b6e)))) (q (q (ReplayFast.packedGroup 6 0x190432482b095a72cf43318ad29fe7051409c90b885e3587c10f82f1064d2bee8469085060241ca569cb3f15922cf457d894915a53f9617b8d45023d3e167f28f8502ea3fcaa66c02903d2239aa65d1431fbe05c487f54a9ae8a59baa52c08f01fe05b2a4cc34107895256390924ca82734b41b88c52a7d71694b2650558196035c80e40d1819e03448d6439ba82641541cd854d04e60e742ba81d732e60544d4f45d78bae44a29a3c39d2fa142ae85591849d27506c74993eb20b91e8e1d19ae30f461becad350539f3e05ec829514b845a089c8a546bda68e1af2a48c423007951ee0bf817d1f3551d62cf84c4a8e76b1c2b5510da21a434aa1dc13f0272414aa18c13f028a421aa10d0ff214605d47ef5413a0aa6b3a9d8c3bf272b09144655055a0aa5f349ca50a7834e0f027f1cfe3228e05ec8535055a0aa4ec2855d3bb02f64ea282ac57920a93d0e7a08f112156102c7a1530782ba153a82ad0550d5a4a4498384caa7e7031c0668f88a7bf1bbc5238768a0ab41549ef8765272a069c0c793e5a7ca0efa82ac73d272a069c3cf9ac727e615a482a541182f63f0aa07d1191ffe42c40059112a80f05ac17a8032a0ab1cf49ca81a7031e16043cf964920a94f7e9ca9407034e1cf43cf940f27e66b1c820938f04e24f7a84dc17d21354fced6393f2a81f4e54a0792912c25503e2c09407358e158c82a5409a2763f5e7eb817b213541568a18fdf244241548515407831e4e5212cd3ad04b14e562bc9394a7ff508c2699430a72b4e54356929109964c1c2a641f383e645aa9fec16f02fa43c29fdc67f04d219729cac54d0e7a4a8c9ca9367073a45f49fd45db8bb646da9c7c567274d243e8c28f91121e05bc9c753fb836205442a753958a9a1cf49ca9ac7073a1e7c9f9c5672c914d1e0699346a7df05d40bb8fcca7db19fc14153eb82f63e9a9f2c271078547e609c81452175435e86b90b70d6643322edd1750bb6469a88ac6b323f1231e4639114938b2714b0f8280a1970c14925503da352432c064903ca7c3032400550c78192431a9efc3c1077e038c76e53d9ac1e3f7a9ebc765274d4f268a193c7a3c205cc87f50cba19646a203bc0e300ed4ef601382c701814eee7e18fe30d663f5a9dcc0710aa54ea69d49080a72b4e549d8c5790a994ea685386b321354e569ca93a902ae164c2a7510d82723f7c8869046a75f08c49bf53a9a72a1cf43ba939ea74f48848d986b324614e7e7b9879ca737214c8db5395a72a15e498385650d5a13148b88b1324414e562bc917ca727037403b538fa1021acc85351bfa276426c0b790f8a33f46fc88c4e419c82450a8b8d0a3228605bc87f490f9f2246140b7909a915f243c4579171233d4abecfd8e5ca37f42040b790e6a30b4abc88c50cba19646fc8c2903d218f04ec00550518d061a1c58b4fb19f6241447e5817121dd41460b9905083d7001c0f5832a9f7f3efc88b507d808e431a838d0711fc93efe7df817b20f91156321865308a9097e12e82f704bd45c614c9170a5a71c34b79410f8e0a1c0c08750ad8e6a1ccc65e448bac6e122a82dcc030946302a82ac17b16253e86178832a9f2f012c02390ac84e701ec2a8426384e6098a720d43b20b605c47cb48cb82ba0d2242dc8cb10b639047d090549ce30dc41bb8c869c7334d445c866327261e0271ad4211c7639c471a816f1c7141460bf8fa49f63449c7d8817921b93e767ce817b20a1029605292d2a7172b4c59e837315f54d867218ec8921f243c45751b984ca09d432e515b873a06d2876d6930155422e845816f21d945563239538a0d31904cdc5015a2aa40548345155b1d205fc0be8f96a02b639c7d84b538d5a2d4a7d7d0151f5d2c4e3568b132016126c5824b53aea22d4a838c17b1f09418ebeb81b8a0c316cc2da8e16913f1984387889f29a136763428d9ca0bf26a424d899e84f309e4c0f4c598c8e64aa62bc6ad18b2180462b4deb827e4dfa146c28d1bd5391e723905f20c20c04831504da0e24134845830522b5441e0a897d6a0e34134181830120e1420e33196e1209d34d669a98db1c29413e38c88a4a09b45548418309237140260258049008a40227cad36129193e0e01b803b006a3e522e6c5cd2c42441a709cf831c253ebe827904d027641827c1c0d31f05384e7c180d7019e3eba4a7c42b0911180e206894e8bfb180c30485fd1c254d9e2c0975a9ac3022498b410f821e35829b2c5bb281d3fbe0238feea6c3189c310824332a942ae01d80d5215546ae06980d52355231e06988c684b31a9c12c5115a22a231a80fc0d5018e407a0e6c0d30399405609f9014a6bb04e4cdd81c2a22b035c9ae51118b9a00c40f197b6a21b021496997270fdd441e2de8708a157104c7884fef809201147f74fed808e3fb2723ce4706060c148834fed808a3fb284fc0d101aa3ed245cc8b91999413e0a0813f026e42aa7fdd10d22213fe6026909e937f439c7e189bf23493ef602880808b87077c2e141fd83fa0cf41924fa9847e09141924f839f06033406a8fbc9f073ea406891148d7b1af47fc80c51f513dfe7c18ffb01a2032c7bf4ffb9f5e03147fd4f83819a03540638f82a02b051409c904e9f03013406c8080918f57c44639014917317ec45c46bd819a031c7c046bb8d7a18ac35d535d81923fea9adc44b2f594d560138132a693) (q (ReplayFast.packedGroup 6 0x2a061c2801d2bc232c4d638bfb15de044c2b390a2815f1c5c05784d3279528ee2b38dd4917318c4a6745fdb4a216221fbcd3b071e2f92131d4c91501007600e826304d616dc2dc86ad06de0ecc1db94c133a617f41fb8a3b1ee50fde7a0803b0b6e16e435684e91dd63c9476799d31eba08bc0a280551172128c1fb8c571ef128ee35685b929824cd429184912aaa5dc4a4385b70b722d4c51d8e38a353093431f5115a22a421a7cdcf9b2289098e1c48262a11b01349c94de9a08e434c87f9601228517be2f78de89eff198c45b4263803a0edc131908d003a3dfc13883a9076e098c27493cf2a3a485c28185692f9a46a290bcf7f269d46a682392192442118ca765139818e1db27bfc01d04c60edc7bf908d8632140c28081a50ace434c8a1922121fe3dd406a879d22e21db27ebd13928353e6e852817b1fc13dfe8d48503003a0ea41db81b12f9a00741db826304e23dfc27f8503086a0ecc2748faf1fae3e6c2b399649f373e6c8464fd79efe53647cd8fd7242e05ec91251a9803a0ea41db91a903714c36331930d2d51492e33198412d5111ee390855484c71ab400e897f2ca60edc1d491a9249615f43b9842b037211ec131524b803a1ab44bf856729f146a600e8151009e39725a9c5b70b721ab45a999d2a2ff0c148a950f5a2fe0a3c1499012a12b10340064fd3a32e42dc92590808caf42547e9817521e91916322865708b1007600e83890acd44e689c9100a347037c26651238462447a7cdcf9b038544560bd8fc6a21b50448405039a26a1f3489b4f9b8fda1fbc3ed93db1f36609481c8ff09f373e6c4058f9e9c7338e48a3400d901600343f043f780961ec4036883710920fda000c05927e200043d487c7108202cc50f903687ef0f24b1e83f6a13342640bd8fd4a10b2a548d1507d84ee454a81cc7ed0fde1f6c9ed97bf02513f6e09c81c29dfb6b1c2b34dd781ee5d0a62bc4ff1e990bc6a9882f0975f1bdc9ef4ac982d2501a3d1c5790f452a3e8918c888137026c0b6495f8202257a4fbc66334f12586116896093bb04dcb3a496781c252a20fec38503f910b621699ae88631d049bb43d588620f52034c6e700d11f5e01c89668f7b0b3c7ed42f98afa0be2358c70f2bf118763388efc842b1a3410a43f3819a0fca283c7111bad11d634189f687fb1d1c1fe43db8fb6202a0f9d11523dd06160b88e4a803b00749d1801d02ba155400e8185009a25bcd6380df0eca4e3a0c2c01d076a00740ae8555030a4f5c00e4185803a057435681f301ca587496684452c9a356c1ea857d030a023cb14827704d207b41d382c1837262ec082803283e700740ae85550ec61d740c281f30582013c0cf84fd27c265948fa8f751ee60f6a160c3a703710ac623094ec83e706848864185874e5472079c2771e61007600e81570aaa1ac400ec185050e00740c282c109d245c48a190a321fe1ef4a1880f30aaa070c0a887ed346a434a00ec1f3003a1ab49668445175e59320f9c185050e27720c2c389003a1ab42a4874103e603841d58185033206443eb8f812faa187413d826908ea4e3cb4a98d120d60ac4bad4475a7d611d423786ff0a4106160f9801d07560e2416080e10a921d240c2938f20d622bc91090a3239246cc87f904720aa050411897870f8e207419c418583e600741d582c10a921ab4b0e93eb08c215f4b8381bb2f4a141c11081851592428c8e491b3208e4864547921283e700741608c5713ba15247c0917122864e9c85191c90f7a50c412181f30385315e00e86ad259a1114b2689dd175f11ec7ba8f7327f5277600e82c104ee27748a14ac98096011481c4a8f828203245d749dd98ae45c484290a303e647223dec0d301aa46a200ec01d02ae1554358c7410ba73dd49cf45c7809641f2253c64d0cae123a22bc7810e2e66ca15ac199245d0076a7c87bd05820ad42aa815b02a2390429e9143244247248d98fdf21fe434c253823100390ad63de82c113ba152415a87bd0582115c2e381970332064430e906e8b8f0ad41e181af245d0ad63de82c1056a277421a82870ba50ad63de82c113ba1ef49d39649058210d42e996650a92148c1d581d3056a41ac45793a70bea48848d994211a661ac42e38ac893bb4884a108b128f7b0b04a7c87bc8c3b1d04a7587690c3a277454747bd8d5a547ca7184c5086a174e35e90ff2286428c8e48fdf2ff61ef42e9551f81d2132aa8ec1b10a0606daa8cc6eb32d1544683582b0a02f429480b91ca858348bc0c782c0a9f315f49174a8f829a14823e5ca8f19990b060d383c2816b032405a87cb058153b67ef90a3208e434c2f0880aa21b1af488654eb8e821bc491d8520a21b65948869142a9cf179c78e54e381be132aa6dc57d090d408e280850903710f6e38483db2045534e3bb958aa7c31ddc9f05085a692070c0a29084a7c30d8473d8708a7b3000cba1523390161f6c3f69348a17344647ff80c9281d42367ff960f1f69405e182916c9e63428c8e491b321a643fc8b580f3060a3cc27c9c6f70dea4fea714d2232c8246d270fd0d5214a41248da918f026e4f8270bd0d5214a472c7c992329a674f648234c57818e034c80b4b89971233b25e9cd3517a618042fb8bfd1c522f7c4a48c8097a734cc2fd8c5717a632044a48e169a672ff470f8d3312922f5a839d29303691926c2c81ca8c83) (ReplayFast.packedGroup 6 0x6b41df8d33008703ac12280429ad3031c1819b049a6727f40d683c093fb48bc69989fd0362160c23c928493fb4a142c189fd035e11846998de92452434c27592189acf03543b64d339a6606849174d33a45e4a1469981a7077e5c3c96583c09acb069c07f808f02da5434b9b4d33a45e160c0d284611aca10d46b390151a65359e2c18d65034e4a1423b83c104ca3dd4b194d65a50a35942c18461034a27f491490d3243213aca764d6598464a126b0c4eb0019355e0a38139219d029606680a496270e3c9b9494f9626253a6a5c4b512dd34a68f0914302fe3f7a62ed14302fa428a62bc3711a1530e67108c1506ea31ca57fce7117dd2b5ea998ad716aa0dcc57f4c2381ca584a60ed1050f25306615b87ec9767031c98b4b9d973a14c42928bc4973b2eec2968bb097371c5c38a871918712dd6d1084cc96a7096c1c993b6968f0b64a4c4b398e1a560a566cacd34462e42583c39931312b6ebc1808f2dd12b1e26a84d31b552a8639c8cb895031a14cef4a778a62397a302c6051b6e14b42928ddc88cf3fcc23390ae949f293c8a044c189820202537c2530065293e90f8587244d292e119937c9487031c6b04a3fa6525bda442c885345528f61bf81a72a1928ee2c1922a942719ac4a44a0d8ce64d2a500c6550e0a39ec98a46458ce2094434e8281089a62a222fc64508be02624edcf9d215d26b68808fe102ea42924c5d0711ff925e61979a07000d25567dc907902f6443a324d41f01a619223b8d09321e605d47e745f385b20e642f983990ee1253e8058b08925b3fac148907a911f192c32194d50d9120b6269920a90571a64c54480f8d3a67b23b8c25134621a74a88474b881a104c8fd46bf9a7631ac45d8be48003102c2318000815f6b1c05742cda11a005c36740af815e159c7b940af86f66b1c35f82cd015e15242b38d91003e0084496816d04e204741db8e408d9b4e94c1946bf803a0b3453b80af0a923972333c4d3338d194690c969123190b361bd99630599183e34d894e859b0b3416c80ae859b6b1c0578549003a0b345218e5c859b02bc2a4801d06de0edc1d4860f0afa199c55482cd0ca1199e2a485fd02c24aba328ce2f07ee368421f93332845183e05783a9076e1524c5d8e5c8bfb134c95345f38d3a02e4ac945918ce21b3229bd42b0cce6c4447843e5809e06ca1aad32926561dfa162d23924b902becb1837b015d0b0e14982c2815f0e140578a3b0e822a044ab879d06de0b141f2874106aa19cca0b9ac70ada152429b9a311baa1d2a29bdac70ada17d43b285f3214647242c885fd16ca14dc5da45fd871e22dc4f7866b183116466038d130a6f0c14d5743e58e820d543399417358e15b42a48d571a322cb45258dc9288637544ed86690be60b6c5de8d7d071e093494742c5815e1d04540835507d66b1c33994170ada255c3ce801d058a1b449b486cb0d36131c736974d00fa030c06f8281065e080c7c18031080640248d99213214648c48239143231a08cc20b813f2e510d564ab87230b9e54049b283e4858b2a04d638673282e02bc2b68a3b0e82255c3ce8549003a0dbc2fa861b0be60d5416285370b2217f416d860f17362a845e5460f8e2e0e3c220860f1aca52dc6c6460f8cce2a849cb8c1c8bfb186c30f85f513b629bc5508a008b232c1c5508b388a6f33d45508d28858b1d943a4836f0a46566c8d990a3239223cc0a082310f5a0ce440f880f058a507c06b859086ab186c1f59ac70ada1d044ab879d06aa14da2f9c673282e1a74128944b18ae276a29bcb3d1ace314c5d98e0086ab6b1c3b8861b07d617d42b6874112ae1e74291888f06aa62ac34d85370bfa17cc5ce8bd9092626b22fecd4b18622ecc6cb45f3849a0e3c2f9934511f620949278c230c1e31722f9cd690c1e385229bcb0d168e14dc58e43558a4615b42fa861b111e0fac3a089570f3a12441aa85f3173a2db45d98bd88be7152435f85230c36223c3af867312ae0e3c2f982db13b620ac50645f38ada1d043ce8e6d2e9a02647204355961a2b6c5a38acd071e0d52057ca81147602bc1c285490e820dbc29185f30ca21b44d188491098232ac41685fd0ed225bc5ba897913de25522fec70b0bf920b62918c070e3217f23a5cad115f22c9c4168ac68ca319c4a0b940b0c3619445098a3d147e1a4433387150e9517ce3389417358e30fc68c8a4b1ba20b8c3288737346258245de40af870a17cc5408a3b06de262c3689a31149e148c2488b53113a31f45fb8113015d2d4ea34959a949f2b7cacd88e9159e2b149448eb2931717cc38b8a810ce2505ca058a3b0a920dbc30d8651099e262cd89959a9317248c49889330d22199c3a545f3950219c4a0b940b14766b1c2a4836f070a262c3289a31149e6b1c1b783850a4617cc5b68e9b175917ce64393e7071e699c9d289030be5293e56f8adb169e20b4566498b8a4624fc5168e9b131528ee1bd838514761d0454089570f3a0dbc5a98a4e98af19cc34e82c926d9293ed63856d15ea375430d876518ae372c68d8a4f188250ac72282e311d20f0c944838d0732699c5df4dd58ce61b449b486cb0d36131c736974d00fa390414085d507ca173cb31820298af65d46004b538a462a0457a8cb72816300474d8ca68ca319cc30d89db098202a4c55845f0ca25e541404a3b870a6b1c291936b1475))) (q (ReplayFast.packedGroup 6 0x32e46558bf73342134447789ff1e2a331a5bccb7911ee32aa695c2e317ed302e6958e0f1a5e0dd46058d8f19993a961c799d5157534ae6658c0b199a34ac6968e178e1a3a94cf04d2b999e302c666870d06ea385a629c0ad055d302e6688c7d1816314c6958e0719ba0dd434593749a57302c6678c531f31302e00c8fb11a56347469699db11f61eac53a8c0b1f5a657a7d8cccb199e2a847ccc6851f321e4a7d6c0130e7e540a7ccc3750f5d3c3e38c999a9d471c5c26895413341332665c8bf7199255346554e7b95425bd273ac71917ed398e47496a89c2f1a145508e749c131104a5b4de78e1a3786b7195c495232a446674d8fa016379c70795c509aa5ad2548d4fd1971006600c854c8f0b0604548401980320e746c74019b58e11f400c8cd082d34ccc479942a80336b1c00c87850b06159c34d816922fa4a444ab854f02ae39049e4827128163544b808ec8830b3b240c28eb09b835d8c7604d79a12244a40b790f098a71ce439b8de08f0b1e140b4917d358e159c1ca8d45167757848b84785b58e00642c181690f092b4e2b391708f0b159c8be852334864f241b7838516762b4c70a8c530f0a1e4c39c8d1c98a723ec3d588fd10d25aa46f28dbf18a61344936445789a2044c22b4c5da87e446262ac6fb2d012b4e34295b88427084cb3c478582ca2b4a0b4cae90032069c8be858302d21a6c62e4169803205840b48e091b82564499988f31af234bc3c2866318a935e61dd8785b58e383a1ddc3750cc61e120b4dac7077600648208e7b02d21ddc77e85832f9a4a440d3816122fa09541bd825d202a35e4b0992c10cfe4afc3408ccf113230721ddcefd0032160cbe681a722fa0584d639a4315a60dbc70a901506820eea569cb3b15022b4a1ddc36f1c2a651c1dd4c5d85b23a8c7924c55a99e28f462a4bd182c22a02569c68515a50eee1b78e1506820eea569cde50cc64cc23aec75d07850066d678018903b41948804759ab9e494455d4649a21a44621abcc5d23c1006600c82d922fa0064820929112de153c09a86ad358e159c8d891c70c92450200cc759072a0e641c69ac722fa00641d683a9103a0d5c23e8ad302ae04741798567064e09b47d843579c2a0d5a40ec3a9075a0e34d63874902c2068c0cf8ae917a25f34192826d103a3eb47d9817d1f31207617d881c97a3385470b4ad3b28e216a40ed129237a40b48fc80c703961fc440e833b044e08b48bd961f22bd00668be80190eca0f143ac839507320e341b79ac7070a0d5e59d8ad3199e198c1ab8781201623a491c8aa126050d5e33183570f021b6c37088e924724c0c5e894771a5d00668be8e6300326b1c2b393c915d100667b292911cc61d641ca8399358e45f41b78019070a2cec569890f22e255547eb4e63a2fa398c98383c49cc76b1c3ac839502c20e341b783851c2f332c6678e170cc61b6c37094e9151d385e6678ccb0cc60d5e3c088e925120d5c63e47639f2246140b893ba8eb3398c16c87630eca398cd63875922fa05449f28157077e385ccde837b070a2b4c44e92fc9c2f45f483c47598ec645f473187590ebe4234522d063036d1d8e73182d91cc645f4522815d0eba1d8c8468f0e948b291493b917d148a0efc883874906f2385a522d07b1cc645f4d63854f02a2055ccde889d2182424c192826d148a2ba2860c89d358e09c41c292fd15a5424e70a91d0a0f7398c8be907b036a06dc0a8813301ba4ef283dce6322fa441c83cc2c73541385eb888e169cc745f47318ea38eca0f0a731d17d1cc605741a28f0f002e3a8a787c1b7264606e2751c6d11c52332a731d17d0785363e6c7957294b73c847318f0f1d46431c52d4fc185260a648b94bcfa1ca3f040ba907e9677382459d8de31a562f3c838c73924dd40be00983290df61da2806c2d90779363e291839b0b026b449d68d8ea017059469741f383e64682804cefd0a99380e86991c923664af487f4d8f9bc6363c7018ff38e763f3e1f892069f7335cc2988d869f3b0314c004d6d9ada684a7c1c227046245d27bfd3f3018a3ffa792c2d91b0139c6bce906a9cbf3d041eb91929c0338042989b029c03698c6ed4d659af614b46b9407b80f6132a61ecd170a5a343a60ccc190a6214946254c19986a14b461e4b3fa206437a598d00d2289172604380891f1115ee044952a896741a413e84ad0ce636042e4832f03c615ecc5b43e989661a6cbec83e88eb71d843ad8708964730fc2928c4c93fb021499d40839ee6020c917493b84aa66a223ecb3d167e2cc4d848b22810727f40418279b58e1f2a041c08313fa49dc13c85830356690c44e8e0084f3020c4fe858308c209e487791db224e409c0a380c703964f8caf9427993fa2ba4667837518f9020e0d281a113fa020c51e858308c2333c60c8ae906ee2fda041c9fd034e19b444e91f12256430481791cf018e051c70a81cb0fda1fc43e1887d127647a42c181a71e76118423e847f2fba02ccb3185d51f9e020c0198d6504f20d4a71cc2e1065138569c58e15282530668ed9127028e449c85e9027018e30640e54e15a7160dd41bb8c0a9c0311e40d7848123da43cc8f890c123d213ac8f34de986ea3dfa6eac375116d2b4e5698b3a9b930dcc7bf4b358a4a2cd26c6cd8d1655365e2988d8d8a5a2c826abcd57038534ce01d8039221127f6917928513fa) (q (ReplayFast.packedGroup 6 0x31dc1f886630b6a12643869a3911365a7a24ccb8f15422e5c14b91f688d71c8c3b3405d8392093c41f805c84f30dd43d38a9e80bb15e40eb923f0d021a7c353805d19ca3374650842507e252ac658405d86ea0e6c33185af09220174386877d11e223a445893590d6a17ec9c08c9e80bb198c1ba805d04f223a41dd877d0dae35ec0588bdf049a2a8213cd3592702328a127c24f1a56093c13c846b1b1237bc692938d11f64c94d25446b93fe093e13c868b0c2238ac6d48abd1a8638bc058c3f10d1a1cec2da84d5084a2a7c444888710b222b4439846b08ca127c47284f109ee1abc24c85ff30e66c44ca687c7049e02c2308c68b04f22f446d18d3d06ea18445e08ce48f4f4ccc47995c48c2334f41ba8da31c4a0fc4346873b15562abc3a484d5084a4e045cb92071112221c9998859115a21cc479846511ca1e9c27b942b0836032c114813d0c212f465e88d0d0cc62a2468d4bd186ea198c7278ca68d171a2c5e88da10d2234eccee8a9e97a309e43458d9d17a236d46854bd19b3a1ce43c988fb264a2a7c652468b84f2314c640868b262623ec992938117a1314e13c8d1d19421a4465c8399270222244568cdd0f4e0fc410282c718a62e5a65cc3750e7232e268ecd9d0e3909e613c8d1d1a57349c6fe83751bee398c6c5842502ca54fa68eccc313ff27fc6908d851a230dd41aa49ff8cc627fc9968d0093ff0dd4452c355193109e60e4827919de09e44528d0d1a7a344433189ff25a635024ffc3410f2a27fcb794d11982a0ddc3318e4f1a19229613c88a4959731c48278ce484f309e41cc838d159530ae0b9914495972b2c6438ca518566aaa565c7391596320c63b808b2605340eab594990a963972565c3750e722b2c65cd26f16f92b2e1ba8663260622dc47d87ab1595326e474935911de1354c794c7d89aa05946559380986f31bc79c8be884f309e46778c37190d0bf645087130cc2180417e8e52986f3294a2d8c2b91f62e6e9928a9e84f309e45cd4bd1b61233fa5cdcb9b19122e6c4524bc18e1a51fc9c04b9b97366b3463b408b811623ea5cdcb9b29fa33925cdc6850e3922961ba88a519d114de2d98536958f39741e14169994e336c0b4938084f3135413c4a7d86ea301a4ffc7170e2a344a497c37706ea301213cc27919ce329467785c1884a1a1c993427983ae170413c48a58cc65aa472788e9194e48e4ced45c18b8217461c28e5a8b83174445285c119d2320c6588bfb19aa1ce417185b31d4522961ba8afe8ba31cfc39185f10c2a17443ca94e1048244422e0c6870cc62e6c45288ef11d2205491c945b196e2a3c6008cdb263627d439585c106624584b014279994e31dc650899f192e1ce41ba88f707762dcc477827917e20d048a4956a84f3205464b82e313fe1cacc648c9c83932ba400cc279003254bc13c801903921fa61ce8a28839309e40e4864f8b024d1a0e4c01917a200643279ac7199a0724688464f8032193cd638ccd039236ec0e4816509aa36e464d84250aba3c04d1c464f96fe09e2293c2e30c750e8e454808ba64a4e0200ccccf0a4e022c13c864f0df61cf400c836f0fd20e8ca8d47e986de1a6470a839d0fd23c941008624803324bc045801903cd24be13c808b125e1604524c39d26a524be13c864f0e7a3334386877f11d24d64497830d1a3924be9ac830d2702340a327c08b310a09e2293c279125e022a221d28926b205942219906861b05947ab8782852b07246dd408b8f96332c13c864f0e7a5b64563830d1bca29f46df84d51b2638143439423084a1cec1f88889110e481c5cb8859115a21cc2938465093e1e9c47284f70d5e08a4c39994d0f8e022c14a80b0861b193c13c830d158e198c13c873d2db20e8c00c8a490bea61ec3b34ac784f21a7cb6b4a49997229244449333115a23cca678c2a94934e0464d464f8c9e1f2a3c1c77d11d24d640b2855b0ab218f43738a488c9f193c13c80192ac5193e6678c7d1c2a193c3c18ccd039230dc0b28bc08f0709e470a92a90c9e23a49ac8e750f06059456398b2978323a4944935921fa553a3c1cd2b02ca11f45248bc10c7a5c1223ec24d0f0509e613c847d19a36b1c29e4c518d42633223ec27908f91d661c78758988718ec2ae427984f23342041c67304aa49dc16c837b01060a0a550c42525da4e02505c7191c91079e1ca950d14160b641bd959d07820ef437d81cf32fe079ca24834895231a4cd6d464f9cea1dfa13cca91072a49ec5488279072a1ddc00c82550ce6567493b82d906f61c140b08aa10506020cc25864f33ea310c47d8de5264a4c62327c69d2896193a621d96f33bd020e2b49761339e020a5e8cc511b5509e613c8a9135ca2f446f18de518861a1473a866306ee39ea5e8cbd11c0e6c246dd4c93992649da5e8ca9117a249da628dac725fd24f6332893c985731444728c2a952309e45484d8f87e20852664c4d50c6f18ec970421b82ca086c31b99de99570b8c389863a953f059454f4c0b89aa635a407c0bf1f1e203a548ca911a5e34746969b091a212a466678a9119a12fde34e82cb2fb52de610287a695232a441cc8b78952332ac5fb8b791816006454882d10d3a0d043b783c30c3e67ac0e781910332062c8374cab97ee0064ab58a91952233325fbcbf7199223bccd08caa97ef2a846058b790d3a1f2ca0e873f00a2) (ReplayFast.packedGroup 6 0x1c6ed6c8425084633c21ddd83f0776343467e8d271a361254a118889109e21644e6871b126e0f5c4018d3687770eec44d480387e225c4a4643bb8d0a60fc3908425264e343c67994233312222439783bb1006347a44dc685307e3404d6d8cf0840300f40e48829007a08040e447b9af5e33a2372d7af2d5e69cc6728529191e52ec66a463f8c02227a31dc52933923a04af08f5e8a4f31046ee8d7f09c30dc43d342019f1a080224fcd731852127c6c343bb892a10e21aec7311981080610083bb06ba2f9c5e48bbf358e5ebc5f5888516dd0d761ae9ac70a4e508c2708b5f2f5e2df2270c4d302ca0bec1b882e30e3e18ec39884e08a4f6b1c5d58ba90e621d34bd78b6286bb2ee4d6397af16ca0dc41ae43bb84020eecd3b8527049a226c34a9935266618fc1b78371253a32543dc8e1b2f5e317a31fd9352666059464a98f50f721b94171863f0cbe565c636891f18bd226e2938d8b1b4619bcd6395971b4e30cc442c7350e99149e6bf8db709aa059454f9333110a35642b0983f059e58d49878ddd0e1631041b787350a4d22166bf8695049a1ee49788dca877769dc1dd449f8e621d321ddc2010d260e3cd63849f06de0dc494e88a90776221444d873133cd226ed638ce52f5e40ac6254885b58e1a4c1c7824d110a1cc4a4b4885944a288c74b8d9487770e3cc5783bb02ca181ccbb449f910a1cc444d88b70d260e3c12689032056127a481d90b1a8d226e1dd8165071e2aec9d2890334550eee1c783bb1ae52216d63838f049a221444d88b782ca0e3c1268908913762bc93748859af6642c6a44201b4ee0802270cbc516d61ce41718cc886bb2e845dd98af176231f45b24201b58e08041ae8bc9173e2fac5df87350e2214a43a694dd293a2dbccad8bda86bb286c435835d084663fc4449333109e240427084950e36678421c8bd689c3676c5d1435d97422ec421093268403286c126835d09c23254332837106de4a7410098ff200262b462f42019afe36dc1008dca89c3093464a8665110a35fc210816509c10d7650d889b115219941b7838f049a4a7445b816506ba1b5cc7548b7871e0594211929f17c616cc6d648a9871e05945f18c8c9137226c02ec66502ca108c02e929e9137226c0b28ea5071e09345f189091b0d226e6aa81651d49217642e8dca910b0594520486b8e3a2e6242ec5b30c7d1e9e39a8c7c89c318fc02ec6d704f100f601e8c8700ba0724d6b84e08f0b44a47e6817121e1138602e9a4309c11b86d1387850bad1a2e7ef91e10302428a2ffcd3531b9138601e84e08ba305946fe8d7118e61cd426a8c0b1c4232aa27ac165071e1a4c3988f39151a3132270ccc319de2e041fac38f077705945f1403d83920174d6b803c83bb1c343a8403d80ba00f434d81dd039100f62ff8ce90bfe072402e8c89198a690c01e42e9829e5a0201ec37503ae198c2bb84611706272c4e78cb7049a1c5c26883bb11de23a4434887326b24a240b298d9007a64c41ad8c950852109c1c686e105d20bac54784b1002a16bc42187dd0a46138c270940509ea102c1fa921b0ba233b22ffc05d0bfe320c65f9a43197117fe0e4805d0bfe31ec0eb86850aee1a2c15445ff8d0a1c742ff46afb5b633e2345cc2b33bd17fe3318375116e690c5bb45dd8e621ce4691455d8e2e1c3468b42058e660812278c24d0d1e13c2102c6830bf6648c2ee820507da38fa29bc375159631c426ec8e905c605949448dfe86b31c3439a82e31936552215cc8f71e7230ea033c37509aa05940fa835880bb072402e9a8d00ba072426e806684970fc42da84d5286a2e5c5508889015a092c4568b7905711376d0582d1343e0e641c280b18d3a19cc1289a3d2b265f54d26828080cf019c0588c86840316cc55040b180ce33bc0e48165040202c46c48bc71bf210941c786070e622212100c165016236245338bc7084a0e3c30384dd0aba0dbc1b89333189a24040eb8d031eb502c639c8ca5153e4ccc48099a71701019e0e4805d00ce02c464482011a461cc4a788d0e84032e1ca7e8db51a1105a614c958c81630dd4058816502d22f246c58dfb084a1c3429b8ded04f252dc1008d6284f31b8c36e86e51885080625e95f51be21ccc1008c4f0e9a36da0b4c16506ea329c952816904f217fa308cc6705b2685c47245ff97d637fc10082e318e105a61ba816881630dd41aa80b11b0e2e8c386824d071e2172058c3750e7253f49378baa80cf072402e80b10bfe349c6869381266623cc0eb806706de0ddc5a38c1480cf27eca1580671a6d17fe0588c7b01621ce40eb8c7709aa4e04cbb933311e60e342ff836f1cb62bfa2ffc9992856019c63f44f78d2e185c79240b1816233141ba89d100ce05a2058c4f716ee02c44be91050bfd13de1ba873909ee17fc54f933311e6252ca15806716f517fe1ba926e89ef0dd48388b7289e319ac31f449f8e7249bc5ca449987ba1ee44358a4c8883386497b95c481630dd41c78c99191a19ac21080b10882694c551424f8102364430c40b186ea382202ec1c9049e01746438ce70af220fca7f8cc3194a02c46709a39173622a2058cab30162389a02ec1c9049e017463d883f197e15e4d4a94ff202215e4a7f866307360dd40eb85af09223304ae288f111621ad42fd8cbc80bb0724127805d107e320cd4a857929fe40441ce94ff1902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0be8b130db6576216ddae714f90ae639c86930f2624043d688fd10d20a4415c8c3f18262c8c26892712c12162c36d992e85731ce4349879311f61eac15482b92b363452148c7390d261e4c47d87ab11fa21a479c89b32a92346205adac70dca0b6c2c285690d3611843399a4331560b6479294170c3e087491791b3231a613c1129047052202d2445dadb0e3a33ea10dc2e304350fee8da918f2396412486390d485b76b1c16d43f791fe23ec81a890085b7019c37283fb05b6222cd2183f691172b5c6fa8d5d1a4231240b28a0a87ef0fdc6268c1b24ae6b721fbc3f709e32f1c692837125d50fdeb4c88f111d223cc42793590f5a6c3c4898cf285b70fec3728067348613c456b83f7116e0b6c0b28c0e87ef0fdc4458d3a916f1c64b7b44f1b3b623ec99287ab09e2281c15496990db20dd4a328c0289e3676c47d93250d0a1c74a338cfa87f7019c2789a43072a49dcace816105ea0fec8828cc310be2266aac8c4890bf22649b844f180ce690c1ca92772b3a058417a83fb097727a4cef443b981237a45b342db8b0a0b6ca99837533b6281c601905b11fe240438a884f11621eb460696b10b1a19e42fa817f0876498216dc7390552303c3ac8b6885172f0c7598d2080cf6b1c16d86e5348630e442f869b0ce6675c16c84bb2fb6505c83080671a4e37f45e48d6309e237c2033cf250c3e0b7c4ab8d510ce60b64bed8c39138a33bc2c28569116e46cc8c6828b051e019c517485f85b630e4d21885f1047349c6fe8c4f179237dc126866305c6208a42fc2db10bd240e8bf9196917330e45c98bed16de2f9cb54816509aa1b5417187192aed217e61c8cef19d25aa4474885f26b24b8245bcbed143a2e7a454d027217a46ec8cc90c722f1227e952933306b623cc45c42dbb58e09543bb82df0dca227c1b7880305b6217693b816125c24ccc479888710d2217216dc69b05b6612c33998d51275227e1bd86e511371614436c56723c1217642e8c7318826b9c636485d86ee212e4d98dde87f71bec350992d2e2e0fec56448039bfa0ddc62747b986ba1e4a372c05f0d1f32bc0ea405f83aa6b9402f46138b6a1a3cd5642fd8d0a2f0a02fc38b03aa07241ca857703ae62ec02f82fd0c25017e1ca857703ae62ec1bd83bf0782017c16b8edc8c27184c2d742fd872a0dec17e83bf1dba0f02309c4b10621173e2cf820086bb1ce41ae445b8e1a1c64625438b839207541c5857925e90e2e0ea85cf03aa6b9422d81d503921b946fe8da9084a2b0c309838b1c611b9622d81d503921b9438d8a671bea362421292770c2605846fc99f70ab51c6e0eb839507751b9622d81d53432324a370d7d5065e316231dc70d2d3d173e0e481d72ad1116e0ea9ae503aa072422d81d7072a0eec2e78c4f1bee0ddc38c86630efa23a49ac93851b15184e1ca81d71d3d173e65393812666300447994cf0cc633a222dc1d50392075c1ca845b19320eec0eb839506f649dcace83bf02c20b841988a37110e4ccc40a88f317ea0ddca6789f50cc636c222ddacd072a075c1dd873909aa49dc0b08559266624049b88ca087770dec94a43a3872a0dec93b83bf256e0d5a188c39506f649dca8d83c1077e05ac18882d701561b82125c68d04950e2e639871326d6377c294866685fb0b5c6a642e598e21c6471841d5830e193c01ec1c9007a061c0ea8c7b0aee075cd639a43295e526c3939a4905ca31d463c94dd18fd0b966a08d1719f233945c4903083ab061c3278187007a07540e442739e722ec20eada55358e0b940ea8ce504e637dc3dc87350e9a31b2139dac719ca1cc43a68cbf358e1b945fd41d58aee075ca4d81d5358e0594a578389315a1c9c139837102266742139cc2518e2633c62f41d5b58e07542bb81d729366b1ca578389315a1c9c34281650e3a09cc878837118963114c678c1a85cb0b946ec816534862ee4af482fd1b610b96172857703ae526cd2194af315a2efc3938c411ab20934c4a83710cca2172172c68505c90bf61c78a8c85cb15dc0eb949b358e05941c498ad03aa1c741399a4f186909ceb9b96130dc1075613981d484036594b8894ca830f072410081870af20b945248c8285cb15e4a7f8c81107e0b9463b8c7b0e760fc4903852919090b966878cff1a2e0e8cd1c4187840200f40e482fd030e343469e8d271a361344a11888710d221cc1728d4131de2934425811307ae0fc460a8c8100266a2c3098cfd29ba34da172d83f2dda33f41728d370b9e0f5c90298ad18290b961ee9205071630520c3c201007a6b1c1dd81871a024c146914187839200f410082fd358e0eecd668d0713b2275468487110a521c6c2b09a8b261e531c602836f08b6044c04e866731de18ec214842710ca21b417282e7002a21bc3f587dd2ac2061c09c81268e3719bc2698cf129ba519468288870e4e69c21ddcd0f359a33fa17ec201007a07241dd82fd1a1a35046938d1b09a250d44438869114229341eb85290e6a4a84a6885f5291a34da17ec1c9007a08041dd82fd1a02343cc238d2285fb1c6c2b085dd0d0a4c4c47d93251006508c68b82fd298e344a17ec685262623fc45188fd09aa0bf4a008c0690071a1498988fb264a23f4450887310d2135467f8d090e2214a4874884b25424b84526997d276a10441e485fb02c601a238dc5dd0d0a1c6c687998919e5) (ReplayFast.packedGroup 6 0xdc4034408389aa55da02ec64f00b901a626a82e302ca18da033c731152e4f2a02ec05d0ce61a6c0338773290e0b64d6483890fce1c9c79299d7348a261c121807880cf020c02e869b00ce1b9416c9a4300d238342c885f5016a09cc17382790e62058c79c81652ab22f1a13ccd231bf22f14171838f2a6909ce39c8273051653f460983f516d909ce39c82790e261d5c46d88d9264a6b5205aca01268101a6d2182d90d361b942c28069016a0b9c139873102c60dc479c8165178e282c5cc4163971634943498ac0816b19cc39c8163051602d4a7e84f516d90a2e60881650521058e39c82790e26058c44584d50d2618cc1718b9084f31ce445b828a80d349dc1bd8adb00d109ce6918df91abe284c5e240b58e72304c5b0870d0d261e4c29688fd120222843d680b482c71c4c29687392a9253d4477858911421244ca4875681070174372858501060b64a0585652d99020e16f805d00ce1b942c282d9348601a461c80830b2217d40b18dfd189e349c5e484dd2a91058e61c816318e631c4ae287350a5a1c34b7141639872058c17182730e6a14b438987511e8a236a139ce3105ca13540b2877f0daa55da0b1cd411a861cd429687131bc1020e372858505be01a461c9a43010637f46278d631a4e2f2422d866b05c611f2041c6e50b0a0b7c0348c3934860b6416d8083143a3092041c6e505b61a6caa4871911de23cc45087ad010614b405ac7570bea6192041cd6f09763502034c69b0eee09549a0808306f666a4b288d5080bb02d402e842b00ce1b9413c948b00d2058c17382730d260bf2173cc0916ce495c0b28607109909ce13986df0bba1cc4a848f6e84e71e4c47e88fb10d24c941738713066609cc68743338a62134cac8992f2e150b9e6918f391789058ea4387730cfe09549a09277257e1a040b08c1d11f64c94ac88ca880d310aca45846105ce01a40b186af181d058e39c84d5152e086c43289b31a2901a634299db11fa240443487ad00d23064540871d0b161564603816f31dd01a6ced88fd114221cc342873909e214b438987570eaa18242fd833309aa2a04993997d02c6109c03442e7a90e1dcc33f8255268249dc95f868102c2307447d932525c10aa693d81a72bbd09e605a805d086a019c372846104f2690c15483f705ce312c626873108b63aa2173c43b0e261cc47548d251e722f1a154c7390552339456b94fd0d7d0aa634299db11f64c9415482e729fa1c7460942e78e723044d87828a8553676c48087ad11f61eac47e88a110e61a1439c8a7505161354540871d264e57f42969a410e2665f4d4384f302c627cc213840d0b161d5409d890b00d109e605a805d0cfe10ac033877704aa0e7c95f827924ee0aa41ae8161113237d213cc9e9192502d602e842b00ce1b942c28461016a09e4a4582e71bf6313c6938bc90e2605941b882e31bfe18146db882709a62a72173c38905ce37646728c6d110a34f2173c4d52bde0b9c60a8c7118821cd4cec88e3110e251cc9d8c5e85cf13542c286050a9a0b9c1b882e31e520c4439a86e903c24e945df81651bfd0c466ee99d9285226ca173c5850c0a350468d8735022626cc471866710ca1d5ccd68e370c72109c437860903c20b9c0344279816a019c3728c393486208c45c82791c5e339463683591a7909e661c8279182a31cc638870d0cc61e0a13ccc390b0a09e4188852d07071534d4843118a6e38c213ccd410a5a09e205accaf0dca0dec05a889a84f3350c68d866308ad017603386e504f20c44d21838300ba0fde6728c490e62150a02ec5d100ba312c60d83f733c10176342837100ba1cc479c8b9907ee6b2a02ecd5f00ba2f122e8c5dd19e60fdc9b843838706174410d86af87ea2da210dc3710435174667b8a9117190e0e2c2868533b624043d683830ab2690438e905a8ab31c7460843838d0a1ce41c1852d35c231d479c886a87071c7435743118b0a0c4433e8383072a1594c1b959c862316142b4837b24ee0c440e799cf02361a2a2a1cd211e722f0a278c73919ca676c47e88691366345c79c8bba887733946918df91b922f12148cc1118de2dac1ba8758851730dc69f427980ce1b941458291348610ec6fd8c4f1bee358c6938bc90e260dc4171816508461994126868904f25d6221dc43b18e231b44048c24887710ec1b884f11ade13540b2873519561562278c43b06e20e242c284bb0a5a15342b291da89770b8c1b8854317d510ee69e8cfd10123502148c28b00ce1b942c28c39348615a47b882db052237dc6b18d271792198c34491a885230b6c14888b885b7350c2e88e3085230a44638947d18490a46aa488e905220d6429b4291a6b2519c67e428b995e1b942c2856906f6478405ac85d1005019e05a99d7016a019c148828a857346548a8830520fd0a2ed219ac70dca0ae46248df517860ddcaa486930f5e23a49ba879725121b541c68d3905150ae6d219ac705520ae421d8c4c85736b1c1549a4309e26b1c15483770cc61c643c18c7a855319fc3bb825524ee4afc0b0910510be330a148c067016a1b94d219ac70522690c33f877704aa49dc95f816109750a4614882a9159a0ddc1ba8b6085531ce415486bf16da2ef4089871f22c90aa61548b6922de2ee2148c7390d261e4c47e88fb120221a441287ab0f5a0a4415c953305b630fc6098b230b16)) (q (ReplayFast.packedGroup 6 0x16142c1808b016a6b1c2a6868721b201ec091922f2456113430282db1359022e05a858500d201742b2808b073a0e24c49408b811616142c185852dbd022e0458d4709463612045c49b2b9101a605a808b00d26b1c5fe40698116058c034852d0e6a07845bf920707e22fe20f0c163016a6b1c2c2854d0a5a017451d408b816a058c034808b073a07845148b7f2a5e6b1c672868709360ccc1b8842527023d14443885510d211944d9831187e2373a0f0c0b501162dfc1ce816300d228a4296952f03c23a6c2708d1483c31c4c29694c509c23202045c0b5358e01a40b1805d06d2022c67285c1195e0c441ac408b8b0a160cd63854d0e6a022c657835905c60784293408b811638621b4c0b5195e02d4d63816300d2161402e85830a9a51b4199837106221ce479c836883c314947b181e086670ccc68b4369b58e16142a6838923ba4a745838b9c85cb1a7c3a1893c80d302d41b48b7f2a5e6b1c0b1805d17e20b9439a871300d231da172cd7b1a12366c17182e486d301740b185850b0602d4d63854d04e648aa186d09d227a05ec7ec42738a4a35920b1c68f016b01741c580b502c60c346148c4d073a09cc62383691896116c1c18c49310a1bec1cf95c506ea5674604439f91d24d6451b9a4b02c249dc60443838bf65a7c98589f686d36b446248663151230d2139c39d0d3e1d0cc4d988508b6312433a969f07da23c4cac88b104e50c360b180b500ba0e2c1868c3106d2319439d83f11646481a1b4c39d0d3e1d0cc4d988518de31ac1a7c49b11050c360b180b500ba0e2c186938111124ccc45888f3069e2ff4296858507050d3ed688bfb0e7a0e6c4fb969f0bea1c2c3b3430d80ba058c5f841bf8eae38cc46d862f3511058e0b181bf1985086e54d9422837f01740b18c992a9223a49ac8a373496058493b8c7a82c702d402e8163037e086a13cc5850ad21314942421b871609e410d9381110e21cc1868743310a0d3c69d95330f4e33921a7d38126b2224444693a5111222c442c84250d0e126cd2084651a7e0fb41b89959153217d4173c63134f1086e13c839d07164aa4d68842527022224443888d10b221a49d289b3043634eca998be5049a2a6210dd89b0d02086a13cc38b04f24e04443886910e622844d982e7061b33ac4ac8ce085cf1d0cc4282e719ca1c4cafe87b70ead0b9e24d88831bb509e61ce838b069e626c340842527022224443885910d226cc673821ba75a126c23283f11ba106fe0b182792a91058e02e8ca500ba0ddc38c954911d24d640b1830d18ed058eaa488e926b24dbc97040b580ba02d40b18c29189a313c0df8d11181106fe05a805d02c630a4627869112f606fc6249277052205841538c4a837f02d402e81631852313c9808c4c82c702d40b1805d18626b346394163816a01745f88a3f00ba0e2c05a816317e226444c6821b18e21cd4386852d05ce30e4ae288ef11e622843d687570eaa16242c5841b046a12740df979885cf31c43868735072a09e43bd959d0c5a0b8426a94bd270109e647493592701086e1c58bf1043631b43388279182a3104cd088f30f5a23c44568c4124c61244b7e861084f3086c63689930521086e7058c4082c701741c580b504f20b9c1b4945b11fe23ec480884f0f561eb40b18c210e1a11045038375183e086c6014369984a31c438694de85cf30cc4b98975182e30bc39c953b0e1a14b447794f50b12162c45084a5094206fc3ab875505bf08d4bcc427997e228fc13c41638cd6058a13ccc250cd62fc4210899305be09e44ab829105ce0b643398c39182a2dbca0b8781049a66446334279984a2fc41c584930b0a160c13c4163a4fa56c40bf9278816b058c05a8cc285b70584153c425247902d602e80b502c60a9c16d954911d248e41b48c9885b7552447493591a4e692c6c542a7aa9223a491c8cc5054e0b6c1b4c6910f710b6e9c68395142a361c6c18a010e6267843c98d850d2619c45d1996d04b621e4168967b085d0a9e662837706aa0e2c10d8d470b0a361426285691dc50a2e16883990786073c2f9416380ba0a2c0b1421b872a0b6a05ac21b016a330a0e0c38f0d9a699a05ac21b016a0174aa488e92472326434881c109ee3072139c5f513ed070602e838b016a09cc10d8c7b19321d2465f954911de2054153869111e61eb447888b106ee198c24d89f7345e23ac925841d038208cc65489a5255a0c2a10dc0b504e6017445b9acd0436342a05ac27300ba30e405a8dfd1a4e362c1718165113e692a1accd1b0667149474d42fd87ae4ac2173c2d907321a74a2e9a3d312e5f6c37042e58b6a1cec0f0427380ba09cc1458cc300ba09cc145837711490a2ed66828a85b709541bd83bb06d2673ccd4428b871616142c188b70b0a0a2c6be4291872a09541bd83bb05b266a41de81cf068a5e9213cc4c50ad2487a139c05d016a37f46c584252a9223a49ac9382816b09cc02e838b04f238ac6d4873b07e202d46ef428b8ace149408990a12bc2489a13cd54911d24d649c08ca684e701741c581631bfa200c6c5827309ee37da139d54911d24d6447888b10e3229a453587490d0e198c24d908335a61ae4475841d046607040df937d10fe508c29f416380ba058c6d4838b2702221c434884a82c70174aa488e926b24e041c5954911de21a44d98d7e816b26ccaba928c80d3) (q (ReplayFast.packedGroup 6 0x50dc33881d700a60a2c5a985670d1e0a0478e861909811a3e34791c68517060c366809300ae1464370815f0dd2062c14583fb1c3d1ba60298d9107851b86d5986448d9b060c049818f0c8b0b641e146078e8260f428e4001a19243147f880012199060e16c839901260e541fd818289ef1514a1e43fb8ce6598c37041838126068c0cf81a707f5024e16c80570306093c0494355a34e40748d287cd21cd093e0e781d7295e0e241de819b032606ee23d848a8127060c04981990d9a48ba049c24f077a0dbc02b818303a6073ccb181bb0c0e13dca2e80930ce609dc37080290156502c1aa44f78306073c12781bb0c0e1b3435684f68c0f19cc14586e889ef181c7e240938306065402b857d03760b5412783bd0d9a075c0e981cf28ba09dc37d867301561ba48a780290126191427b8697293e131c36846fb8306073c12781bb28ba19c43748195077a1b3407946e9823e00b4370c6fb042d06ee12786cd00ae060c370857d286e1ba40dd92932842074c055960701263dd47b98a0c8dc3093c366871f0dc206ec9498fdc8e3f015c12783bd32c61b840dd929306de09dc1aa46e183061b340ca85dc8967075c3a080af307a14743b780531c89093e0c183ab049e12cc36686e103051ba634d927f0d9d093e1cc818307561b341279a452c3e1b82127c39903060eac36681d3039e19c437080512c3e093ca66821e8dc3064c0cb85dc86ab405c1aa8c008d9b060c0eb856688873f4c481908083d322742214183830607a491742818d9e1b4434b99e48307060caf081e91039060e1e283890305076659887ca830707a41e180570502013c0c18efd03b215aa0c1c1e903060f0c02b81e9078a0e541409293071a3a4c02b836f32c6549c5988442850319cc1cc81b30a32159c2d794190b8a211cbad802904ae1d1cce086972e320a020f4c6cd16761b341e181ad00ae15f41cc86e10dd207a4c188abe8dd319bccc986eb0de21474a7394151e3907a61e183990dc2587c36681af035a015c2be8573078a0dbc1ca838d0d5a658c27484430ce64a1437485cb03d2271437dc619043d1ba68a784670d7e1ba402c9229242646cc20a973e8dd3445c7f690af227a44c47fe90dd01ee0a1420a80c9291d1b8636683c3035e06b42eed0d3231a47248d990c7208d110e66685dd11d248e422195b71a5d1b361e2838900ae15cc2b3462da48a18b20c3c0e3030d1afe01d803922c5061e0c398d483d307a4ca746af8bce527a347d04523624344863918a858746ec8cc90271f9608c416146459d0a3c7c75090cb1dc918e6a6b9911043d18de11d87f88c6703944bb462d8a36122c3838ec28c231d0409646078ee2438c7c282310af654ac0428fa48be708942bd45dd999a571466745d18e66338a2e0c0cb1ccd1646a6b961f2999156661c88c519020dc41ba8bfe8a7f011429f45438a32146c3a3840288bf397ca69845e8a7f0a4ca504537a526216a298c13b12690b164978c570589149e9499737036513de134827b0cb913d628c80531d7d0b6e0c6818905b6146a245c6eb0de2146a186c25109160a02005c30d1e36276c4c5800b12a90b6e38384d905b503ee0e587f1279a03ec9f844f1808e1fb43f887db27b24fc2270c1312f8a13f49f0990089bb3ff488790af223a431c88b44bb883649ca256cce519d22df45fd87311e72320a250ce4705cd127e0dc81b702626402220c74f328910ee220843b243a105c9014493a4ea0954be743f59ce2179c455433386660fd2220c4190881122eac992dd055d11f6c2d848a80b721f402d445b99d2126c65344578716136c68a849b19fd1106209841b241d10ee20a841d24110fde2a4808086ab2ffc1aa8bf087eb422c89242e785ce0fd41fb849b0b1a224c992942300ce31021fbcc6d19ca30ec616970a87eb0b9c6198c2f184e30b426d969a8777390c760439f80e601c41a4438b99ca126c684436983c653320f0d48703c10d762c391e686b3178c3554333866605cc0be90588667436c0bb906686172df4673954911d24a24cd18c8285cf5b2466642db811e0d940b6412d82460484af0812c85a310642a042c5925e30c20f3d53d1965078612a867d20d2455432e418784ca114a0b1c0190f46075205ac0b521e1044e0a997bc816b4fbc848408b8d3a62f2034c58323c5019e24d858d1126224499282c480bb4bcc31788c280af02d40338057016a1fa42c2805700d202d4d63854d011601740f38d2280bb02d4d638069011616146fd80b5358e01a462582e306e201746c3869100ae19bc3b981c1178a1a74168936d02260e24a4396cd095a261c322411380ae02d4337936d00ba6a0c2f9408b816a6b1c2c2805d00d2015c2a681e70b0a160c0458d8b093e3402045c5850a9a48ac2988605187a109434881652479015e02b816280cf0174657818680af02d4d63806900ba019c6258d8714c2297c6d98e9b022614bca118533110e223440a87eb011654bc691837105c60594185872b00ae545a045c069016a6b1c02e8d871b6637ec1ae879080cf02d4d63806900ba019ca978b7f05b6022c0f042db985235cc6808d830e661d32045d281186a343c6d7837105c60594d2585fb111222349d2835b11620b9a033c0b5358e01a402e8067011607866248df31d3636c2033cc291ae63ee46c587130226134c033408b80ba) (ReplayFast.packedGroup 6 0xe540f380e330ba0b4c0e88f6c83cf0a842eb40b58126075c002800103ce0ea483980b483cf024c0eb80050002015c1df8399025a3a4c8b8827903a20b4c7c083e51cb904b694981230a4e578409681d103d21462049c0050002015c04981cf03a60ec41db81e705626b1c3c5856528e21bcc0dd818906cd0ac6002831883cf00040f382d30126074c0e78f6c83cf00140008093039e0ec4b838e5c8377122c0f395188127001402b82b1103a024c0cf81ba8127001402b82b101263e6a150d47b1f6a0604836409380ae024c000800505623ebc40e84e927ca038c1389613072a068c169826d06ae114422684ab05ce6b1c94e86293202598c07782a1061642c47fd8fff225e170489d430ba14a05f48f142e78ace0d5a158d2932bc20a8e24594af06310a2e9f98f7f1f6909ee32f855917a654ca0ddd3e51f3502d61388e928163145c0da400583760e240dd80570afa15cc000809332c600141df818f20361bcc1b3951f358e1f2c1df9755054606f43b996cd0cfa0b1c17380b1016a195c7e483711712116c5c3970b18f102c63e5818704da1a04a12904d06e2116c22b969b071500160dd9ac700ae15f42b980010126658c1d881a7000a216c6bc826d09424ff4016c17320b9001602b857303766b1c3e581a7035e06b41cc800107624a742be809309d2048caf08005024201fc09a887b211e00bc01680ef07ce61f410b82030876452c13d80b1227509ee13d858702e643ea13dd0b11ffe34cc2e041bb80ae15cc00081bb076e063cbaa82698ace03ca0ddc0570ae600042b3914303760efc134973727ca6592134c271299506ee1d481a7278d02c60b990f8800302c40008389077900060588001039e075c02b81930756066c0dd901a830709dc4d6410f9dfa03ca058c001016203ee0eb831881e7428c87f817723c102c6000819b077a06540c780b103ae159c079942081db0d548d640b1aeaa000203dc839061900061e283890001001603d812280030f0c02b84e901f61614087819f03465cdc7d780010d7a00140e587ed0fb604ac829400580ae13a404980fb0b0a0f0c087819f034602c427b97370002001428c86490d7a3ebc4a68fed227e42e489083f5046211048a34005800a00042e780fa800b03ec05883c3021e068c00080ed00ae07440028cb304421af40cf80932e6e3ebc27b81610b0a0e541e2836f073213a432481030562234485581cb20a60fd43f683db1259001605880fb00ae0f0c08781a3000203b40e886bd033e024cb9b8faf02c216141e2836f07320e542748649212e0a1ca0481030396426485587f3081a41ac891800480030f0c087819f00ae024c05880fb2e6e068c2c28395078a0e64cb184e904d209ec000985d184612c422285d5320203bc26c81830a42100c7d791b30516034c0e587ed0fb604a4869428ba1723b4496441838e8e060a000c3c3072a0f14087819f016203ecb9b8faf034616142d688c70516072c3f687db0002015c0e8827709d2016418583230ad50fee9d4880b21ad0c8e2c284e908a202a42559901196603bc110812926f2431420990cc800303ec1e1810f03461614463819f00ae02c4b9b8faf072a0f1413b828b03961fb43ed85ad03a215ac2748451015212ac8528f6d10160884000430ba102202c85b428b816203ec02b83c3021e067c04997371f5e13dc0d18161078a0dbc1cc839509d20a2c158c8c7281e040c1fa91848517231c143d13b20da44dc7ff90b1212e4252087c0fb01620f0c1e28057021e184414384f6821f03ec05883c3078a015c0879293050f06a40978131009e16142748e9322e2467c13b82790b5e46fc28a856b00b2114405484ab01020884143943126f210342099200850f437c81c8ffe84f311342b5410f80ae02c407d83c5012609e4af08faf051615ac14381b3009a3a4c13499f3011a120c08784531d1a3adc0b78ed0851706cc72085ad33e612c4bea4287aa32151c0d985851d2645c48cf827704f667ccbea8f810b3e12ac2309579086a11441109715237e188406b8603121e4f0c5158f9684f3015c1e18399016203ec0d985190b5616bc2b5844d108e1d1c127c12d1d2507a63a3884682070c2c5fd40fb863202c61e180b1034e015c2b98ad281630f0c0d781ad00ae15f42b983c5012613a408180b10e921d040578efd0ed61c8c28e876f0246048423386ed0dde0534476807b06461afc26e88c7250a40f48a780fb0826106490640b180ae0f0c0d38573072a0f141b783990126658c0f495e10162159ca6540b1816201fc09141838d563e4a058c57d04f202a41348573020606bc0d680b12566159c94241038de21bfc37c8703020502c613c92430a3a1aac10e86f50dee114c2ee40938126060c05881890c8902c616c81830162015c12783c28503014c27240b185b2060c1e18057077a12cc0589439050d057e87a91a122ea0a6480e40b18d9a060c04980570a321b840af86e903ae0a04ce7856d01620edc34540b180ae1b34a1e809303061b840af85190dd2075c0e9818b05025fcc2b699cf091613a40588b530516587c72a850d0da26894158978e8517024c36680570a32060c370815f0dd2062c0eb82810ada1772058c18300ae1b3428c80930dc2057c37481d703160a042b680b107f61772140c2d90d9a024c02b81830a321b840af86e90316)))) (q (q (ReplayFast.packedGroup 6 0xd2412483b90da2002c71480012cda006c0eb83b500ae658c005833119d2478c90a95e90715040e00d81d7021615a4226801b00020ee41d783b501c205641a482410926006c00083b92c2e1b4400581028217015c005801b00020ed41d7810b021f0b6c0c492748217006c0eb800102b20d2412483b9001615a422686d1020738a400d8001076a002ca9991e28037040cb6680010016006c0819ac7272a042c0ae8561021e57847cd410fb58e1dccd108349015609041c494870cfa616cbd8410b8206006c000815d08f652ba081c0570016040c308801b0a8a02bc1ab810300ae006c2a285668207000408180b52cda042c0ce917082170004005801b272a04b408180b50b5a59b40ae8017047609fc1108278816b02d400d8001272a04b42cf966d0b0a0574b0b8349044215ac21a90ab1c2619247f19409083612bc9fa8860816b006c02b8001272a04b42cf81032cda1614cb1815d0a460cc427480b51f025f541248241086a114408583c106de043c48791852752067409f83fb0fc61f743ed87fb106e1fb40e580d301aa46ac842914c821f33946748ce70e62254caf6410b8002040c00d9395025a05747c08249016a59b40d18395074e09ea081c01b02160804085810f02c2000400d815d00ae002c1a48241272a04b4d108d5b2c2e0e7cb36859f0da242ac12783c10372408c9e782af06de13f4081816b06c64f841b0856b0e5a07b421682c08217000400d815d00ae002c1a48241272a04b4b0b839f2cda07a42d6810b1846112cc90872d050e09fe1d3835683d3006c02b800100164e54096859f04fe05741cf9a212c2e0d248c0824132421cb40f48287878213840dc41e98002006c0ae83490482015c0059395025a167cb0b9a211ab609fc0b08585072a0e9c0cf85d530b611f4aa98403118e0004b36800b00ae13a484b8287058a50ec0f4427f8002006c00593952cda06dcb0b8395074e1b4413dc90f2a6635e213cd1f52146434c8a191b3231a04dc406412d8002006c0ae953d0691006e000800b003604b495b8f9a849f0e9c0f3412d80ae006c005824f1d264a4cd14812c849f006c02b800b04f21d04127427980363a4c00d810f00ae002c0009293294e05540da8519004e0d241d68399049217143b186d11662332a087c00b000206dc0d983a70a6d006e1aa800b0002015ccb1801b0b5e16ac072985d089a5d9c93b97612c0e5f5401481b703660e9c1d68399025e35b44b6810f086209e2087c057001606cc09781b7071a00041a4824132fe09fcc2d84c90cfa19e44f3955307da09ec6bc401b8016015c00d810f033a0a8a087c355021e6b1c569410f80365f541aa810f089a45c2087c00b03b1006e005800100360d1c087839506f662ec72e83c0821f006c02b800b0002043c085808f093e1d040cf966309e9042e08581b6821f3bf400d410b874e4f2200dc00100ae002c3e5922f16626174a93844d03660e245ba812f32fe0d22005c01b021e06940d081a7031e000495b80570ae66b1c1a2810b0ace40541d980af0d7a3efc005837b2cc61fe2085c01b358e015c087818f0ae6042c2b383a28217006c0009ac700ae043c0d281a1034e063c95b85732cc6640408584d90ace0d5c7ba8f73208e450c86983b3015e09dc3ad80c70c6e46cc914916b246222bc3eb918c8037043c0c78001256e006c154838903cd0aa600d810f034a069c0c78001256e058402b857d0afe079c1b783b306f601ecb3186370c924bf487a8b8917022dcc386877f11d24d6451b401b8002688408781a5034e063c95b80570afa15cc2bf83312c26023c1b387730552521c51496cd295e0e24b3187cb30ba5fe422387270cda0f046b691b907ca091434088cb10f60e2c00d909b2275006e24d8b73003635dcd5a817d21110e2e6748ce50e621e4c47e88a1150e5db461d4367821e06940d081a7031e000495b80570ae60cc42b3835707660decb31863732ce46cc823914323ea434c8c6813f01921f02199d29d00f1043e02b857300020ccc1da8355021e0ccc00080570ae649dc1aa819903360ed433681d3077206540ac857d06920884c1d824904760904cbf951f1fde616c1b387730cfa521cb6698d5301212ac02b857f09d212b47c893a921ae0fec0bb91df026e1f6c8ec987923390d9e02b8001066615cc1da835504d10cce02b800106ce59b4154857d0ae615fc19883892d9a52bcd63929d10b61594385844d0f960ccc1c5845b07ca0f6c1d68245058e0d24bad812f03610f6e1e0890f071a0f6a1f2c2490c510f6e3e58ce50e6256dc47e88a1150e1d54c4e8b3e87170e2494e9ac705b265fc36887e70d2e18921b3c0570ae62b4c1aad66d00010c8e3c6924d3012122a127c24f00ad0c363a08721292a02bc3b5430b8616686c86f430b82e605fc7d342e781aa6052169cfa306c90a8615082d304e246f216dc25505ce06347e882da85cf1464029862c85a7445489042a1a24205f4843412d8ae604b20f4d129233a42fc99c99d0816b5f54d0f940b2eb5024ec2e81e6800b32cc46940018002015c002809303ae02d41509737071207a2150c05705423a4c8b880e30ac209c4d138d7905634ff40bb90de85434a4c932812c816b024c0eb80050002015c05a973703d20ea4c5d82a10a8e3972150d7371dce075c1d498bb158d07a60eb83bf06ae) (q (ReplayFast.packedGroup 6 0x153a114d52d002105060a0823504523bc20a0cf23044e3c0a008c14105aa00443828263064e09b432a99a92981098e16a801129820504b0294c2848b3d041eb85b70b724e44131401180220c347b982d50b7a0504382836b065a09b42dc8a510c861bbc00882450eca057403b8f4107ae1bdc329839f2e1a116403a8cb307450e7e0a086ef0c8649341cf856c874716e4a64893286d700443b2864302820b54b0286ef249a01dc7a083d70e0a16dc1d6959d1e6a4e4456a42d582820f141a081412e8e29b2115c6f70c9616dc32185b90dde1b3c216876882833dcc00880af0282055c1cf854e815f1514057414180220504d63859f0acd05061d186f70dde1da41d181411e820f5c329864304e211641159ac71e820f5c329864304e211642b4422ba982004403b8f410b6e152c1b58d90828300441d181410c9616dc32185b9270e090c36786228283192c32186cf0456015452382d507464b6c00880770b7216ec2c285450b26101477a8f4100763b2c7908e8702823d0a1d1c39f0b7216ec00880af080a1d9418a80771e820f5c2db8f3f29924e445a0439f80220db62c98f78862b3d041eb86f70e061bf42db86ef04820c542e640119ee66b1c008856680ab015476280d71d7900460089452842b3d0401d8ee90f6260a43fb8ee11df661c47b3401180220d1c24880770dee16dc32185b90dde1d9c2fa86c7049252cca0c84bd1dee24ccab8892b1246248439d83f1084208521b5c93112520f7449040118dde1bdc008876a833b15ccb8e4011874e004208dceeb083e3c12008c585023600420a1cf2b1e6629fc73c411ba89a192c2db86430b72050c136811a828706742c28705065a050a16dcf4100761ec478887f71ce63aecbbc8eb884570dac76a822b1dad05d6b698174859b3d0420984151ea107c673f977c833b1bdc377876b07660672008cf411ed2105403b87491e823da47ae8e8b002239420a1c0770e923d0401d83d70b6e3da4a5c8ecf1dd63a2c20a814315a2249c592805503e24f120cec6ef0dee1dac3b3864b0b6e190c2dc811b8d9e52ca03bc3a300ee056c16d800102360d0437b864b0caa190c377819d0ed2391430f82cd0d8e013ca2583bd0336296a16dc0770c960b6c1dc98ab29810b6e321864b0d9e00041a0819d82361bdc38285b70b721bbc218876882370e8c08d80af22fa01de1d1819d05b60e7c16d819d00ee0e8c08d94f32f9a0eea16dc19d0746055c08d82d5815e153a0cec077033a072c0bb985d1e5a3b240be8e82833b0e8c08d80af06da4c1c0ce827705b63c347a085b90b7610147a3840b0a9e0544ba08063026a3d0401d8baf0d5a0b541f287b4873f5f340bc430d8682578203bc00100ee1bdc37794f680ef0fd41d1876502363d041eb86530c8601dc22c83fb061a02bc2b6839f26c10fee1d183f502ae046c2a740778746055c3b2811b0dee192c38285b70c8616e437783fb0706153c03b80af0d9e10c6193842d8486188a1fdd5e107450fd61d187650c961c142db86430b72000451c832b0c464e1c36743e587ca0daa1f3c4eb0f990eeeb7c8ec8874f0d04b3643a38dee5574000436db58e046c2b3436b9daa3c220c2c7f7106e2a5208dc11b1ef105d6763813d1d21055602480471d29046e0ba836d0236164c1d1818482371bdc377876b074e05541b5955d02350e9e37b86ef06da05d47a083d70e06190c0e5819d1c6a165422f947286db0f6c1b683a72bc25f341bf43a786da0e7c1b5436d86da164c7b9436d87760dae32a83db0e0a0dac37786f70ed60e9c1b643bb8dde1bdc3b583db0caa1c141fa8365075a05d41dd83f5011e5d9c37b86ef0ece1c141f3925b2e610fd61bd83da87cf192c32a86430d9e4f4c47341779b825d8c75581771ce50f9611582251da50eee37b864b0b6e16e437787670b621dac3638c23353252ca0bcce43077638ec0bc8eaa87b716142b981d4874706741cfc6f70dde5f34c72876a82eb3d041eb86f70dde165c2cd859d289a1dac22a824902b20e7c0ba80e112ce673cbea8cb323223ac47aa8f611d063d1c73084df08c6059467f41758b361bbc37b876b0b2e1674a16817506825d521cfc6550e0a0ed41d7836482eb3ac472581751d05040e081961f2d5617b21c5c06f09990d561aa825f0002004c3c4856687070084038811c86cf097c9e4436381ca11346a8435584be4f2416c835486c3136c61e435584be429a191c41d30e50c2e6668a710bf229ca16dc27103390b160398a088587587c7d0821685830bec70142b1acee591424642a98cd62ce2151d1ef0b0e47ca14ac70d07050a1e16e84c084ff04ec0a290b084f7004c62a42798a265c72139c9192571097e1c28000849f09cc7dc42018c96530c16c97311b0107b67c1911e83d30e5cb7741cb9e2638ec76081811ce50676b0a8ec882d703a495940298052007c01382571dfd00b66bc82b1005a41b2096c44d0989043e6728df30529042e2268e6c820708f4d3240fb8da2596c367409186161e1200dc5650f19002e16191ce8003002c00d8001358e03ea02bc25f02d600ca000c001003605641a4983b00ae002c91740578036040c00083b9076a05641a482410122602402b4091afea024498e405780ae006c0058001076a0ebc087810302b20d2411d83b90cf61134228832303220abc000801b02b2) (ReplayFast.packedGroup 6 0x24e049802c805309142ca8029149209140148455352a1654a7f8585359e0e74cb1857503aa06e406f985732e6009c0a78132837316140ea8595148a06e40a7c07f029e189c96c8af0812b0254c2b44558b2a4bd2229d979117d080639d8d8e814b0b64a2c4029805209142ca856b086a11348a2922b1fc2051c0524029848a165424882010ad612c4226858500be33bc65284250d2200a47eb8c690a3206cc0da83ed015a0e34232879b10aa1b7ca56402999de3294348842502c228dc444885908ca0fb428c8c691f350046008802886c700441b144418022598221dc0110c6509ee008827a830f00440c341138022044a174c01105d10c4e0088312886300449fd409980220262152c011054910b60089004883f0044d0e440580221e721fdc0111aa10fd6008989687d300447c543e58022285a1eec01108dd0a7e008829e87a70044b12431d80220c7218fc011063d0eee008980e874f0044967439f8022591a083c011020d0db60089686861b0044963430b80221972169c0110e11080612284910ad6112425884bd0616098c2c2800100be004cabe82d30e620804a788cb08403198c100932d11e222c4d2d85f50c02647c64e430b848a15ac2ca830d097a12c42c2800100be55f4674820111d24d64185430d889a45147cd8fe102e205fc88091e306f25cda169c36d19c90916122830d0b5e0e7c5ae85770ae60b4a1cfc30d073e16bc2b98af5128653c21d1d6eb15c50e865448b1e873f16bc59785770ae62c44d668b2085db17d4176436d8cc66bf21b5c68526190c2ed72830b2846329a185c6630616346c18ac3750f050c3616685ae86171c3438b8ddc83e31dec0f8954285b7198c3358b0885ab1cc457842d3966e6b3458e42cd8b0a15cc02f42c5b5fe4e0202bc25d00ad098ed72800084531ccc11442458af216ba115c3a1158908a634199e284035aa4100969e842b08cc408420186ea15720f8d69f0e2e1c3459541cba4b218e20e0c693038106761f486d0830b16143024179844a20320bbc1712c1d05d604e8f7e82ab03144fe40638276018a0a1c7310ba1050601d8c62823701148bb41098cca47f2077c147130502d61ca8fe480ef031c93340758e4e3e52031c227066d015611689b880233dcca43805500c61c0c37b80ef0b420044b218d6b031e01dc12f800103360dfc79a8f3d099e0d2c75a4063a90e01540318075016903be02a957100220b140298051009e16e47b48ea729924a0c7a640b580220b14029804f0dee1c0c2db85b91ad64ee453d8a6314ae29642fc8f7680eb01dc02a801f00ea5d9c05a407780aa00442db85b9127e24e4498893300ee1c3498487330bf2148cb7140b580aa01c403780730caa1c1412f817905a63db203bd57100220b14029804f0b6e16e44958939126224cc2fc8f4a80eb018c0088055058a050c12f80b52ee201dc03a40b580220b14029804f0b6e16e4ab8972514a60c2c7a5406380220154162805300a2013c37b87030b72018c6b580b50b3e29eca2240b580aa018c38186f71ad601c400885510b5d018e0088055058a014c02885930b2a223c05a958f01de09147be8f3504da018cb8f40ef8b2a004402a82c50b26223c05a958f00a601441358244816b55c400882c500a6013c2db85b914ba2a145498dc31e9501de3828001039609b41964055a90e015203ac075214e05da03ac0110c96190c365975680ab159c02a85951ef101561b694872d4a0152031cecf02fe394202ac075016a16bc0ce80b500aa0b342c280111e8200ec37b864b0e0a1bf42db86430b721bbc031817500ee09b407180ef064e4efc0aa82290d925ce40a087b10242009c0558215086a13a41e98f4b0bfe5c7c62d818506ee3b62077c055016a2954008864b0c8603bc36497571d9e3cd40b98eb481df015405a80772cda0bec2db85bd04da05d40318655059a00442dc862111f2046a03bc6550c865d7c03b40b580aa02d4382958902ee03bc136832d0212050e008864b0c8659f2084c5b7002216e4100862081df00447a0864b0b6e190c2dc86cf0c425c7cac78f671d12137c59440b580aa08ac39280ef0b0a0424114864b0c861b24382826d065a018c0f882cd00220b1ca35933d016a055416d8142821300447a083d70c9616dc32185b90d9e01dc310958f04c65d1c17d8109297200442db85b91b89042600885b90b6e192c32186cf0c423ccc7b38ecd1eb204247444263811e004432a8705065a6884473422b80aa05dc008864b0c8659f4114c01129a9015602a80759cbe15aa02ac07500a901de008864b0b6e190c2dc86cf0c4256d203ac0110c9616dc32185b904e21b3c310958f19ca4e8cb9c40558ad609c421a81f1059a16140088f4107ae192c2db86430b721b3c310958f19ca5ce418a8f3f1dde01540248a831de63c0a02ac0110b7216dc32586430d9e1884ac780551e8200ec0368863095e3d72008c229002201d4010966f00ee1c142db826324b650bc48a40758456004416a815b04c603a404082290c861bdc32a86ef00ea515c3b4422b85aa004437b86ef061a08ac1238768845708a416a830d00ee1c1411583272bc239dc567430d80220ee43b2864b0c861b2403b8f4107ae16dcac78b4306825d1c9c842d58dde1bdc3b5826380220ee411486550c864f02114c2291ee602bc008815b0b42))) (q (ReplayFast.packedGroup 6 0x12c209803b04421ea442089e500fe13ecc0d98cb028236f205ac2210411012603f807d232e356c120824922ea454c8db81df016a446427a819d021646b40fb91a7009210d48d98451234a4e6c1e483e1107a20d4402884104165e9c14484612eb648da024d1ad04920674120915300fa01fc6ad9175044201f4b0990e70a6e035401c80490f521f0cbd484f883ef465c05a9119021646b406a824909ea06741209153007201f403f8d5b22ea012411084d70f621fdc0fb97f3236e454cc3891a483ef465c120824909ea46cc8db81f708a2214a0fbd197049213d40ce824122a600e403e807f1ab645d402480b52232042c8d680d50442135c3d887f703ee0bec000937e89af04e40a3813f216e46bcbe99080821713d427d84d7021646ca26bd19709ea13ec26b95552365135e34d9722882313ec2e5961d0d36135a0ced1b709f6106c20b8411235a46948d385cb2c3a0f2c0ce44f5a32e02d488c824122a600e403e807f1ab645d40248249236e3f0c27a854b236a06b40d381af216e439c80e85750836107420b8411235a46bc8d291a709fe13da2bac0cd044201f427d87a930220fcc3e191ad086a5f7423084c68ac73f0c88c910d18ba05fcbd9919c8a97446429bc139027e152c85b44f5816a44647e1824122a601f403f8d5b22ea077c11091a10a6e407427a90b70ab306ac8da454b98d2420227ac22100fa01fc6ad82490482454c8ba81df016a44647e191a10a6e407406691b7027213d48d795c70fc257dc2a4d0e70a7b06948da44f582723f0c0668249236e01f403f8d5b22ea090411084fb0a7a420488684f5038514f68a98039009213ec78b882f234a105c3d887f730e114de0669175010a5eac3e388012d0902d6120915300fe0ed4955833d233a0004567830921024adc87380b52a1d005603f80e920d645d428e90b7002a03dc07890e72102062c0c69ab3203a468417d808a802b147485b807f01d241ac8ba824322a6077c01a813b0442011c09387e30fba2014410822312c20cd4144908105f60c04d59811f233a439c01383ab010e468400a8299079240742e291a68a4f1d043b5923b11a51486009824115161c8c1a4451d832a46d228bc1d500be4b4400044fba36613ec8d78593236913ee27d91b30a4600a228ac02b07a243b2286c22108020f1c94543d387a6640227dd1b50b2e46ca27cd7d520390c76009831c89ef11c4a7044f58fda1f6cb0d880a89c3105c8db44dd8832103420991af234e469424084ff29c1135e78b80e508960fea008d7672aaa042c3398010898303c4b188305356112f61248cb2887f1a849a1830b267e69921a1c1651ede10fc36f86e72666621c31e8635250d058e9af888710d26b7c1848a3480db13f427d84d709b213e437f87410a924234057854509d2118424286470cb610ac9268a030ac648848d992192426434c2e3874b01ae287c01d884310924f6c0b1822100da04dc09d90a323920d0cc6341638a9201347c083f71fbe036c4e9977a80b7016c9ee403d82c600f208dc085008a033401a811b1e2112ce1498076895f6a5c04044ad822238e2250c76b0ede1c2c757449f8a8a0e6a246c7170919126601485aa88cf08e4233418784ea061a249c04f288d1236212866689170e6cab1447db2c607220b4c73b02d100f601e805e88df0bec0004363805216a203ccb7f00f22bb20b4c3f10b6a135421288cd2f8252d442a8169252d01e6d638af100f22bbc2458079358e1a0c2fd8389295e4a74375862125462b141269963073611bc29e930f28c62bac5728ae315ce1264570407988fa1a6457694af0e4e5ebc337877307125b3416c98a90c320d8c03c448baa5e2b7a23ed52f15be6b1c57885b52f5e1ccc572847d0c9e2b8a23ecacf05c6086a23dc3f10a5a481a237cd9724590aa699987ad10ee4b842c585891ace4dea0e5c49b1e31040e33196f2811704ecbcd829910321f6c3fe92bb1559002e22f819b0ce600040c7819908b61ab4bd781d305b2542c0e5810301161a6c2b48f2f08fa0fec005408b85b2022c356847b21e2474c816919d0be645ea0e5c2d90b02131c41541038002117c0cd808b02065ebc1ba93d5031e116c2b4816521e5040e000845f0336022c33982d92a165ebc0c79551033206f422d8103170234b46a193e90d26578c24881cb0ad222ba081c00108be066c045846f031e554422d81030916333444e8cf5055234ba081c00108be066c2378199031e116c2be97af0ad20b64045955108fa040c4578b8f171653f45c941038d3619cca8587f903960bc489984710205122e000867305b2542c22f81d32f5e066c045846f031e55440cc81bd08b615a4245847b115d122e5b98b8f170a3d245c9447db48a0c6c079447b898e072a005c569001511be000845f03360d048064467ac3e26c222fc35508b700041ed96fb059902961a080a488b34eb40d694fe87031a1c459403d80020e0401e425784ae29ba22bc70d2dc909162c98028829f2bd404acadf071e2b12014c029029e15e4524856132c615e42d79a950c9e69f41ce8a45012a615c9aa915a829f00a42b08245029e2bd4d638ae508ae0b545708e6b15c5115e25b93f6829f09140148457029e15845778ae515c21a1416a998888af091457a4455af5e0002122c029037362b4000414fb58e00a2099d8ad1821) (q (ReplayFast.packedGroup 6 0x3c5c16181eb05121a8c02091b5234e069c2f5883925f20262013c00d2232009c0b980b384be4672013c00d016642dc88c8139018e070c05990b7001a009c88c40b3816602dc0b080ad001a3c5c0db81b101da09e407e80b481db00341e140b782c2003488c80c72102467c05b80d18fa21fbc9a440b7a102003488c813f02c2467c521800d223242040b0919f018e4d242309081001a4464b2f816101a242dc05687ef27b603b41c681b7021648dc8d69775356e104405b410b89f614442c18459080d03b606890b701664682068c00d22320344013c7ed0fb6009a068d081001a44640b0919f018e4d2205bd6c71f8502d64af99e90a16260416940b3835a46d203fcfdb216d009e09c95f6801b147485b91b5031e06640cd90e7203a468407b802722ea0abc14c800d0f8e1f7c4008aad280a088c8cb908122a60c6c024c0011589003628e90b7236a06640c790e703364684006802722ea01248d7815b203a0a6415784e90112005427d9787143202dc06190551f86118465991ad234e132c2a983f12ffe50744ae4049a03a0a64274813d09d657dc8d387e30fc220143e4978700ca415410791ad0bb261da013c01500a21392006d1b5031e439c0cc901d0112147485b80f70336468400691af050a1f843e48027235a4154bd497ab2f0e02cc8d3917505121184a7391b5031e439c28e90b701ee00348d782850fc21f240cc901d004e46b482a819b23420224bd591752f0e0a248db95c72c3e454a013d1b501d2147485b818f21ce03dc00691af027a066c8d08199203a00540e784e51f7a45d41578299122205941c8400da36a066c8d08199203a00540ad800d01d2009a006c015050246d40cc91ad20aa147485b818f21ce03dc80e84fb1e2e469c076819d081a012400687e121022ab4417919680931f2442297dd2f52287c7e191ad08224692013cfbd010245d415782991295005600a90e7004e012419883c3002a07dc8734027834e46d200ac027009213ec00a80d12232147485b813b01ee01fc0e484e902521f9444080b5235e479c9ee91ad082a042a05ac0d12232147485b80f7009204ec27d807f039213a409487dd0fa2005405a8f170a0a05041d5919d131e1014840407f81a2446428e90b701ee05dc03f91b48283012419882211e2e0ef413b8405088501fe28e90b7009204ec27481290fc6201405a8331044201fc03e8199033613fc80e91a102825154121906b22a645d414c85c282ef034488c851d216e03dc0248331044205dc8d791b503360ef40a0852d04be2b9a105d1b3089a46b20bbc0d12232147485b80f709f6012411096430e92050685b813b2fc9034600a802701a2046e22691b281a302d406891ad09f6161c8da91af09fe3d92068c0d1203a02d427d81c9023646cc00098ad0acd046e27480c71e0e0fea068c049037a005401380b506623c5c08d80d12eb6120c21883c48237111c8d940d180920cc478b839f055a0f0a055c44d08a246b417391a4802b009c21a816100923f0c00a911918ba0514c2f8950802b05047e18027016a0124110901d0156446428e90b7027603dc00a87ff0fc22ab200ac51d216e04ec0628015235a104c20c91a5235e600423094e109fe46d200ac015234a11248d94015802a1382055d01d00b23f0c0138435016a0124110807f00fa13ec0a281772e960fcc2308497235a132c33886190bca469420b8415236e46bcb4491b4804f02d4024807d09f6034402c901d0792009c26384712369009e88c80c7028a0584110807f00fa46b4105811b01560f8401384612be61f1c9f88037023a420208dd1191f86317408d43e1a23202ac015840109d20f841fdd0b70a2246d21f0c0c7028a03dcba184f10fc25a0cb18907d23390f26068901d00b202d4024822100fa13ec78b851d216e04ec07b83c91f8602ac01583e1235a41541fd840109d204a43f0981504110fee8d690550092147485b813b203a1184c0043e1a59a39b423983fa8793012428e90b7027601f427d80b5044200d406283c9235a131c23097f32fba46943e3801509c24fc21e4c0c5006a012428e90b7027602d4110820b0f521f6c556420b88260826bf991a481a302d4024822100fe13ecbea846d1f8646b401a80d10412446428e90b7008e04ec07b8aad0fc61f84410937d067210643a48555235d082605a84fb08da46b4bea8fc3044246d40d590b709ba604205ad1b3016a13ec2b2410b8896469205ad1b3234e012c0248221016a3f0c01a810b2232147485b813b041246b4068840d26fa07dc3f090e701ee2ab2104c0490216446428e90b7027602d47e18035234e11248d281f721ce03dc10480c502824072104c40b0096088427d937d0fc258bc09491af09d23d920fbc18f2369042e05a8fc3006a10d48d3804b0092088403f8145019a042c8d68449234a102c1f990e72c3242048868dea8217469c025840d07e6599c87387c302165f740efc53d2039042e29e9236816b10d48d3804b009208842268451235a4694209803b03be44640a280d5016a042c3d4915308c248dc3fe8243046e5d6c8ba85db0512083a0efd1a70092147485b813b033a042c0a09054833b48dc0a0c199236902d68d383c90076104c0258049044201fc03e814501aa256c3d488370ffa650c8db906b22ea077c0858461246e5d6c14480b48217) (ReplayFast.packedGroup 6 0x4032034c91d000206041bf806906ea2662034c91d03be0824b8383b100020d04107891d00020d0410581b703021de42b48e0d00d1083e028804d009e22a2105c7411ad60e0c38383288413077c0c78209123a00041bf818113320dd40b290f0841308240c087790acd08260ef83b7076a07ae028804d009e17720efc1eb123a077c037807100e63db41ca8355317507de029804d212d07ae0ef891d00e201bc039845b31760e547b641df923a013c026845f036506ded689a8d149215fc0b4419d923a26641a189d083032724bd7801f004601cca5796cd07120b64bc2939d2ece0cca0bdd0b5230613ac8c441718b5601bc0bd81710f0e2a9c3de41699ba6193c0b4417180e216640b8417b80de3a64d5c983f154e1322020c13b008105e6029804d1a6261a20bbdac7139105c6273855082d3270c85689a7133e26d423d89a8820f1a4415340bb8d0e697a036c743333d00ce39896d51219005e0bb806d346605442aa87470d4264b4ad29343047a01b4d1981510102185c3af8169017612d400b83eb2d16129c1ea8433020e0db40b8803305ea0be2036d5a5268608f43a386a1325a05e42aa8081015e01b4075801701ca279cc30828282f313f437886a102f21214abc864702f505e6a1986f12b4a05e4b7f86c302f752149a741798dfe1bc4ad293430d4263eca94842b0cee123c18582ab087d01b6378806d090d05dead29343047a1d1c350992d0a8e12e4785417180263b7c169416f8cfe094c185416987fe17c20a0c4db1669046e3438421092a11a2085c24d02d103b62cb8244816f21a4aec40b5911223fc72c85568167000456c40ad88a2259a04cc2a3225901fe335949080b7247403f902d00b63ffc0be83831fd5016e02d902500a20ee41d78015055e43d44a5407f923a016c81283b51ffe0144809807f00b640940278ff100425ed47f5813700e201cc0378271002a05e40b790331fee0d7c7b6407f80fe3ffc7c480710042026408f8feb02f6247204ccf8900fe05d47ff805b204a013c7f882fb01320c5c7f580f102f64b5a04cc07f1ffe3e24816817f123901fe7c4805b204a008403f8feb294e0c6c18b83b904f901fe02d902500a20ed41dc83af205a0054157818121ea244202dc05b07063fac0278ff100fe0144405813b2026089c923405b80e2008417d805b200e026413b902d060617a204cc2fb0046016c803807f00a2013c80982271fe204ec029903b00b23e2401a80ad1fd6202c18187e1205a09ac00a80cf12d64b7c205904b2f7240da02dc2fb00b501fe038802100fe0bec2f4807109d202640278ff100a640ec2759043209216642a9874913521244483807f05f613b4277813b066239a402c830506060c1c17f9007205a233ca1788950f2a09ac13b858f136a00549f983ef28a102660278ff100a640ec275904309d201448098227027601c404c881f0aa21d2419c40ad85f65b3a03fc04f1fe2014c81d904909d6410c2748051202601c403f8099103e018c3a485530b26411a04cc053207640fc2068051009e241c7f8904909d6410c8098227027601644e3937d1ffe166c4d4849d095212944cf89bd0c1e267203fc04f1fe2014c81d904909d6410c27480710b32153a02dc07100421832020c2271ccd009e2f1847f080d0056013901d0a92009c80e8099235a003488c805b1f86033403f93db002a46bc02090b7027213ec07b817112a210d423691a70ea658ba04cc05b00fe4f6c00a91af008242dc013901d001a446427d809921ce26fc1ae84e909d646d4bc691a680b700548d7800d223202b48d6858700b502b6013901d015a00548d78041216e13ac8d384fb023611b202dc4fb00b602b6013901d2faa00548d7800d2232010485b84fb0132439c1ae820a8133009c0ef407f804e407403f808d0fde00548d7800d2232010485b813923665d9c8d680d5302501fe3f7800d2232009c80e8fc3019a01fc29e8c5c80ff003488c804100fd0056013901d001a46d40d784fb1e2e005420285010eba153200ac027203a00348da81a5233e003488c8027203a00548d691b5034a439c06a80410eda42da00ac00d2232010485b8027203a005400b815702ba42048cb80f1280a1f8c3ee87db10421f443f6896108ba4c448a9919d04ee3f0a020c0270ab24072013c02721ce026400691192f9a420402080c7015a13a48da81a1246642da056c099236613ec80440ab8ea6202a04cc09909d2009c87391b5034242dc00691190082031c9ae4099804e439c0069119236602648d6985d1f8602148d7814700822ecc01390e7236a069c8d08041015a005427d84610b06096456293ad053208748ba4099801a44648d78041018e13ec2c3841901de016e27481c88083009c8738041216e06848da4041801a446401390e7008246bcbe6908102fa02ca020c02721ce003488c91b30082465c2b1985d235a04e406384fb0b0e011620c801909d2016a020c00d223204e400082fb2366009c87380c7008a13ec02097cd235e02648d6985d1f8605fc8ce832122a64844d7496312f16103c8d29789234d026609c858708320064274812b1ed64f72020c02721ce0cc40069119027246cc840910d006e5014c2e87e1235a1f2404c804103d9026602289c701561fd410491a68083009c873800d223246cc886985d235a000400980ad002a))))) (q (q (q (ReplayFast.packedGroup 6 0x95c910409d88421a1c42c88b1013a48d45624259898a51d41144257892a2b8a129ccd11679091e0c38477025908f65738af103921cd434c8f250bea14b46f34095873615e40eb80950b55015e17b80568453168c014422385960944cda420f884a0e02105c00115e901be2b7806f2db9081e69f8b010267000417d8132839b15cc24c416995ee508c57c41418f9605046c641098d12128c08485890b1a0afc15e853b0a724dfa04ec8b1109e199421e86b9013a0aecaca41158cca4b949b1828d355903ee24d93ab349500ce39b838f2b9e23fc45888ad0cc6252438685fb0452648cc6f803313d6081c15f840f11b902560eb9963073600a203ad523000100f657285450a4600f403a809501f604545ad8b5716ba198c90d8b5100de0e8208ac5710a3d03ee38d803c812b025403a8af2812b2b94a7d807515ca15145ac82d529e101d6b66803d315a15142d0820e807b00f4b61854515ea01bc5718ae505aa1e42037c56f002d00f657285470a8a148c2c2807534d200f41118711012a0a24d0f869d00de08840a18ae1084603ec2cf85a50b3246c43339141027e073207dc69d0da24db43f385f50cbe115c579406f80de03ea04ac22300ea151cd348ae5022a05a425b84d315ea050c04a997715c5045608a822300ea151c01e9a6915ca075ca1c838d15ea050c269997715c6502c10583d8822b17d4111807534d22b941988af5012a585c08a97af15e501d603a82238a8a2bc203acaef15da2b941118adf0e22148c2da87330bf601d43a888db11b248e411e8033071e2b14c6999ab15c508f657980792d5e3d3c56e40758bf61a0c3998ae504462b7c38885230ea22384458823d048e19941fc99050d6a12445798075158a093430940758a8a01e45a48b1f00ea15bc35483cc848f2c3403c8b0e847b1ccc2fd8ae50e22148c3a88e5711b1088e6488aec841f0e541be93b10781082e01e9a36802f0ffc00b41bf8e1a06fa104d16b2c3e4632006c00d095d07de006879880af003402b41eb801a0a1a0efc00d23fd06c600683f6833b00341484181801a352a0bcc00d1c8905de0068ab4817b003405e4171801a5ffa0b7c00d048d05a600686d2811700341f14081801a1872039c00d1df101be0068ef680cf003476e405b801a3b6a029c00d1cc901460068e5c809f003471e404d801a229a01ec00d1b210096006842e804700340404021801a25ba00fc00d08564afc0b7933704ad00360268053007a0034243899f001a00f40fb400d923a0004c56891d00ce0004012800d003e0d040b4401f80ce159c010400d801a26f400f819b00a2013403789c900460ee4157801521ea25a470b8962804701bc00f81bd123a009403380190cc6013c02d802306ea01c624d88ea80df2474033801f037a00040128019068205dc331804f00b60dd482f88ea80b701bc4cc404f8042007c0cd806f00ce00f4029804d02f215a4215907509121a044cc801f033624740128051009a0dd4b51820f11d20edc91c8015183a43d44b44021809a247402d801f0336000417d8051009e47d48c690d30116472200fc06f003e069c104401f809e01340d8838d003e01bc48e802500ce067400c401f80de008400f839d223501be48e8a3d0001019e48e806700020b341ed81a725a1019e48e8001059a57341ed4025804a075c02680250ae6013c0d981813175009648e825f004a019c48e807100de01cc1c18f6d005905b623191d680cf019c177872880cf000448e4025923a000400994af123a05b42bf8001031e00f4026805329b606f40129567015e0e0c1344025801a008c4d489bd00ce2742011c00d0042007c0118025145a28845188e17144d05b648e807100de0004039816d031a54347b6416d892601c448e80012e0e0ebc1d5820b0aa900f6006807100de01cc01e81eb02da132c0b8857d2e0e077c7b64171801a05b40f5806f099615f401e98ba82db07ac0b68223047a05c42cf8492847b07ac0b6800d00de014c02785990ade268c16784c8844707ac2ce85a5092507ae0b6803d001a247400081eb2d5e0e2a104c07100de013402780731eda06c20f5c0010b0a4b440ea41b7adc25e7a0b6c16d007a247416681d7317505b6006891d00e201bc03984cb036e193c0b68ab113da2aa41ba8f6d03d6059436a862b26e905b64e4806f001a132c0db864f0922014c027816d099e27ec4f1986d13c245644ef416d923a0dd40db86630042007c0b681eb80de0034265803d09222474b8399fb0afa06f44758018836f0dec006806f099600f40ef891d036e024a0efc91d00a60134000950525ce35120dbc03d00e20084a86811e8127024c1ab403d807a0606010801f072a05b201ec181001a014c00f804d007a547cc2983af033610ac1d883ab091e07acbb39068807b060448e8053009e16142ce85a50b46146401e4181923a000448e8385279224741c2801f2ece0242034c59b0b4248ba006c00d03ae077a006c9a9123a077c0008021003e082400683ab06f23e1a006c2090302077c0db8051009a01a411183b9075e0abc006970721ea05844b489630e1a1cc4aab4223830201a4104891d03be0144026804f201a0e341d8839500b6003411183752bae42fc863917a8447133c4f8849328da2782107c051009a252c02d91d3053245ea034c91d03be00041a08069031a) (ReplayFast.packedGroup 6 0x346049815b2c8603a40118021031a00047d483bc815b44a409680a3807242fc01790911fb601f63f687db280900c60688116805f00bc1488039217e03dc017803123b203a403e8135024d01f603e826923bd01f6017828100fa03248ce803123b200bc0a9805b23ca1f8c410804d30ea46f203ec039217e1f84017803123b203a40a9807d233a016c8f295c722be08fc011407d807242fc09e87c9005e00c48ec80e902a6011c756917b20d6479420e82332b8e5e2c3ff915f23aa07fc7e64031824600bc12190f1015a030c07380db01c200548168fcd006a09a48ef84190546118423191d729c2475401887dd27b6028a018c123048643c405680c3005e039c00a80db205a03847e6803504d2477c20c82a308c2118c8eb8401006200e485f807d01ee0a1414197871d5a0a2410b917a850700bc05680e11f9a048c12190f10186039c00a80db205a00d413491df08320a8c230846323ae53848ea843708020f1c8f185c90f8e1f1441993db0b7e0a0cbf7852500310a8e01c90bf01ee57cc3e387df30e658bc119822523ae05b68f292b522f502b613491df083200e485f804702da04f40568fcd2cce1f6c12195f721e102b60b6802f23c2477c01c90bf027a090c87880f7015a4754151902d0fea1f8409342a3805e0a7e0cc91e282db47848ef824321e200bc0a98039217e08840b68fcd015a475465991d707ce0a068f18199205905b6110802f007242fc8ef813d048643c40a991e3033240b47ce8cb302d9090e017818f23c5048e8f1802f0506090c8eb850f005e054c79b831d0245090e01c824307da268c140416f82a616840b74291b11e43c2141c59723c104b606a80c723b240b423c812c82cf13dc8ea402fa3c600bc090c0ed23c100be14190f102ce09a48ef91e3225200e485f8f3723c22ba443d80111f9a0a3427484eb0282475cc3b84710e7e10041f4876b005e004c090428d9bae1f749ed8951050f10d42b24283a3c663940d383be82cf478c0b397370506091492482cc8507059cb9b801305034784135d5d10acd059e1348f3721e202448f08029002244a48f08029007242fc8ef91d910f6059c1ae4269a3c609a42c991e084d3055c2a78243a3c63cdc280840482df05bc20240d981aa03648ec4151a9c24b0c91d96112e3631420a5c0cd04d63f3206cc0d3019a031c096919d1f9a40b425880d8825b3cdc06980cd018e46747e6902d2faa5d6c222844f053d00e601c91e2809700449f740438b42478201cc19522520a0c025803923be21ec09681a1035a43c48e981ab028e40b404484b3008504b60d683be8073054402585850072153a025c03922520a34141804b23ae0684878812d035640b40a5813f0501052e0e287ed0f8657cc2308d74809709a48de812d034243c40a59091225204fc01b815100960a34141991d038a50943f687f10f86470cbba91e523b2090c20697a900464ebc81680dd233909a609681a121e2052c8489129027e00dc0a88039051a0a0c0e287ed0fe61f0cbba97f723b24794bd489c7046640b41108ff92339052e01c971c825b0a0c07e40efa37a08b4134915e807303bc01c9091006e44a4146812f050d03be0a5850323be14448eb840f2252051c274828d050606840d681ab0afa15cc87891d3205a03bc8f0808910f604b425982d92339052e28191df0a22475c2079129028e13a41468283034206b40d5857321e2474c81685c901de12cc43d80438086467207ed1e100522ba201cc0fd0a16144c79b9129051a00e418f814a80733cdc01c915f06264a4a146c0c7035640b20a5c14b050f46f428191df0a22475c207804b2252051c27482830ae603bc9d7887b233a016c9bf823523c90a0e63481a100590a06b8e909084f34a742b6427181ee011c06a8a78826b04d409d8023237a090412c40d981b23cdc132827507ba5d6c16584c884d7035406391e123b25da48164269a37a3cdc1138231046a45ec8ce91e5054a00bcb134259847645ec0268015075e0cf400091d3051e2b143209a46819f4244a1283250002582a020c221009e09041218237002a46f48f2917b082e010425d80cf23b211347e6425785e60c9a129c40f082a475c1e591d484730cf4d478326809f08fc02741e58b4a45f20b8d62b132905be934854e82cf13a400c411b8472013a08ac16f2f72090c01881e502e24fb4bd640b58a46557204ad9630129027605a8115165e02745ae871715c61994a3c411595c6095c08d942311121084343885908d222c426987910dba045208dc09d15c64cbc596410983ae126205ac09d086a15ac12b84350d5a09ac05a809d02122d6439e8b2d0eea2b8c12b849f0d0e199421a86ad244269f41d3998107ae0facc21872310a21d9c46496da8213548413480b5107e2caa05ac25715c6027405a952115e502d6596870d08ea520c59382e511e1027603c8389358e2b8c12b810916b61084343867d016a10e404e8a651689042612b84350d5a0424b66825901da488a084c3890ef22b8c210868704ae10d435684c504a609c421c8889112e23fc70c8941128a32bc58194350ab616242c686e302ce14ec084824d069a0d4456283992399042621086870cca042445a8077023509c63bc825315c609c45928a77169109c6a4498f9165e39bc45f426b898a488208dc855023509a621a86ad098a)) (q (ReplayFast.packedGroup 6 0x38412a97cf01e605641d782412a1a0d22050c25527da02842b5922e81e70e5402740f1865e078c29080072e3617c2077c389002103b601485b081d323cc39a852d0551005e1ff801730d9039e2a2810881b30dec02740d1872e5bbc11540cf961a02745aa40cb8e7a11aa062c3850682013c16c83c50326004c4ab828902f2066c0cb876f0ed240bc39f816f05e21a3a056c1ef3489028e0788f2680df01bccf740a18eee0782049c0ed0acd021e34c8f2480d71c0413d40638b3e08a2027c3bd009a0efa002c1b1000901360e7805080972b7c567837315e5010e5b88375170101060ca91f680730274570401f8cfe007a01bc25f056a4f22018c13904e100be37a86ff0a35009e057956680330f74bad4011801600440a591288023002c79b829f205a032c06280c923b23f348ce91e30b3a47840c386c1048d002e01891bd003200448ef80270a4a002c8f1887b008640b401c90bf005e424407883b9002a063c0cd828521e2474c3f080890526663a018c02f0022009ccb5801923be149400591d9083200e485f909101e204dc01b8047066203bc01887a8804f00e485f802f212203c409b80410022477c01c90bf009613ac8eb84e9001647648f18419005e424409b8037008e3cdc3ea937d009a46f42608227046208d48af917b233a47940f185e70d5e009c1378409053a0c2a026c039217e011c0179091006e04dc00891df0016476420c87d526fa012c27591d709d2006443d83b9002a08cc112816c809700448ef8039217e00bc84880f1009600c43e7404b807242fc0179091026e03c4020c11708de0462018c7db0509002e8f180190b0a00e485f802f212203c409b804f001644a40498030801700642c2804d009e002c8eb801123be00e485f802f212203c409b80471e6e03a40b584c70ce210d402084e90a5653842009877258a47541e386970a1a4a2c1ef830b004620c40ac87d9237a0464118942504c24672020c0190b0a013c01c90bf005e424494c80190b0a063c025400b809a00642c2801123be00e485f802f212203c409b8047081e13ac8f1804f008201ac074806323aa021c005843508de0ac2005c00b0989021e01c90bf005e424407881372ce210d4263406b805e424401c90bf01264a62027c01123be00bc848996b09be4784224827920ad0136021902d0022477c01c90bf005e4244230804f009a35848eb404f8022477c20791d7009b11c48f14043a3c60064008804d23ae013c0214063844203bc0ac8022809f00448ef8039217e13ac06f847903321614008802f212200e485f809300c5013600c8585002200bc8488039217e1204026804f033221ec06f8063898e4784224996b2531013e02684810b0a00448ef8039217e00bc84880f1026e13a4292978d23aa045c3ea883b0086037cc0684c7078e10d42df404d80220134021c19910f500660178063009e478c021801903320694016404d805e024c0d2859d0095010e00891df007242fc27591d723c613a420c8415009900660179091007242fc09b804f008640b403184e90022478c043806b237a13048af91df09d6475c01b80471e6e0064076859d01e61a2c07099cf04da19fc133801511ae4afc11890c729c24f148bd851531a20c34cca4087805e0d5c122801880d700448ef8039217e013c27591d723c613a4031802f212204dc01b8159003203b42ce868b23b203841d784bd23a60ee48f280150d6608cc29f404f80c600448ef8039217e00bc84880f100d65d4c031806b0022477c01c90bf005e424407891e1124a013c26d407d84660052035c01123be00e485f802f212203c409b806b0832105420e825323b247548f2809303be46f409487e30fba20843e8807d284a277429a833680fb5eb49ad84490d15018e8f080631fd22ba2031c01101f901360b391d8808700448ef8039217e13ac8eb84e9005e65ac294804302a23332021c12123c5004601c90bf005e424409b80110b0a010c89480d9009a0044021802f06ae013e07691e2809b01f40e2404380860042020c03715fa4df400087d53005004600891d9007242fc017909101e204dc020815b22fa1554274874902521f8c3f08821009a46f4027806322f6046c00a82310675013601c90bf005e424409b8037008e01343b2801523ca035c20d8a4a809f0bec01c90bf005e424409b8037008e46f4a12804f002a035c118937d302a106c8ea811523c90106017804106ae09ac0098000808300448ec912901aa028a008c0112252056c056855480230104025814b21e200e485f8f3723c200447e68087005e424409b828d09d24a442a692d5014210d42b696ed099902b63a480e902b6008c0108221007242fc0179091026e46f4bf19404809743c401790911e6e012c0794041805e0104049815b01d2008c0c680011f520cf41de404181a201048ea91e1089215b2020c0d1008215b48f04041815a13a407380e902b6008c01c90bf005e42440788137006e47840208259019d039e05684e9007242fc017909101e204dc09487db0fda44a407393111f99039ec2e91e081a302b42748039217e00bc84880f1026e034439092552dda51c4c2e947523463f34230902d0bc204a2068c0ad09d24a740179091007242fc2aa953d02ba582ca1282fb04063eacb3140ad805e034443680e7015a478a073dac72c85) (q (ReplayFast.packedGroup 6 0xfc455c9704811b198c0db401984ea099400c407988820f74265406f82ba1d942a9406b8b0a010e2b38017b15a000400b401b81764e24d3c4017802e62b45674017995e006c5628043002e1cc4037836f117601aa037c079261e2b7c00b80430e622ba408b8ae48037006c570806f04b60e4c747406f802e2b94021806f15d21cc408b8ade80f3006c570406f80365b342b08ae080d732bc56f401b80f2006c035866f008652bc39380170e6232bc56f808d3386018c9b68ac5334e23fc47d88a3264a01bcd2c9423164902360218017295e32bc56f806b00262b3c393873106de22ec5629a2d0bea2b944cb8aea80f301acd2a801b80d619bc21a8389003501be21a8b15162202b4adf406ba95e1c9c0358b430cd216cc594804300262b3c38580170e6232bc56f842309a60e2433e82e31026517cd298251158901ae021801715ca1a14d6140178372005c57a401faf9a047463482f3036608e47fc40179052005c14396cc802f007c00b808734e6082a00bc017003e32bc6444017802e007ec56800100f1005e00b97af0415005e64a8ce9196e6b1c57a81650416004c1c3878f0f9619842d980430ee6134c94084db194e10aca458b830d120934c628429084e01ac662801700de1d1c35084d9003d005e4e784d30cc21804387801719c6050c19885df0d6218fcb658225140901ae4718946808701acb578001008501aed63806b011a32bc580408d995e01acd63813280d74bc40779ac7014e01ac0468b2a814f2d14046c371011901aed63806b011b62b4059406bb58e0dc40b18b0a80876b1c5784041929e2ba200bc4d30e22050c0b28ce31c6e236c43399ff095a138a003c72f26e100160038041009e0e641ca819b031a002c0eb804d011a010c002961f05e245a413e985b13620c9cb55832504ae084400b8f250e021c1c28d83fd2a3e05bc053922121fe059410c40058016001c020804f032e01342ee800b000e010402781d3039e075c002819b00d6159a021c0070082013c1cc819b032e013400a8ac500865102046c1d3039e075c0058007000a0104027819b00d60e540088001009501ae0dd92528087001c020804f0732066c0eb804d03a6587c13e985b0b220da4792821f15de662ca8f8e2880830014003804d039e074c1d7804100860004b35811880870044a8698ad0cda01ac0af8043023101ae08386368083001ccb18199002201340e781d30046049c1208001014209f4bea808d11ce094433f80410f1a012a020c24904820ebc02680a104fa65fc0a78aef2ece07ca002c00703a600140cb80fc800b1d04d6380070022002c0eb804d039e074c03583af033600142b385dd20d608dc74e8041021101ae3a080070022075c02681cf03a6013c1a08345000204240d8811901e23bf4020cf7522d6044c18490a2800f01040cc818f03ae097c1d583b500160e2405e804d0232001c03540bd809a0eac020819903ae097c1c4812d009a0054562856723ea0a4c823406b809a159c79898231c0501061c4804d076a002c12f81d715d20eaccfc801509d206f450790d5239603cc118804115ea245c57987130235010609d8272801706440c9804d017a0abc0208189032a048c562800100260dfc005925300860042005c1890322064c02680bd055e06540208123158a00041bf800b076a0e1c01399f917022e2400a81ed209244042bd8e171705002e0c88193009a02f41578041032a073c0058123158a0004035971d065a0ed4195400b8322064c02680bd055e01040c481952e3a048c562800106fe2dc4094800b179e439413b834b2335002e562971d03062dc4005834b2201002e064800a82533fd4a06834b04ee40a205ec0bd070a065405e83b502124a4c0948007202d04a602681910326065402080bd076a4a4c094812d8d46564a094c1090002587c562812905260ae2094d0211fce0c1480141158c9a196205ec0bd032601340e98107042e08ec0274107ac3e0da413e40bd8322064c336404183260102043caeb010e336405e845519a9021e0438cdb020e335c398870d15d6555c000816102ca0dfc63f408780be32ec05e88bd19a9017e0948cd900be021c66d8aeb0e7226ac4d7810719ae1c34296811529ea1624a8388a1133603543a88755083608d400082fb2f31041e0948cd915d6041c63f837504be0042083c0bd033a3352043c12919b2017c05e8cd535a2335c04385f5037d017e274812900be2baa05ec107198e02f466d864f073a658c64e93ad1976126c66988570a4a32b2083c0bd012a336a05ec12d017a331c0a588e915d604d4abe8cd7025218ec66c40bd829623a457581350d0a04dcd638caf19ae31fcd65816506860e3c47f8107071a2dec4568c9d0afa02f20a5caeb026a4d6491c8e2d071a678466b9ac70e8233640fb9b0f18fd02f605e820519a504d665d813519ae0004ced88fb358e1eac09bccd912ca5a8cd728c7e826b32ec3428e1719b232bc38e8c7e825b0004575412983722baa093c33f067a008a091cfc1201e0a3c80c412189322cc40e4411b8e6253d42c5858d1c2e14e429d93f882330abc0af8ac4822f134c54b88d910ca1c4426d8aa5280620b4271823505c60bacb39411591de23f4920410980022b3a079c2310a6103868ae9157061246ea050c0a101e603841ca80fd8042013a079d2770142) (ReplayFast.packedGroup 6 0xdec672873104be0b1c1c2803f158902d600b800704be0dbc57480210d0a15f405a866330564cb458d40b5831a05ac940816e800f0284062868507660aec1b780d90cc6001c00081090e325bd439780b51285001e33182bb06de1e041b588e90bea48e40038e9c81b30e1406c41178086194206cc00103050316050837b15de03141b780a51905031612f8162814302841c2820a8187198c1c2800102c102d605784a08143658c010c37b04be01f2006c395009a02840c792748017002c03e839500420362005c0690a9a000400581d3001a00840008385009d0036010815b07560034817402183ae00142a681d3004102ce0db87ca815b0d041bc804e815715cc0da40a7a64a1eac9a89434814b0594d8792e3015901ae035928481031b9403ec05f15cd007e000804d07520eb400f994703cd017e03e805f15e901f60c19b0915c900fe56f8acf007e22ea036c6d72a89017e56f807d0c9e017c036873d25462b141ce989b275a1a040408b191696030c7f980b5159d0206274848b159e0b8c1b98719305a393458b873b010501b61ce805f0c9e13a40858ae90102339458c852d00d9020603e810b15d24eb43278adf0cc641440408b1b169a126c2da80a71c9e0d34550408180fa198c0858ae9275a193c38687350a5a02cc3be88ef11421d442fd8b171c162c9a02fc0810d32017c91f812309d202aa040c69900be01f42748adf073a48fc11e836f06e6013c0408ace80fb193c0b5839d02162ba49d6816d00fa058c24d88570a4a05ba03ec64f02d60e749d6816d07e21a340858ae900be063429684d510ae235443a849105da059a02fc73d00b7060cd688adf00b62b140a780c513de2b3a02dc05b15ce01f402f8e9c80fb1a7416c89573462187c30b8673341a0fd403e82c9289e25e401081b10566234c0d5860680bf05e4052405b80b66b4457a405bb5a22b7c02d88fb104a1eac984805f17ee186c562814f1d3a5684567405ba8b66c1c571805b158903ee01e81cc81af0e7408540b38e1a198cb4f88e926b205a45718095a6b21094a1a855b0dc60d34107408db1de205c874403f85f6012a019c685122e246c57685fb32e200fc38688a132320cc439885fb03ba052434292f33226103cc9182270cc600cc40880d7016602341c6836f009d01d600080750296097cd72812516e101d608b80750c9e02541038187073a042c666811f037a03ea08fc2bb00020e141ce83c0812b045c00082bb070a0e741e0811700ea02546668001070a193c0de811f024b0dd4008411f8cc6342424d858d112e224c45887ab34f24c24c92411780026b9467681510cc637546424107844e041a038c66300e1045699287ab25d1042e3a285790f4207a49a980950b0a075457740c386e61c64171810a817f0f040c5815e815715340a0922881130e5cace407d8d3a19cc1289a0d0876088a02dc2d9073202fc4078617253500ee057803b2451002e00581db2521002e0eb807d00b6054c005854d0eea0222005c00b009a016c2a680ab0eee3dec0218199022a053c79d40ab80fa016c0a98089809e0d041dd811e80fb016c00583b5002e010c0f28199031e013408c8117002a411c8fa923121fe47249d382350af5016e0cd8016801701340eb80010016010c02d83af0732065c03e405b80b6013c0eb80010682153203ec5dd2c3e016c12b966e80ef0d04027405b83ae010c977805b0016000402682c080b70c5c000405982ae05da01dc0590b0a1d04aae800500024a14917857d0e82557409e8047024a13a48a1803b130a00540698d5701561fb485187db2ade5cdc87f403b8e821dbc3b39231134648ec20e9213004200ec06180eb00fa4dfa02cd0d3026204bc0e387411b8e557400280012452450c0a3814d250a48bc0d081ad0afa06ac28890ff23ea016482392190112103c2598077002a0a2414c805b05b2463491884c52c3e047c25581c8829b00148a19229028e071c3a0874921a613a40e287f110fa1504168841d081e105491092312432484c28885272fe60f2c0a681810c2a100a0e3d0d3038e001466f87ca838f002c9148585025e4a149179143034206b42be81ab028e43fc8fa904701120d9c8a184b3002a071c4bf41c9818e01dc9bf8289053208bc10441c7a2860d542598077002a0a2414c82dd130a07ac362918d353a08720e2d55d0002071a09bc1370e2a367a0ddc5250395005e00b83188097005c02540cf802e033a0dcc017059906de00b8e008127005c049419d802e130a0cac0171565064e00b8ab68323005c5f0418d802e2d620c4c0171c39061e00b8da48307005c579416f802e2cb20b6c017169d05ae00b8b1c82cf005c5864163802e2d520b0c01716b9057600b8ca482b3005c7134151802e33aa0a5c01717d1050e00b8bac8277005c6734137802e2f9209ac0171c4504ce00b8bfe825b005c5ec4129802e376a093c0171969048e00b85688237005c2b5411782b641aa070c0e115f5044eb4f88f111622164331849b2dd648d43719936813b2c1404e8b18820f011c09d979881fb1ccc543401b893611a4232801b304d03ce11f962080db1cd41a79537286a3f3c594888716961a7c03640f1824e013a077c147081e085205ecb29013a322a059c68508a61ad2056c77f0f021b6436d863103ea0d6a043c5f50c02241404340a7884a)))) (q (q (ReplayFast.packedGroup 6 0x17f2010c02102760094d728c8306ea2bba012c00115dd00865778ce9000204ecacd88e926b20294ac893a11905000e03b80032931003e0078aee803f075c07d807c803300241e0400f999600043729ae5000255f467280d7027633a49828ca119060dd447b816516fa01fcc698c8e8013000c005810b0086000c16c800b0c9e042c4bf8003001e097417b8019004a015c015800b03d2042c23e804d01165a4c1e783e500122b3c00f825506ca03cc07080672509007e00180e31a9e592446f40198016193c16382d9013a000c08584c500823d4c8f680cf05b62b1434a80bd0abe0a5ca30400f8016000ccfc807c80170b1c026800b01f6010c562800b000647d40a7800323ea013412e80571ada00ac8c68299208e0374a7c80c080172b94573818336122bd2004c00335ca5662001c003003e0e5403e812f00a1000e016800b04da0b64163804d005209fc11f801f075200441ce80190516000c7688fb51ffe00d40428155013e11843df87d30fbe2684095906d09d200248a38021297e0d6420083d1083d0026023823524be0c8c89d8059227d000e023826d1fb61fb43ed87fd00123e249ae8aad056e000c0078461007e13a4113820d26fe17641f784071fa90066005826d005e01140668018808b002c136804d005e427c03281a3005a098413782d7058e00a413f823f003e0ea400883ad1da2437c89d80a301ee0f7483697e5035e030402c80972946126403c402f834600b4005826d003e00a4026802f1f6a437c07b977327a22ab2017c02f0eda3e9a01fd61f1f7500be7ed80098fde4f6c3f687db013e0024556402d801609b4026802904fe007c8588f9f019a070c3f793db013e5b1c04290a903463fc2005c395001500660d78fe08017006416c81a722da002c016401985b20064005c3a9075a0c9c380800a805b00a41d4804f0021006616c82c7003e00a41d48011073a0e3402682bb033a00640d49293007e00bc87090071ad241da00cc3a900220e740ce82d9058e007c014838d009a0aec02a802f1dda42cc870802d008a270406a8fb70032459a017c30117f604cc5f78bf316be1a14126802e80ab442c027c30102110116859876d21c100fe83690df00aa442a017c22d028a0cd440d87f703f2579cd408807053500b688590b3200e44e4870401f80020ea4026801f012209b41d483ad064e1c0416c800b873a10b4005401f809a00b42c281a70dca12642a3801e805b0ea41d6804d005a079c1368325000100b601681a300520ea400883ad073200040d3819f08ce48bc00082fb05b20134be6812130ba00fc3d98fe1006a05fc0ba90b1226a444c20a8106805b03fc16c83a9075a0134be6802d01d60e5404d8001034e067c01785192bd6132c1938473083d00b6be68001034e559c0ec4029875200441d6804d224200a415091c902e605fc8758fc70346067cc2e97cd23f2423c8e080ed203e01148e24029875a00a40d391ca80530eb40168029217500b61d690eb072a01348908139005a06bc81280c703861fb43ed805f1bad00b61d691ca805306b48e5402182ae0142005c00b009e060c026805d0086002c0278183009a01bc0108029010e0d4cc80802c810f01342c2818318d25f34bc88257075a02ac28b406f830601761ab8d29294a4f22027c04f00220dd457a8aef05aa198c1638ac5334e23ec3d581f0809f002c2ae82bb009e33a46a086632d3e0b1c4788b7111621a2435b85f50c0264fa027c00b1906157415d86852c06021c642402183ce02440088c6931ca5f3404987b3064e00a4af580b3021e1f2c1ba818506c2348c4c48c3c8017275c4fc8257075a3512003c10b284e1e9402e80070736002c04c834100022cca003c73d2aba1e94d789573275a001c55f80010042066408c40078216001c027834700a101ae38c811280bb005403783f100d61cf4d7893ad157e01743cf86a5021655745f880b50022001c056815e816b1e7c352815d06ee2b8a056d5730e7a1e7c3528199002a01bc1f8806b0f4a55745f880ad004300841e040ad82ba042c0d280070022570c1b98c7680df01ac39e9af1275a2afc02e9573016a47ac8c18299207606949b38199035643dc7ea913713824322035c10b0f4a002c04c873d35e20d143b2879f0d4a005408593ad043a101c08b40158f4a042c00a800b00d601bc04cc04f000e0f0a035c7a5002a1cf43cf86a5275a509c1cd8d99026a148c74e8c610e32373418793ff05fa384200ac0b500ba1e9439e9af12ae64eb43ba809900d6005455f815f03320f0c3b080ad05d20a3c06840ad8ec20ba455f817a80d71cf4056879f0d4a042c4c2804d00d502663b7873d275a02b402e9af1068e0d1455f8051002a057c01180db01be02641479189230e161c88940b58f4a1cf43cf86a5275a101a056c10b08f901763d2873d0f3e1a94d7893ad021602d41cd805d179a2e9416285f50bee032c5e5405d8f4a02d41cd873d35e24eb405680c500ba17d42fb80cb025a382c5da40c58322382c5db405d8936080402e88e4815b1cf4d7880ad16e21e9405a879f0d4a4eb45d380c509162d8a068d0c323d5031639d814305c660b438c8082815b02b400080d0816b1cf43cf86a535e2509c9d68bdd175204dc5ea8ff3058a1c8ca774077804e01da050c00500f900fe2249652800f0b640508007016a) (q (ReplayFast.packedGroup 5 0x9cd37802903aa0632014c64f030e69bc66081bb0251009e06b8ccd02b21a0c3278187004e19840c48029290200cc094814b093610940c9819528463c64297853311124d6442c88b1112211a435d858d019201d498f4033801217d448280108053126c0ac8cc1036e215a013c64f030e05640048207004e052c35383a52902092c660402782b21a0c2da824d0abe04a2010c3970141002ed7280010015003670b8b1a8017002400e8395001a002a00ec38506f60046000810900fa2b7c008836f32c600742be857315d20084013802903061c643318e7d0dbe0e8a014c36f128225140b080c3163e1c6408a8687093601c433a9ad311821ad435c80d301dd009e17181c102c201ac58f402180fa658c1b78044803b0004084807d00220284cb1836f00822b14022801d015e003c574800f058e690c1cc80210086293a010c029004202e403d401d800201f400880a102120dbc56f9963008a01045628251058e690c1cc818315c600e4343801d007a0d8c24884bf007e420c09780230426009c0198af0803b2ba400e8099006a2cc2022c041158a690c0038ae3008a23a491c8af51c322bc2022d5470305010656f8289029e493c9d288f50082001c56f8af133962bd2003c00700f901068278182807f06d405885d5021a150a008c0110002012a01ada210041001e3a0800680070014001402f8cc602ec05388c080571c5cd7394e52bb1001e02d800680531ab4b2640278d5a4c82012c8bd000d008635684ca801307a495180092a46012200ac0a726ad00261449523072e02241bd93ad24ea4bec00080bf06f60022001c027000500361bd800c801f15cc073400b80160f02003ccb1002a32fc0078021073a001c672813b2732161426d94931126162406a88db0c9e69bc01282fb194226ec4db8cdd091a125c39980fd027e0b7c0ee4025804269bc007839d000e339409d949311b6161426d864f194233745fd848d0b6a1ccc07e82ff0435005600a802500520bec0008021073a001c67280e9001d00a600a800f0a4a1344010839d000e339409d871700da1deca89862f110e49aa00ac021073a1cd439d801519c90096007852509a204ec38b8029005657640178871112613cc2c580252ba900be3d5806d119900ae43288690f7623bc0364029801e1494268813b0e2e0b84014802b005a5764432886910de22542799263027203e406a9748805b1494aea80f5269a4b5c43980d52d6500ae292858b2b5e2254aea80b6805304ec0078717000200a4aec802502225704a8a889506de2284046925b19c900a609d886510d24d6447793b2804b003c29284d102761c5caec992f02fa) (ReplayFast.packedGroup 4 0x3e00381b9006e06ca006c0070372002424c80632f9a00741ab400983ae001e0048001002e097c00340098086002c12f805c800f074c0cd80f0800b00740f3400383060014001800b000e0b54a788ae4800b000c57a8005004a01f2002c00915e9000e00d800d000600141ca800f15d2010c01d80188007000c006c00b001a007c2be8016801b005457a81830cc64cb4006401595be060ca3780148007000c008401b801601f200ac02700560e6c004801500421f2c127801b1932018431d88f30f5a23a49ac88ef10e606fc39a92e1269a52c430586090062162200dc63b11e61eb4474935911de21cc5088d73037e1cd426a92e109e6182c30485890062162a00ac0270e1a198c01584250d0e00b41449a950f96040c014849b005e4a040538a330c760054b75853b10aa230447480d30dce4d6494480950036553a016c39b001200b43e580218042042a016c70d0206044c9408bb0804316142bc81d500421262015c02734de520406b87cb005600b43869281052a044c5db402d992e141c64f402b8f96049c940815c804f658c01340298cc6029c24d9a7a804f2dfc32780270cc600246608081005210943438a89014e126c42a831108c900a666084d50cc6366c68485b50e763c3c6bd86630e2e5a3ca58802b062a00b404140278012))) (q (ReplayFast.packedGroup 2 0x8a005c009000e16b403485a68013001c2c286e5000e06e400484990002004c0318547001a0054be6996506ae09dc0478c232c5205c4007800b03f6354c03985d507a664040298a390c9a04142f740158ba645c2007d7cd32ca0d5cb148014801b001c0dc80090932018c284800d001d00560728d5b0655) (q (ReplayFast.packedGroup 1 0x2c003800903a200040029619023a04040eb81b3003a08e47c08090801731a4002c00703ae00140038263002216140ea800b023600240e880a903fa) (ReplayFast.packedGroup 0 0x3000e06e400385850dca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35905 : (runProg 6 (evenMask 217) (s35905,get4 s35905 0) p35905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h64 h78 h79 h86 h91 h96 h100 h106 h109 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s35905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6953,(R u1 Z4 1)⟩,⟨(R u86 Z908 86),Z4488,(R (R Z7802 u64 64) u128 128),(R u86 Z908 86)⟩,⟨(R Z1813 u100 100),(R (R Z5326 u27 27) u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2677,Z5841,Z2677,Z2677⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3732,(R (R Z7117 u64 64) u128 128),(R (R u68 Z174 68) u100 100)⟩,⟨(R u86 Z1125 86),Z4676,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2021,(R (R Z5426 u27 27) u91 91),Z2021,Z2021⟩,⟨Z2806,(R Z6153 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1299,(R Z4823 u78 78),Z1299,Z1299⟩,⟨Z2221,Z5533,Z2221,Z2221⟩,⟨(R u121 Z2941 121),(R Z6440 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z669,Z4298,(R Z7615 u47 47),Z669⟩,⟨Z1533,(R (R Z5220 u27 27) u91 91),Z1533,Z1533⟩,⟨(R u79 Z2447 79),Z5718,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6719,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3586,(R Z6989 u47 47),(R u65 Z25 65)⟩,⟨Z970,Z4540,(R (R (R Z7839 u46 46) u64 64) u128 128),Z970⟩,⟨(R u53 Z1874 53),Z5360,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2713 u100 100),Z5862,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z250,Z3778,(R (R Z7167 u46 46) u47 47),Z250⟩,⟨Z1160,Z4708,Z1160,Z1160⟩,⟨Z2041,(R (R Z5460 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u117 Z2844 117),(R Z6220 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4004 u78 78),(R (R Z7443 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1331,(R (R Z4859 u78 78) u106 106),Z1331,Z1331⟩,⟨Z2241,Z5555,Z2241,Z2241⟩,⟨(R u121 Z2973 121),(R Z6522 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4329 u27 27) u91 91) u106 106),(R (R Z7659 u64 64) u128 128),(R u79 Z744 79)⟩,⟨Z1594,(R Z5258 u106 106),Z1594,Z1594⟩,⟨Z2493,Z5748,Z2493,Z2493⟩,⟨(R Z3260 u128 128),Z6764,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R Z7027 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4573 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),(R Z5381 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2737 117),Z5986,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3827,(R Z7261 u46 46),Z330⟩,⟨(R (R Z1203 u22 22) u32 32),Z4731,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2072,(R (R Z5478 u27 27) u91 91),Z2072,Z2072⟩,⟨Z2895,Z6310,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z560 4),(R Z4045 u78 78),(R (R Z7483 u46 46) u47 47),(R u4 Z560 4)⟩,⟨(R u96 Z1433 96),(R Z4889 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,Z5585,Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z773,(R (R Z4359 u27 27) u91 91),(R (R Z7722 u64 64) u128 128),Z773⟩,⟨(R (R u96 Z1656 96) u128 128),Z5278,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2576,(R Z5773 u106 106),Z2576,Z2576⟩,⟨Z3380,(R Z6826 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3694,Z7071,(R u4 Z151 4)⟩,⟨(R u86 Z1103 86),Z4611,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1977,Z5408,Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R Z6086 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3862,(R (R Z7319 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1235,(R (R (R Z4801 u27 27) u78 78) u91 91),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R (R Z5501 u27 27) u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2922 57),Z6382,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,Z4242,Z7533,Z599⟩,⟨Z1479,Z5194,Z1479,Z1479⟩,⟨Z2388,Z5678,Z2388,Z2388⟩,⟨Z3093,(R Z6674 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z819 1),Z4388,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1735,Z5305,Z1735,Z1735⟩,⟨Z2639,Z5797,Z2639,Z2639⟩,⟨Z3427,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,Z6964,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z4506,Z7806,(R Z938 u27 27)⟩,⟨Z1817,Z5331,Z1817,Z1817⟩,⟨Z2683,Z5849,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z186 1),Z3738,Z7128,(R u1 Z186 1)⟩,⟨Z1129,Z4682,Z1129,Z1129⟩,⟨Z2026,(R (R Z5430 u27 27) u91 91),Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z6162,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3930,Z7403,(R u65 Z428 65)⟩,⟨Z1305,(R Z4845 u78 78),Z1305,Z1305⟩,⟨Z2225,Z5539,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6450,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4306,(R (R Z7626 u64 64) u128 128),(R u79 Z732 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5225 u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5723,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z6998 u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4546,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5364,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R Z2718 u100 100),Z5867,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u86 Z270 86),Z3786,(R (R Z7187 u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1165,Z4716,Z1165,Z1165⟩,⟨Z2050,(R (R (R Z5464 u27 27) u91 91) u106 106),Z2050,Z2050⟩,⟨(R u117 Z2848 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4012 u78 78) u106 106),(R (R Z7452 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1337,(R (R Z4864 u78 78) u106 106),Z1337,Z1337⟩,⟨Z2245,Z5566,Z2245,Z2245⟩,⟨(R u121 Z2979 121),Z6549,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4344 u27 27) u91 91),(R Z7674 u46 46),(R u79 Z748 79)⟩,⟨(R u96 Z1634 96),Z5264,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2502,Z5752,Z2502,Z2502⟩,⟨Z3319,Z6781,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4583 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z5386,Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z6010,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3831,(R (R Z7277 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u86 Z1211 86),(R Z4777 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2079 u100 100),(R (R Z5489 u27 27) u91 91),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2906 u128 128),(R Z6334 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4194 u27 27) u91 91),Z7495,(R u4 Z566 4)⟩,⟨(R Z1444 u91 91),(R Z4893 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2278,Z5660,Z2278,Z2278⟩,⟨Z3052,(R Z6642 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4364 u27 27) u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z782 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5284,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,(R Z5777 u106 106),Z2601,Z2601⟩,⟨Z3386,Z6839,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3710,(R Z7078 u46 46),(R u4 Z156 4)⟩,⟨(R u86 Z1110 86),Z4617,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2001 u47 47),Z5412,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2759 53),(R (R Z6097 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3873,(R Z7349 u46 46),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,(R (R Z5505 u27 27) u91 91),Z2189,Z2189⟩,⟨(R (R u57 Z2929 57) u61 61),Z6394,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u79 Z637 79),Z4252,(R (R Z7560 u64 64) u128 128),(R u79 Z637 79)⟩,⟨Z1497,Z5204,Z1497,Z1497⟩,⟨(R (R Z2398 u78 78) u109 109),Z5700,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3100 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4405,(R Z7778 u46 46),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),Z5310,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z6969,(R u1 Z16 1)⟩,⟨Z947,(R Z4513 u106 106),(R (R Z7811 u64 64) u128 128),Z947⟩,⟨(R u4 Z1828 4),Z5337,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,Z5853,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z207 65),Z3758,(R (R Z7136 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1135,Z4694,Z1135,Z1135⟩,⟨Z2030,(R (R Z5451 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6174,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,(R Z3984 u78 78),Z7421,Z440⟩,⟨Z1317,(R (R Z4849 u78 78) u106 106),Z1317,Z1317⟩,⟨Z2233,(R Z5544 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2949 57),(R Z6484 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4311,(R (R Z7632 u64 64) u128 128),(R u79 Z736 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5233,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5735,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3211,Z6738,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7007,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4552,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z5371,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z5872,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3799,(R (R Z7201 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1177,Z4720,Z1177,Z1177⟩,⟨Z2058,(R (R (R Z5469 u27 27) u91 91) u106 106),Z2058,Z2058⟩,⟨Z2875,(R Z6278 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z532 79),(R Z4028 u78 78),(R Z7464 u46 46),(R u79 Z532 79)⟩,⟨Z1394,(R Z4869 u78 78),Z1394,Z1394⟩,⟨Z2254,Z5572,Z2254,Z2254⟩,⟨(R u57 Z3000 57),(R Z6558 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4349 u27 27) u91 91),(R (R Z7682 u46 46) u47 47),(R u79 Z752 79)⟩,⟨(R u96 Z1640 96),(R Z5268 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2506 u128 128),(R Z5757 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3351,(R Z6789 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3677,(R Z7049 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4595,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1968,Z5398,Z1968,Z1968⟩,⟨(R u117 Z2745 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3839,(R (R Z7287 u46 46) u47 47),(R u4 Z347 4)⟩,⟨(R u96 Z1217 96),(R (R Z4789 u78 78) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2086 57),(R (R Z5493 u27 27) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4210,(R Z7509 u47 47),(R u68 Z581 68)⟩,⟨Z1461,(R Z4897 u78 78),Z1461,Z1461⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5667 u106 106),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R Z3073 u64 64),Z6654,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4368 u27 27) u91 91),(R Z7738 u47 47),(R u79 Z791 79)⟩,⟨(R u65 Z1698 65),Z5297,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z5781 u106 106),Z2608,Z2608⟩,⟨Z3413,(R Z6853 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3718,Z7089,(R u68 Z161 68)⟩,⟨(R u86 Z1116 86),Z4652,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2008,Z5416,Z2008,Z2008⟩,⟨(R u117 Z2782 117),Z6106,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R (R Z7361 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u47 47),Z5521,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2933 121),Z6406,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z654,Z4260,(R Z7574 u46 46),Z654⟩,⟨Z1506,(R (R Z5208 u27 27) u91 91),Z1506,Z1506⟩,⟨Z2433,Z5707,Z2433,Z2433⟩,⟨(R Z3104 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z879,Z4412,(R Z7787 u46 46),Z879⟩,⟨Z1782,(R (R Z5316 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2663,Z5810,Z2663,Z2663⟩,⟨Z3471,(R (R Z6916 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R Z6979 u47 47),(R u65 Z21 65)⟩,⟨Z966,Z4530,(R (R (R Z7829 u46 46) u64 64) u128 128),Z966⟩,⟨(R u4 Z1836 4),(R Z5353 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z5858,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z218 65),Z3762,(R (R Z7157 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1146,Z4703,Z1146,Z1146⟩,⟨Z2036,(R (R Z5455 u27 27) u91 91),Z2036,Z2036⟩,⟨(R u117 Z2834 117),Z6206,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z464,(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7433 u64 64) u128 128),Z464⟩,⟨Z1327,(R Z4855 u78 78),Z1327,Z1327⟩,⟨Z2237,(R Z5549 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6494,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4316 u27 27) u91 91),(R Z7648 u46 46),(R u79 Z740 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5249,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2485,Z5743,Z2485,Z2485⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6745 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R Z7018 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4565 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),(R Z5376 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),Z5966,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3808,(R Z7244 u46 46),(R u79 Z315 79)⟩,⟨Z1181,Z4725,Z1181,Z1181⟩,⟨Z2065,(R (R Z5474 u27 27) u91 91),Z2065,Z2065⟩,⟨(R Z2883 u64 64),Z6294,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4040 u78 78),Z7477,(R u4 Z551 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4883 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2259,Z5579,Z2259,Z2259⟩,⟨(R u57 Z3011 57),Z6578,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4354 u27 27) u91 91),Z7691,(R u79 Z756 79)⟩,⟨(R u96 Z1649 96),(R Z5273 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5769 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,(R Z6814 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3684,Z7062,(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),Z4604,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z5404,Z1973,Z1973⟩,⟨(R u117 Z2750 117),Z6054,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3858,Z7297,(R u68 Z361 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4796 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u121 Z2125 121),(R (R Z5497 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6362,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4230,(R (R Z7521 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1471 u61 61),(R Z4901 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z5671 u106 106),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3086,Z6666,Z3086,Z3086⟩⟩,⟨⟨(R u96 Z803 96),Z4379,(R (R Z7758 u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1720,Z5301,Z1720,Z1720⟩,⟨Z2613,(R Z5785 u106 106),Z2613,Z2613⟩,⟨Z3420,(R Z6874 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,(R Z7103 u46 46),(R u68 Z166 68)⟩,⟨(R u86 Z1121 86),Z4662,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2012,(R (R (R Z5421 u27 27) u91 91) u106 106),Z2012,Z2012⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6130,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3881,(R (R Z7387 u64 64) u128 128),(R u1 Z401 1)⟩,⟨(R Z1282 u91 91),(R (R Z4816 u78 78) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2216,Z5529,Z2216,Z2216⟩,⟨(R u121 Z2937 121),Z6426,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,(R Z4276 u106 106),(R Z7593 u46 46),Z660⟩,⟨(R u96 Z1527 96),(R (R Z5215 u27 27) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2437 79),(R Z5713 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3158,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z890 u22 22),Z4418,(R (R Z7796 u64 64) u128 128),(R Z890 u22 22)⟩,⟨Z1802,(R (R Z5322 u27 27) u91 91),Z1802,Z1802⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3493,Z6934,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z6956 u47 47),(R u1 Z5 1)⟩,⟨Z914,Z4490,Z7803,Z914⟩,⟨(R Z1814 u100 100),Z5328,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z5843,Z2678,Z2678⟩⟩,⟨⟨Z175,Z3733,Z7122,Z175⟩,⟨(R u86 Z1126 86),Z4679,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2022,(R (R Z5427 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u53 Z2807 53),(R Z6154 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R (R Z7397 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1300,(R Z4825 u78 78),Z1300,Z1300⟩,⟨Z2222,Z5535,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z6442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4302,(R (R Z7617 u64 64) u128 128),(R Z675 u46 46)⟩,⟨(R u86 Z1535 86),(R (R Z5221 u27 27) u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2448 u109 109),Z5720,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3183 u46 46) u61 61),Z6725,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z6990,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4541,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5361,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R Z2715 u100 100),Z5864,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z251 u22 22),Z3780,(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1161,Z4713,Z1161,Z1161⟩,⟨Z2044,(R (R Z5461 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u117 Z2845 117),(R Z6222 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4008 u78 78),Z7444,(R (R Z492 u78 78) u106 106)⟩,⟨Z1334,(R (R Z4861 u78 78) u106 106),Z1334,Z1334⟩,⟨Z2242,Z5556,Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z6526,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4330 u27 27) u91 91) u106 106),Z7661,(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),Z5259,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2495,Z5749,Z2495,Z2495⟩,⟨(R Z3261 u128 128),Z6769,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4576 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,Z5383,Z1952,Z1952⟩,⟨(R u117 Z2738 117),Z5990,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3828,(R (R Z7264 u64 64) u128 128),Z334⟩,⟨(R Z1207 u32 32),Z4732,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R (R Z5479 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2897,Z6322,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z561 4),(R Z4046 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1435,(R Z4890 u78 78),Z1435,Z1435⟩,⟨Z2268,Z5586,Z2268,Z2268⟩,⟨(R u121 Z3036 121),Z6630,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4360 u27 27) u91 91),(R Z7723 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5281,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2581,(R Z5774 u106 106),Z2581,Z2581⟩,⟨Z3382,(R (R Z6828 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7072,(R u4 Z152 4)⟩,⟨(R u86 Z1104 86),Z4612,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1984,Z5409,Z1984,Z1984⟩,⟨(R u53 Z2755 53),(R Z6090 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3863,(R Z7339 u46 46),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R (R Z5502 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6386 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u45 Z606 45),Z4244,(R Z7542 u46 46),(R u45 Z606 45)⟩,⟨Z1481,Z5197,Z1481,Z1481⟩,⟨(R (R Z2395 u106 106) u109 109),Z5679,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3094,(R Z6677 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z840 65),Z4396,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1744,Z5306,Z1744,Z1744⟩,⟨Z2645,Z5798,Z2645,Z2645⟩,⟨Z3428,(R (R Z6883 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z6965,(R u1 Z13 1)⟩,⟨Z940,Z4507,(R (R Z7807 u64 64) u128 128),Z940⟩,⟨(R u4 Z1822 4),Z5333,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z5850,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z187 1),Z3739,Z7131,(R u1 Z187 1)⟩,⟨Z1130,Z4683,Z1130,Z1130⟩,⟨Z2027,(R (R (R Z5444 u27 27) u91 91) u106 106),Z2027,Z2027⟩,⟨(R u53 Z2817 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3934 u106 106),(R (R Z7410 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1311,(R Z4846 u78 78),Z1311,Z1311⟩,⟨Z2228,Z5540,Z2228,Z2228⟩,⟨Z2946,Z6470,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z733 79),Z4308,(R (R Z7627 u46 46) u47 47),(R u79 Z733 79)⟩,⟨(R u86 Z1544 86),Z5226,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5724,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3207 u128 128),Z6732,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z6999,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4547,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5366,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z5868,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3787,Z7191,(R Z276 u78 78)⟩,⟨Z1167,Z4717,Z1167,Z1167⟩,⟨Z2052,(R (R (R Z5466 u27 27) u91 91) u106 106),Z2052,Z2052⟩,⟨Z2857,Z6234,Z2857,Z2857⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4016 u78 78),(R Z7457 u46 46),(R (R Z518 u15 15) u27 27)⟩,⟨Z1338,(R (R Z4865 u78 78) u106 106),Z1338,Z1338⟩,⟨Z2247,Z5568,Z2247,Z2247⟩,⟨(R u121 Z2981 121),Z6550,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4345 u27 27) u91 91),Z7676,(R u79 Z749 79)⟩,⟨(R u96 Z1635 96),Z5265,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2503 u128 128),(R Z5754 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3331,Z6783,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3671,(R (R Z7036 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4584 u106 106),Z1023,Z1023⟩,⟨Z1963,Z5387,Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z6014 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,(R Z7279 u46 46),(R u4 Z341 4)⟩,⟨(R u86 Z1212 86),(R Z4781 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2081 u100 100),(R (R Z5490 u27 27) u91 91),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2907 u128 128),(R Z6338 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4196 u27 27) u91 91),(R (R Z7500 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1450,(R Z4894 u78 78),Z1450,Z1450⟩,⟨Z2287,Z5661,Z2287,Z2287⟩,⟨Z3060,Z6646,Z3060,Z3060⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4365 u27 27) u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z5778 u106 106),Z2602,Z2602⟩,⟨Z3388,(R Z6844 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,(R Z7079 u47 47),(R u4 Z157 4)⟩,⟨(R u86 Z1113 86),Z4619,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2003 u47 47),Z5413,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2761 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,(R (R Z7352 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R (R Z5506 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4253 u27 27) u91 91),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u79 Z639 79)⟩,⟨Z1498,Z5205,Z1498,Z1498⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5701,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R (R Z6688 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4406,(R (R Z7781 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R (R Z1764 u100 100) u106 106),Z5311,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2659,Z5804,Z2659,Z2659⟩,⟨Z3458,(R (R Z6900 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3553,(R (R Z6970 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z950,(R Z4516 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),Z950⟩,⟨(R u4 Z1831 4),Z5338,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z5854,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z208 65),Z3759,(R Z7141 u46 46),(R u65 Z208 65)⟩,⟨Z1137,Z4696,Z1137,Z1137⟩,⟨Z2032,(R (R Z5452 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z6178,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z459,(R Z3985 u78 78),(R (R Z7422 u64 64) u128 128),Z459⟩,⟨Z1322,(R Z4852 u78 78),Z1322,Z1322⟩,⟨Z2234,(R Z5545 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2950 57),Z6486,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4312,(R Z7639 u46 46),(R u79 Z737 79)⟩,⟨(R u96 Z1581 96),Z5234,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2481,Z5736,Z2481,Z2481⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6739,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7008 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4553 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z5372,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z5954,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3801,(R (R Z7214 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1178,Z4721,Z1178,Z1178⟩,⟨Z2059,(R (R (R Z5470 u27 27) u91 91) u106 106),Z2059,Z2059⟩,⟨Z2878,(R Z6282 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R Z543 u91 91),(R Z4032 u78 78),Z7466,(R Z543 u91 91)⟩,⟨Z1410,(R Z4872 u78 78),Z1410,Z1410⟩,⟨Z2255,Z5574,Z2255,Z2255⟩,⟨(R u57 Z3001 57),Z6562,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4350 u27 27) u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u79 Z753 79)⟩,⟨(R u96 Z1643 96),(R Z5270 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5758 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R Z6790 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3680,(R (R Z7052 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4596,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1970,Z5401,Z1970,Z1970⟩,⟨(R u117 Z2747 117),Z6042,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3840,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4792 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z5494 u27 27) u91 91),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R Z2911 u128 128),Z6350,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4214 u106 106),(R (R Z7511 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1464,(R Z4898 u78 78),Z1464,Z1464⟩,⟨(R Z2293 u100 100),(R Z5668 u106 106),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3074 u64 64),(R Z6657 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4376,(R (R Z7740 u64 64) u128 128),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u65 Z1700 65),Z5298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R Z5782 u106 106),Z2609,Z2609⟩,⟨Z3415,(R (R Z6855 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,(R Z7091 u46 46),(R u68 Z162 68)⟩,⟨(R u86 Z1117 86),Z4656,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2009,Z5417,Z2009,Z2009⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6110,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R Z7366 u46 46),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u47 47),Z5523,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2934 121),Z6418,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z655,Z4269,(R Z7575 u47 47),Z655⟩,⟨Z1507,(R (R Z5211 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u79 Z2434 79),(R Z5708 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4413,(R (R Z7790 u64 64) u128 128),(R Z885 u22 22)⟩,⟨Z1787,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1787,Z1787⟩,⟨Z2665,Z5811,Z2665,Z2665⟩,⟨Z3472,(R Z6928 u46 46),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,Z6980,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4534,(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z5354,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2703,Z5859,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R (R Z7162 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨Z2038,(R (R Z5457 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u117 Z2835 117),Z6210,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z3991 u27 27) u78 78) u91 91),Z7434,(R Z487 u78 78)⟩,⟨Z1328,(R Z4856 u78 78),Z1328,Z1328⟩,⟨Z2238,(R Z5550 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2954 57),Z6506,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4322 u27 27) u91 91),(R Z7649 u47 47),(R u79 Z741 79)⟩,⟨(R u96 Z1588 96),Z5251,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z5744,Z2487,Z2487⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6747 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4567 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1946 u46 46),(R Z5378 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2732 53),Z5970,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3809,(R (R Z7247 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1182,Z4726,Z1182,Z1182⟩,⟨Z2066,(R (R Z5475 u27 27) u91 91),Z2066,Z2066⟩,⟨(R Z2884 u64 64),Z6298,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4041 u78 78),(R (R Z7478 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),(R Z4885 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,Z5582,Z2261,Z2261⟩,⟨(R u57 Z3013 57),(R Z6588 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4355 u27 27) u91 91),(R Z7693 u46 46),(R u79 Z757 79)⟩,⟨(R u96 Z1653 96),(R Z5274 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5770 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R (R Z6817 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3686,(R Z7064 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),Z4606,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1974,Z5405,Z1974,Z1974⟩,⟨(R u117 Z2751 117),Z6074,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3859,Z7301,(R u68 Z365 68)⟩,⟨(R u86 Z1224 86),(R Z4797 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2138,(R (R Z5498 u27 27) u91 91),Z2138,Z2138⟩,⟨(R u57 Z2918 57),Z6374,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4234,Z7525,(R u68 Z590 68)⟩,⟨(R Z1472 u61 61),(R Z4902 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5675,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3087,(R (R Z6669 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u96 Z804 96),Z4380,(R Z7759 u46 46),(R u96 Z804 96)⟩,⟨Z1726,Z5302,Z1726,Z1726⟩,⟨Z2623,(R Z5786 u106 106),Z2623,Z2623⟩,⟨Z3422,(R (R Z6877 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R (R Z7106 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u86 Z1122 86),Z4663,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2013,(R (R Z5422 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u117 Z2787 117),Z6142,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3882,(R (R Z7391 u64 64) u128 128),(R u1 Z404 1)⟩,⟨Z1288,(R Z4819 u78 78),Z1288,Z1288⟩,⟨Z2217,Z5530,Z2217,Z2217⟩,⟨(R u121 Z2938 121),Z6430,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z663,Z4280,(R (R Z7596 u64 64) u128 128),Z663⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5216 u27 27) u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2444,(R Z5714 u106 106),Z2444,Z2444⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4420,(R Z7799 u46 46),(R u86 Z895 86)⟩,⟨Z1803,(R (R Z5323 u27 27) u91 91),Z1803,Z1803⟩,⟨Z2671,Z5815,Z2671,Z2671⟩,⟨Z3495,Z6940,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z6957,(R u1 Z7 1)⟩,⟨Z917,Z4494,(R Z7804 u46 46),Z917⟩,⟨(R Z1815 u100 100),Z5329,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z5845,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R Z7124 u46 46),(R u1 Z176 1)⟩,⟨(R u86 Z1127 86),Z4680,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2024,(R (R Z5428 u27 27) u91 91),Z2024,Z2024⟩,⟨(R u53 Z2808 53),(R Z6156 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3895 u78 78),Z7400,(R u65 Z424 65)⟩,⟨Z1302,(R Z4838 u78 78),Z1302,Z1302⟩,⟨Z2223,Z5536,Z2223,Z2223⟩,⟨(R u121 Z2943 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4303,(R Z7619 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5223,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2454,Z5721,Z2454,Z2454⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6727 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R (R Z6991 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4543,(R (R Z7842 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5362,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R Z2716 u100 100),Z5865,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R Z254 u22 22),Z3782,(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1162,Z4714,Z1162,Z1162⟩,⟨Z2045,(R (R Z5462 u27 27) u91 91),Z2045,Z2045⟩,⟨(R u117 Z2846 117),Z6226,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,(R (R Z4009 u78 78) u106 106),Z7447,Z493⟩,⟨Z1335,(R (R Z4862 u78 78) u106 106),Z1335,Z1335⟩,⟨Z2243,Z5557,Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4335 u27 27) u91 91),(R (R Z7666 u64 64) u128 128),(R u79 Z746 79)⟩,⟨(R u79 Z1599 79),Z5261,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2498,Z5750,Z2498,Z2498⟩,⟨Z3263,(R Z6775 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,(R (R Z7031 u46 46) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4577 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z5384,Z1954,Z1954⟩,⟨(R u117 Z2739 117),Z6002,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R (R Z7271 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z4769 u27 27) u78 78) u91 91),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2077 u100 100),(R (R Z5480 u27 27) u91 91),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2901,Z6326,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z563 4),(R Z4047 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 Z1438 96),(R Z4891 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,(R Z5653 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3037 121),Z6634,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4361 u27 27) u91 91),(R (R Z7726 u64 64) u128 128),(R Z780 u15 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5282,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2582,(R Z5775 u106 106),Z2582,Z2582⟩,⟨Z3384,(R Z6835 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,Z7073,(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),Z4615,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1998 u47 47),Z5410,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2756 53),(R Z6092 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3866,(R Z7340 u47 47),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),(R (R Z5503 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2927 57),(R Z6388 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u45 Z609 45),Z4246,Z7544,(R u45 Z609 45)⟩,⟨Z1495,(R Z5198 u106 106),Z1495,Z1495⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5687,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3098,(R Z6678 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),Z4398,(R (R Z7768 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5308,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2646,Z5800,Z2646,Z2646⟩,⟨Z3430,(R Z6897 u46 46),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R Z6967 u46 46),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),Z4508,(R Z7808 u46 46),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5334,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z5851,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z202 65),Z3741,(R Z7133 u46 46),(R u65 Z202 65)⟩,⟨Z1132,Z4690,Z1132,Z1132⟩,⟨Z2028,(R (R Z5445 u27 27) u91 91),Z2028,Z2028⟩,⟨(R u53 Z2818 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3963,Z7412,(R u65 Z431 65)⟩,⟨Z1313,(R Z4847 u78 78),Z1313,Z1313⟩,⟨Z2230,Z5541,Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R Z6478 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4309,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u79 Z734 79)⟩,⟨Z1553,Z5231,Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5732,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3208 u128 128),Z6733,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7000 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4548,(R (R Z7848 u64 64) u128 128),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z5369,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z5869,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3789,Z7195,Z281⟩,⟨Z1175,Z4718,Z1175,Z1175⟩,⟨Z2053,(R (R (R Z5467 u27 27) u91 91) u106 106),Z2053,Z2053⟩,⟨Z2859,Z6254,Z2859,Z2859⟩⟩,⟨⟨Z523,(R Z4024 u78 78),(R (R Z7460 u64 64) u128 128),Z523⟩,⟨Z1339,(R (R Z4866 u78 78) u106 106),Z1339,Z1339⟩,⟨Z2248,Z5570,Z2248,Z2248⟩,⟨(R Z2998 u106 106),(R Z6554 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4346 u27 27) u91 91),(R (R Z7677 u64 64) u128 128),(R u79 Z750 79)⟩,⟨(R u96 Z1637 96),Z5266,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2504 u128 128),(R Z5755 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3337,Z6784,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3674,Z7038,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4586 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,Z5388,Z1965,Z1965⟩,⟨(R u117 Z2743 117),(R Z6018 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3835,(R (R Z7282 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),(R Z4782 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2082 u100 100),(R (R Z5491 u27 27) u91 91),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2908,Z6342,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z577 68),Z4198,Z7506,(R u68 Z577 68)⟩,⟨Z1455,(R Z4895 u78 78),Z1455,Z1455⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5663 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3062,(R (R Z6650 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4366 u27 27) u91 91),Z7735,(R Z784 u32 32)⟩,⟨(R u65 Z1692 65),Z5293,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,(R Z5779 u106 106),Z2606,Z2606⟩,⟨Z3390,(R (R Z6847 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3715,(R (R Z7081 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u86 Z1114 86),Z4620,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2004,Z5414,Z2004,Z2004⟩,⟨(R u117 Z2780 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z384,Z3875,Z7356,Z384⟩,⟨(R Z1256 u27 27),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2204,(R (R Z5507 u27 27) u91 91),Z2204,Z2204⟩,⟨(R u121 Z2931 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4254 u27 27) u91 91),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1499,Z5206,Z1499,Z1499⟩,⟨(R (R Z2400 u78 78) u106 106),Z5703,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3102,(R (R Z6690 u46 46) u47 47),Z3102,Z3102⟩⟩,⟨⟨Z859,Z4408,(R Z7783 u46 46),Z859⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨Z2660,Z5806,Z2660,Z2660⟩,⟨Z3469,Z6902,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z6976,(R u1 Z18 1)⟩,⟨Z956,Z4520,(R (R (R Z7816 u47 47) u64 64) u128 128),Z956⟩,⟨(R u4 Z1833 4),Z5339,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z5855,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z212 65),Z3760,(R (R Z7144 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1141,Z4698,Z1141,Z1141⟩,⟨Z2033,(R (R Z5453 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z6182,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,(R Z3988 u78 78),Z7428,Z461⟩,⟨Z1325,(R Z4853 u78 78),Z1325,Z1325⟩,⟨Z2235,(R Z5547 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4313 u27 27) u91 91),(R Z7640 u47 47),(R u79 Z738 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5247,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2482,Z5740,Z2482,Z2482⟩,⟨(R (R Z3233 u61 61) u64 64),Z6740,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,(R Z7013 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4562 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5373 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z5958,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3803,(R (R Z7226 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1179,Z4722,Z1179,Z1179⟩,⟨Z2060,(R (R (R Z5471 u27 27) u91 91) u106 106),Z2060,Z2060⟩,⟨(R Z2880 u64 64),(R (R Z6290 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,(R Z4034 u78 78),(R (R Z7467 u64 64) u128 128),Z546⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4873 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2256,Z5575,Z2256,Z2256⟩,⟨(R u57 Z3002 57),(R (R Z6566 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4352 u27 27) u91 91),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u79 Z754 79)⟩,⟨(R u96 Z1644 96),(R Z5271 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5759 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,(R (R Z6792 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3682,Z7053,(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4599,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1971,Z5402,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z6046,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3841,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),(R Z4793 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5495 u27 27) u91 91),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2914 57),Z6354,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4216 u106 106),Z7516,(R u68 Z586 68)⟩,⟨(R Z1469 u61 61),(R Z4899 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5669 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R Z3075 u64 64),(R Z6658 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4377,(R (R Z7747 u64 64) u128 128),(R u79 Z793 79)⟩,⟨Z1706,Z5299,Z1706,Z1706⟩,⟨Z2610,(R Z5783 u106 106),Z2610,Z2610⟩,⟨Z3417,(R (R Z6868 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3721,Z7093,(R u68 Z164 68)⟩,⟨(R u86 Z1118 86),Z4658,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2010,(R (R Z5419 u27 27) u91 91),Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6114,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3879,(R (R Z7369 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z5525,Z2213,Z2213⟩,⟨(R u121 Z2935 121),Z6422,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,Z4271,(R (R Z7577 u64 64) u128 128),Z657⟩,⟨Z1510,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1510,Z1510⟩,⟨Z2435,(R Z5710 u106 106),Z2435,Z2435⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4414,(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z887 u22 22)⟩,⟨Z1788,(R (R Z5318 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2666,Z5812,Z2666,Z2666⟩,⟨Z3488,(R Z6929 u47 47),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,(R (R Z6981 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),Z4537,Z7835,(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5356,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,Z5860,Z2707,Z2707⟩⟩,⟨⟨Z228,Z3775,(R Z7163 u46 46),Z228⟩,⟨Z1156,Z4705,Z1156,Z1156⟩,⟨Z2039,(R (R Z5458 u27 27) u91 91),Z2039,Z2039⟩,⟨(R u117 Z2836 117),Z6214,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7440 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1329,(R Z4857 u78 78),Z1329,Z1329⟩,⟨Z2239,Z5552,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6510,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4324 u27 27) u91 91),(R (R Z7651 u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5256,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2489,Z5746,Z2489,Z2489⟩,⟨(R Z3258 u128 128),(R Z6760 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R Z7023 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4568 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),(R Z5379 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),Z5974,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3823,(R Z7253 u46 46),(R u79 Z322 79)⟩,⟨Z1189,Z4729,Z1189,Z1189⟩,⟨Z2070,(R (R Z5476 u27 27) u91 91),Z2070,Z2070⟩,⟨(R Z2885 u64 64),Z6302,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4042 u78 78),(R Z7479 u46 46),(R u4 Z555 4)⟩,⟨(R u96 Z1431 96),(R Z4887 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2264,Z5583,Z2264,Z2264⟩,⟨(R u121 Z3026 121),(R (R Z6598 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z758,(R (R Z4356 u27 27) u91 91),(R (R Z7696 u64 64) u128 128),Z758⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5275 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5771 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z6823,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3691,(R (R Z7067 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),Z4608,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,Z5406,Z1975,Z1975⟩,⟨(R u117 Z2752 117),Z6077,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3860,(R Z7303 u46 46),(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),(R Z4798 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2145,(R (R Z5499 u27 27) u91 91),Z2145,Z2145⟩,⟨(R u57 Z2920 57),Z6377,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4236,(R Z7527 u46 46),(R u68 Z592 68)⟩,⟨(R Z1473 u61 61),(R Z4903 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5676,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3088,(R (R Z6670 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z811,(R Z4381 u106 106),(R Z7760 u47 47),Z811⟩,⟨Z1729,Z5303,Z1729,Z1729⟩,⟨Z2634,(R Z5787 u106 106),Z2634,Z2634⟩,⟨Z3424,(R (R Z6878 u46 46) u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,(R Z7114 u46 46),(R u68 Z169 68)⟩,⟨(R u86 Z1123 86),Z4665,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2014,(R (R Z5424 u27 27) u91 91),Z2014,Z2014⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6146,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R (R Z7392 u46 46) u47 47),(R u65 Z415 65)⟩,⟨Z1290,(R Z4820 u78 78),Z1290,Z1290⟩,⟨Z2219,Z5531,Z2219,Z2219⟩,⟨(R u121 Z2939 121),(R Z6434 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z664,Z4290,(R Z7601 u46 46),Z664⟩,⟨(R u96 Z1530 96),(R (R Z5218 u27 27) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u79 Z2445 79),(R Z5715 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4469,(R Z7800 u47 47),(R u86 Z901 86)⟩,⟨Z1805,(R (R Z5324 u27 27) u91 91),Z1805,Z1805⟩,⟨Z2672,Z5816,Z2672,Z2672⟩,⟨Z3498,(R Z6942 u46 46),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R (R Z6958 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z924,Z4501,(R Z7805 u47 47),Z924⟩,⟨(R Z1816 u100 100),(R Z5330 u106 106),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2681,Z5848,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z180 1),Z3737,(R (R Z7127 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u86 Z1128 86),Z4681,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2025,(R (R Z5429 u27 27) u91 91),Z2025,Z2025⟩,⟨(R u53 Z2809 53),(R Z6158 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3914 u27 27) u91 91),Z7401,(R u65 Z427 65)⟩,⟨Z1304,(R Z4842 u78 78),Z1304,Z1304⟩,⟨Z2224,Z5538,Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4305,(R (R Z7622 u64 64) u128 128),(R Z678 u46 46)⟩,⟨(R u96 Z1539 96),Z5224,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2472,Z5722,Z2472,Z2472⟩,⟨(R Z3205 u128 128),(R Z6728 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z6997 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4544,(R (R Z7843 u46 46) u47 47),(R u4 Z978 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5363 u106 106),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R Z2717 u100 100),Z5866,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u86 Z264 86),Z3784,(R (R Z7172 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1163,Z4715,Z1163,Z1163⟩,⟨Z2047,(R (R Z5463 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u117 Z2847 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4011 u78 78) u106 106),(R Z7449 u46 46),(R (R Z514 u15 15) u27 27)⟩,⟨Z1336,(R (R Z4863 u78 78) u106 106),Z1336,Z1336⟩,⟨Z2244,Z5558,Z2244,Z2244⟩,⟨(R u121 Z2977 121),Z6546,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4336 u27 27) u91 91),(R (R Z7672 u64 64) u128 128),(R u79 Z747 79)⟩,⟨(R u96 Z1633 96),Z5263,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2501 u128 128),Z5751,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3317,(R (R Z6778 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4579 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,Z5385,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z6006,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R Z7274 u46 46),(R u4 Z339 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4774 u78 78) u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2078 u100 100),(R (R Z5488 u27 27) u91 91),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2904,Z6330,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z564 4),Z4190,(R (R Z7488 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1439 96),(R Z4892 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z5654,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R Z6638 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4362 u27 27) u91 91),(R (R Z7727 u46 46) u47 47),(R (R Z781 u15 15) u32 32)⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨Z2585,(R Z5776 u106 106),Z2585,Z2585⟩,⟨Z3385,(R (R Z6838 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3708,Z7076,(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),Z4616,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2000,Z5411,Z2000,Z2000⟩,⟨(R u53 Z2758 53),Z6094,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3868,(R (R Z7342 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2162 u46 46),(R (R Z5504 u27 27) u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2928 57),(R Z6390 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u45 Z619 45),Z4250,(R (R Z7556 u64 64) u128 128),(R u45 Z619 45)⟩,⟨Z1496,Z5199,Z1496,Z1496⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5691,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3099 u128 128),Z6682,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4400,(R Z7773 u47 47),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5309,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2649,Z5801,Z2649,Z2649⟩,⟨Z3451,(R Z6898 u47 47),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R Z6968 u47 47),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),Z4510,Z7810,(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),Z5336,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,Z5852,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z206 65),Z3756,Z7135,(R u65 Z206 65)⟩,⟨Z1134,Z4692,Z1134,Z1134⟩,⟨Z2029,(R (R Z5450 u27 27) u91 91),Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z6170,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,(R Z3982 u78 78),(R Z7419 u46 46),Z436⟩,⟨Z1316,(R Z4848 u78 78),Z1316,Z1316⟩,⟨Z2232,(R Z5542 u106 106),Z2232,Z2232⟩,⟨(R u57 Z2948 57),(R Z6482 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4310,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u79 Z735 79)⟩,⟨Z1568,Z5232,Z1568,Z1568⟩,⟨(R (R Z2479 u47 47) u64 64),Z5734,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3209,Z6734,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R Z7005 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4550,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z5370,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z5871,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z291,Z3795,(R Z7198 u46 46),Z291⟩,⟨Z1176,Z4719,Z1176,Z1176⟩,⟨Z2056,(R (R (R Z5468 u27 27) u91 91) u106 106),Z2056,Z2056⟩,⟨Z2871,Z6270,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z526 79),(R Z4026 u78 78),Z7462,(R u79 Z526 79)⟩,⟨Z1340,(R (R Z4867 u78 78) u106 106),Z1340,Z1340⟩,⟨Z2253,Z5571,Z2253,Z2253⟩,⟨Z2999,(R Z6556 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4347 u27 27) u91 91),(R (R Z7681 u64 64) u128 128),(R u79 Z751 79)⟩,⟨(R u96 Z1638 96),Z5267,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2505 u128 128),(R Z5756 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3341,Z6787,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,Z7042,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4588 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,Z5389,Z1966,Z1966⟩,⟨(R u117 Z2744 117),Z6022,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,(R Z7283 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,(R (R Z5492 u27 27) u91 91),Z2083,Z2083⟩,⟨(R Z2909 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4206,(R Z7508 u46 46),(R u68 Z580 68)⟩,⟨Z1459,(R Z4896 u78 78),Z1459,Z1459⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5665 u106 106),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3072,(R (R Z6652 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4367 u27 27) u91 91),(R Z7737 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1694 65),Z5294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z5780 u106 106),Z2607,Z2607⟩,⟨Z3412,(R Z6852 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3716,Z7087,(R u68 Z160 68)⟩,⟨(R u86 Z1115 86),Z4650,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2007,Z5415,Z2007,Z2007⟩,⟨(R u117 Z2781 117),Z6102,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z387,Z3876,(R Z7358 u46 46),Z387⟩,⟨(R u121 Z1268 121),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2209,(R (R Z5508 u27 27) u91 91),Z2209,Z2209⟩,⟨(R u121 Z2932 121),Z6402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z653,Z4258,(R (R Z7566 u64 64) u128 128),Z653⟩,⟨Z1500,Z5207,Z1500,Z1500⟩,⟨Z2432,Z5706,Z2432,Z2432⟩,⟨(R Z3103 u128 128),(R Z6694 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z864,Z4410,(R (R Z7786 u64 64) u128 128),Z864⟩,⟨Z1773,(R (R Z5313 u27 27) u91 91),Z1773,Z1773⟩,⟨Z2661,Z5809,Z2661,Z2661⟩,⟨Z3470,Z6904,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z6978 u46 46),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),Z4526,(R (R Z7817 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5352,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,Z5856,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z214 65),Z3761,(R Z7148 u46 46),(R u65 Z214 65)⟩,⟨Z1143,Z4702,Z1143,Z1143⟩,⟨Z2035,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2035,Z2035⟩,⟨(R u117 Z2833 117),Z6190,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z462,(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7430 u46 46),Z462⟩,⟨Z1326,(R Z4854 u78 78),Z1326,Z1326⟩,⟨Z2236,(R Z5548 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2952 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4314 u27 27) u91 91),(R (R Z7642 u64 64) u128 128),(R u79 Z739 79)⟩,⟨(R u96 Z1583 96),(R Z5248 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,Z5741,Z2484,Z2484⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6744 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4563 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z5375 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z5962,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3806,(R (R Z7237 u64 64) u128 128),(R Z307 u15 15)⟩,⟨Z1180,Z4723,Z1180,Z1180⟩,⟨Z2064,(R (R (R Z5472 u27 27) u91 91) u106 106),Z2064,Z2064⟩,⟨(R Z2881 u64 64),(R (R Z6292 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4038 u78 78),(R (R Z7473 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),(R Z4874 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2258,Z5576,Z2258,Z2258⟩,⟨(R u57 Z3010 57),(R (R Z6568 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4353 u27 27) u91 91),(R (R Z7687 u64 64) u128 128),(R u79 Z755 79)⟩,⟨(R u96 Z1646 96),(R Z5272 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5760 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R (R Z6805 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3683,Z7058,(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4600,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1972,Z5403,Z1972,Z1972⟩,⟨(R u117 Z2749 117),Z6050,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,(R (R Z7292 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4795 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u121 Z2123 121),(R (R Z5496 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z6358,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R Z7518 u46 46),(R u68 Z587 68)⟩,⟨(R Z1470 u61 61),(R Z4900 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z5670 u106 106),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3078 u64 64),(R Z6662 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4378,(R (R Z7753 u64 64) u128 128),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1712,Z5300,Z1712,Z1712⟩,⟨Z2611,(R Z5784 u106 106),Z2611,Z2611⟩,⟨Z3418,(R (R Z6873 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3722,(R (R Z7094 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1119 86),Z4660,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2011,(R (R Z5420 u27 27) u91 91),Z2011,Z2011⟩,⟨(R u117 Z2785 117),Z6126,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R (R Z7382 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z4815 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),Z5528,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2936 121),Z6425,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z658,(R Z4273 u106 106),(R (R Z7587 u64 64) u128 128),Z658⟩,⟨Z1519,(R (R Z5213 u27 27) u91 91),Z1519,Z1519⟩,⟨(R u79 Z2436 79),(R Z5711 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4416,(R (R (R Z7795 u47 47) u64 64) u128 128),Z888⟩,⟨Z1789,(R (R Z5320 u27 27) u91 91),Z1789,Z1789⟩,⟨Z2667,Z5813,Z2667,Z2667⟩,⟨Z3489,(R (R Z6931 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,Z6986,(R u65 Z24 65)⟩,⟨(R Z969 u91 91),Z4538,(R (R Z7837 u46 46) u47 47),(R Z969 u91 91)⟩,⟨Z1871,Z5359,Z1871,Z1871⟩,⟨Z2710,Z5861,Z2710,Z2710⟩⟩,⟨⟨(R Z249 u22 22),Z3776,(R (R Z7166 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1158,Z4707,Z1158,Z1158⟩,⟨Z2040,(R (R Z5459 u27 27) u91 91),Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R Z6218 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3996 u78 78),Z7442,(R Z490 u106 106)⟩,⟨Z1330,(R Z4858 u78 78),Z1330,Z1330⟩,⟨Z2240,Z5553,Z2240,Z2240⟩,⟨(R u57 Z2956 57),(R Z6520 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4328 u27 27) u91 91),(R Z7656 u46 46),(R u79 Z743 79)⟩,⟨(R u79 Z1593 79),Z5257,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2491,Z5747,Z2491,Z2491⟩,⟨(R Z3259 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4572 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),(R Z5380 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5978,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z327 79),Z3826,(R (R Z7256 u64 64) u128 128),(R u79 Z327 79)⟩,⟨Z1192,Z4730,Z1192,Z1192⟩,⟨Z2071,(R (R Z5477 u27 27) u91 91),Z2071,Z2071⟩,⟨Z2891,Z6306,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z557 4),(R Z4044 u78 78),(R (R Z7482 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1432 96),(R Z4888 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2266,Z5584,Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z6602,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z771,(R (R Z4358 u27 27) u91 91),(R Z7719 u46 46),Z771⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5276 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2560,(R Z5772 u106 106),Z2560,Z2560⟩,⟨Z3375,(R Z6825 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3692,Z7068,(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),Z4609,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1976,Z5407,Z1976,Z1976⟩,⟨Z2753,Z6078,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3861,(R (R Z7306 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2151,(R (R Z5500 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u57 Z2921 57),Z6378,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z595,Z4238,(R (R Z7530 u64 64) u128 128),Z595⟩,⟨Z1476,(R (R Z5193 u27 27) u91 91),Z1476,Z1476⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5677,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3092,(R Z6673 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),(R Z4384 u106 106),(R (R Z7762 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1734,Z5304,Z1734,Z1734⟩,⟨Z2635,(R Z5788 u106 106),Z2635,Z2635⟩,⟨Z3425,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3729,(R Z7115 u47 47),(R u68 Z171 68)⟩,⟨(R u86 Z1124 86),Z4674,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2020,(R (R Z5425 u27 27) u91 91),Z2020,Z2020⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6150,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1291,(R Z4822 u78 78),Z1291,Z1291⟩,⟨Z2220,(R Z5532 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2940 121),(R Z6438 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,Z4291,(R (R Z7604 u64 64) u128 128),Z666⟩,⟨(R u86 Z1531 86),(R (R Z5219 u27 27) u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u79 Z2446 79),(R Z5716 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6716,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4473 u106 106),Z7801,(R u86 Z903 86)⟩,⟨Z1808,(R (R Z5325 u27 27) u91 91),Z1808,Z1808⟩,⟨Z2673,Z5838,Z2673,Z2673⟩,⟨Z3500,(R (R Z6945 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35905 ok35905)
