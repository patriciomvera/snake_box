import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s29869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 1026919682362613922) (lf 102266661453876) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 1130522266342981692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718415) (lf 96768163708966) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476885643) (lf 14362402902) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 119860592590926) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 87970325725196) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 107764890763326) (lf 8523800679) (lf 8523800679))) (node (node (lf 12080840850) (lf 139646432886812) (lf 12080840850) (lf 12080840850)) (node (lf 11363716799950966136882) (lf 1130506869958737932) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12691792317210438467608) (lf 17181032462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14093884496544902529086)) (node (node (lf 34636831121435) (lf 139648580960286) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860061) (lf 1022425977802244128) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777063) (lf 1153011675298037792) (lf 131407277777063) (lf 131407277777063)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 12482723894) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 1022425980218163268) (lf 15638012103) (lf 15638012103)) (node (lf 140753059315888) (lf 1153042462026727462) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 81605370723237347941498886) (lf 17046757502) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 126458467762266) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 103363488743436) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 17181573200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410071) (lf 981897974504865820) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 1022425976594284558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191309338) (lf 101165136543766) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3514795)) (node (node (lf 105014032031887) (lf 783720899605282860) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 1022431475628900388) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257893) (lf 8117396142730743578656) (lf 15638257893) (lf 15638257893)) (lf 3350935))) (node (node (node (lf 1368199) (lf 1105948) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 1117005965339246646) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 16846028880) (lf 13893197963) (lf 13893197963)) (node (lf 2007219) (lf 118759067680816) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 774706000279355420) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836805) (lf 6493974567954688507918) (lf 14832836805) (lf 14832836805)) (lf 136904835801273)) (node (node (lf 32437673631771) (lf 1117018059967332380) (lf 32437673631771) (lf 32437673631771)) (node (lf 136351858458776) (lf 1022435872735952918) (lf 136351858458776) (lf 136351858458776)) (node (lf 16980353243) (lf 17181098006) (lf 16980353243) (lf 16980353243)) (lf 3277079)) (node (node (lf 10625756950164884619280) (lf 136350985551916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139650796044462) (lf 15235072038) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 8117504229121800667168) (lf 909355) (lf 909355)) (lf 3473751))) (node (node (node (lf 1646737) (lf 11678048302) (lf 1646737) (lf 1646737)) (node (lf 11745452195) (lf 12483035194) (lf 11745452195) (lf 11745452195)) (node (lf 120959836651660) (lf 2097403) (lf 120959836651660) (lf 120959836651660)) (node (lf 8389566517) (lf 7674701321951836094524) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027202705) (lf 1116987273641295900) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 9372081016405773746266) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 6936804512115580141582) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050675347548)) (node (node (lf 981886983952621706) (lf 8043591150937750011934) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399583387) (lf 1022435873004388378) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859747) (lf 1153024869035114522) (lf 1859747) (lf 1859747)) (lf 3309863)) (node (node (lf 12013887651) (lf 119858445107246) (lf 12013887651) (lf 12013887651)) (node (lf 1614019) (lf 1022421581366280248) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 96768029491236) (lf 7315693613) (lf 7315693613)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 56628003266595) (lf 117659824472116) (lf 56628003266595) (lf 56628003266595)) (node (lf 4899528773) (lf 15235252284) (lf 4899528773) (lf 4899528773)) (node (lf 16040927441) (lf 7010609516003201613862) (lf 16040927441) (lf 16040927441))) (node (node (lf 80999653353768227677749252) (lf 786439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 136353267253326) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1153011673955860492) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 120959030493246) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 102261024309276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 1022438071088152588) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 6789122477532624715798) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106302)) (node (node (lf 17044242358287) (lf 8486484145493424947230) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570745373) (lf 1130524463487221792) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805189808295) (lf 91270202834976) (lf 135805189808295) (lf 135805189808295)) (lf 3211577))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 1116994970222805046) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1044959921273897028) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 7010609521500759752752) (lf 958515) (lf 958515))) (node (node (lf 96217938911371) (lf 117656804655190) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 15301640288) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 114358605185036) (lf 1728707) (lf 1728707)) (node (lf 141303956299961) (lf 17181671516) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5973155865) (lf 981902372551442460) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 15234875406) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 104463671476246) (lf 121510733373595) (lf 121510733373595)) (lf 3211529)) (node (node (lf 855771900802187414) (lf 981879282806997036) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638307647519) (lf 1044959919126413348) (lf 34638307647519) (lf 34638307647519)) (node (lf 136904835915945) (lf 7969840204539308245024) (lf 136904835915945) (lf 136904835915945)) (lf 3342661))) (node (node (node (lf 335879) (lf 125353386082332) (lf 335879) (lf 335879)) (node (lf 15637815465) (lf 119853210615862) (lf 15637815465) (lf 15637815465)) (node (lf 14832771275) (lf 15235481688) (lf 14832771275) (lf 14832771275)) (node (lf 2023603) (lf 7231970454783723536440) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 86867861291036) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 9150566958536455831630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777861) (lf 87970459942926) (lf 1777861) (lf 1777861)) (lf 9187586568371679461560)) (node (node (lf 50031738707979) (lf 1135043453861691420) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 1044959918186889238) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 87971265249306) (lf 53332555800609) (lf 53332555800609)) (lf 3211553)) (node (node (lf 10805821592) (lf 981879283209945132) (lf 10805821592) (lf 10805821592)) (node (lf 1597507) (lf 1022418282294476848) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 118757993938976) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145))) (node (node (node (lf 900812294652559494) (lf 12080701492) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 12550758539) (lf 138550948364346) (lf 12550758539) (lf 12550758539)) (node (lf 43435743043599) (lf 1152999579327774732) (lf 43435743043599) (lf 43435743043599)) (node (lf 2040053) (lf 8560145037491505184828) (lf 2040053) (lf 2040053))) (node (node (lf 1269907) (lf 1035923578652311580) (lf 1269907) (lf 1269907)) (node (lf 3959857203) (lf 1135033558256894048) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 7010609502809062080526) (lf 135804250415255) (lf 135804250415255)) (lf 114852565098911132447113276)) (node (node (lf 33537319477275) (lf 86867861487646) (lf 33537319477275) (lf 33537319477275)) (node (lf 102816351084699) (lf 16845586458) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280612) (lf 108861986488346) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327)) (node (node (lf 55528894341157) (lf 136351119769646) (lf 55528894341157) (lf 55528894341157)) (node (lf 1876165) (lf 1022435875017654328) (lf 1876165) (lf 1876165)) (node (lf 7449927759) (lf 101166076067876) (lf 7449927759) (lf 7449927759)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 126455917625396) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 1022425979815510078) (lf 5973286981) (lf 5973286981)) (node (lf 17248886993) (lf 104464745218086) (lf 17248886993) (lf 17248886993))) (node (node (lf 9731940491) (lf 15436144742) (lf 9731940491) (lf 9731940491)) (node (lf 846773498580123812) (lf 14362083414) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502259728) (lf 96766418878476) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 120959433146436) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171532435) (lf 14362001436) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090997) (lf 140752723214348) (lf 12685090997) (lf 12685090997)) (node (lf 16711885001) (lf 87970996813846) (lf 16711885001) (lf 16711885001)) (lf 141304359002361)) (node (node (lf 88521357615255) (lf 1035914782559698974) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 140752723378208) (lf 139100905971885) (lf 139100905971885)) (node (lf 1908841) (lf 7010555469509138186272) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 14630469686) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1022438074980466758) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 1153025970023153712) (lf 811091) (lf 811091))) (node (node (lf 7600770206283894702214) (lf 1144031962157006934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 17046683744) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 17181016076) (lf 14430134419) (lf 14430134419)) (lf 141303956283625)) (node (node (lf 14563877015) (lf 1035947767908483100) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119897) (lf 1022401787874983958) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224362949183415074970) (lf 7969885235038023893014) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326217)) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 1022420480646676518) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904835899593) (lf 8117423164328507850784) (lf 136904835899593) (lf 136904835899593)) (lf 3457359))) (node (node (node (lf 598033) (lf 10603446277) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 138546787385398) (lf 3154485291) (lf 3154485291)) (node (lf 14832722061) (lf 15235514460) (lf 14832722061) (lf 14832722061)) (node (lf 1859795) (lf 104465953177656) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 1134993975837704220) (lf 10805715087) (lf 10805715087)) (node (lf 1369121227842846736) (lf 9298140915524447191126) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 2007237) (lf 7674593210272011567118) (lf 2007237) (lf 2007237)) (lf 1040507)) (node (node (lf 102815008776331) (lf 94568603549726) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550600218) (lf 1022408385213284378) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401323098144) (lf 91269800181786) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522851)) (node (node (lf 1335331) (lf 810743596881182766) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1022425978875985968) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 1153042461624074272) (lf 1958059) (lf 1958059)) (lf 3440987))) (node (node (node (lf 1812062219) (lf 1105974) (lf 1812062219) (lf 1812062219)) (node (lf 26941055082509) (lf 963872581281824826) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 7969687071156861091852) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007269) (lf 108864268189756) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 442396) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1022399588180606988) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 1153025967741452302) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153060609606975676)) (node (node (lf 51131384569883) (lf 113260301500446) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224218816401005428890) (lf 1022407286104293408) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099005867797004484) (lf 1153042461221421082) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3244337)) (node (node (lf 99517413499043) (lf 981880382721572910) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497987) (lf 12349038648) (lf 118210990497987) (lf 118210990497987)) (node (lf 7449731119) (lf 104464611000356) (lf 7449731119) (lf 7449731119)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 981883681256456244) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 16845881406) (lf 7047159881) (lf 7047159881)) (node (lf 140753462165712) (lf 7969930279830390702118) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1171471) (lf 16912449543) (lf 1171471) (lf 1171471)) (node (lf 846773498580074636) (lf 138552827412566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 1153022669072302092) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371723990) (lf 118761215164496) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 963857191877664902) (lf 15435874332) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638441930791) (lf 1022407284896333838) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133398212635) (lf 91269531746326) (lf 51133398212635) (lf 51133398212635)) (lf 141304291885304)) (node (node (lf 105014166282391) (lf 9298194927933650157598) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150149804) (lf 1022418281489170468) (lf 138551150149804) (lf 138551150149804)) (node (lf 66527500754985) (lf 96767761055776) (lf 66527500754985) (lf 66527500754985)) (lf 3506491))) (node (node (node (lf 319495) (lf 125353386082309) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 16643981366) (lf 11342766245) (lf 11342766245)) (node (lf 1794251) (lf 140752723689542) (lf 1794251) (lf 1794251)) (node (lf 2023669) (lf 7969930285327948841008) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 139646433230853) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 136354877866086) (lf 105015105904783) (lf 105015105904783)) (node (lf 1777875) (lf 7969687072256372719630) (lf 1777875) (lf 1777875)) (lf 136905641238713)) (node (node (lf 12416458905) (lf 126450683084828) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 1022418280549646358) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555816989) (lf 118757322850326) (lf 53332555816989) (lf 53332555816989)) (lf 3244303)) (node (node (lf 53328528777241) (lf 119858310889516) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866543) (lf 1022431475763118118) (lf 140200551866543) (lf 140200551866543)) (node (lf 909421) (lf 107762877497376) (lf 909421) (lf 909421)) (lf 3260753))) (node (node (node (lf 1384583) (lf 11543085063) (lf 1384583) (lf 1384583)) (node (lf 11745468587) (lf 1135043453861691446) (lf 11745468587) (lf 11745468587)) (node (lf 14832672909) (lf 140754334482524) (lf 14832672909) (lf 14832672909)) (node (lf 8389599349) (lf 120958627840056) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456909) (lf 927836086473162780) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1144034160576036954) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 6936768483318561112078) (lf 47834326425623) (lf 47834326425623)) (lf 2089211)) (node (node (lf 120409073868939) (lf 8412499010814847860766) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559979) (lf 1130506870898262042) (lf 105016045559979) (lf 105016045559979)) (node (lf 843875) (lf 7010609509406131847194) (lf 843875) (lf 843875)) (lf 3260709)) (node (node (lf 11476967587) (lf 837765194645454894) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 16845766704) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 6789149506826970382372) (lf 2056363) (lf 2056363)) (lf 3318163))) (node (node (node (lf 13624254603) (lf 12483354682) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 1135009369001033786) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 6493974566855176880140) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523817079) (lf 8560280145480326545468) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957907) (lf 6442893340) (lf 12147957907) (lf 12147957907)) (node (lf 837768498751226002) (lf 1022408384273760268) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108003719927611542) (lf 118756785979406) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720444884832141422)) (node (node (lf 51131384569869) (lf 125354929586206) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 1022420480244023328) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273252903) (lf 7010501426313609642016) (lf 57731273252903) (lf 57731273252903)) (lf 3375413)) (node (node (lf 125906229469349) (lf 1135002771931267118) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 1022421581634715708) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958063) (lf 120957285662756) (lf 1958063) (lf 1958063)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 1026919682631049378) (lf 8043618184630142189620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466157489772093574) (lf 1022438074309378108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114718383) (lf 8560081975002093977638) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624369291) (lf 14630469639) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059301) (lf 13825212494) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656526) (lf 1153009474932572172) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800663) (lf 108864402407486) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 12482723868) (lf 1237015) (lf 1237015)) (node (lf 11363716799950764785700) (lf 1022424876948422668) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12691900403601495359512) (lf 6936669408524805292054) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358953151)) (node (node (lf 18144022421519) (lf 963857188119035934) (lf 18144022421519) (lf 18144022421519)) (node (lf 33538661785629) (lf 1022431475360464928) (lf 33538661785629) (lf 33538661785629)) (node (lf 135805324288167) (lf 6789149504627947126816) (lf 135805324288167) (lf 135805324288167)) (lf 3473719))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 963872580610506806) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022431477776384068) (lf 14027399365) (lf 14027399365)) (node (lf 974965) (lf 17181229094) (lf 974965) (lf 974965))) (node (node (lf 96217938927759) (lf 963883579015348302) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770711055) (lf 136354072559706) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 1153024868095590412) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 120960775323736) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893719) (lf 113256140750876) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 1022431474152505358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584816600607743361050) (lf 7010609507207108591638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 105014031999119) (lf 98967589650476) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 1022435873675477028) (lf 34638576082975) (lf 34638576082975)) (node (lf 136904835916005) (lf 101165807632416) (lf 136904835916005) (lf 136904835916005)) (lf 3547567))) (node (node (node (lf 1630343) (lf 117656804573212) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 1135020364117164086) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 1044959922079203408) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 120958090969136) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 10603446300) (lf 2214731789) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 139654889193596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443482329) (lf 6789122473134578204686) (lf 16443482329) (lf 16443482329)) (lf 9445854497302812360920)) (node (node (lf 50029859676187) (lf 1135032458745249820) (lf 50029859676187) (lf 50029859676187)) (node (lf 1116994424494424216) (lf 1022438071759241238) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353243) (lf 6789122479731647971354) (lf 16980353243) (lf 16980353243)) (lf 3293463)) (node (node (lf 10625756950164750401552) (lf 138550008840236) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139650796044446) (lf 16845684774) (lf 139650796044446) (lf 139650796044446)) (node (lf 811083) (lf 114359947362336) (lf 811083) (lf 811083)) (lf 3490135))) (node (node (node (lf 1384601) (lf 95666572099630) (lf 1384601) (lf 1384601)) (node (lf 12550791339) (lf 125356808634426) (lf 12550791339) (lf 12550791339)) (node (lf 120960239304844) (lf 140753059471464) (lf 120960239304844) (lf 120960239304844)) (node (lf 7852564533) (lf 7969849227131725791292) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 1135001672419213340) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 1035953265466703968) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 7010591488410552565774) (lf 119311441748119) (lf 119311441748119)) (lf 14020088513050675347516)) (node (node (lf 981886983751221386) (lf 9371756724247253647390) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276715) (lf 1022438072027676698) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 7969849208440028119066) (lf 1876069) (lf 1876069)) (lf 3440941)) (node (node (lf 8338730055520019054755) (lf 11677728814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 1022424879901212728) (lf 15369543875) (lf 15369543875)) (node (lf 8389500973) (lf 8560081973902582349860) (lf 8389500973) (lf 8389500973)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 119858847760436) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 1044959920737026108) (lf 5973286983) (lf 5973286983)) (node (lf 17248936145) (lf 8117414160427787976742) (lf 17248936145) (lf 17248936145))) (node (node (lf 9887580933094851559428) (lf 1106016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 138552290541646) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 91268860657676) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 127556100358206) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 1116994970222805020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058227) (lf 15234859020) (lf 12685058227) (lf 12685058227)) (node (lf 16711885015) (lf 6936696430122569564182) (lf 16711885015) (lf 16711885015)) (lf 1153061709118619838)) (node (node (lf 34636696870935) (lf 9298140884738121613342) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399665325) (lf 15235022880) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394310) (lf 8560036935707285307424) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227961))) (node (node (node (lf 873787397950750854) (lf 3359103) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 7046766631) (lf 1135009369000722486) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 140752723673156) (lf 15638077641) (lf 15638077641)) (node (lf 974947) (lf 103365904662576) (lf 974947) (lf 974947))) (node (node (lf 113810124955787) (lf 1026938371845161046) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 15435874400) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 118756651761676) (lf 1728659) (lf 1728659)) (lf 136905775456473)) (node (node (lf 1253527) (lf 1117010363385823260) (lf 1253527) (lf 1253527)) (node (lf 31339772813337) (lf 16845488142) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820241098) (lf 1153025968278323222) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3227913)) (node (node (lf 855771900802187406) (lf 94564442882092) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216672815) (lf 140752723410980) (lf 69823216672815) (lf 69823216672815)) (node (lf 16712016101) (lf 103364830920736) (lf 16712016101) (lf 16712016101)) (lf 3162439))) (node (node (node (lf 598023) (lf 126452897726492) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 1117012562409111606) (lf 15637881001) (lf 15637881001)) (node (lf 14027415693) (lf 16846094424) (lf 14027415693) (lf 14027415693)) (node (lf 2056419) (lf 7674692312553558081592) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 1026907583170199580) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9298140911126400680014) (lf 1450033) (lf 1450033)) (node (lf 2007257) (lf 8560009904213916385294) (lf 2007257) (lf 2007257)) (lf 9445854497302006923448)) (node (node (lf 85231410240267290920763402) (lf 1144050653250650140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399003) (lf 1022405086678351898) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555735073) (lf 1153009475872096282) (lf 53332555735073) (lf 53332555735073)) (lf 3244321)) (node (node (lf 10805821584) (lf 1035922479141093420) (lf 10805821584) (lf 10805821584)) (node (lf 4765294659) (lf 1022420481317765168) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 8560262115688654241824) (lf 1958115) (lf 1958115)) (lf 3342681))) (node (node (node (lf 1138699) (lf 1144013269854748677) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 139650460008506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920481182758551622) (lf 82472767504396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980549861) (lf 1153025970828460092) (lf 16980549861) (lf 16980549861))) (node (node (lf 1466515) (lf 98959670804508) (lf 1466515) (lf 1466515)) (node (lf 3557187619) (lf 1144052852273938528) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 103363622961166) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719037)) (node (node (lf 51129505521691) (lf 1116979577059983390) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029098) (lf 1044959918455324698) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 114359544709146) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522863)) (node (node (lf 88253503491431971867082756) (lf 138550143057966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022438074040942648) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 8560118002699601379364) (lf 7449927727) (lf 7449927727)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 136351522422836) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028805) (lf 1130517868430622782) (lf 7047028805) (lf 7047028805)) (node (lf 17248886961) (lf 1153025969352065062) (lf 17248886961) (lf 17248886961))) (node (node (lf 11610988683) (lf 16643981317) (lf 11610988683) (lf 11610988683)) (node (lf 792728653582860428) (lf 125358687682646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256791027728) (lf 1153018271025725452) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114783975) (lf 118760544075846) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 14630469660) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622757) (lf 1022399588314824718) (lf 12416622757) (lf 12416622757)) (node (lf 16711884953) (lf 1153009475603660822) (lf 16711884953) (lf 16711884953)) (lf 17249067261)) (node (node (lf 88521357615247) (lf 1134993975838244894) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916332548268) (lf 140754333990944) (lf 103916332548268) (lf 103916332548268)) (node (lf 66527500755045) (lf 7674638256163890004000) (lf 66527500755045) (lf 66527500755045)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 786486) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 15235334214) (lf 6107553867) (lf 6107553867)) (node (lf 811059) (lf 8117450194722365145136) (lf 811059) (lf 811059))) (node (node (lf 7600842263877932630150) (lf 119855827910746) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 126459138850916) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 6124994650483552600078) (lf 14698569923) (lf 14698569923)) (lf 141303956283609)) (node (node (lf 1319065) (lf 1117012562409111580) (lf 1319065) (lf 1319065)) (node (lf 11511025036863824265240) (lf 1022405086409916438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 108861718052886) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195149)) (node (node (lf 18144022470681) (lf 8043618180232095678508) (lf 18144022470681) (lf 18144022470681)) (node (lf 11732696719070832476190) (lf 1022421580158320678) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16712016073) (lf 104464342564896) (lf 16712016073) (lf 16712016073)) (lf 3490127))) (node (node (node (lf 79791760605869320014184452) (lf 10603446279) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 139646433230902) (lf 3959791659) (lf 3959791659)) (node (lf 14832771269) (lf 16846127196) (lf 14832771269) (lf 14832771269)) (node (lf 1859763) (lf 108863999754296) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 94561624227868) (lf 11879456911) (lf 11879456911)) (node (lf 1369121227708629008) (lf 1135024762163822678) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1098999269854691524) (lf 7969741115451901263886) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1007707)) (node (node (lf 120407194820747) (lf 6641611579735509680158) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178115550791936065562) (lf 1022413882771505178) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323032608) (lf 7969786158045244817434) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178789)) (node (node (lf 2617548835) (lf 11677384750) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1022431476434206768) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 127554087092256) (lf 1859787) (lf 1859787)) (lf 3473755))) (node (node (node (lf 9597722763) (lf 9060483126) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 981886979791339578) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 8117261023746805940236) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443547829) (lf 114361826410556) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 113254932594716) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1022401787203895308) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 107761669537806) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445872513900345000124)) (node (node (lf 33537319477261) (lf 117658348077086) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227823600260169882) (lf 1022408385615937568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099005867797004452) (lf 17181130778) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260721)) (node (node (lf 125905692565667) (lf 9371927869829187059758) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 16845832248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958119) (lf 7674728330355460833316) (lf 1958119) (lf 1958119)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9150566944242804670516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1044959920871243838) (lf 13490512069) (lf 13490512069)) (node (lf 140753462165680) (lf 114360350015526) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 43433863667727) (lf 16912539772) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 7010609501709550452748) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 1153040265822011472) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 16643981340) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930775) (lf 1022408384407977998) (lf 34638441930775) (lf 34638441930775)) (node (lf 50033349713947) (lf 1153012774138593302) (lf 50033349713947) (lf 50033349713947)) (lf 3195139)) (node (node (lf 105014166282383) (lf 9371981904228622581790) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 1022420480512458788) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 8560081971703559094304) (lf 66527500738601) (lf 66527500738601)) (lf 3522875))) (node (node (node (lf 581639) (lf 126452897726469) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 16912449590) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 1022435876628267088) (lf 1663115) (lf 1663115)) (node (lf 2056437) (lf 8117504237917893689392) (lf 2056437) (lf 2056437))) (node (node (lf 1140973581) (lf 139647037456480) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 138553901154406) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832787653) (lf 84671925010446) (lf 14832787653) (lf 14832787653)) (lf 141303956185305)) (node (node (lf 14563942553) (lf 136347495694364) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 1022420479572934678) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605853) (lf 120956346138646) (lf 68725718605853) (lf 68725718605853)) (lf 3162391)) (node (node (lf 53328528777233) (lf 11543511084) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866527) (lf 1022435873809694758) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 1153029267484344352) (lf 893003) (lf 893003)) (lf 3342673))) (node (node (node (lf 1646727) (lf 95661135872007) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 113262180548666) (lf 11611234467) (lf 11611234467)) (node (lf 120960239354052) (lf 15571116136) (lf 120960239354052) (lf 120960239354052)) (node (lf 8121131109) (lf 1153042463234687032) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940557) (lf 963864884028997660) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 8486529214475047567450) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 7674638246268285353998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056411)) (node (node (lf 837756402512576650) (lf 9297942726354516951070) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 1022421579353014298) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 7969840201240773361690) (lf 1876195) (lf 1876195)) (lf 3211559)) (node (node (lf 12013838499) (lf 9371783754641110941742) (lf 12013838499) (lf 12013838499)) (node (lf 1459205866317692932) (lf 1044959919931719728) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1663147) (lf 7010510435711887654948) (lf 1663147) (lf 1663147)) (lf 3375457))) (node (node (node (lf 10403045515) (lf 1144016568389681159) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 1144016568389992506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405532684431) (lf 7010483400919983849484) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147495) (lf 1153042463503122492) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253523) (lf 126450682740764) (lf 1253523) (lf 1253523)) (node (lf 1482805) (lf 1022413881831981068) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 120955809267726) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 1302559) (lf 126454441230366) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1130506871300915232) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798918) (lf 7231862355198526914592) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391797)) (node (node (lf 125906229502117) (lf 1144009971320225838) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1022424880169648188) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114718439) (lf 17181212708) (lf 17114718439) (lf 17114718439)) (lf 3359083))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 837768493180338228) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1130524465366270012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 1153018272770555942) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 14630838362) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 125358150811726) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 7231862344203410636812) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800631) (lf 114361960628286) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836387863) (lf 927843783054671900) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740197) (lf 1022425976460066828) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048137830297584074776) (lf 84672461881366) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 141304358887615)) (node (node (lf 34636831121431) (lf 981871586628550686) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570810925) (lf 1022435873407041568) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 7674593220167616217120) (lf 128108608413863) (lf 128108608413863)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 981886979388424246) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1022438074846249028) (lf 14564270277) (lf 14564270277)) (node (lf 958563) (lf 8117396151526836600880) (lf 958563) (lf 958563))) (node (node (lf 113810124972175) (lf 113258758144078) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169894) (lf 138553095848026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 104463000387596) (lf 1761491) (lf 1761491)) (node (lf 141303956300009) (lf 1153042465382170712) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3825475609) (lf 1117005965339246620) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 1022435872199081998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388194831515674) (lf 103364159832086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3383707)) (node (node (lf 7010483411371519295630) (lf 837764092583657516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705583) (lf 1022438072698765348) (lf 69823216705583) (lf 69823216705583)) (node (lf 16712016103) (lf 1153022670414479392) (lf 16712016103) (lf 16712016103)) (lf 3195205))) (node (node (node (lf 139271) (lf 9060483100) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 117654187327542) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 140752723771472) (lf 14698504331) (lf 14698504331)) (node (lf 2023651) (lf 1153042462697816112) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 963857187447488540) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 963883576398102606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810649) (lf 7674566188674247294990) (lf 1810649) (lf 1810649)) (lf 9445854497302812360888)) (node (node (lf 50031738724379) (lf 1144039658134208540) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858360472) (lf 15234940950) (lf 136351858360472) (lf 136351858360472)) (node (lf 2072797) (lf 6936696432321592819738) (lf 2072797) (lf 2072797)) (lf 3195163)) (node (node (lf 88521290481808) (lf 139649520484396) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 1044959919260631078) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811051) (lf 8560226086891635212320) (lf 811051) (lf 811051)) (lf 3178841))) (node (node (node (lf 1646745) (lf 1144009971319816199) (lf 1646745) (lf 1646745)) (node (lf 11745452171) (lf 126456320278586) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 5903597691702104670220) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 8117423179721670639676) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127763) (lf 11677319196) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1135032458745249888) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 101164599672846) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675216444)) (node (node (lf 8043618172539877081226) (lf 10603642910) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1130524463084568602) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 8117423161029972967450) (lf 57731139018789) (lf 57731139018789)) (lf 3457325)) (node (node (lf 1351717) (lf 125356003328046) (lf 1351717) (lf 1351717)) (node (lf 1646789) (lf 1022425979412856888) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 1153018272636338212) (lf 1957999) (lf 1957999)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 12080382004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 140752723607612) (lf 7047028807) (lf 7047028807)) (node (lf 17248936113) (lf 103365233573926) (lf 17248936113) (lf 17248936113))) (node (node (lf 9887652990688889487364) (lf 15301640197) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 139651802185806) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 1153012773467504652) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 17181425726) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279848181766) (lf 1135009369000722460) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170917) (lf 16845471756) (lf 12148170917) (lf 12148170917)) (node (lf 14564384921) (lf 7305631311597431685142) (lf 14564384921) (lf 14564384921)) (lf 1153061709118554302)) (node (node (lf 34636696870927) (lf 9371927861033094037534) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 16845635616) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394278) (lf 1153012774809681952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277113))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 13825065014) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022431477910601798) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 1153024870511509552) (lf 974931) (lf 974931))) (node (node (lf 113811198828687) (lf 1035945571099918422) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155303) (lf 16643981408) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 120955675049996) (lf 14698602707) (lf 14698602707)) (lf 136905775456441)) (node (node (lf 10805780631) (lf 1135024762163740700) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 1044959917650018318) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820241050) (lf 107762206408726) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3260681)) (node (node (lf 855771900802154638) (lf 1116987273641377836) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672799) (lf 1022413883576811558) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241481) (lf 1153024869437767712) (lf 15638241481) (lf 15638241481)) (lf 3211591))) (node (node (node (lf 204817) (lf 783713199668314119) (lf 204817) (lf 204817)) (node (lf 8560118009301034123428) (lf 1135026961187029046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832722117) (lf 1044959922616074328) (lf 14832722117) (lf 14832722117)) (node (lf 2056403) (lf 103366441533496) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1035914782559158300) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 1135020364117311566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810629) (lf 1153009475066789902) (lf 1810629) (lf 1810629)) (lf 9445854496202495295672)) (node (node (lf 102815008776339) (lf 1144052852273938460) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 1130491477735243802) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 90170288537626) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)) (node (node (lf 88521290481808) (lf 1135001672419639340) (lf 88521290481808) (lf 88521290481808)) (node (lf 5570617411) (lf 1022421580829409328) (lf 5570617411) (lf 5570617411)) (node (lf 2056431) (lf 1153040262600785952) (lf 2056431) (lf 2056431)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 102258474139655) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 8043708259921224646714) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551566) (lf 1153003977374351372) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2072821) (lf 107764756545596) (lf 2072821) (lf 2072821))) (node (node (lf 1728659) (lf 12080021532) (lf 1728659) (lf 1728659)) (node (lf 3959873587) (lf 124805710831654) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1153024868229808142) (lf 135804116066455) (lf 135804116066455)) (lf 141304224522429)) (node (node (lf 33537051025421) (lf 102265185058846) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 140752723329050) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644005) (lf 118757591285786) (lf 134705812644005) (lf 134705812644005)) (lf 3178801)) (node (node (lf 88255274414891845003001860) (lf 139649654702126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 12348842040) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735119) (lf 103365099356196) (lf 8523735119) (lf 8523735119)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 138550545711156) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 1022435875420307518) (lf 5973352521) (lf 5973352521)) (node (lf 15638077617) (lf 107763280150566) (lf 15638077617) (lf 15638077617))) (node (node (lf 11611021453) (lf 16644104312) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580123788) (lf 126458199326806) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712335) (lf 6936804511016068513804) (lf 1712335) (lf 1712335)) (node (lf 17114783959) (lf 120959567364166) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 786460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058213) (lf 1022401787338113038) (lf 12685058213) (lf 12685058213)) (node (lf 1117012018962432152) (lf 6493992586751244533782) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17249067257)) (node (node (lf 105014166282395) (lf 8486529181489698734110) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150198964) (lf 1022408385884373028) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273498697) (lf 7969786161343779700768) (lf 57731273498697) (lf 57731273498697)) (lf 3440955))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 15301640246) (lf 7046832169) (lf 7046832169)) (node (lf 1695947) (lf 16845946950) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 107763951239216) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581174406) (lf 126452897726560) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 138553766936676) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 82472901722126) (lf 14698569875) (lf 14698569875)) (lf 141303956283577)) (node (node (lf 1515673) (lf 1135026961187029020) (lf 1515673) (lf 1515673)) (node (lf 11511308765289750265880) (lf 1022407285433204758) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 1153030366324899862) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 18144022470673) (lf 113261241024556) (lf 18144022470673) (lf 18144022470673)) (node (lf 96114251522628260181950494) (lf 1022424878693253158) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16712016041) (lf 1153025968949411872) (lf 16712016041) (lf 16712016041)) (lf 3211601))) (node (node (node (lf 1187975) (lf 10604306462) (lf 1187975) (lf 1187975)) (node (lf 3154468899) (lf 1135032458745249846) (lf 3154468899) (lf 3154468899)) (node (lf 14027366541) (lf 1044959922884509788) (lf 14027366541) (lf 14027366541)) (node (lf 1728691) (lf 114361557975096) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 837764092583575580) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526761) (lf 1026940568519573594) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 91268994875406) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 120409073901723) (lf 95668115193886) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124557991190806554) (lf 1022418280818081818) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944727638820388896) (lf 96767358402586) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195173)) (node (node (lf 87650737709102135901454371) (lf 95663954509870) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 1022438073504071728) (lf 14161633475) (lf 14161633475)) (node (lf 1859755) (lf 17181179936) (lf 1859755) (lf 1859755)) (lf 3490139))) (node (node (node (lf 10403029131) (lf 139646432886791) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 9298140900131284402234) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 84671790792716) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007221) (lf 118759872987196) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 117653515976732) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1022405085738827788) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 7969930266636251168782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548161054572732)) (node (node (lf 51129505521677) (lf 119857371365406) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 1022413883174158368) (lf 1548349) (lf 1548349)) (node (lf 1099004218327990436) (lf 6493992592248802672672) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309873)) (node (node (lf 125906229436579) (lf 1026916379263762478) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 1044959920468590648) (lf 118211393151171) (lf 118211393151171)) (node (lf 2089199) (lf 7969876235535350530084) (lf 2089199) (lf 2089199)) (lf 3228009)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 9298140896832749518900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 140752723623998) (lf 14027399367) (lf 14027399367)) (node (lf 130857454665904) (lf 118758396592166) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 81604190059559036492267526) (lf 17046683653) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 14630518874) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712329) (lf 7969840193544191967244) (lf 1712329) (lf 1712329)) (node (lf 66527500640313) (lf 120960238452816) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 16912449564) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 1022418280012775438) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374922) (lf 96767089967126) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260675)) (node (node (lf 87421577519247) (lf 9372080983420424912926) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148527) (lf 1022421580024102948) (lf 34638576148527) (lf 34638576148527)) (node (lf 13282196222757367775272) (lf 1153018272367902752) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3244351))) (node (node (node (lf 1171591) (lf 229381) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 17046683702) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 1022438075651555408) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 114361021104176) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 1035953267681312868) (lf 2214731791) (lf 2214731791)) (node (lf 131403384938639) (lf 139653412798566) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 1153006176531857422) (lf 1810643) (lf 1810643)) (lf 141303956185273)) (node (node (lf 14564139161) (lf 138546787385372) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 1022425977131155478) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057693) (lf 1153042460952985622) (lf 68725987057693) (lf 68725987057693)) (lf 3211543)) (node (node (lf 10625473221738958618640) (lf 125355869110316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551768223) (lf 1022438072832983078) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 108862389141536) (lf 892971) (lf 892971)) (lf 3359063))) (node (node (node (lf 1253521) (lf 837765192095219719) (lf 1253521) (lf 1253521)) (node (lf 12550774955) (lf 117660227125306) (lf 12550774955) (lf 12550774955)) (node (lf 114362766885004) (lf 16846225512) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121131061) (lf 17181376568) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 981879282806915100) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 9298194960918998990938) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 96766553096206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056379)) (node (node (lf 981871590588432522) (lf 6862999530218191224862) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399648939) (lf 1022425977399590938) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892579) (lf 8117414153830718210074) (lf 1892579) (lf 1892579)) (lf 3227943)) (node (node (lf 11476983971) (lf 113261375242286) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 140752723509296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030763894587562) (lf 6789194542823244169252) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3408225))) (node (node (node (lf 11476787339) (lf 13825064967) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 8486529196882861523002) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656582) (lf 7674566187574735667212) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147479) (lf 127555966140476) (lf 8121147479) (lf 8121147479))) (node (node (lf 1482899) (lf 136347495350300) (lf 1482899) (lf 1482899)) (node (lf 33538930286629) (lf 1022418279878557708) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 1153042460416114702) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884832141374)) (node (node (lf 18144022454295) (lf 136350046027806) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064438813) (lf 1130507970812559392) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563847118798886) (lf 8117306070738196004896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424565)) (node (node (lf 810742502202319010) (lf 12080037940) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7896134315035445444742) (lf 1130517868296405052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 6789194543922755797030) (lf 16040911055) (lf 16040911055)) (lf 3391851))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 113261777895476) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 12617277500) (lf 1646665) (lf 1646665)) (node (lf 17248936169) (lf 8560118003799113007142) (lf 17248936169) (lf 17248936169))) (node (node (lf 1155085) (lf 786437) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 126457662455886) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071970524325265550) (lf 90169349013516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986798679) (lf 118760007204926) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 981886979388424220) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622771) (lf 1022435872064864268) (lf 12416622771) (lf 12416622771)) (node (lf 12691900407449987383320) (lf 1153006177068728342) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1153061709118619886)) (node (node (lf 34636831121423) (lf 8412697169198452523038) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810909) (lf 1022438072430329888) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 7969741125347505913888) (lf 131407143297191) (lf 131407143297191)) (lf 3178809))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 102261024309302) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 15235317828) (lf 15638012101) (lf 15638012101)) (node (lf 958547) (lf 8560118009296671146032) (lf 958547) (lf 958547))) (node (node (lf 113811198713999) (lf 1144027564110495822) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 139652607492186) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794259) (lf 108861046964236) (lf 1794259) (lf 1794259)) (node (lf 141303956299993) (lf 17181638744) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972959257) (lf 1135020364117164060) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1022438071222370318) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1153024868766679062) (lf 121510733439131) (lf 121510733439131)) (lf 3178761)) (node (node (lf 720663361889681550) (lf 11543167020) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 15235055652) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257833) (lf 7010609512704666730528) (lf 15638257833) (lf 15638257833)) (lf 3227973))) (node (node (node (lf 204807) (lf 125351036682247) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 1135024762163740726) (lf 12416589993) (lf 12416589993)) (node (lf 14027415749) (lf 1022438076188426328) (lf 14027415749) (lf 14027415749)) (node (lf 2023635) (lf 17181311024) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 981871586225405980) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 981897974907617358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449541) (lf 7969714093854136991758) (lf 16443449541) (lf 16443449541)) (lf 9445854497302812229816)) (node (node (lf 50031738740763) (lf 1135033558256893980) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116994424494424216) (lf 16845553686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555800657) (lf 7969714100451206758426) (lf 53332555800657) (lf 53332555800657)) (lf 3178785)) (node (node (lf 88521290481808) (lf 927836087681400876) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650795946142) (lf 140752723427366) (lf 139650795946142) (lf 139650795946142)) (node (lf 614443) (lf 1153035864554209312) (lf 614443) (lf 614443)) (lf 3227993))) (node (node (node (lf 1646761) (lf 12080021511) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 136351925076026) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 7674485122781442850828) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712114405) (lf 104466221613116) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237139) (lf 95663954444316) (lf 1237139) (lf 1237139)) (node (lf 3691421747) (lf 1144039658134208608) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1153022669206519822) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050138345532)) (node (node (lf 18143888236557) (lf 963857187447685150) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 15234973722) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 104463939911706) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408175)) (node (node (lf 55528894275619) (lf 126455514972206) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369576645) (lf 1022431476971077688) (lf 15369576645) (lf 15369576645)) (node (lf 8523735143) (lf 8117396144929766834212) (lf 8523735143) (lf 8523735143)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 125356405981236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 140754334220348) (lf 5436416069) (lf 5436416069)) (node (lf 16040730801) (lf 1153024869840420902) (lf 16040730801) (lf 16040730801))) (node (node (lf 9887652997286160605188) (lf 15435874309) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460010125) (lf 119861129461846) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252492816) (lf 7674638245168773726220) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130791) (lf 118760409858116) (lf 16712130791) (lf 16712130791))) (node (node (lf 118208171548823) (lf 13825064988) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 1044959917515800588) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043033) (lf 7969714098252183502870) (lf 136903762043033) (lf 136903762043033)) (lf 1148555360443678910)) (node (node (lf 34636696838159) (lf 1026907583170740254) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021037) (lf 1044959918857977888) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870067985174806694) (lf 6789194540624220913696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 14362001462) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1022435875957178438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974899) (lf 104465416306736) (lf 974899) (lf 974899))) (node (node (lf 6420178585566483398790) (lf 1117010364392734806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 16912449632) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 1153042460281896972) (lf 14430134467) (lf 14430134467)) (lf 136905775325369)) (node (node (lf 12416393367) (lf 119853210615836) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 140752723230734) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020867820175514) (lf 7674737329858134196246) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293449)) (node (node (lf 855771350710796430) (lf 1135001672419295276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216607263) (lf 1022418281623388198) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241449) (lf 7969849211738563002400) (lf 15638241449) (lf 15638241449)) (lf 3260743))) (node (node (node (lf 335889) (lf 86865042718727) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 125351037239350) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 140752723837016) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 1153024871048380472) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 1116979577059786780) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 981902372954128470) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2007261) (lf 6936723447322287325198) (lf 2007261) (lf 2007261)) (lf 1024123)) (node (node (lf 120407194820755) (lf 6420241643651337650206) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 1022407285701640218) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401323098192) (lf 7969741122048971030554) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326241)) (node (node (lf 10805772432) (lf 98967723868206) (lf 10805772432) (lf 10805772432)) (node (lf 13356277955) (lf 1022424879364341808) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 120957017227296) (lf 1958091) (lf 1958091)) (lf 3391835))) (node (node (node (lf 1812045835) (lf 442375) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350181) (lf 927843784262795322) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758518798) (lf 6936669403027247153164) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980549813) (lf 8117459208518689669180) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 102258474139676) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1022395190134030348) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 104463134605326) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153060609606975708)) (node (node (lf 51129237069837) (lf 837756398552432670) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 140754333941786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 120956614574106) (lf 128108474179749) (lf 128108474179749)) (lf 3211569)) (node (node (lf 99517145063587) (lf 8486430111093989425198) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 15235219512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735087) (lf 1153024869706203172) (lf 8523735087) (lf 8523735087)) (lf 3424615)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 139650057355316) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 15235268670) (lf 7047094345) (lf 7047094345)) (node (lf 17248690353) (lf 108862791794726) (lf 17248690353) (lf 17248690353))) (node (node (lf 94567664820362) (lf 16912449541) (lf 94567664820362) (lf 94567664820362)) (node (lf 846771849111306380) (lf 136353804124246) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448465) (lf 101164465455116) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 17181491270) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 15301640220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 1022405085873045518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 7010510428015306260502) (lf 1794139) (lf 1794139)) (lf 17249050873)) (node (node (lf 88521357582479) (lf 9371972897029367824414) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198956) (lf 1022413883442593828) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498665) (lf 8117360113933724549152) (lf 57731273498665) (lf 57731273498665)) (lf 3473723))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 15435874358) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 1044959921408114758) (lf 1663171) (lf 1663171)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842271574514024582) (lf 138547525812320) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 139653278580836) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836819) (lf 1153003977508569102) (lf 14832836819) (lf 14832836819)) (lf 136905641238745)) (node (node (lf 1777817) (lf 125351037239324) (lf 1777817) (lf 1777817)) (node (lf 11511308765289616048152) (lf 1022408384944848918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057755) (lf 114359276273686) (lf 68725987057755) (lf 68725987057755)) (lf 3162383)) (node (node (lf 53328528793629) (lf 117659287601196) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911243935) (lf 1022425978204897318) (lf 105015911243935) (lf 105015911243935)) (node (lf 9150634525732254580904) (lf 8117450185926272122912) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369))) (node (node (node (lf 1253511) (lf 11543085061) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 1135033558256894006) (lf 3959808043) (lf 3959808043)) (node (lf 14832771213) (lf 140752723869788) (lf 14832771213) (lf 14832771213)) (node (lf 9224480056518695862450) (lf 118759604551736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 11543085084) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 1135026961187078234) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106488855) (lf 1153012773601722382) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 120409073868947) (lf 783713203023888414) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559987) (lf 1022420479841370138) (lf 105016045559987) (lf 105016045559987)) (node (lf 827491) (lf 101165404979226) (lf 827491) (lf 827491)) (lf 3227941)) (node (node (lf 11208532131) (lf 102266258800686) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 15235153968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056395) (lf 1153049058693939232) (lf 2056395) (lf 2056395)) (lf 3539291))) (node (node (node (lf 11476770955) (lf 12482723847) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 1026922976333529146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 1153006176397639692) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 120958896275516) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 119852807667740) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1022407284762116108) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 114358739402766) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2089087)) (node (node (lf 51131384602653) (lf 10603986974) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 1022418281220735008) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 6789140497428692369440) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 99517413531813) (lf 1035923578652721198) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 140752723574840) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958095) (lf 108862657576996) (lf 1958095) (lf 1958095)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1035923583082487942) (lf 9371972909123995729972) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 140754334236734) (lf 14564270279) (lf 14564270279)) (node (lf 140753461969072) (lf 120957419880486) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 81605370651179753903570950) (lf 17046683655) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 125358956118106) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712273) (lf 8117414146134136815628) (lf 1712273) (lf 1712273)) (node (lf 13872496543863466164312) (lf 1153042464845299792) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797335) (lf 17046683676) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 1022420479036063758) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374874) (lf 7969822184643240591382) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3416479)) (node (node (lf 105014032031895) (lf 95669054717996) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 1022425978070679588) (lf 34638576148511) (lf 34638576148511)) (node (lf 13282196222757233557544) (lf 7969822190140798730272) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3309887))) (node (node (node (lf 1237127) (lf 229383) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 981897974504865846) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 15235416144) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 8117540266714912718896) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 1144040758250029158) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 138555109113976) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728709) (lf 6125039686479826386958) (lf 1728709) (lf 1728709)) (lf 141303956054201)) (node (node (lf 1269787) (lf 139646433230876) (lf 1269787) (lf 1269787)) (node (lf 136351858458792) (lf 1022431474689376278) (lf 136351858458792) (lf 136351858458792)) (node (lf 1810651) (lf 127553416003606) (lf 1810651) (lf 1810651)) (lf 3227927)) (node (node (lf 87046200935750735069642768) (lf 126455380754476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015844126878) (lf 11140882470) (lf 105015844126878) (lf 105015844126878)) (node (lf 909387) (lf 7969930276531855818784) (lf 909387) (lf 909387)) (lf 3424599))) (node (node (node (lf 1384593) (lf 11677319175) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 119859250413626) (lf 11611234443) (lf 11611234443)) (node (lf 120960239353996) (lf 2097379) (lf 120960239353996) (lf 120960239353996)) (node (lf 8389566565) (lf 7305766440476973973564) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 1035922479140667420) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 9298276025712291807322) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419007622332438) (lf 1153018271159943182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072701)) (node (node (lf 981886983952621714) (lf 98966650126366) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399648923) (lf 1022431474957811738) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 103364428267546) (lf 1859779) (lf 1859779)) (lf 3260711)) (node (node (lf 12013854883) (lf 117659421818926) (lf 12013854883) (lf 12013854883)) (node (lf 1459221259681832964) (lf 1022420481854636088) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8389501029) (lf 8117360116132747804708) (lf 8389501029) (lf 8389501029)) (lf 3490145))) (node (node (node (lf 13624270987) (lf 13825531982) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511147) (lf 117661569302606) (lf 103915728511147) (lf 103915728511147)) (node (lf 936862535504150670) (lf 7969714092754625363980) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 17181409340) (lf 8121147447) (lf 8121147447))) (node (node (lf 1482905) (lf 138546787041308) (lf 1482905) (lf 1482905)) (node (lf 93091568025198314593337380) (lf 1022420478901846028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 127552879132686) (lf 66526963769417) (lf 66526963769417)) (lf 1720444884832075838)) (node (node (lf 18144022454287) (lf 138549069316126) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 1022424878290599968) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563297027211302) (lf 90170691190816) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473717)) (node (node (lf 1026915284316102818) (lf 98962489393204) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 1022435875286089788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 6936768496512700645414) (lf 16040911023) (lf 16040911023)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p29869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac406877105a1405e0df90170e7d409602980892047404c39450218e96070a80fc04117853bfe36c8efe8e6704c4089452d8a5a1cca3c0c8150f0140763318809902a202431b477b85fe20843bd47c7901a1f1a80dc7470e6f206439b50198f8e405e406874aa01b403453450158fe21e5a3e0c68709b61f042bd47b58f6a404e40d8732a023034c034500f81ba01a2806c3a11475402e28986c6a0131d5439450078272401606f81cea007141c396c0530e5a1f227fecffd0e55400620a81270a9a141c2498fff8f8e3ff640687b69ff70b840344ff9807a0b223abc80d0ead3fde06a80689feb04f403447d58a1613ca0b0c6830946147c3ea87e10f3220d41a885c10e01057e0b0801f02bd3fce16c8ff18bf20b127f7c3511fc614927f6c4ad07a60ff27f5c22d03d53fa61e983cf09a53f9e17b82f51ebd3f9636982ed028e3b3c28f8fe38f361e8c3eb4fe18db21a4c2fd87089dcb1b541d08f948f9b3b943e64f3b8db6150479d47bf902a1efa755c4a71d553f7e3f087b29fbb04f41238fdb81c201a27a1c7a30f351e0e3c187f190061fc22e4c5c91e861e5a79fc6d507423cfa7ecc6d505da0e7c1a64fd787f6162a7eac2e50cad20ae41587910df71b4437d862f06993f4e774881c9fa3128c28e4fcf8daa051c2904fcd9ea617723eec8210fb93d162ac8f449f971a042f386f89f93034c0584fc787da15ea7aac7df1ea93f162698fc387c200aa7e0c247068d3efe24a84809f7b109c0344fbb8912164430c4fb98872129c29f85309f6f1d347dac72d00a51e2e406878a9f6710b4034478f8fb21e3a26ec4a309b93ec636e83b90e193ebe39286f88fff1ffc2e44fad8bea1c1a7d5c43f1f053ea634a87069ec31b7432a82f505ee3d842994f41896600aa38fc71f103d1c9629d86d3105620bc392871f103a1f3c7a085bb0dcd3e9e392881d0dc53e9613185dc9f4710d405684829f4312942794f9f8dba098c1dc860306d619243874f9d905a1f327aac6d30a42147c2df8f549f371bb46ea46ff8da21bfa7ccc5ed0dfd3e5e2fa870c9f2b1a1437e47df8d9e20ac41787250e3e20743e78f948e431c843ef4f2f80a63cbc19b4f958a42147c2dd86270dc13e4e077815c9f2303bc08d4f8f82da32927c6cdcf0a9a3a727bac5e31eea1be27c5c4a9095600aa7c4c6dd07761c3a7c3c24905c5345e08383a90416345a27bc6dd02aa3ae2278c4f70c8e13c27c2c5ef0da21a141d586fa9f0717dc2ee4f81888210f40154f7f8da21b847bec76b1ef71b4434085e70df515fe2ac857e9ef315742fe83fb0d2e163a7bbc435001d3dd63b586e69ee71c4c3844f71847e08e42b94f6f8aba158410d47fd8ffa1be23fdc5c9103a20b43fd4f6d8e421f527b5c6d11ed21b84769c81d0e4a1f344158ed29ed310cc2f686d10c46189c37c8ee30a393d9e41087ce9ecb11147b04f638106055c7b0c44300553d7e21d843700553b8e77187ce9ebb009c0ae4f5b8cae3d6604183d501ee00aa7abc7ef10613d5631686f89ea7157c2b0802a9ea31a0c37c4f4f8da21bea7a6c55b0cd615ca7a5c0ad04c60edc1624f498ab6003a3b5cf3710551c8e391876a8fdf20543f74f4784ae0a921a0c3410b913d161f6857e8f831fc440187c09e87200c3ff4f418da614ec28e86270dc93cfe176834c9e7b095c17683548df31b4437c4f3b8cda1bba79cc7cd1e6f20b440e476990061da279ac0b7016a007c02e81149e6708642ff821c9e6300140804335866a014c797c78d0e5b20043964f2d879e0ffa795c23903ae0802794c0dd039d3c9e020823b055a08626e5c28d012d14b640d874881db12b4296400581da03ac32b4003800600140a54dc585de0daa6dfcdc51b96105c6df4dc5883210546e24f25826a01a2791c58508423c12790c55d0b0e177278fc1d703fd3c7611d823905213c6e20d841d08b5003e36e825d0bb90006007800107b53c160208f049e330034000826f03d53c5e020823d00d13c5607481009e270efc30183c29e2308cc1994f0f81d23c3609a81009e170964784c4390bb93bee77d82cc9e0f018402f80551e0b087401484009e07010c21080689e0303dc253815c9dff1b741e14efd8aba1b6434986569df71dbc3aac81b0ea93be611c8ef8839b04e40e64ef98082075c10e4ef7855a3bd6020823b043d1eae40c87aa9de71b3c3c887990e4a1c8440e87d50a3e148431385bb0dd13bc63688685075a1c02777c42b00d13bb630284869dd7053c0a9802a9dd320b43c84ee78da20bb434283551d861bea772c82d0fb53b8e38f882e8397072c2994ee187ea00aa3c9c6d10f261e6438f8721105e1f5437c85bf0a413b7e0fd82929dbb1b441d285ef04ae1bfc76183509db706a415881a69db3156c2b84ed7859609e276ac6db087214c2769c6d10bda10cc37c862d0a393b4621286c29d9f051c1aa4ecd9d661f6a765c1fb1d93156c1f485749d8f19842f183850dc53b1636886fd0dfe188c2dc86e29d8720bc760c8210f253afe174834c9d7b1b443e687cf0e4a1c7c40e882f0dc216e437c4ebb828e095c28f863506a93ae625685329d6f1b442f782510df61ff62e4882f068320843fe433f8682018c19f4eb585da0d4a759c82d10553ac633686f49d5f1c8441a41cb896612d401541c9839201740e54ead87a21012755c5410a55) (ReplayFast.packedGroup 6 0x3ce4374509f87d2134a3e6c1b702861f327e4c07b1f91427603d80b0a13710d423e50998c06425e3468706a12b14fc849c4a70a551f3628f87cd0aa14246338908f87d23b62846cf390dc9422e7e98350a113035405a50878c023ea2842c5450ddd071e06f81c6a0fb1c842a7505d999a061465b504188661472807c0ef0225402e394876105a5400627884ef0962044a7f7c4ad0a553fae27e869e9fcb095c1aa4fd18f7e136a7e3c0d301693e5612887d888ff173c23f4f75879e10027b9c5930d3d0cd60928334811f00b40474f3d8daa3fba79bc6cf1ee93aee1d18eba9e6b00f483e4f198ab6402a3e0c5590f813c061cf8fe482c31b540b04ee782663cc20e5c6db039515c62ad85709d9f032c8004ebf8d0e3f1a75ac6d51d9d20b61d08ee690431b6c82e481b8dba410240ac6d51d7d204e123900e901b1b4479b480b8da63f42402c02f1fd5200e01f8f3490031b647b947ff873a3cf23fcc6d11f291fde1168f188feb01d478043518daa0d422b3c5570acd15ee2ac857a83db00bc0f641eb805e07aa1edc03107b50f7601883dc811b00b40464089805a0222045c02d0115042e01b810a821b00dc0864109806e042204ec0350139028601a80a0813f00d404f420f8072083a106c03904190f7e01883de8fd71b5475a43ef80760fba37ec6d10df915f62ac857c8fcb20843f2472f905a1cba3f0c82d0fd51ef641687bc802b200400a475f90021d7a3acc8010eb11dce40087728f5f20043d747a7901a1fd23d1c80d0f4d1d76406875c8e7f203439f41d58f4607523c2c7a30f091f0e3f087c28fb3200c3ff47a9902a204a3bec8150ef91e863d087a88f971e843fc47bb8f421f2a3d2c7a10f751e7e3ec87f68eeb1f643cf47618fb21dd23a8c7d90ec11c6e40d871a8e8b206c3d2473190361d1231bc80b0c6d1cbe402863683ab1d440ea40538e62014a394c72f00a51c9e39480528e3b1c9c02940158e3a005238dc71b00291e6e3cd87a3106e3d3a841c3a7028e0d3c31a86d106a2171c31785c11e9e20bc3e7c8210f9e14927ccc6d11f310d3636a834c86ab1b541aa434f8daa0d3a1a9c6d506a51b8636786e08dd31b3c37446e78d9e1b9a290c6d30a41149636985248a3b1b4c28e451f8da6147a291c6d30a4515a62ab85688ad7155c2b55075808641d283bc04320ed41c601e90708e6700fc399503d8db240f27e4c03d1f9140ee2ae903aa10312548304fed80863fb27f9c2591fe53e5e36c8f969f5b1b647d64fb18c063ec27d4c6d91f513cce0208f329b9703646e54eb18dae3ac27b8c55b1ee13cb60218f2c9e9718147a54f91807e3e4283fc5ed1ea13ae636d8eb881db1b6c0764dc58dba371278fc2391e3d3c8e11f8f228433010410c421b8082086a10ec0410439088602082208803010c2004405808610121ffc04307fd0ff602183fc8807010c2014ead80863ab2385c6d90e151c2636c87088e1b1b6438647078db21c1a387c6d90e1d087e020821e8a5f1b6c29743738dba0dca299c6db0a6514ae36d852a8a631b6c2984eab8db63aaa379c6d70de5078e2b081e287af157c1eb40b3807a02ca05bc03d016d163e2ae858e822b00fc08a4117807e045a08dc03f0235046601f8118816b00f405a40af807a02ba058c03d0161044e01f81128ae7156c2b9458d8aba16322c5c55d0b150dae36e836a86db1b741b6436f8dba0dba1b8c6dd06e13b1e3678ec68aeb156c2ba46f58dae1bd2378c6d70de11bbe36b86eea0f300f483c4fb98db63ee27b7c0411edd3226139826f191141f6057807d20f701fc2ee4eaf8802157c1e986569cdf175413482670cae382e25784b100551ece2ea85d3010a3d4a380ce6f0af2382a236c6d10bda11b43808eaf0f6541e606a847320e141de238907587a20ffa839c63d0c8a1b0a838c07f016141be01e8041058541b633385ab0d853f5e34885f70aba16947eb46cd8d9a41ae02184f0a01715842ea820105253b46334900a9c2733c414f8e128ae3199c7688570a0d31a4433490678a161b1a366c69109e213cc1e983fe8d971b2c31c86cca0cb04ec0e75063826204bc36344bb8cd212ec32b50618bee417e21a8482a0bb19a42538656a0b725fc55781b7123941662fb84950c3d415e2fb849b0c3d1e463678790903f15642f5868920ad1f763ee881ea0af082c2be482b8d9e20aa82ac65f0bbe1b8e36786e2a0a31574828503d8d1a40f23b2c8030ec9414e1f68c328dcb1b3c3724ebf84ae3afa828c5a50d1e40ea827c27f0bb94136824904b840a0b2c15250498b4a3e9e2f9861a9e6f128c28f482b8dc63cdc41547b190061ec23c8cfa70f213df63678f7d0dc5138627086568fd30be432b47e78daa095c1ce834c8eff0bfc3b1c7e910061dfa13bc2770fce20543b150478ba2187a822c1e91735410e1128bc4a047408c029504185560ac41b9408f80a6408c047503f85b20e6281ec5f50e1140ee2f9858ca073156c33385ab0ae140de28584eea06b200c3f450338db21b7415883c4a06325b4817c3ad14411ee636c86dd05620f02248c49103821ee4400874c8e57203439580529ffb12447fe8052a013014c80481eaa05b1f9c40a8822903304bc03447c58f8a1cee40c873aa01f04e480748079042201c31b502b8a6e3daa814d02913620dec4d1502986fe0e14500502780a6)) (q (ReplayFast.packedGroup 6 0x3ea62fa8fa8a33b46747a7472f85ce1cba906cf0d0d8d11ae41987b108d5482e29b90411eda209c373520987d240e2903c24b0689437e32a8fb321be0dc2902c3e107ad480e3248316a4030fa418a8574a3ff07ec14847e58fca20428fec13b038d47ee14c829503e2097c01551f98c8e1b228fbc38111c947d6330837b0dc53b3676686f8a3e705547dc51f1887e424a8f7c5b500d11ade35b86ab0cad47b608b91eb81e603c432b51e980e6033c04b8633015e479e21a8605229547962e7845ca3c711442ee4fb385ea099c1b8401b8496006a699c579041d0d0e097823d068521962ed845e8037006c09e8fb2890b18242ee447f88fe121242ec03b006e34ca3b0c5fb0e1d0b3e3948761059d216e432885d0742216a8f0c54d1d4d477e0318514a3bb017428a40118212004410651db8272073a8ecc4210805425621c9094a3a304ec8e891d780c2073a8eac603077a1c328e9c5cf08bd474609d8514a39f01940e751cd81de1cca8e5c0d720c919be33786f4a393112c2ee51c788ea02ca8e2c0f500ea0d7c0b151c381ea195a8e0c1db040146fe1868100a37b15b410051bb847208628dcc4e7022d46de34b84f28df702040ae463380e6033c058462b8daa18ac3ec879710661bea315c62b0c6646d67a791b39d860d328d8c43f0a653b8670591a509de044477051a9848208028cdcf8122f9448629b9120a3230f0405683c2860b17dc24a83050c3a1af48d44f278cfa13f426d462f8c5e0d323dcc2ed149d0c162fb8495086a120c23e83050c26091c069919323621ee42ee825b23363c9c381858d23211ee62fb84950f7146c62fb8495086a120c18282472326003c1588715078146be05f80bd1b2544f609a8311068d3306038809e87e7032c0608cc0860b10d424a85f70aba156c18286bd049616dc210847c860b1914325855d0ac218f424a84350bee18741f99081007a034c15880ab034611f48d283052279426e2fb848287e710d484d83f3090546b620a8c4287e719142ae843501a60ac41f980af1eea01cc22e505f985e2eec2bc8c4ca067034c15890331e691ee63dc905ea343019403383449d5f017c8d04305892a17dc38a8703067e0c148c8861c860b3dd4021824b084216dc3398eaf060a15d28d5c57b0bd627aa8d4c24b2345469e6cb8e3f0a9a38ea8d2ce0b09e5468e09a8344a34301741a25191848e10d436c870309060ac48c983f31eea117414080730bba02bc8c8919f80ca0d127bac41b1ee90fce123804307e601a40978fa0a33b1ea4418519b8bba0aa41e0800f05c546660e981eaa32f0a2c0ff5195a32a0ddc1bc88d6a32b26c41c18902a3270ac406982e29eff197c7bf518f870e235a89ec043086a0f041e386dd231e46442ee836306b20d9c89e8eaea323157c32884010906068c279518f848e010c030806508360b8c19e845d001e09741c582ef01263d4c0748370a31b0bbc876c37121da0db226fc3eb09bd462e1c491898bc61b9a8c3c76b2239461612e836ea30719041b85181825a04628bfc0d1016945f62fe85dca2f701d40ae51798bde3d3a8bbc66f071a1bc28bac2311f6945ce32c86e4a2e3098c1b9516d9f6a45b28b7c6790df945b63e48502a2d70e3c37851698d061bf23dac7b50119459e31685bf0a39459641a882722c71bfc37e85b922c3188c370515f8cf244fa8aec6750cad456e2fe869707f6162a8acc1e90cc615a28abc3ad0ff145562e38354a2a30ebc8a8515386f620528a8c5ef0dfd453e33786f0a29b096414a514b84b217728a4c14706a5451e0f482fea28b180c1dc870ea2873b8c29051419f0217723c5c7710f160cda89fc6e10ed61bf2888c381028a444289ece6f06e144ee3398ed8a273170c28e51278cc2178c893513780e600aa89ac5e30dc105860a28160a177198485d51338cc244c675e8f54a25f04ac089512d83f615ca895cf57103d44a634b858c8f071a24105881f0f060c82893c3850dd144962ac86891011448e177836ca2431f7c37e4f958be23e5288fc26906dd3b2e3388ecaa23b0e1c33086e4a2371ea4351511982363e44078836ca22f032c7dbcfb703794456083868b09b9444e176834ea2233bcc1a7510f82620462886c0d708b9442e11e821e9f9b05640ab83671f993d6e38287031eb6003a884c1b71b91441e1f084d2a20b05041a751039b5636cc6a4910186b6057a87fc6950e1d43f669c818319f143ee0968112a1f307ec2ba50f78c0a177287acecd0aa143ce1c48f36a1e309741b550ef85de195a876c263078d43ae7b688350df943a633c865921b1439e2ef865f0dc1439603e80b6a1c709746e250e184ce437e1348f8aa1bb01dc04b508f83e20a422d1c5a3211d436e34985fb0e0d436675e851d0b7616fc370876b0df1435e27e8550a1ab20444078f6721a73acc28e85bf0df1434627d869ea19f1dac37150cd83b607f2865c3cf07f941f683e8826a1931b8c7e9834e8c6f1f0c31b50c78bf61a4c20f842d0b15431625284d2a18708fc10c50c1904e1b8285fc005060e040285ecf670a3942ee1c386e8a17306dc6ea50b787b61e8402950b58cd61bba2d8c7e1101d15c62d88570a167098c16450b180f602ba857c71f102142b632d85930d4142ae123833c858f0b141638261043942a626d90a78f7e1f42852c26306d5428e03d80b6a143) (ReplayFast.packedGroup 6 0x4bf615582b50bb94bee26b810a811b09c404652f980520fdc10d52f78842161483a5019837e4064280456d8ada3caa8bac02f024600dc20c9174a5eb100c202806125e7008c05952f1804202ba0f6c22503a607b2932c0c924c94bbe03e82ab01653bbe0708eeea5db0abc10d802101654bae01884111f694ba6038809ca5b74b6c0b9816915e54b9e26b8b48a5cb04dc3645031a06229ac51e839f130140c681883a1074e2592971ca61074228ca958c3a712bd30a605e8b229847308c614840f1885410e958904317514b8606792df80e602ba96dcb5702ce2bfa581c173161e2c0c5838aef083208dc96d52dd97be05cc57e52db80621a7401a80bd1e5d4b667da869d0f1a0cda96bc0c300de02228d4c55b0ac246a28ebc06523ad4b562a286f48413082490e52d381ba49e2968c3bd0e1d4b3e09980d7039d467e2ae855b0496467c2db52b1846208ac5ca4c23882e104c611500983a6402249dd2b112754b361899282a59704d4964c24706894b1e621854d18994b1601c803516354b0e03980b2a5833c7410e52bfa57e2f6c1138bc4a57f08d41158baca57b2e2c61f854d18912226061806f11114aee14f8b2ca57331440b58b668f8b042c3e28500a5671f24283528f9e2a015c93e5277825649a255cc73701392226044852d037d1e863a3873b02110d1e19688f084130e44328855b0aba18f455c869b11120d1c93b8b8f041216dc216842717221bb4269420991120d1c1c887a1041249dc5c78b77071e0164031823f04922dcc947927d02022d2c0738b331f720c745248a27028a23e21a3c7a11572156c2ae92b3155508263d0855d155622241c8820915721a6c1a38b8f0f42156c959c59315510d1e2ad855d049616dc0328346a507156c2b09282a563156c2ae89390b2624da957cbeb0d3a311a444c8890f422ae42ad855d122a222c5548aab0b264ac493f488995721a6c2e585d30ab6157495788890b6e10ac2138be70dda187c146845c97cf194431e84d29113222412485cb0dda4acc30f48898492092c11192af15721e841c8863d04da1bbc3088887111228345f392b7865a28ca5f3cbe917ce2f24093841525114abe2e9863d098a1bbc3088f198992116a5bfc56516fd1e863d08f1908520e4455c869b026e040428a80e7255d4ad608f810aa55f1914328855d0abe13e424a83fea55b00ec01b8b3ca51303248054f199e321e8455c85cb0ca218f49598c49255e1a7495a928909a61bb494a92a4a51317542a2845525124ab295ad2af0d3a1a6c2a2913d25594ace3089084a55f4abc958c6ed18c54abe62a8549171d4ab65bb854917d53c661c887a11e3249e2955c6450ca213ca3d0c39124ee1e82952cc63189e1a745fb47a195721a6c3d092a50b96156c2ae86190c3e0b7c21685b6a54b1bb49528b8aa553029424152a78aba158410e52a5987e152c62847a1988a1bb49518b870f422e12951d2a30a9a152c62352a3987a152461d52a1898a1b1a94fc55b0ac20914100529d8032015c080529b84963c9294cc145252f128c28f4f1980be036c0708f188f3f1e7c3944c45989e31142a68b9095732ae43768c5ea52b0b7c125861aa4ef49dc93c4ab9871e18f437787170e26246c1ba8a390ba619442ae8ab91582299c1d08f7b105e3b04889813f028a14c455147a18a8e2e0a1efc0530f420f7a949cec1069d4a4662a8b8f02d649fc5b580571e294a3e2ea82931e32017c0318245039e2e3a5f1cb990aca2f8a946d28d170e2c240b3925516c54a369468af502d64954579528d82ea05bc92a8b4aa4ff31540b5927ea4cb1cac9325289848e4a22945c38f07854a261218292a50f054c0a78f52a50b19142e585d30ca2157401f803d008622d427c84871152414c452528384860802175c2d9078109566198c4909ae2d12104d27723b5079e16c861a83ab095410481e705d60752940c24b067949fe5b58c5502ea2c3c93ec0e924f701d47a952798266073a93bc05f01ba035c78c527580be073a939c4330a4149c63898faca25b19cc896526f8e5a1402936c7290f1e3c420efc1df05f149ae76c8f2aa37304c48dc526981ce0402933c4eb09da195a932c74b0381498e11e821ca4c3039c0958116a4bf075c0fe50858cda421292ec0d9012d37fe1518dfe9e4f128c793525b85ea099c1b552598b1e430c2c552578aea091476c5255826e3c52715cca11bda09c4715525381b2038422e52518d521ad432b510d81be4432927c49f01ae117a766cecd0aa1493630785dca49700fc01e81aea48f05547b092469e83176c1338f410a5549269228370a48f055492283729ec319547b052458bb6099c13481caa4870374832511ba23620c2920c1071a7548fe3898fa8a2d719948b5523d8be6169430c523b8aba1a5c8aec4a522b948d634184a3246948e67b6883520fd48de86786f8a467128c91952358a6e436275fc5591d7d48ce29b8f398dc23ce482052318c023e22917c67d0a6e13f4916c6e1245742bc34f522987f6456c90f84f90b1e1ccc11f9227804a0862912c1071a21488e3f0881ca44301740894f618a6611147b0521f87f61a5c27750218e56408290ec5451d61486e2a08eb0a4330f642b352179d663f2a764c6711d9148560aa91b0a4271c4c378521184820b8a3b7d0130edd16c634f85b10af5483e7a785c10699))) (q (q (ReplayFast.packedGroup 6 0x8ec171543da6be4162a1dc2e913fd3cf60a28f3ca82b50541b953e1877605549f0543986c21772a1bd1c905294f2624a93c8a86b1a547c45433892a4fca7d1c5f5092a3e8a1e9c3d307f950c624a942f886a117271cc54b1c7150b61de9302a7fb4dac9fe542b871e43c2a14c3b921491cbe33f872ea84f17ec2c54015802a042aa12c69525a3180c968542383ae0a4aa10c5f9078d507e326865126c950769848480a837156c9b24f659eca50662e98656a82f1064282541584ba0e627b2c2f11ec9504e9b38656a8230dcc1b782ef073147e631f91f8a81f0bbc9e5540d8d1e162aa05c6410c921b22a04c5f10fb1501e02080430b1d1d7e2ed8292841b08343af8740a80b019c10d501ba03606fa9fdc55927f51fa601380290fd1005600a8740a80717cc30e5401895a195a1a8c5230b8e0d429ffc605087e17729fec0f702c5170e29185c310114fee3438808a7f3164489653b785e24eda9fbc5fb0d2616329dbc25b276d4fd6102858ca7e710d422f53f18d2e40ea9f7c06300ba0b8a9f6c24705c533ae692818319d54e866d193a11a414fae1738300a7d30974177838b06e1438e1c590e2a7cf10cc29253e584c60dba922d2451ec20dc29f1c5db06e14f861b985d10bb61c3c3238532889f113c2ee5171877245c29efc5cf08b54f76347858c9ebb008c7ae53db876e4f129ecc59103ca15ca1fcc04307f200aa9ebc5cf0a654f5606d9350a7a700fc01e81aca7a30bd49d583729ee33dc410d53cfa48a3d841b953cd8aea495c0fe53cb84c60edc1b953c9886a4204984845ea17b3d4425190bd105d4f1e7b68520a09717cc30e904b2075480e31c9202a11f096c84753c584c63712052c0a508fd49260aa9248a78704ac08c4fcd88723f322b4c5df0cbe15a27b2c65505e63d94299452f9daa14bc25a93c1888a00aa9dfc4b3088614aa9dec439001d4eee8d18316a4b300ac0219258a77300a41e99258a76f07c40f14fd98dc63f4c7ec53b584ba0a429d9d3ab1f654ec62c9881ea73720742e0939aa09b413482853af828e1bfc37e85c10b7e18b479e53ad88420ff29d5c021004a0572867d0cf1e9d4ea68fa8fd322a54e96196867f0d4147be2d991eea33715748cd4fcd8dba3f3285bc409216d3d061348f408f9b14e43e64e6f8dba39ba75dc6d51d754e7e34293a48ce719cc9cf537f88324dfa80bc0e5202d22260b38888a25f039c89752018ce64802888c53b22214e8e17693a2a4b317ec92c533d82624cf29a0c0c126810236062808ca61f0304987530d88264c322c0c23f0b014bee09192fa83ab155c0ea52ed81a64bb20e3c133038d34ce1158d32a31f0e148c750ad8cf642b29c7c131271d134612284d0a70b10849c253a7871a19ba8dec24523794d3e09d9320a67710ec9a75327819e4c9a96bc23f267546661129198a35f059c96b4ebf8bd23afa8cbc241232d2ae606091ae87e703341f945a38cce168a400c5f510011ffe36a87fe8edb02fc1688ab90ed94e36067938ca61301cc98452ef81a64bba961c0cf25851d863498760a1f319cc87c50cb8836432a83bc41d20ed3cb620d8f2ca74b0e843cd8f3ea747094c1d0834ca4b31a4c92c53a1830633929b3c2f326cd4e7e0fd90f908b20a5a8a6c2d922994e767a188290dc94d863469360a7373ba41a65399828a14828a7c391229d4e5e29093959dc63d3a9c9c5b90b7a46d29c8c4570c3d3fbe21c8fee9feb091c7fa538f89d2045a99ec4e3022d1346213933c897f12fc2688656a71b01cc3198605015d44ee0fe913b03fd4e2e03380610bf20b8a9c4c6670ae541ee06980b325de41ea9c3c265057a41ea9c2c58507fd4e0e11f85830d4a16da9c0c5f70c394dfe11b81290e554df601887a30e5600241ed537b81b24d429bcc0d3216114b629681c2a6ef1d240de52e982fe4ba29bac5d105214dce3b9874ca6e31a4427c536f81be41929b6c0d501653bbe1248eeea6d7020c04085dca6d319c42b94091812200aa9b3c2f1005546ee0eb91baa6cb17dc21a85dca6c7072c0ab802aa6c31c547d650ef8dba43ba384c603077a1c229afc43521024d7697e80d31e694d6e2af855d0ca219142779359883a0ffa9abc1330389477603091dca6ab3d4c33483cf0cae4d4e17a802a8ad7209481a856a81af035c9a8c075012d4d3e049825f010920b612b882ca69b17cc2c551c39d6641fa3e4d23b020114167da87c90a0903de07b91c2a69701b49a5527580c649d29a5c0bb01154d2614285dca68f074c1065345803204dc2148068a687107c034534180e24c3a99fc167005a032c98dc11f263516062c085f904354cf62b785b6a677161410e5339827a0d1299bc42108014cd62168514a6673b6410047a18f4206f22b6c6750ad94cc606b8096a65f01bc045532d8d2a4c0a80bc11f02fa405c085409f8176027a995c5ab0c3540f638a903ca65303bc08b53278c660edc9615325894e3b52991c6010e194c862148514a63f0064034531d802e01a298dc03702fa3eda98cc1010cd2001285bc03b079642da98bc24b0b6d4c561888f0ca6270c44787531180ee01e42ee525f8472497a987c467013d4c361e5857907dd4c2e0d090b0a613033c04b5307894a13e23dac0d700d1123e20780c100da1ed4247530588e611dc2ee53038c021c3a980c3910cdd4bfe23c847b0bb9) (ReplayFast.packedGroup 6 0x17e413c90350fd60d3c2e0825307360c644e28ff305b202b430d8a8d0b2253842be8aa708b22af281ac13f028a3ee45534ed784b20b6414a8315052509e6228891f0f2e2b0c1c086590a7a1b9440e8ee90fce27b42fc88230f5220943b2869b0e320d2433f86a10b22186430d82cb05b203844e283970bc6094c72787eb04f2476c0b38dac8f2f151422894dd29be1e5c3cc90350eca3db41a4866d0dea0e4c4e28253123e0df45589201156e196c76b8a8d29c2425455354e1828a486629c92729daf178421a8495286617dc90c80871dad537e22894dd138a094c48f837d0fd604fc0a294b9154d53762a294dd0f2a1df4a6d845105da4c04a678a170cba0c02a6ec54508a2536c3f389ed123e0824558869b26020cfca6785f91e162a9c29c8e58a9b70dd490e5201a4024872a50cf4d24be1632761c3a71d85511636e9444a8cb0eec9234f0b8db63c2a9e8c26727a13c2636d8f08a67b1a0ca5046818d0251928acc5e122b103ce079933c9eb71b747ad4b03824a2c0a9aac04326a91dfe2f0915903d21dfaa6cc5a121211dee3bd8810a15b17842c991590fca42b2a6bd44701a606b2a6ac13f069d51e617694790fcd172612b85c90fcd534e1ce8954a9a318e493854cf865a285aa13c693284d1d9e3b382a690134c247ba94308b8b1f443eb88091e8617141a954cd892a11f2a65c1dd044153261bd88ec855b0ab4a1f480b9ece202aa5fc1b701363322776c0ad1dd9529e7e987e6a20b0bb41cf9104a447439c91193b0a7ff0cb44e747e785da1f9a841c697294d1e4e3c0944888a31144772452b85b2187228dc59109121872228d083243a1e4c9ff94bf0702235c3c993ff06f60e0432c88310f52420c33f82ed0daa23b476589170aae177c40484a10a56244c28d84508a574ffc1c086d505da19fc41890830f520dec4768ecb122e20cc417871f21ce14d432c8557101212842ef852b08a3239416c8450a98f096c10c4793923a425455282ed0cfe0e843c98aaea2ab3b047b39154a98b192427954c3865a28520f3c5f903cd53062fb8480a527129c8d8476f8ede0b32228c2590bf241bc14881f7052a025422893a509f61a7c2c892930c39116636d855d0bfe3c2a228d08f0bf209648378291052a07dc04a809308b2115c228861d01fa00ac07f8f0307ad486630e845b0b224862949c49d252551fe9b981bca1a319c484883e90b22434426951418bee450289fc537227d1f1609187c4a74b19d426983e52525146e17686d528fe20b4419851b106145568aa85248fe71d543f9451b9012146c9d2452ba74a10c429554bf86fe4ffa9d2c6d50bde095c3ec53978cba4e923c9c1450a721e4c9cb54b5827e46c2a55c3c10355512ea2594a0a72f0d542e085c7272d4a4e07f8068a107420c1ba83a127fe4a4c772882f1d82444c9d7d4bf1239420e841837507420bb425391b1027e52ac1a7508386ea0e8433f90830bda52d47a7508386ea4ffc9498a8a9d87420c76193aea97f051455254bd84b217e416c82c0a9773d0c41b87991eda128c7a785bf0a4952ce27994af8d2e3cb2a54c5f905854ffe33f86591e7d4a4ea54865b0c4e0dd433f94af29664a4c1c886d70742235c4de855b27fe17042df94b71e7a26e29ffc2ed236a267c1d0939f1e9e20bc1278ec127fe444c0a289b8a96752bc1ba9293072219fc1d089b511ae17b47a7882f1d82444c09f8145297226e2949d4af2952197433f94b3252552e62a09324a96f15048f854a986ea0e84176867f28921df4a5494b1865a0c02a54c375074219fc17694af296252dc949839111ae26e40a2853929514a4e1ba83a105da282c77288ed105e051494954b786ea0e8477294b5905e3b04889813f1f7152ce1ba82ed236a273c4d18209289952c6a578a0d072226eaa57c375295b4e8ca55cf43106e3b92a54c793069d170e0a285c2a94f0fec27c54a584a617b49cf54a39daa18fc37754a18bda3d3a79fc2ed07424e4c3718f3f219d527e12c82c2a93b173c30d549b82da320a416c5ef1059526612e8294a92f026c672549584ba0b8a867d393219d3cfe40e85c11dd23cfa4c2c1451309162e2f986970b42162aa49c76b21cd52461768354a91f17dca1e548d8dba0dc43299364a9170d347e986e8a8d317cca3453f58bf61a4c9fa54898efa0bfaa43c3f90b1d52161238f24a9070fd41eb548185ee055c1b6547f875645e2a3ec37d274551ee129939ea8f3082c3ca8781064151de012815aa273017c163c0a3058d4056411881d10123e7489c47ff8ffe405440f54759df20b028ffc25923fd429e083814309ba429c28f5473847e087aa38c69527c551be4068ee31ea151b69b581628ec707a48ac8763060546d61d285ef04ae46d2a35d36b02b551a62d0861aa81310cca044fd19fa220c2a33c5d105294f069df93c10a5551962f3857ea8c7178c89f5461904e4472845d08b0dc9517e12b8352a4db08cc936539d86f64e72976c23b25d951760aa80eca8b71a5432b54598e261bbaa2bc3090cad4f8e2fa870e9ecb05549f184f69d7312b436d84f3033e3d9475c545582aa4f2aa29c20b0afd51462fb84950c39513e0569080a83b1254a0e9432a89b1b6c2fc8f0aa8973b8c82054498f2a20c49075447835a06a403d80b2a73b4e7440a54458bf23e92a21c5f92295510696181a6a87f)) (q (ReplayFast.packedGroup 6 0x8cc5cb55598c8a18f436486110d8d555e11980c905a55556558891f130214f40db8554a08b17541488a17208a27125e7cb970aca2f3a5dacb950aca2ed2aa9cbff0d3a2f7a822c38520892dfe5bf8b70aaa307a44e2554f97562f741388b10aa0f15742af9506aa9b039c3d942898ab61584144954b848207fa612cba50aca3092aa4cb9f186e159461052bba5762f12aa3c42b236555162e8861a9fef3fdc6a5816f19053fde0b5817518ed3a962148ff68d033f2c7ab86809d3f3744752854d1d3d5056a0a836c9d37152c2a48e9aaa87142c361554186220cf2874c4a321d154fe0af815b094e00849e0553d9d3a33ec2338e949d2f3a8474b84671a01455621f9154aa77015c02d93610a2a1a5425293e09f7f17dc021803d086a3efa7b9c67b1ee554e62f694dcaa6f17ec3499406aa6b107c214847caa67374c2bc8dbc8a5f4efc775852ea81b1694a0643418bc60d02a98c41f2372139c01383fca7c300fc02184f8a7af05549f086490caa4f5aa97c4d71a814d0e0219342a39b067c8e6552d90621df417483770cc654ae0f48302a8131b4c905863128114fee25193faaa530dfc12983a52a4f17bc4155183871e09748c186f4aa4b178c1c486e8a42f485c40e5523815e42c488f54bb82fe33ba8aac601090d3d3e25194bb22aa0d5441785c11e9d4f9e25193e6aa4310742004f458d0e3d12a09c6750db6174c2229412a8331b6ca0c85329fb3178c7ec54798d1251e2a8fc4410156121a3fdc5570bbe1fec82a551d903a1b9a3c8c79106a546ce2ae855b0b6d20ae415951d0c5246caa8ecf4f0c4620aaa8dc8350f320bb4907c685241d54661bf85e304a61e64413853b028a1ba43148352aa2f163c2c683d12759517e09f945eaa2b09140ff551385ea099c1b95511886e5112a87c71322ed50061f68e529e8b17a47a250d989461a0c86c50eba1d614827bfc5df1efd4e6e36d9400a19f4e4c867939b0dc554360d4807b03594aa624b92a8aa170fac79354cd886a533278ecf1d043d1d5e0db8912800f08b416687710eae1cac00381ea844b00e411253d7a7ae1c3aa84c147229218d428f54f38fb253ca2d8c67d07da17a42d84feb8cfa3faaa83c42107fd3e562ab8f94a723076413540778ba201dc6e59390aa0b0e0448f543f81a60abca1f409b813628f2a81c3eb284d435e0db90d6aa03296c2288a2c94db0e94a804a3f947e114453645b18b2616c2a80c3ab144129d60aa8ed4949b29d42288a4ca1a73e748694ee39dc653aa248c127019612427cac5e11f2953fe21d925ca9fb0fd423e49af86fa26baa7dc5ef0df153e629e81451ea924ae341892a868309441a051659eda4592317c6ff0dfa170431754f78b6e18829bad3750c3d1d663ac878ca9eb1a1451c4fd984a60dfc7ec54f3904a439a79fc6851e7d3aee7ce8ee91d7553c62fc8f08a45317f491454ef87ea13e2a76c42b0b6d53ae2f686f8a72b4e5440654e38866538a333c667265553a62d58620a65717d434685708f3f1e7c2ce5121883e1002836c07b02b53f7634886c88ae316ac995906d0ae218647ee86c48f9b128c3e650c18fbe3d5489086ff1eda188c2dc90c082cb01ec0b254e782863522a72cd0103063502a71c5ed2179538621f8eeca9bf14ec33954dd8cf21be2a67c53721cd52260f082f89d9b19e429c8ecca01304ec034841f085211fa3eac4a50fa91d76010802502c50896112900880231cfc3ae8010a7e30a349bd50f78cae03dc29381628ef71994377477982663c52350c7190c3513de21a849508b5026e27b8ac304f229ac36e88a10d361a8455385410ef20cfca678eb11f7210e41b0815502b2055c7a9944526ca026c54647798a824e9a350c4f7158609e453586a1205a285a350c779156e13dc561867f05ce0cb432e921d21223b241ba859103ca1dec350503584162af23bcc6d3123e13dc561827914d61a6c2ab85630cb640d419f94cf142e0b9c5588539239e27141c181e921ee0bfc2c885930ef22af439784a315364fc478f85451bcd473e1c7921ca20b183498850f787061dfa81ac4f7158609e4535902d871a48727ddc3c71b89338e9e586531fce511204dc98108ca27b41e380b701360ea467144f789ee247a7a4d127070a07a4a4488228fd712542fb86188f2f098c87b4673894641022b4c569205a439a27bc7970cb21b7c450827914d61a6c55887190a7a13dc4e2838b21c64fa412e8fbb0ce617dc21a87eb1e9240d2339caa7027e2a3421985211d523db43398827206b439c55b4fbb9f9a0554a1044f784f229ac3cb8ab10a7a1a6c36f87190cb219fc89a88250fe21fac27b85f90be627b455e881f276216448488ab689ef2ac429e8659226a209c390881d1f3a208c3d488250bc61a6c36f87190d9e3eec54d8a8d09ee40d27ddc4fd0a9e3eec34f44f785de1b7491d8abd0ab213dc21884391f2a2a9c4f68521027e4f2a81acab1039242e44c044f789ee2a9c21985211f2a04fc9e589ec8fd7208c3d488250fe22ac413c8a6b05de1b7433f869b20b212542fb84350c321644124869f09f613f454d923b157a207c4f6944505ba156c62291cf0b6d1e5e32c94cf142e0b9c1c38ab10a7a1b94411877d060109e62288ab108a2247c3cb8ac30702196429e86e5103a3ba43f389ed220a26047ce88250fe21a6c38c82ed0cfe) (q (ReplayFast.packedGroup 6 0xc740908bb1043a088415d8ef71df2088c11f8b1f17960c5c60580bf10d6287c45fc595204d0ca60f68bdf0aba158417d8329117e2ec410e822105763bdc0318b1f179649a459d8aed1e2a2d5a576c07103121db245fc1ed17be0bec18e927716751fee01f8041117d11a623487ed0412285c4e28383123d1fb650b8ac3070e247a234c01503da194c2ad85610c7a0c5c45089ed08d254541048ac32ade4532234c91f0c8a56140f6863d0d9213242e985d50ca611a4535837124fa15fe262846089b306dc6e7446986920df4ac89504879b2cdc5a48579167907565a88b31063a2d5200ac55d0ac20a6c11080150782560c5d940158536175432983cd06e60f1c0ea83710aba1584110855b156e2284ac2903516a2247c2348b7301ba066c58d8071002a4fbc0e74469851205ac0b38bbd15f2133406c828d176a4fbc8f78bc4879b15742b0829b0442228481a9589078e2eca0eac29b0aba560c450855d0ac20a6c1108bb3175a0f1c5fd835b06ea07b432285cb0ab6157c31e95850fda00ac0358015138a11a430d861f0d8e10b4a8a85b5172a09c457c80db026e4c7200ac55d157a1a242f5889d113e156c55b8561053608845a88bb3078e05ec57681ed175e08249f48c631586285c41288231052197c17381d506561fc43c08325224a15fc07284d9079a00523f6c55d157a1a242f595850ab62adc2b0829b04422ecc1e38bfb06b60dd457681ed0c8a18f43f6846904124fa46318ac3142e2094411865f05ce1fc43c08325224a207c2bf84d90b222a6c28586c888d3157455e86890bd656142ad8ab7053615841108aed0b9627141288717158641543fd88250ed21fc4153881f0afe1644234861d092a2a323f6d5850aba2af42ad8561053608845d681ed0c8a172c31e86c50d8e164440f87ed0e3e318c4e295150c3e16d45ca827115f2036c9a24c638ab62adc2e9865104124fa4561891f142e177c85d85350a7614c45534bfb8baa194c2b0855f06e205440a688a100552ee65bb927d25b92ea693e805526a122fe59d831d176122c61058bb48fe70194033833c83db07b484287f30e2e0cfa3f9c1ed06224872396c8bf18591a864588b8083db467c2e5872d03da186435f871883db07b439684250fe6467c2e5849f1fea186c35f86a08e5b467c39690732ada468a396c7f3233e07b42e5855d0e5a106c79684950c3a133412385d308be036479248b99172106420b8c3a917346b4626472d8e5a229a206c40d08163132453c55d15791cb638c869b0fe64b340f69571233e175482f88a708161cb445f86170846115424f82931e4a0ce48ed88b1024e22e4787839925b522e601d9043177215e45878ba917b6031445c4bb9972a2eb457c80c9117309c4047472daae2467c96690430b96122430e8bb9081600ecab8919f23ae22c4093854d0196141c45c872c9773204c76788b0917f310c2bc8bb891632dcc2bc8b8e914f4b345cf81ed233e172c2ea88a7048e18745e8845505262c1413889c4914f467c38c869b0fe6229c458849f1e4922c62e5861d185a204c7678b80914f0f940f647f3aae2467c32286510aba016401f8043117e1fcc5fd84f51f7e22c482988a68fe7565c631456b8bbe197c2b590e683db07b43f9830f25051fce2ad8ab703da1fccaa0c1352a812fee09e86bf06891fceac09571176a15745fd87f30af22af25fdc5cb233e091c30d806703da15742af8bfb08020c4493b92aaaae315742b09262984355c45584bfb8d7e563c38c47f3984215945cf41eda33e19142e5863d2b2a07b430d86c3259507b6ac085d50ca6156cac28717026a4b340f6833d048e3c3c14883712b0e2fecac58b9a83db4b34ac287170d3656048cf855d0ac20bec19c821d208655fc5fd8b9b1762104c2b281ed0fe6167aacad19f0b965654acc84290c31566609e9581233e172c2ae85610abe565430c861b048e038410e931f263a00ac9a188bf2b2f2f1c2bc8c38ab2b18f435f95950e3156068cf863d18c6560435f87192b1e565626286f4ab1f1bb4ac75581ab32565403295412b01564eac493caab035664acb919f18165664aca805b2b261754329855b0ac207fc5d489c504ea2c3c93e9580ab33467c2ea8243048e2ea45ed959918160a4413789c4ab33467c63195990ca218f426983110dda0e62accc5cb233e091c30e82430ca2175431e829308ae134aacbd593233e175432981352a820cf460583132a0a228414b927d06e15656ac9919f0ba6175432981352a82302ca82837111423c9493e849f08b9564e8cf8c630e2e468aac8c2091389563e328863d09a60c4435f833e9857318c6158565175556365bf8b8eab17159455b5589829a05447a95587a0522b0aac2c09b1581560e81a89ecab030dc4a82ca6b2a0a2b0aabfc5d5158655bc48f82970712271281ad035147955f682c9326aaf7172c2ea82dd0586035430f519fa33e1af462f557994d60e7451e55778496551aabac55b0ac2552aab9cb7504de2de2ab8c1b7130155be45085d50ca649f41b8950514d555b62e582470d4155ae2e5861d0d7a187aab4caf516ea09c45b8556783fe0c3c14a5565853e2dcaab1cb31162a060c5a5421b847e086aab0cb4f16a609c457953fba7f6208a822c6530ab618f418b8ab7208a2b0aaafc06100be46caaaecbc9173209c457e555b845e) (ReplayFast.packedGroup 6 0x4114093855f184e109c22a85610e9e1edc8d9869b179a00fc07380911f791ede111824524d22e823a7c40b00764114093855b184e109c2ae84931d9e1edc3d2869b0f8e1d3c2db84d10a0206fc11184d509ae05ec39593c3005e2cd2934c02f20412f367678b5f185a2f3459f4af1a08a049c6138615235a157481f8b050076102c81047c595de2c1c5848af1160a276c2a484d715e605f43e251ad8192030c57d51a9960e1524584440d881a30bc20c8c36a347049c08f8b40962733049568b2d164a2c9c58c8aef16262c8420c81270a9208c406184d724dd467e01d8039176d406e6318c309edf049c5f4c12517d13306017802d15ed1d1e01a9045184e15740bf901b037e0a6c3a3874d0e6e33042328f2d1ede3ed40178ba126822e7a7b7c2231ede410a80dc17f20364ba2614c0cb185145d62e585d308fa4b0a626cc4d25ce30da892cb61224a2daa89bc0d1039d449634e8b54a08b309c5c584cd208a49e23e2c0e50f894326364869d1559414e18a929ea08b174c927503f88ea3cb281ac055039d405e6218467186d40162e585d309053fe624a8f2c9efb04cc794861c9def172c30e41cd8c222c4206fc0df0399318e62384d716851ba61bf86e89843177c32f8f7c97f7015c0e74bf98a7224a25f1c65f24692b2e2f39236958f2b2c563853b15992b2e29e853915952f7e61f846718652f3e01f80ef24f52f3626b9016976b1914328803f008613d25bfc03d226d2dce149839896b745d49594b1f826e4c82568c0e71ea52b3e88681ce92532b3c494853d15a1287e099900493b700f458f48bf8aba157ca9048a7832a072244ec23b055e3dba044c06f018a02223fdc2b126151fb612586c12a8d1db601c822b0e4d165614793088aab0e844eb4329953e07a44dc42c5819251fc16641ed847e551a038cb5b02fa05fc589401583da16541958015073601c4162832913da1554453886b2b0a41141ba85cb0c3a1224322863d0d9213ec2ad8ac3156e415441387212aa9165600a839b058a0ca44f68071114e28f42e585d50ca60b044c0839f14d640fc1b54329858a01c400a839b13da0ca42aac5cb0baa157477c91a905810ca645380710fda28f400a85d50ab615742b0855506320ca45cd8bb125821fea194c0710652229c1ca4555914e01c43f6832903da0e545ef4329858a07544f642c5947a00541cd85d50ca60b12038ca3d002a0e6c2ea865300e20b161ce83a9130229ac450958906e501c64f680150736172c2ea855d00e23be416082d92ae901c603882d9147a00541cd807121c629ac1cf89811142172c2ea85610abe0b14054828981fa00aa038c1ed0ca618f418b88a7002a0e6c2e585d500e2010419582c5163e0dcc1cb407183da194c31e8317114e00541cd85cb0baa0b04164803d163e206c1cb4015947a561400a89ed00e20ca445085950aaa07542ae8abd0ab62adc195828903da191431e861305b60b74364876d026e13248979343176a2f8c18e83cc8edb07b45fa8bc5063a44bc5a445958ab62adc4538ac300e20ca41ba8a6b05da415440e8ee9069a094c16c89c48aab0cacabd86450c7a07b436286c7026e47ba195c55d0ac208ec10e41d58aaa01042e585d5076e3fe42aa407193b60cac50f8595078605ec5fc832906ea00542e585d50ab615742b08ab714d6177c32f82ed03aa0b0c10e886b04462f6c59690c900e21db20eac9db0b2a194c0f68a6b0656287c1e185d50b9641bc32286510c7a06840d181d528322a9c0a2891e8b2b0ca448f89db0baa172c837855513020cac50f835b156207240db8b7316951556329959286570cac2c88bf913b60ca41ba801503da19142e5855b0c7a2adcac290550d922ac448f882709f6187429e872109121554aaa83b7117d0cae453859103da0cac19480150c8a172c2ad863d072a0c5455b958516fe1b242ca889c96ff16440f686450ab618f455b9585179e1324364489d899218749b78b7e8b2b032411a859103da19142ad855d0c7a285c55e8ab72b0a227444f83150b2a1b2481384c9024a2f8a45fc1ed0ab615745f08bcd046e04940648abd156e227444f88be97f3229c5614bad81a24d5a5adcb3303122c5a58ac5cb0c350cae17d88a70652276c1958b5b162a2dce09f86450ca2194c31e8981123e050ca0c8aa696b70cac09f82fb114e0ca42ea865306e60e52195c2fb0baa172c4ed906f114e0ca41958b15058a2c7c5ad4b15876e0e52195c2fb0baa172c4ed906f114e0ca40f6855b0aba158493b81d505860874435805f00c6088c78a8b55162a2d4c5b5832b006a0e640e28abd156e09b45a58595113a4a220eacb1f16b60aec0ea4b1f8ac2157c03d80e900552bb61ad8394943f172c2ea82c110d6306a4f9c2532915276e00a89ec914f229c0f686450c7a1bbc9509584914f1c5cac2486b8aba1584234c23f04390ca600a88a708d20ca45fc47fb942e554455b432983da2f7c3fd85d50ca60ca41b8958910d62de4610891e90d7194c2ea837103da2f7c3fd958903910ca60f68bdf0ff619142e586510baa194c2ae863d10d62cec19483171df244bc073817b033e06640d18f5316ae50645bc8b1f143e01ac09280bd058602744ed89f30e6e05143a381bc86530ca450b4a1f8ca6156c2b0863d062e465caa6486b865207b45ef86530ab615742b0863d006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5a046c223046a08dc118808d1791024606481c280d7309c264806a811f156c2b092bf232e410a046c5d50ab615845cb95672505022e06987fa80df059c997406b984e1334822809100d601bc8d4817502ce05cc5b18c032626022c035904500de06e40dd81b7184e1574016817502ce311c62a8beb16c6106434e823713b62c9c01a806d26fe014c7da87390f761e3404f8503066e119417d8f2d24ee406a037c06b208a01bc01680c302ea059c0b98c4716c6300c09389db26262c9c5f580350116315420c869d046e400a045d04500d605d4213816716c6276c593806d02e6300c9898beb01861854435905317aa2ef4aad8ba5053e09c43b7808c80df01ac2138091208a2c240b5817715e62bfc98981cd15fa2c1c322863d21922c3a035cc27084e108c0489045189201ac435849f00de2c242a48845011646cc79295588117309c8228b090a922be401c861515f6089c8d68127048a3304578902115de102c14f808b160901be8228091084e01ac30a91ad10d63124016806e8117172c2ea855d207e0b0c473406f8b2241140938c270ab6157431e8611092a1bbc796919f00de23e449b8923127a24e434485e90bbe197c2b387e30fc215f475f857b040e102c937406f8a92315a035c427093e41146248127184e18f404886450aba15842cb91ad00de0874ab882230d921cb42cc806b25563dd420692ad0e6a276c280406ba08a02442138c271892191431e806f2ae21b24396855d1df233042b0821d0446018c1108597235a049c0738763022601ac054808b0a0e13d2037c597189218f461384270846024482286450aba01bc5878afb091a1cb420c803d013240fc36487c51e4a0ce493b406fa57e411404891ad1892049c2ad8c270aba1584016876d25563dd4206919f0e4e023c809826d01164d2c035806f0e8e3d4c07e80e9040655823a3c55b0ac2016401e81ff1625165e62480910ab61574195874f007e010c5da884b1092210c1e68c4d09ae165c3a38b048e9f0cac624863d184e109c2118091208a19143a787470e5a52143644747865641146248127184e02442ae802d01861db49558f75081a467c393808f202609b4045934b2aea01bc58989db16c62dac2a487468edb4114061802d024e039c0958763022601ac0bd808b20261d240df854918aa2ef420c876c8b332f6c2cc8bd489eb13d4811474f8ca2156c2b0822320864e941004735805a156c047872b04da09c439a8f1f265e2d3a396cb0f161216662a4893a8a0f157401d80351ff22c82280c02d0ab61cac047873504da09c49a58f1f163113d620c8c5a891b17542e582cb05862c245778af90a920a7c47344278122174c22f4091a08a309c22a80910172032c0648c2917a600f40398f53084e00f40398f5301f62c72213c24901f63ef2048c091184e115482285cb0ba6109c4ed8bcf24fa010c5da84810e5a12345968c4d202e228a246c043179e468c45c92a3091a13d43d287bb092630ec6168b3f09ae140227ac0330ab613d42c985991072014a27ac0330ab6157445e883b0b36014a246c043179e468c45c92a309ea1e943dd850718762c946178467091913d62e58041006622e4951861d179e468c2ad8561232e4fc482184f500a605dc0178b9a8e5b2ed402180410ab6157442588491086417c3968c4d0b263b3a213c74f184e02442138b428e8f15745b08b4f166200bc118803724de135426b8f7516b9109e213904506221d1c3dbcb2302d605a46014747884e4b343288c2708aa024445c90452546172c30e824701b21f1c3a391a3007e4e923a3c5cb184e115430e80d9048e4b34822874715a2410c3db803d26123c9416c841b22e91ede58c87b716352b4612392a68f8f091c2ae856116d62d845a7812704621edc10e8b508f6f00bc01c90208ec700fc5684427984e1154048904525462d4c21390451ede309c22a88b90b96194c2ad85610c7a18748cb83171b9601cc3b187b70f8d109e5a98091184e115482285cb0ca6156c2b0863d0c3a465c18b8dcb002e49fc213876302d630f47678c4696a702443a78c2716872c740804b2396c605dc5ab4b1d88aa0f9400f80190b96187492e80d905be01a23a7cc2708aa024445c9045254619442ad85610abe018c02b805d023a4e9407d92771e1a4a3c100802b00e61d3c3db8b6b0f8f1d1c59647b7917241143b1874716462c9458e869d1d9d1d8e5b08b5f224a3b3a3a7d04503624a4421384f502d62d845a78b5b166113d66238ba516b62d0a213d12502d64aba048d045184e115495186450baa194c2ad85610abe1644213809100c6015c07f80fb026a46cc93e802b1da2024c38b839906e229844dd8915141a2abc554838105d2178c33187628123309c822845525461574624812701223cb47ba846509aa30fc20a848d1ffe1402048d0451892049c613842708aa4a8c0488c2d186210543a78059044608fc122927d176e2e7c5ae8039005e05ac81040919892309c213904508aa4a8c322865101221edc3a78b5f179e49f427a8b3f09ae22a23dbc40b0076049c02c8223048a092493e8b53169e00bc932926f02f6135426b93c316610246624840b007641140938c27084e1154951809102d605a461e8c0320a62e94017874f04463ed4937874d09aa318c0e0817b27851d3e8d9869b1d9d024609f840b0076) (ReplayFast.packedGroup 6 0xbc018856a97ab1a0ca254089818a089c811808897a7087c110806700520ffa5e6c6dd0db6057a5afc5ef16bd1e2e1058ba485a704843c582d2978304845844bbb994609c46f74bb58bea5082397c72f101d2ece36c945a8c9f193c17b82f504ba45025d2cf451eae4cf25cec10f0359201e846851e8cc7155c33182e7100d2dfe25984ad08092d8e2148fda913b41740c781871a25124620a84908ae315c48dd452d818614b218fc89d063d0b3605f82cc841b039410643418d9e0d02112c02f044916c632d85b096bf1a0c9ca4b5b8cc23d22592c68b16492c762fb8b1c8f2f1b743cb420f875e083a374c5e30dd12d4e1d0951a96a3173ca8b4b4f886a4aa25a2c39d28f102c606a80b08f5b107c3d6474f8e261d3a5a1c55f2a212cfe1dd93d6895f12bca414b318cea43ba18bc675062d27ce25289f2856f00dc15b4b2f8cea46f2596c135164f04dc3654b258946429a591c6d320292c7621a941c963717dc9af4b198d2e48a23bfc6630efd2c4e330939c8e5f19743974b09806242da57cc67500092bce145937a95e3375474681871a0122f645e8389070e268a577c38121152b6e38f8ec105d247d42de834c95a30fa42558f8b1ebe024c2304a7d8cca1bd24f9c043007e4dc24cac127024a1a8a49ec187030a32d249dc5471b8524e63f59059092a10d42fb855f0aba01ac99b83d9090250c492992df126f0b64984492384f225f2287c7eb20b2092424a85f7086a420423e943d01a61084781863d0ca219148d9850f20c613ca2b8c5f91df21a3c2d281e724be3c7c33a857091cf03bc91090b08b4f169c7d3410b82fa042a45ed18f11d90f2e1e5840907b902c623a80b0917341dc92648a3894a1a4481b486b8dba0bbc91d485d87da3c9a302c0ad0c0a0edc85941118c0a1a5c1fd858f1dda547c10b8f811c16044427c484b8d521ad407b406f818601ba424c4a30a763ce2421c7a90f0219fc1969397064216449fa483b8d2219a4aa1483986ee0ba40f4866310461df4181482b8c9e3f9c7d2481b8046009c0b1481981aa471a3fdc25f01260a4a3f2c07b0fc742540b1452d82ce14b48d745238f323d0c7b688290a4616ec37347e184c60b023e3ccc31b060a7c6c747c580d23fd412486c48f7716ac9c447af807e20623d6c4e72372009c20047a1877640f23bdcccb053e362a3b7c5db08b91db61ce93a88eb738b464982751bc91d4633191468e9f17d430d474784ae3cf23a1c2e923691d0633287408c5710c431547418e2e1bc239ac3a50e691cf62f9940c8e6b095ca93472d86fe20aa38dc3a522a515ee173857a8bd31a3c2d286c28b33129c90a4597865a0b9c17f4589a2b21f949cb458783d215a22bec717210915ee2ab901c8acf09cc6f0453189fa19f435145078946482a281c1b729cd14067e785c72a1113d60c48d10891b1964917440d8bc627ca164c7170ef50af6020803d0bb6173c16442b7806a32d401c8d1910ba2d1c5a2840d01a6035424682b7057a029c2ee92f70c39123601a8cb5081a0354069805f0072346442e821f0b0e161430e440d806a32d401c8d1910ba2d1c5a2840d084e4bfc0ee821910ba00e468c848d0b0a2d1c01a8cb5081a109c23d847504761872246c85d007234642068b47006a32d42138b4529964bfa213c0b30046008403e807f1e4250141ff440d806a32d401c8d1910ba00cc5a38b45056e0abc15e938725fe177497b83d10c3a107483b83fd0b12085410b8069026e46921e6c14d05ee4f2a1d8c0d5083a11d497983fe863f0abc97f92ed0b0e41ea166c29f059908764f6820f874e275a106c17d023e1e82103c6d70dba0e520e6c4b90996195a0e1c28121b9042603583d917cd027e04f8108829714ec56a41498ac2157c5bf410980022e2a04fc1330172073a000c00101862c2a000c0cb187e027c05e80010c2e2cba000c001007a49f2071c68505da3d3a000c03d00e63d4c04f889d0c2a15842ad9197008a02e43298001021202cc14d881b029607340e180e300d6174c328855d16622cd459b8b3d079a115c0e983cb1a66299429881490eb507362ae855f26b1070e03987628297052c04f41098ac2027c2ad91970c2a01cc01e8f5301c6000423284750211052603580310ab615740e985650e36052456d41098ca618f432286512832027c44e8045017201ac01885d50ab615745e08ba716ce2d146198c5b03a604241e585650af24c344ca8adb0f5a068c38d8373029229f2084c17b030202bc1588c16800300040be8b668003027c039803d1ea6227405c80010166119423a8bc10206038c04f804d0172070c95a810904aa0c749a2824717dd070e04f87410f5e30cc035930d0297185462d40018ac2027c2ad919700e600f47a9845718a22274027829b0562052c3a180010ea22d445a781cd268d052e071809f113a00f402680b9256a042426a88bf02960c7c18e8c1117c24bec12381351d4a30520a5c0e317662edc18d92fb175e2eec1239344800305ac04f82b1053601cc6e5803d1ea6038c44e85610ab6465c028804f00d61d0c39e87510e621d140e181cd17662ec41a58001029507362b0855b232e013c05c831f063a2e745f081d3048e185409a820f00d2306c20e85791821070e3ba8751039a070c5ce9347176507365d893471735070e1a583b083770834084409f8192)) (q (ReplayFast.packedGroup 6 0xdc6974c659bc634aa5edc0c918c92e5e63280cd018a31f257dc3650cad264eac6956913792646035829915f62f2c5ed8c93172d25a668e8d9892af2ab44ab899312d2488c4c84d838466089c6c147e98abe1fa26a2c18b1a892c360678073161a18ca69bcd6b02fa34da659c037196538fe23f843d08010fce06483f297b32f641f94d3f82fa06146b34d1d9a7e347271cc3570cad35de11682331aed2f660668bd89bd701ec0584de3846a08b41198d811bd534ae6c08d2a9b6b158432b4d81a4d637f2695c22f046e378a1efc02f0aca104c1ef4cb3807200d4659423b808208ec0344cf18a9a390244ec89d19e236d40c18d2a998b08dc39b4c8f807a404263ccc931b01319e33a83390d91319663280c30196323a632cc79018e364a05dcc670176031c0608c64817731f405d8cc498cf030c06580bd18cd38966a58ccd0312344a69fc18319b9336e1de81ac93df15e44f74ab9807a033c03443f395720fcc66d4c5d98ba38e471f4c5d8a9a152471d456f8ade54525f9c5d708bd13e60cc84f88bf71b642fd936b24b12f6605f8cc48837010c20d8068968f1a5c77c4b2b84e23212586d2d101652b260c18d3e8e6f106496c43c58262045a09cc6c90a26142c08b412d813a27b2036c06d171a31042a6854b1896131462940a182621452036d1d718c21b5c36c87190b9a04b456481390c3a16d42d286bd1882312c5f98415025204cc5ec8bf30466033436c85d70b9a1b7481a80690f6a03445868483165600b40368403006a1c7461a873708ce4c3c050817b05360a841e28c1882731b64321863b0dae037438c86130d9204e478b881320a200fc0218c35203e312c62e8b470af2135c4564ac98bae1324262845a825b31840968f290dae1b6438c8e25025a193432193e10bae173482e861d09de16948f78f2d221928fe51f8ac8a0bb1b642e686d70e321aec30e5045a4861872712c5d70b9a120c06881cf025b1934321812d027613ca703c5d308b9351e0cf912e98ff31fc0b68d469c0732046a4816d1b550c3633a830d0cad32fe01c8035197d379e7018e25045a379a701c22f0466377a6fece031bfa08d41138e069bfb380c6fe822b1c4d380e11482370466380a81fc2af206f08ec10c5023a23e00aa810d14329b94076196820b18c5406e1d489d680170a7c00544f5991213d40be8cb4a033240c4618147122532266a484f519912eee4af8a0d036e23b23adc75b19122eea3ecd0850e2e1c4c3ec88f09297240413c894a8fb33f9c13c891a8c63178c12886cf086617c431887d90fa620948208627226918c631886251e71405e3b59134a02b23c41ce88e49fff3d7c22e4ff991860e7c4784fe785de240a641cdd102f2320a7edc4a3215219ca333c1d50f2d146e38a866688df0fb475f851b08dd3ef67af800e9f6b48c430086451eed3e9e2ad85dc9057194c415472d84a61cb27d2cee91d660bb41d0920e9edf19d4a2b4f578bc654a27a7c25306fe4e7a7a4d12b1f093cf6074917a9e431c4c8a74ea5807a3a92776c1d903f93b46320865509a53ad609390189cf30abc83d44f582fe13d2406c14506a63f8c4064e2b873a24026c2ccc51b0a0a7c6c94de58a82528a6c5c025020126161748d8a92df54340b1492f925e23244c2896e925f24bc484814314e524be0a08147125d37860f0826b003e0be23edc7db0aa1362e1738a269a67010411f80689a3313149064c8783b6080a2b3c253292109d6715856704de09d464845678ace321a665d1e11d41330e17682531d6933061d588e4992709d4642c56513791f5634887d493f700c4017802d190927664ec8a7b14a60e744fd49d9992627641d58a2699270e941d089d498c71a1419049c787da271a62bd31d263e058a628cd05030632ea49cc2b920f2177246fc81f11bd143e2878939291d3136330837b1e7d1d0e1bc8742988f14a40ae4c3f8a76436261ec3a7028e4302619c443282530be32b84d3185b0f640354c2980ba0cf260ac2f7029a0db22f5c5eb28a52b6e074815c94db0cb433f86a2900f0964a6347398bea1c4c30c46ff850a4722311c3711f66194c17b91408aab14e49cc41bb86f62b6a04eca6d0aaa274a008c6230c5a14ec403400d8ff21bf437f8f6d22cd002e11380110e720274005800d0375295e0d49191034d291e1d291789487090418b47f98ff220d4413853722c51fe641a86ff14ae305452388350bda1bf43fc86831485295e52388351ef61fe452b435585da05141aa4a47906a1fe452382c922de28e2523c545148d309e60a8741148d306e31a834e982b20d48b787f91471291e41a916f148e14d441386fd0dfe1fe431185b90dc22962523c535106a209c5238c1518363e6437e86ff0c4616e43708a42983720d48b44c15906a1fe2523c8350ff220d437f8535106a209c2dc8a4722c21bf2523c8351ef6295a521ca471fae290a608c38f0fd6416412482e301a64202601d36115592bbe0a2853b15dd2f5e21a925301a63dd424043e387c60a2244bc43707ad224e014888d9f160f5a443c31d04191c063808e78907b04fc949456b9126221c904856b0a6a0b2444b853d107915ae446856b17ae0b2444b456b805e00c42a2856b112d2fae56884d297cf1a343634be18b5644b23e5cebf1eae41fa3e0c5e707da1f023bbc7cb0eed1e2e1d5878a97af) (ReplayFast.packedGroup 6 0x39dc5528a992a0a4ebc8064ad995b24cac997533381fa03fc01582df211d4cbe55285391239403680680e314754cae56c931f265629ac52f8a5d246a197c53190e92412299a995d31f1cee0e0448f838112264c7c754871926560e04488838106fe436432f88d717c2245a995c37b1412436432f9209141d4c7e29e853712252b6698f92a8927f24fc56c531f95222a74987931d95622abc86c93198cbe4824554493f8a7624fa987ca7b12294c3629d8914a5534bdc55648cf955e29841bd8a0c919b4aa453c48cb9196233c2c988cc831f33240c78d10973f173c30f44f989f21c3a1efc06b07be2c245cf4a4d8a7214f452644818bee12542409058a6174bb497dd309210143d687a9538a5ef28cc13c8a60a5e70354224944501654bb62609430a5d3131467b52e79a0e422430f4a7b953a14ec5574a5394f609e452952d784b217e416182930c3a075c96b858a92472594491896c8b173cac2c58ef8a5c7240c48d845111e10706ac28a5f1462114455140c9aaae03240e04ae795ce29dc2288a4ea5bf35cc754816b1ba94aa69548aea9213025424f922e8f0728345558ab11466278c19682e707561e0a47cc93f11f2114448452d98be64b6296ec60b27bd052e82a814aa5b34ac4a7b52c188be4afe30585dca56b20c43be952aa5671d7c149825f111942be8578a6c992310b4214861c95c317dc2434adf8192030c6484a4d95be293457052b1885a10a431052af80d6104c2048c368ad3164c2b4511b8cf219748ab832d22354aae516832d140d4aa62288a50a54f01042ae8855112221040db86a0a547222c16f4481a6ba12021aec2f706ba4502950c5f528694a4616d82dd00d13fee12b8aee85bf0b7c7fd52898a7a447293fc3ad075e274a63dcc7b1b2149ae29b8ed2a4d306b41ad81a6a4cb112430f525fa0b21aeca28522fa3ca187a914c33900d13b4e7b48ed30dc942ee2ef89bc98870084a3b4b6b8b7a42ea5a4c06b07b2308c5c78c43161e2dac99f8b4892c74b8c558495d92c64ac44ae4ea1887602ca71cc2071c720e52159cea91d42152c6ea42a985520acc2ee50719b9e34ec0c18cfa9c27553c46b4c899c260a741508cd68baf175c22e412d813a55e40964c51881e089227ac4f518a23222085c43520e10396072810aa44353946ea464f8ca6193a248c54d092133ae6758daaa353442c8d444f5827e13d21cfc39f29a530f629b8c3c99870e7c66152158bee4aa22b8c0410ae1042e08f810a859b089c166520f8e2a4caa473c5f7299912be0ce88e6887b10f42574f5b86ca3d6a003c02f000d3ae633a8eb8a41b1b749aa520b8d2e521a6fdccb104e237ea10ec55d07fd083e10e820f074629aa8fac1811185367606480cb1c75235647088d508a2234a6c0c41f07fd08c66c082309af313a40d64ccd8dba0d7cac4865698f731ec1388d788017367466680bf0015478603a9351071e058a6bbc5db03c63e026bacd771aea08bc6c751df87b201ac15f82b9089d07069b981c0a38f049408f8d209783368c6dc8d11178236f28dfd1b919ee46bc8f451ada35a032c0648e3ca35b36640668dc299ef46b467b816b02ea31d267bcd4902de320216bd38f034d0b5616b82d500d102f606580bd19ed46f68de91bf1a9205dc6b751bf82d205c46e751bd9b56357c0b58e76a3734ae45c551af971a314c0b58b68a35b32b46b781671b9d2d665ac816902ee2d925accc0502d62d628d4d1bb04420bc418b519f81d2495417781629ba337446ea4ff781aa42c26e8cd7302fa35026b8cff71ba232bc0b38d70a32303a40b1518fa3aa510281ad0352a7d45ee23085db03c63d7a8bcc6690d8945d62538532a2d319943785167a21a0d12564cac91ba5458e49c8f34a053363433683949b1b1bbc1ca4d1386fa0e044e14377a0520ddc50a400b9b3a33348b08d13001636328b0cda51a260c746c650cd83ba0862038c0712ac53d76ab28b1697b3130422e43f387e62f626f9c031005e37ca712c6650de5341e1588fc68f8b03643e24cbd89964322468c05b00ae1452464c67506221b12463ce25118e32f40c18d06918f05fc0be8cb6918b50441cb48c1918a23042f188d086130c2486648c5919e232446388c5091a23426eec1012632007c04b914299ff2cc480d43c5803e0f12564cac919fd35769df8f5c993f04846ee4085887602121e2c3c5034d31ce264916098df380c6398c6f193e059c6ae4c7382d205dc6395161963e118a8a9c5d308b5451e48985371229450e2e984609f873d7c7e1888ca047496c60a9022a2570d6c1cb4e278db203dc9fe83bb02b914be12d852e9bc719f433d8a949bbb0c740054d0d920623944768b131239319601d80371a1908c66328de31bba08c471351259186447e4b6838112fd443603391dea1df21040344c6f82ea05ac63750c9839a0c2c80d50b392360d1c4764c7382e631ca647c241191d42a696d8b87970e2de40b88b4aa14f0de41c38a689e5f049479742978baa0a5a845c35b28d9418e14085dca0bf175414a505d826e00148df81cca06b005c0ad502f877606b280fc41f08050a0e14185dca03704dc79846038ec2180ca3a5011a65206b278bc3a7205d36d629b86309a5f0e7c80d4377a0520ddc4e1488d911a00aa695c6bb26693476098932897b74ccc8e08db4972f2f6c5cb4c7d8076))) (q (q (ReplayFast.packedGroup 6 0x32409d844fa4c206a203cc0970a96478c227807908b5136e06484c52649032652280c9138e4774616935109b64c2ca1944db8276032446891dd148a271c68e813f077651946168aad0ec2378c0a8814d09f6511c7cf83991c02412454884db159a2ba42d88ae489b7136c54e504983ea3b22700d01f1f8530b61dd90e324a9271e5229095138e0ef467f8a611397278c1ce8a32938f347484a813b2a1a4642301c2d904b2180c14944db8946196429d851f0fa23db43df882709b654944e389ca948b2454700813b01924124522922b25d21b5c6e5828d0a8a421403c8617220a30b422d522ba4564774468910d051a0e5c67182e2948b0324942854514894a1638c92b1026e1452915c719098a35c28fdc659245645ca8dcc263292941268248e019c02131475850499c0241241c69254a09303249544e7b88924afa700c0c9098a1c6458f84c9026e4cd46bdc87308b534ae96c861e948b2c7c264813726e2116a47cc8f91a5611444668a45149134ae5388a7921d229ca522d0e914891d1e5418a9d152229844f1843309461d1a67fc915153a2abc5308e011465333636e8cfe943317e416c861e92133ebc50c48a5955e0e04530481b8a8a4fca35ccca31af639ea064d361122a1ae406443c5a7e24872064c5110a26206c064813b25460f14974481b8192144c288881b114a4bb4a1948a5a6f63efc16f481b8a22144c064813b254632b49bd928522564f4c68e929129ad1f061e094468d73131416442d78f8246f2064c9151036318409d80c9212a416482486b90c36172c2fc84c519ee4b0c0d391bd197a039c16b46b989f6164435c481b922a04ec064881b098a46f240dc6a70276032426291af0f8346e465e40c9922a15f406446b995222ac454e8aab0f822a0a064cccd019232b473f80c9199a2292064cccd027605ec136881b212a242406486c12a8a1ae414a40c9a61e03246e781251cb11ae603a90490a22144c310949d2a8a079c24f849526da0a4492a81f70d71242628989091a561884aa284570529206e6669049212a132492a80e9062a0e2c3ae881b02c6448400b8075256534ae44591ee999b144c09d8d2b0d4e333465691fb0992131496e861d27aa2b5a942c4c515ad47ee334912b072e4f4c36e9589219133363538669199a42548fd86dd276a41749429588a3f7206c92a80e902c6005c03a91fa999b33349af839501d20c540b1808100ea0a4a9afc13f071629ec9a1ca9115622a745578a0d0d0644ca0b0c53502c1333635386690db62b84864416195222ac454e8a6112c60582452c66902760e5c25c835b27a6053466686af271e2292570d285250d0f1698483c524b903267218e590192373a484c4c112111ae6034934315c21ae2808d0110355490e13382f503c5327e7288c9f1a512f6632a935e827704ec921906526de472c9b88bd9249d4dc65cf8d2b1c7d38061769110993f0c7470848bb817e327a45ac2a105463802452cd411cba3a3418d8a3290e7173c30c47c189461f02431c66d0de11ae645a88a910e622ec452878b10c5062e0c586b91b65381e03583d91c0d4d7e8708372a0bf417c1868298a6bb18f43298651185d469e12181fc9ee32a6452e837b1411332e6658dd48b5f18f432286c88b5b16bc2d6806883b30764aa54ca19b9206047434483890632849c04e3f8b9e1872241c5f709064e042d28e3e83171ae40c5418999de359c0c48d289e4b02744c0456da8ce0a648a6861b0ada3cac0eb94691ee134fe39e87189a0b115c03691e2997732ec0c094ba9977359c0c38cba8d733c9469f8d048d5b1ae435686569f8b174430e4f25830205f46944e199d1a06146a04d939f163f120c1ccef1a52060c6d94d8580ea4642650c42108fd2b5e73b8dab02ea328249fc8f91559038e56b8ad314f229440a280e291f323e4466893f0a7629cc2288a489af705d46d64d09824634222a5c0db0a95236e47084fd11b534260948d089a3f00c40178d7a98bb049408f8d1e8a9743748e4418b9a92062c688420d819608322a4cc5d0a92152c2a38cc7053e361a67ac49909363c9231dc63b0c861b22657c64709a5320e641817302ee32ba62ecc5d234e4d746c948f58d061a1447a45499b0a31742a48e19053e33d29aec5471b291ac635886a50cad33160948cc4a6b304846875105a20a4972485d15f1215108e211841d07ad4d560f78316a177178c85d534b8bba4c449c850cd847a43328afc65922bd2b660848ad8a68f29741c089109b9b1a0c3428a44927724ec6e64ad99d622b6274fc3a111e1371e6e38e9ea01b40347545345955e24541c38a0c8a5f1b6c21f852f1f0548a619d9228a67f22f448e89c307062852689d33f1a2626c41c48a68a67f240c46b837f12394cbe19d833920694c76a058316a3ef47bc3615035893e12740344fab848244ea56ccad90872424a7c6c9d723ee27aa74dc25b00553a6607490349b9b3e347514dc79d3637342a38dc692773a6449d8dc89d3b1b6c7d54e998a92152c74c4cad955e26ec1c4891495b34cbc56c8ea91cee32b438c8a91263a2a72656cea91d46373c2a68e9d0c2e182c24a849f267e32b44898911123a243c48f93419ed248d2656cdcf02e646f49a88caca67f1b7412e9436a67b197c91b532fa61e4cae98f932ea01b37542a48ea695b34cac534932b15b2) (ReplayFast.packedGroup 6 0x26a6505874313c11f3e41781710f9d05861bc81608f6319943d8498588a226a20b0c67d02c1258e6d68ca302ce358245bc675116d16a610a85a927b924263418742919f0e940a28b5e8d3f196434f48b7a4521b1a452c12f23d9210e1d08a30903728ec3c58aba8fdf28bc2288a968e8f54e43b591728b8714ec76944db9e7e28ba237c5a3153d113e40e8f9d10461b3c251853b0b85058625181450fde0582064c915010f021c064834f8e2642120a5c7131e7503265578087089e19240648375114a0eec8788cac8193032422786390c8e021c3468aad0cb2136c59f846f029620941a787468ecb50c47ba88e68e8f28cc55587471f46278a3a3c7f1103e4ec42c1c59121222aa2237c08709b62cfc227868d08de2ab226dc087089e1a3455686590c8e18e41a780c9212a1b3c5198a61153a2aac548814b05da4fea0a5c6e50a6a427c0a5444f810e136c1dd88b7010e136c1dd903d155a19649189095089d136e84a80871806196426d9303285a0e6c5308a9d1ff6278a26dc087212a2294601846f8cb2113e9878a9d211a113a1a7caaf010e1a4c2fa8f89069d113e548867315050d461738842869f021c9b08aad0cb22294227834f09b6021c9b08aad0d262294227834f08de4c0c1cd942d103a29847748f9d0eca051429d8c1b06a111be32c869308de4b443a344db8dc61b9482a85e30a76136a1a7c6930ec20e6c33a86592a6e129c6198efd22ea424c172813f0a6a1b9440e8ee9069e2982227c0870d2622949b08aad0cb2425440d9303285a0e6c22785829037021c9b08aad114a425432c846f0b06196440e8f9d153a20260a2853b101216ec29045838dca53640a5446f94e229cc237881a889f208c40e8ee90b06233c2278a04919f26144214583944e160c4ea4277894609dc82048b7a68a438c656481b909229ba404c6e3103a3e740a2853b0a42147c2e386350f211d1e4e587468ecb27c43f38a48857b4a1ca264087810e245213bcf6d28c1021e0438ab083ab07541db9445057a338a071c5e103d21fac82c8591059609dc8ac408781c6021c81689ab010e373407182ef0dba2024656881b03aa098c9e593650ec9206e4f185ef116d20266e690e31d960e6c40486fc8f0712a4883408781c61b748f9808703aa098c1db944526ca0af46718765827e2a445419239119d137e2a293c884f71c5c6088740810f038c48491cf23e61b4436e80c9141a278c54889bb153a17bc1288f511066021c29a82c9155a48742d8827b150610d4a19936506c2137a13dc9bb13c610cc7ca8aa9212253642c88782810f2a747a8882f1ece20cc3b284a313760e0c36e851d28de19cc2dd8431027e2a0c40d808704f607a426f941b1551137e24a8a9d1ea220c43df84a30d0609a426f83592439206e24a881a919b07541e683b7119a5112484c0e312c60e648f989c714f624224e3c1d5079a0edca22925b057a3d7a484c0e323e62abc9a2890892c726ac53d89ab01c64d144b18909155d258e12e83b70bf20b64837882b282a04fc9a1490995221a0c4b1881d0dce44742dc8908935747cc07149a182aa1b740ea83cd076e510c466d513119923e61f488f889bf4c2499881a52982040c26f49638d063acc37c85ef13e2128c86948f98ce24f32467ca9d0946149421884330cce2a0a466c44508860af401548b7953a3ebc55748158a76198486c480d82aa492c9234809905e1c7c5548aaf261e439a227c58313a1038e530880901c6113a404c0e3155a114451945c1828a20342e0946e8fdf0ba432e85c58daa17120b0c14527cd038e071816106ea1d020b0c0e30e2e3cec071816105911ec66c68e248f27420440488e68b6319149ae45838fce20544ff40e381c62982237c5df29b229da071c58315d62b4c06488cd14a22ab41d080e311f216c43c98ae91ef620cc41787b10fe23b04a3e89cd04b211bc9498ae11d3911be16c8aeb0bce17e42378ad28b6317e425388cd155a19a452882ed15d60e845698683116e032446785b116a651245748fdf0fde179c7bd947b105e273476082d9222604fc949846f959a11bc5d28099040a527a47cca5105da2bac34189f9114a46d22c1c58315611e4e33485a50d1e271c36445b18db6414439e85a50d1e085c36487e913561fcc1fe45838b62160c3c9839b0702268432f909513911ee63928fca8b63160c06485b10f272ab484a88f88b6337341cd83810cd21e4a2c1c7b90cea37341c0858312c616c455686990e32196447c8c1f183a433c2538fd4939348245718ad50e4a3dea2d8c381263226822c1c7b90cea37342d88381019215744b189c9155a1c6432c88f9183e39ac86784a7072e0b94a5e81e70b06195a4e4c6751b9a0e043c9d0510b4a1a3c10286c9064e28cc176879318c5271e347855d060e20824d5d4e107ee04ea3dccdcd0702258c3dc8f3f2876433a4d0cf3f14651ee63308a0c8b630e046e689d90b621ee4556845113aa1cd47ab85df13563b2c57347b987021ee44e389d513ee3cfc2f3865f28f627d45f089a0938f0e0439a91b50bbe0bb49048a4e8f7341448dd87bb13c61cd48da85df0f7116c62d882e905da27fa2d8d1b5219e19844e844db93923b2c56a444f94a62ab209dceeb2361032648a80c90cda291426294588193291409d80c909b60eec22744db8b620e6c26d8cfe8b63)) (q (ReplayFast.packedGroup 6 0x429c1e0812d1ccd009e013830086a31a0c83f86f90bde2772180ca9b1532461c4ec40278022032401383011d1a203407183510607272c5614301802203241cd830101c60c0c1a8c38704ed0c0e2518a8b17aa2b0a180c301138e39fc1c3889a86031a3c2ae83571041009e00880c91a7e009c071830113ea0e1c1814301802209dc18085251585038e553883d1549009e021868f0aba05547b088208023032401380e3296e282c29c8011004e038c50494b714160d441bc89ce86a327f42e28a01073a095c0a2866306a9038e0088377004e0d440718535089e137c31c945889bf48c41c9921c889f00441bb802701920d4407185390cce52dc5514351952e0d444ef83798e2647521a8ca2f06a2171452e4351865a0de43f3839d168a1e541a88a9481c7004401385c10da200441bb8027089e197433e80c907760e4c8ca94b701c639dc26284de8da300441bb8027089e199e008802704f61974064867d06ee0cfca5b80e3065a1c4c72e40e3946228841bc80e289bf13f419f832d1cad113e51c82e709be27041c185c514ce094c227834d06a60e6c09f814526062a8c32391b08b8b0eec2e0c7132645137e51c86d9041209ec5338379089e1f9c8f389e8889f1e647b694b725322a8a13dc3bb24621924a1540278192009c13d844f141109ee29a91f104f5113e0088377004e171499f8a13142a27f44d184df22e619f432c85c10bc6280432382ed04a6113c3c894b51415171636c8a13142a27f433e86590b8219147da8a0107020bb48b9844f103a282c774843f0fce510c4e745c193fa48c4a168a01139e15ee1c087e71fa645ca013c027267e0e6400880c909be4bec73f849521021d942bd876089bf00441dd92310ec219144fc402789be429c1ca83770022032430086d9086a39fc24a88e7210215ec3b093030eca3dd431c864520c64d24a288575266e108401385b700c604022bdd0a7072a1b64381819b181236ac739854d1cea132c80d454989fa14be32e8a6c89bf3ed4008446f8cba2a9451890af0f9d0dde9b0801081c714e407143298da217bc12887fc84f714f429c8a1c81f747742a440e389460ba40a285c4802303ec00880c904f6137c1cc933f0e32303460790590fd64d941248591049e3bb46f78ec90a5e0ca450489b701c62a4a194c6230d060ddc237865d06523fac25190d48a5f271450b80e3156d09eea5b80fb00220e6499f87191cfd03ee2bd82090dae03ec2fb8011019210d48f3800f0a5e09ec21a82090bee003c36b91e70d061d0c29c85c104121b5c8f384350bee003c34187430a72128c869880f0cce19747f58591243a413ca2847439352297a333caa314ce27a41bc81451db914be7df82090a8614ba2e0ca01119e273a2bdc0fb0022032438c905905b242542b185c104f72a5c13d8a088ac712547df85f704ba3ddcac48e07051a5232237ca0b13a228521bbcabf13a22a8a13dc6790e8503eeac280118192158c07d909504f611bc1c98a5d151e28243a08377028a14e40088a9888df0e4c3a0846f1346282c5008a152a323db4a7c446fa67e188c522911d0cc2207491a8eb31372297c7e5883908de2a8213dd095086a199c13d857b151e28244fb8a988af71a0c21a866704f6188c99f857b1346285453789ce8af7188c34186d1107a27ac55285ef09463d444188a3b0af6482455a483d8d064474330881d246a3acca7d89e081f7158c064883d212a03ec31185c1151e282452e8a991ee20514008c011226520f62fb84350dae1c5c3a08209209e41622e0c623107a282c5008a15070217043149234907b188c853883c8c4714f429c8aa481f712547df85f70dba09747bb95891c0e293c3118095051a3d4ca2880fb23dd29be2f78f3694ab3b744e74a53875628c2524d0a714020e0450a483d907a29165528a6905d2170241ec683223a198440e92351d66297c37e89a9073602b47f9474394ba1d0c4ef468b9c8e388c72e8d0111763502331cfe3252d158e41e8a45002a032454d8aa70ac61c5c3a08393086a51146084563894614e436989c5142e2b0c89388230cc6158c345483d81922914a5b89c5142e0e0c45083991586271c29e8a6b224e0ba4129881d1dd220f41a94a458afa291452445c58b8a4a5a527c0ab267529260649505158629ac50b8a9b0a7a0ba45248aa7028a4a5c7798f6d06a6209c5b54a499142005429f852e93eb27d45614a4584ba1b7400a9364944f04fc94b4a1b934e0eac4cf416f9aae325c0b78e58940b3e1c30c49ff941628c41968aa293ef14ec330911d187e27da4fcc5f721021d947bb930893a314ec86c90e913a127de40e8eb313b328bc7c289de8d1728f434589d893eb0e1c50b49f18cd21b224ecca170af62ada4eacfe9080927463308a12939727ac1d58a3a9393459493948159dc649ca331d209156d170e1c38a088a4b0e643698a991516128c83f8683086620bc7b38525027e3ecc51d88f90cc62ad2181ca991516128c83f84330bda0c0a180c6d315862a64545889b142a128c83f8683086617b4418882f217a1df429a8a3b05ce198c55a83010ce23b241f49091157e07cc35d8bea84ef14ec2e18a8d142e09dc54d45c38b86281c40a8a7e938f05547b092488f9f45cc88e8a1a86071f3c85e43018cba0c04181832d03ca3b2452a437d86fa26e24d5c3750de9) (q (ReplayFast.packedGroup 6 0x27621c9c16f09ca233436b881b043a00440ca81a1033e3ac4375926907260f0410485f9293e09649fe8b47052505be272881b19ee11bc40d88cd0e2e139419f89d113aa05ba4ecc4a5185e134ca5784f093a32334008881b0e2e08742728cf703323ac40cd9275067e05ec0998a1f020227441db922702de33ec7218d3b1176387a4e8c39325ae0f02272d2cf13a223344ec9277119a27443758717067e1b5c40d821d0022069c0d493092306082414383c10bf2477c8e490c5026e14248648ab909ca088c4fb89d5235a2f040b58d5693ef49dc19f90c5219213948d68dcf1d223a548e38b0893b33c54074805d23c127564ff853912112746466881b1d61273e5249499267d272e8619403044124fe526893e935716b484849a98dba10ec13492c09347182c2a54909955a4adc50648cf8a6a27fcac293c7184d2336008821d107921a62a68da6907b49dc41cc7d50e31206e2a2821d00221c643488542902b39f46f68e6d04ea3212150c29d0541202e7048e29053e33a23fec22d0466089c6ec448d891a39d23f7c6dd28711fa671f845c8fb70a1c2ee47cf8056382ca7747cb89e2010c8d2463f8c7218fc279479593a64ffc4f447918cf253d23a3c9ff2b0a20542984743821e0cf2380d2770fa9138627284e08de735240b68c808da3088410f802100be02ca333c1271a11168e6d485a31ab5198ea178ea108b909ae059826b25fd171652d8a8904f228b22e1ca3b146228b47698a3c8b834b6c5bc45a382ce3272150c2a1199d152664381db279913e650d89c4899708f4799421d8e26152400892a10bea1a549f1821d0022129427c84cb0022129493b9307034e13cc23c84751e3113e60cd9080843b0044252869527c60874265c19f24aa13ca10ec011094a0e5434a93e30db2087400884a50d2a1b6493b81a709e62c3426590a9203508768eb819909f213cc265901b0fd208722a4c0110d2a150e2529277098a13ca298d2ab1511149692d875c8a3b37fc66c44df899a11720e1c0d90386478a26dca1f02663ca430f446fa4ee04cc89b81ae88b3017c614442392761bb46d5437780aa2fea15ec3c11d1905860aa88cc804f434c3ed4011810e009c1a78161004e00442be8a9680230af40b08a9b002229fca9c882f1ece20c43d486791412197401391f3243a15145478375071e14e4219851d136e128431a92b521a22a4a15ec16115361a6c3f78a5c82c305841a7802682c3108c0648377004e058450b8a132a7220bc7b380e3141647cc5008543142e21a4336921d1f7226ac1c9813f057a29520b0d09508b20ddc2378aa715820584535446f88b203241bb85ed0d061be44178f6701c6070222cc3770192108c8f9958520fe20c441787a91ece038c551854914610dde013834f0022281c0648a8d0d060ddc54085390946108c544865d09fa434c40792ab0d45108e2be802686ef009c1bb866d0a823794379815520510dde00883771512009c33685410dea108c8f9839288472a341c7950086ef1c5c013c37714120ddc50a80c908b214f41bb802710d211bc508868707da108c50594df1fb63db427e88271426439c334920f141d108e1bb80270022032459f839514020e04738901f16fe10142018ead1cea01840328423039e1236739854d1b5511be06484590a7a0ddc013846f1416537c7b6882721ce5364507446f967e0e54500838108dd11660088377140d0de67f5848d102216ec405437780220ddc53f80c9153214f4330838706f22a5c8b98823103a1df47ce8459151e410431a94b1145d11661bb8a9906f22a5c1c38027167e0e5426d8a2e86f34d84013437786f203241bb802708b20e548539361157e28ec26dc33f065a393222ccb3f154a038c3e887bf0f521e8455f865d10ba3c9c7f58abb07d61644a134379870e032429e8377004e4a2440e8f9d29be4d841bc80c90a7a11641ca838708df14fc73b445986ee0324944881d1f3a537c1c3853d004e0eec59f903d06f32a8c27e846e86ef004454580110192009c94488230f5219849b08a89255614c2013c0271412009c50a80270022032429e8a17140e4d0484a8a0a84ef10cc81040e38a7219ca013c02700220324ac280e314fe2a6454b853d0b861d1a071c0272b0a004406480e315162afc83f865d09fa20c43d48a6d1475038e29e8661223a208c40e87a91d6641fc54484fd14da28b2013c0110192038c0138277212a188a13bd0a7072a09dc26f8379089e20cc41787f10e3e44745458abb0cd21f2c1bb8f44889f3f2c83f8a8686f3137c8538a8d15862af488e88250fe23afc7a2866906ef1644102853f0e020d4680f89d4804f038c8538027002203241bb83510a7a188c5458ac314d2168c22c907f156a54b44e1437795362a6452e866109b50d46008909504ed038e06480e323e6188a071c027076e098c00880e304ef0d441bb8a8f1532170c13b437786ee2a2ca718aa486ef198488e90d9103a470c5404351889e2a9a180c3b704c6038e0aa89a12821009e00880c90602009c26f8379214e0ddc13b911d06a2038a26fca9b15322a5490b911c86f30044064830123e6038c22789f706f1113e4fa827715850de6545881b13d50c0629a853d0c462a642538a7506ed009e013839506010dde56189eb121229a21a8c81d1d663ba41a889ed14d63ee4174945e8603) (ReplayFast.packedGroup 6 0x156c95e80bb1152410c801812716e22de457a8c93171d22a635e9169195a3022319c10914d5123e03584110c8a19442ae855f09e6027c50a933704aa286a084c6450ca2192c084927d179e010c9f082550b6222a422b92bc8213191431e81090d8e16bc30886450ca24af41d8808709de13cca838763015640121d8c6450ca20ec43b193c300e613bc802950687634af432285cb0ba619442ae855f09e64cdc23e82550c6613d44c141098212115c1d8848f0d361914328855d0ac24af4539808709aa13cc9318763011e01cc5228a4d171529ce2ea865306e218f43288645283224bc5b343b18212194432285d30aba157c35e824b08ae4af4539808709de0ec4210921507fd29ce8978a72891f0424188848f08ae372cab54a738ca2191427985cb0ba615742af933708fa09543198a4f949e2b12538c245062e3c52508ca111709286e035803122da049c50d4a6f8c8a18f4361824b2a8129b6094812716ed29ae5c58b6702ce2c2a52ad55b1791293e5ef8b28949b049c5b0816917fd2916962806b07b2308c0188a45170a2e3c5c18b170182505a522d2c500d600c4000926f189128765c28a1b82462cca50ac039006e2cda508cb0702e62ffa507c22d044e2e522e0d2db0b822bd40b68b4a940f4d249a547c7851648423bdc77b1b3633146c7477b9bfa409c3bd8cc50f8d05c65ac8b89169a05c45bd49f58b9627d430d49f980b601648d949f793ee2ddc0908b3293ef047c0928b3893eb55dc30f41c1838214e4954426184c20b8a4f8c1430282297a4eac97d12ee13f44b9402f806200bc6f98d1f0a9a37d24e8c039006a32fc668854d19a5263e01d803718fa31942a68d3092d749942ee4967853e32e241ec12510790e7e4b2839f12d9188e311930e827b04f48b3496396de2e4c0b58c5892af004419f88cf16ee2d540b38afc92ab2c445c8816716d924de4b584fd12cd233e4af897d065a259241ec1210252343a41cd05b036e25544be897b12f2488c4b246b999061ae240dcb0907be30da3a3c4490fdd1d0e3a187471a8a342a3d7c021002e007c12f91408f2305144ba4747830a060468147439b4e348c0be8d588e03187c31085f30b6d0a161428fa71e551a2e4ab898e8cc7199c62e93591b3d193e1228ed90405170e2ae86db087e45f22d1c0dd26ad15b62d18c7f02e605a46384481a86210d47ba848084ff09fc4b1451d9e360ffa272d431099a50ca247c01f1e1911c629c853d131511be737837287631f5441d88a308421eba150d02302a200aa0c8c2a10a3905be33c919d0d450046008816f03220ec43ea883b021e4a021d8c33f03210b863c89584832305bc842819084ff09fca4d8d4a84ff05a40b98c76840f0edc1318ff0832349dc008816f20d206449698011032211bc1038395073249a416c82e1051a09fc1d885c319ed0ec614684c50a8613c434b83b1099a198a237c01102de11c4237848f28ba2754754448f82de292473f4471802205bc0c884c50a8613c432186450d2e39fc524933f268a097445c8cca88df369472781771cb50f1612e90dc83332afc50a832d14750646008819102de41a20c8c16f00223ea41e28375040e0e541cc825d091e0ddc93a81990322064c0aa958908de415c80485631f0611c4278446f8ada39720ccc48f08de0f141ca83b7091e066c0cc816f02f6287c272868a891f0f141cc839504ba0044103848f0b872bb49e9958924ee495478a883d24d213c4032805d0d2e4bfc1ff8b43288d123e1e28399072a05bc0089277035249a41db957d1ae2150c262869709e20ec4247456dab0a14c44ea89ff1da62afca6185c2878b0f143bc816f0c9e0f14237816f00220f1425287011c5a393c8eb927506ee05ec0cc819b1a4e33b445d8e0f0ada04cc3da4701802229244e7825d230a472c1b8819929890f160b783c50c9f4cfc73f43c5802212940b78fa90e0229249a289f504ba4ed43c883c5230a43c49e9880d027e193c31187471cb90f165249345139e00441db91bb0dba05bc0bd92770e860dc47b281a124aa188c1e2845719951d0e32086490ca64174279470182de39fa375cf5d16e9169e10f822100c6362a151cc891c6238141518cde891f411c2474431886208622c2c24d2069158e2fb861e89cb187c31085f328e5123e310922f09a20a4a218c5a704410f1669e8e211cb6391445d8cfc843b13fc805416f802208740b783c5048e1d0c19f871710710f162b187790ac64954008821d0ac610c41e28585040e05bc306848f0dd6425407484e50b62422a247c6130c2e1c641ca869123f205340a884ef241a118a1e2c011043a05bc1e28562886349dc00887d5098a0044278821d0e321bb436b87010ac604fc0b786170c1a3c5407485430a821334032806300ba1924322869728da46e41b585dd073606841db843120ea4fbc232826d119e206c7258ce11c92123c64a481b992e05cc6d147018ac605bc008821d0c1a184c9bd89d10dae08240e143c58e020f1438c456382de4b4c40d8cf702de087493b8edb0352069c49b93090ac60f0249bc9372585274638c86910a1627c2466c1dd284520f665e8fa08b0b3ac441e43938b0a086a0b7c16f0022206c7f7416f82de1de41c9816f119a1b5c40d80111d621bac272d3d324ee03a492a81ad2a1a12947a984f109e6058c324836125fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187caa38e1303720102166c3b1059a124e3088e06859b414c01983b10f1e172c4fa861f03da131404685d5052601ac1cc82fb2a9e313c20882cc87634b3c26284570b96187495e927d0c8a19441d880c90a8613bc07e950702924012206c0332abd0cae07084291fe90b5e046878f00d600c41ec85c11422276c5dc8cc50ef62c0c60541bf8baa0a4403583d90ab60b5a05dc197225d027e9648316811f00cc96540538066156c2ae8919123a245c2b4891a80832e44606816916d900d6047809f008200cc03580310176184c1e5832b142a00d4029872b16921e943a580e514d610340bd81bf09262e0a206c09f006601ac01885d50ab61574465840d08ca3ff469b8b82881b3f1c68382d911890396019855b0aba1ecc27a81a701fa255c46540bb8082172c142861d0ca21914279808f013e01ac018855d0abe414c99b80bb255a095438e926f0e762e145a080e516c10f2e123913c850b0c442d7422b86fe1032019c033050a4dbc1154285850a556411542858066401c1154115822a3022115c03300d60f642e992cf08b90456035855b18b62c2c6498ba68113172c822403398be00cc30b83cb00d60f648a94035806a08dc1158bae806b2fd41148bc4806715fc044803300d60f642e585d50ca615742af83cb22a6450c21480db022a0a1418b81370d82142c07e912102921b140348239058600d437586a111d100d603583d90796454c8a180db011215fc3298115050a04dc214831700661b043628069044603f40a4850b24f601c42ae855f224200d4957803100023edc93089f68d8b00cc42046c180d60f648a9914301b610a412290ee850b045403583d90796450c04480330b96174c325855b0aba15842af863d0d821aec118928f0d8a080c14292770a16027c4fb8b0922422f945ae8b3d176e221c5c046c5879601ac1ec9143011204dc8a980db0afe19142ea864b05223772360c57f022a01ac1ec83cb22a6450c06d80890c8a1754325863d0d8a4a7c14881371bb9045604485cb0d7e1b0430d407182f60454038426f84de09cc57b457f811201ac1ec86450ba6192c1e5857f026e454c8a192530c2a0a346ee8617119115fe2ae80890a160dd4019855b0afe1c5438b8015122e2464488891d0bbe197c3438aca8813156c2b0828f08111b0e03583d90ab600ecaa488468aff00cc03583d90c8a156c31e857f0d8a206c61589168aff022428586c10aba157c8909053017630e45c8806b0062000485b812517ed102618a82028797131404441b98ca6018c5384089811255642bf40898c9616c42ae85610112498c4ed931303724b34019806b07b2172c2ea855b08ae0f2c839861713220b0c48b88e5123223c445892ba879715742b092630b961754308861505862f1c2ae88e51232082c47840898c9602242d842d796e25634ab989bc811306e4966855b08ae0b5c14b80890d7a185c4c887b70baa194c1b887411a2502260dc9571259a191431e86c30c2a00cc22b82d701121bc414b85d50ca60f2a16bc457026a0c4453786ed215616ba044c06b00622ffc5ab82d715fe2e6c5e58bb1082209c401c80888373381c20492cd006601ac1ec855b03721af4ac68916881306e435e92cd006601ac2ad8409258e2114448c565122d21165d1854d174106e662286450c7a06e409a8033108a47da40dc06b07b21914328864b0ab618f4121830f17b51ede035855b15fe2e6c5958c0a8f1f00045ba80c515e916be2ea928316e515fe95e8409806624521e5c3711a250b5e5bc812717fd0b365d58225178d06e62e580d90c3d042678b88c281772954aad822d1731023e8d18a1c811b29b45f48b84806b00ec01a8b20808301ac2078411187500ce0198a1f0b5d00ce05d806b07b2174c2bf808d01761314084927d13e6023405d84c50212276c92a8bcf013e2ea4136927d008201ac329855d0abe448401986bf0d7627dc18b92af011e4df45848af30ee22c845db82cd17a100ce05d85af0aba157c890808d098a042404f927d008200cc03582d715e618540478b910796021c0dc881a87974a9c44542d7811a02ec262810924fa010453e85cb0baa1574837889b10e2222c44888610a7a082c5de41098f6e2e1a046c0bb026e142c16b810901fa045c035855d0abe02ec28591210b5e131416b88a90812042418a831107b200c42ea855b013e4ab44fb878f0d76185c1498993141e02344c187270e8a0f2a507cb0f02ea31524c1c06b07b230942b2817515ed1e3e05d82d702120c444fb855d0abe142c89092ad013e01ac2d784c51152102418a82fb0d36191446486150f1e35d46f3955b02ea2bf2454cb81160a05d4618478f80d600c4394878f066e2f24aae900a85af02ec16b925517520e2c319d0951b090b5e05d84c50c8a192c16b45af817601ac1ec84c522a50426262928c817702ec50f8108891f091418b410980d60f642e9845d259e02ee31989db017616bcaac86450ca24af4802950709de021c9e18255149d02ee31989db02121a6c2ae8561259a3c3c98983391422498c96280bb091e410c454806b0822191432884f3013e286c45f8254891f02ec2ae85610c663c3c93181092626284419c92cd0d361af430a848f115300fc9308cf526b5123e2478a0f17b902ee31989db0aba158493192c500d604249898a1108224b3414b869b0062) (ReplayFast.packedGroup 6 0x22963418f5109463f420bcc17b114905de0bc8177190125ae00888e488031d84996840084bf097c74d4447888e0ec24abc1a703520ef405944d789ae394a4aac659245921ce21688732a6922a64548dd092a30fb47ed49398cea4eea04fd3ef2a96027a495c5b70c3123a67c094fd005523462f780149087210c52f48c5943216bc83c8ff2917f552c18b48b983e20c5a458c6911c1615a2457c07f076122b603d936c9157488446148a9a1624882452d3c309e9224e48789110f162462448d089057e1b023a3c0d52139000600087468f5f00043d74887800225aa240c0010901212e0008e7a8fdf00043f744e180021382135c00104d5070e00081c28fb700043ed4847800226a2422c001134520e600088a490430004798481b8002333203cc00100f11fb60008d048d5b0004356430d80020c323dbc00129e11ece00091048d63000435847a58002418a2a5c0010a951e5e00092be8f23000474e478f80023e0a3bdc00124a11d8e00092f28e970004503435d80020d7239dc00128d51cde0008e3885530004154472d800232f238ec00122c51bfe0008e268de300049a4428380020a0a375c001203517ee00085fa8d8b00047de46c380023dba360c00112711ade0008e788d430004a36468b80021bfa32bc0011095194e00088b88ca300043cb464f80022eca0e6c0010399192e000939a8c8b000487b463d800245022ffc0011eed177600094448bab0004a2645d380024daa2e5c0011e15170600091e68b63000478445af8002510a2d4c001277912fe00084be8b0b000483d457f80024d922bac001163515a60008b308ac30004988455f80024c122aec00125f903de00080f68ab7000497f4549800249322a1c00124cd14ae000915c8a3b00048f544bb80022be224bc00123d1124e000914a890b0004242446f8002478a221c0010d6d10c60009032882300048e4440d80023d6a204c0011e690f7e000882087b3000425d4005800200121e5c0011dcd003e000800e876300042ee432b8002195a16bc38114cd0b361d48a3c854333044784297874223fa146c67503ea15d2142c67505de11ba13ec5d10c3109e60af80010db21c0c57d426f8bf214aa12aca5313c1008e01180290886072a118c9f10f2225b2116c91b0447240c13c88f08413045437e4203a4b60a820fec143220507b64a8838912fd0766113822d1bb506fea71898a837304d41898fc0831b041c7c88d108293000409a90bf0d5904e687e8dc8824f19e44954125824a32ec6a4818d1991049665d8db2822b230c1d688f081cb25fc1c3895e81270eb44e9408f8c9e07f2046d0370861022681b89ca80e314dc9a0403585ce00d200ec023003901ae320854880a7049c62e40438bfe16a2020c27d03b100d61d5901c806719a409c4031892e2f5a00ec01d112500562f1872c800300d4000936f002a00d40448000802b00d4000840d20c900060198b8b002a01ac1ec91430baa194c31e927d00a61bd41b880010ec630240498d128003014c2ae80150ba6157c03583d90082450c93e803522a610a409b80db00d2088c02184f70a3a104c000803100e227dc5848b3d26362d72038d2ad0baa49f432983710c7a005437a842901b604dc034822300024b3419583df0522047c6898b3a80a7157400a85d30abe01ac1ec8041228649f401a9153085204dc06d80690446010c27b851d0b22000420486c307be049408f805301ce4c545f7405380d6156c4488b348087005495c4041802a01ac1ec91532286036c01a8429026e01a41118c5b0002005403583d922a600d42e9855d0abe18443f684f717ee14740928b09187100d632585b1002b0054019c03313f2010c01f86450ca2156c2ae93e111a2095445788ab115a164c62d4015802a4b4c02080352439010662f80150c2e00d402084c5002a00cc95e8aad011e014c65695531815014e62f8015098a4af404780530ba6156c2b082d900e2465c26f40718c8a172c38780350baa194c18b82970a8649f40648371077d014e0198718806b00549698015006a185c62f4035806600541e58041098a14d432285cb0ca2156c2ae92bd155a4a9437687190e1e014c1cc839722563e248a2912f27de03f42798035029201c43454053802a174c14684de808300543098c5e802b045400a8041041201ac1ec855b0ac213140dc84570f1e07b437680e5259a44ec1018f1f011a088c17d81bf107e014a0dfc1bf00d507b600a8b1483733bdc00ac041037218f400a84930de1005602080330b96156c376861f2a8e018c0f681b90c8a49c400a82090ac254542ea8e1304620e344aa89db058602741e08c1684633c5453541b98b96115c90e86ed0c3d01060208115943e0ec470340e58baa0a5408a405380d600c462d8bef0e6e3122020c3b10baa039414a8041162a14d4019806b0ab6158438c84c50372079496682031e3e0bec02981bf8b8228444ed8411258a0b5a0dcc5d5052a00cc32285cb0ab615740df89910f6e09bc6898cad11ae3e7c7c4883881cb00cc2e58041162a187426283b10f1e01ac1ec86450c7a0a1438c808d0e1e06e418a92770a860e541188aed117e3e248a284e521122c240728c36837319142e583b1050a18742ea855d0ac20a4c1cc8397228a088407f858480830ec424985610ab60ec42ea82cd052a545401985cb13ea)) (q (ReplayFast.packedGroup 6 0x186c30f842b093e4d8417794290cea1b641dd92e7007e3bf48ec929b002e10ac1778317048a134481a85b721f2225c07c81f50056152c2e98269010900fe3238fac807b4d8400b82ef285217d401e8fb327d20dc404693ef013e176c964870d062e0904171903524a6134430c403d802e3e5c33a85f50db2174c7e6803d0d261bfa01ec0170db217d41b383b1086e174c1779429235200f49db80e90d8900f600b93ef25920c5c074824100560b8c81a81f500c224aa00cca150901005e1bb8fbf007a425400b801902ba4f4c01e90950736015401f813f00b222144e4887e80ab210484a80590a7a14ec459403f80aa228201ec03d007e016c23f405580ae01540e781c510aa210402c953b13ee07141fb853d26c200f401f8cdb205e225443c88710af621821fbc08712ed071601e93612a7627dc01f8139112a222c27e888080b3226c00c83f7002e01640ad805500ae071401e803f08ff13d442a405980b210e4755405b807e00f40d34059807a015402b805907ee016c62b803f06ee069a1fbc84107ee1006816801087ef4a741c686752426486c00c801702ba2ad213bc5ed04ed0d5634384fd12a10a1e2f1873511c909ee35e920682631a242f540f581ea4d4c0ad40a79b4634840be8d56814b456c2168f79047e1a5c2fe9407094a420c098806904f611fc05280a7163109ee25290830262456c34b85fd280e10b47bc823f093601a2135c13b00364d8438985c704f63c8486d91d506ea0044472843d12062d1448c402380461c4c135402389ca10044738fbf003610d430086d915fa1ebc14387a528a2108401183cf2665008e36c801b0f5e1704300843515f2239c20086f115fa0a1c1fb87a528a210842c8849507d6093c7df9081001e4d8409d84f721f214d498b85b7062e480c93a82f326ce13149818ee10fca008c1cd80c9091a0d5416bc91b05ae2afa1aac355097629a455d8f8d275e1ffa25dc67f0d3e13f49a3435590221c7c33f84bb06aa439c1c08a6286ab204476088170fe246ac1aa8a648977204438f8ec1102e1fc447289171fce207c873835487ef1b6434983f709764962200c01b086a180400786d915fa131c272828715ca1002386c5a127ed131e0089361027610f648d832d11d910069b0833f1c99006e1358713003509ae86d843c8037420405588e70db215fc7d193610c022d3c574826b00520784263870d27da4684a2890590802006c182470da7220e5c18b44c7898e1e4c3498ae900223e8c981839b279214d468644c7a10202ac47386d90afe3e8c3008b4f265a1a54a1a81a304d60784252864f09e6131c26184f68a5f13f4251852f17da1cba2fdc96f0351077600888f0827704ec0ee843d0e2628ea21ed081086a180436c87eb0e1a4164843824923261e943b241dda1b61c4c51d813b82763e8c4e9413b95d20774996839b0bf61f3c09d8011146247c429a8b1311d504ee51886d90d2a14ac17884a527c24cb48f88eb90276130421e47cf8d2a12949f0932d0db228949498153029e067c47787cf00222026178852a8bf72884996839b26c2095c51c865915b907765748b031466077429b936115d217ec51c8a2f0cb245cc33e84fd103a209c7ce8809041917ee29b8a29144645cc41187bf2a16239a0eed36114662ba430086d903ba28c421f91f1252614d40a98b031472378c2fd859123f613f45174b0394420e0447845fb8cb20a6c8b988230f5228dc51788f11fd600442c98675146a15cc89693910761077614d8a310ec2436c34986d9087e4a4c0d0814f21364554308879707ee40ec0ee85fa95ff529c3724afd886a0ec257dc67526ce0caa57cc25b07612bbe010936724524d5256ecaef11e10d564a3835515b92bde07486a095d33ed41dd8ae895eb2824517832d152d2ba63b08601286a1e4a573c487007a2232572ca49149f293c48e4ae3a3821ac2527ca49149e2924476463f89e218fc25294b321892b8689786eb09e52b5619f8da295a7247c4898ec312052b2e03d8cea958b34940be8daa957b29847618ab082f346fc0bc4ab5871a4632543d12f09e929ee6a48d5f02e631d48978a7a94fb15149804a7b892e13d253bc66d28b129d61c692128a3b43ec8c086950a39281e50384e9221d29ce897818a94e3150474c94b894df149c0ae4a6d8c7232ba213c0d508ea109a398c73126ed29ae185832a81e703cc9c7832a94ab124c9844a538352069c96182b9057e1042527c37b120529361258f0289af135c72b4a458a9a395a51ec8cf1cb91e6e00888ec8b8f5344909455587421a143fc8f6d0aaa171c2df879b06a92876342913e9437004448f4a15886a17dc82c85610f4a4972508d4c912391f1e06c87c6941f0e9471548cb8a163f72234c46924c61b22460ccd7063a32da3ccc8cb118108ae32c822a8dc314dc17682571e02189c29b81471d763f9440e87990dc23db42dd8fce940f147439949f9800a34623a8c3850ea127de01f906a93eb147408d41f983f21eea4f9c6910c951b5600889148b931b542e445018a6e14024f8c19527d1276e388916a93971c448a748afa1ca22bc05b49a9a7263e94a8e49a38d2219a4252832a8f8707c445844dd8be61684a50420d9eda1c843e192970aa2153c10684dc93271a34388870a91730bc445c4991860e12f43bd49838c1a0ec2371c5e30dc5) (ReplayFast.packedGroup 6 0x5cc73381831d0e4c4c728840b066a08cc1148e2f1c220abc9bc440b882a102c7428deb1d050cd601b8505066914ce48a853302ea3a22299c1c91b6506260c489768a0b041c2824189a25e062c9ab80d10311146655884dd875a28ca255d0951539101e48a8011284a1a5436c89e3146649c49508c03155e298432c8381094a14ac57f82f305e214d4203862287c701fc29941f58cea3b640fa83e285ab0b5412c8295052202540fb803e8123555c9b9809089433a7c481435d8c0217fa101cc1504050ca648783ed12310bde1c88740849b0f8412f41dd892a17dc502905882d70b6412c829281f7029490f40a183920b249d3833f01421fb44678e591aae05ac6d140a1a74e0b2419f81c9118649dc85980a6811f48741c781d501f6151405093c9071a0b2419f808e8203493c0e7408f871a49dc34b866d0dde19241c786d713b2143408084c90b4e009400f808f03ba118c3088617049a1c1a0eed3092662069a050c38d0022245440b86f70a8a0b2407d81d5071e1b5c9e48699002223942f994d903ba44348e891dd05c6324419480a106b2069c75083b081f7151436b866d01f60cac17a835d06ae0bdc0ea838d0dde040440f805d2586211c0594329a3a24774050944681f71b5c07d8817071a00440ea88e5122a0e3c252854505921cb40eec01112260cfc47a81dd087a396472b8d5717da146446d83290bc2245a17bc4ab05ee0caa07dc38d071e19b440b81d50dae20ac19587350a8a004436b866d0656129447288f507360ddc25084dd122a0b2485a88f90042244c2bf909107d2243c30986070c2251cca258463261201e499880fa90570e341c782f511f1207e93b83cb0349205e1c6801110274214389891e9023006c48f44359b9e3e6c6d54363886a19420e2c36303891ffe2d5861c8eeb48948878dc88e1f1dd4032870e87cb10c438e861e82b305641f247eda37e2a1a3f5c54d1d690a261448da28fcb17443828dc48e3b035438e42cb87121b8a04fc5f9278a0bbc33a82630dba003c16c914d276a423c04f81c3264e0cac5a382c2854b1fc43b485f70bce09441d5820b103e0a942c882cb0c3902961fd80a48f9f2b7c6cc80c519011f162e880d508111f0e176834c8aaf01a424943798a6e19641bc40f58aae177ca794017802e03d23dac01715f51ebe00b8aee84bf005c12f479d802e23a23ccc01711611e4e00b87c28407005c1014285802e0a123bac017116d1d9600b89aa8e7f005c4e34735802e2f622d6c0170b591cbe00b94848e57005c9974729802e364a387c01723ed1c3600b92288e0f005c81a435d802e0d7237fc01725210b7e00b82de85ab005c16a46c5802e35da344c0170f89199e00b917a8c7b005c44645eb802e3f0a1f1c01707c5170600b8ad08af7005c4154561802e2d8a088c0170221146e00b929a89af005c8f744c7802e4f3a25dc0170a35126e00b93a488ff005c31e440d802e4912203c01727810fde00b936687cb005c9b143c5802e1ed21dac0171e810ece00b8eee86ef005c8704351802e437a117c0172335084e00b8e0a8397005c20641c5802e39ba0e1c0171eb1043600b8812813f005c7c0408d802e3d8a034c0171ebd016600b8f8a80a7005c0e5402b802e00aa01fc01700d100f6029803f228a17d47c4803d0e261c5436c8059011a005c2b484a721c212ac2bf83b11ebe0724457904927564ecc27a93e90f32072427a89770e5a12f449d841119ed023600b805900a600fc8a285f50e1e15a47c486750db24ee404685b10afe0ec4457843b16a23e2c37f821303924ecc27a872d01fe12f44bb90351275023600b867504d2099c002802a80b300fc17786d90a55014e01f85f51f120bbc33a86d90a5627d201fc017011a00fc01e870321c61a4c34a8793212a016417782fb069217d436c86f724c2131407f84cd013e00a492d826720924f442028311062a1fb40bd89fb03c6014c30e842f25223bd2029d4730c264e0c14d840723ae263c5cb81c300a635d40868729038a1dd41da410d907a199c6cf405380a608bc12483b50f3a1cfc08684d724da0b3e6788e3c83872e5c4c781c3045e092418d8289948a3952124ce870a9a3a12117c0531a4234a41d9879d0e5608bc1198d14838b364463d82ce838736cc07ccda30636344204fc01701fa02140e185610c3a47647e1408d807e425402c803d0e061a542fa86d9019225dc0e493d124c203f4042818b0df611ba042c017099a03f47ff403f807a1c0c87186930d2a1e4c02c87130e2a19d42fa86d906a200fc8ee8085078a2192042c07918e5016e47f853711ed00fe00b909521c6191c177867509a60fa41f280fd007e37141d89411062a10ec7af815d03c603249c18f7d1275016601e86930d2a191c36c8495093a100c02c801708a6112442583d704d2099c1444059893a1a543498495080600f432387150cea17d436c803f088e2c7c269403f802e09a413380fd1f8500f62fa86d9007a00fc84b87071f2e3ea41ac83b1088e112458f8a6c807f00f41c585f50c3e1864124803f01ba3ec4171403f9f5217d430c803f085a187c01e838b1f2e0ee49f793610a2900fe665803e80af1b6434a852a807f17d430f8619049200f41c58f97077625dc7d483b906b6464c9f7811909e900f601e8fa9007d01562e9815c807f3e5c00b85f520b2))) (q (q (ReplayFast.packedGroup 6 0x208c3be811111e223b433082e7087a1d4417f81e51d92245a088c2870a6a23b41b188f105ce044425d891682231a342c38b5b0b220c9c38a917880d7044448a85450a6a08344a6806b1222076c4a4867d09fa0a5c461801b124e19cc4a88fdb0fa2251c1f587a929b2509c4a185910cb63faa14bc4a3121a238c129829683b701ac48884a30a8a083448688e304a614d40ed88c3052f3c0447f41db82221514106894d0d1a01ac48888e30da614d400d8927086619cc3e992090e2a250c3848f9511c901ae2a2820d121a04444a6853f00d6249c00d88c302be07240a3905b1a9101ae2a28d13086612942a2820d121a238c1298111129a1b6429a82970bc2250c2fa867107d2424476492570c9e01ac0ed82e506120bcc034837f1cfe0ec446186110ede50943a54297921a238c29a829711fd0dfe7e78fe322910a5e219829711863f3c7f18cc2852f509447285f10b920e5c603420d8222240c1f6894b07da240c14b89150a6a235c2f1837f0a02244425185070cb245cc33e84fd104e2c8c176820c8a0f244448a8507124914060ea88c304a60dfc2f1942511ca140431889248a035094472865922e62bfc412940911e511c632c83792466164484890ba87db4d841b1c111123d0a5e48185350222235c48a81d51022230a0eac25306fe051c779850106a63db431488270dd10446088890306c623c414b8915050e14d41f6847111b215cc85d81d5137911c67b5920921750fb614b92090a6a245414388f106c6178c48b81d58d0a197c50e913119820eb409f81d511850d8e29f8912852f0a1c08889150a7e14d414b88d306c6239447b85e3205623bc36e82630afe23ca1b1c5ef11fa196480b94dc852f2454143853f0a6a1a1414b88d511ba238432c8ebd1eaa04fc1f682630bf20d8c2bd88d906e20dd476943ed91ca33047c28a1d106642ec3f8909129b2164446f42978d0a0a1c29f85350bc60a5c4728cc11f0a20bc38f90e7226a189432c8eb712662504219857312490a5e29f89130a6a14fc48a8111050e178c14b83ad11860fb448d8685050e14d432c9131027e07521f6c9072056513c4824297922a0fb414b890a87db457c4994297a056457c1b18924850f151448e4111922a151429f8111126a238c29a8287052e00344178ec1274623fa14bc54502220a5a143c5450692344a088c3490a8a14d40888d1303bf0e841768685135104461f68915069214fc2a2853511ee30f446188f311a6077c143918908d620744888eb302223f2c47d446b8d06128c869881d0dce16e42dd90bc87db14fc2a2853507da23dc1a481df1da50fb62f68f4f11ad04c67e588330fe21a0409882050c0a23920dfc08f014106ce9b081b3037e11c44ce41bf837e06cc9b085ed07da163c39e83eb11490fb62f683ed114906fe0d993610dde26740df85ed0d0610cc39e83eb217a53ac2a3846a8ddf06cc9b084718a6e19cc7b6882700e2533c9048996836713542329361131a41fc417871f036606fe2c781bf118506ce4c5873d219640e44c381b321cd06fe9b0920908e21bbc0df899c8ddf1bbc4c689970bbe197c42446ef80e23f2ca4989868b1f266c4c48071133116362c793ad0b19079e0f38b2f02d5102633a86ee816b02d42fb8408844f3844717829f19dd066e596819a83bf077c113470f8cea1c3a394c0290f5d1a2e24a87628bfb2f3439d45ad84624062112c6710449165e32e859682b3196c7b9408d811a056228ec6d90a39039600880e48b2b12e440d44e9886e4812203c4070191121e2ec87c4814b456c7bc823f07f602942fe84870576086434b900100ba4bc2258c2991029108e2118cca87cf1a2c2a543b39182339a1c0c2b312ed0b562888513007d089e47788ff06fe234a112c3e70b5a3b620efc1df070226ba0efc9a5071228aa0cdc3b30ac21b2a078c0f103bd01e686e80788233044c08c84b101e2193a090c1210eb2314c24b4121844a02ec8d782270eb208940cd812105a9126e49d879720190b56984801121c619d403980cf01ce0c2c93084a509d2193c24d8729025a08449db422782423a22112c121044e06a20cdc759261204848c2819b092e1b6c1188b6483371d64112819a844f1d64112c0cf24f1066e0cd80110eb24c240909185044a36c20cdc0110eb24c2409091850362066c112c1a92612033c930812b094a089416a92c3265a04b2112c0670a12126a0cdcd6502d23992090c759261201cc067881f0022066c0d193e9100a0f043ac881f033646f43ac881f0336068c41580ad14a6477c15882bb05364c2413685951c3e34ec00882fb044e365c6db8dc11afa103c066822502420c446d0422780220bec6ce811f107a089c77d91991bf120f66ef8e3b18a238ca415c759103e066c8d7481f9dfe125a40bc4c909e1201601189568d8311dc36087c50abd1d6667b8133226d1cd6252864e86671a4483342298abe4b0a0e9c22903a60bf4402875906651cb684a8f3c8d3303244bb45ff85e60c5a2d3cc0116f63b3c5fe457387d215ca00ac8fb1202234c2f380148ae74beca18452b9c3a33e469c8e411176395a274c4e90a5514ce0ce912e8a0b12142b9440b81b600fa19ac977036725d429b897e831306245e68977225e07240d981b58306125c65241b3839244bc0c4869b12ee24546948533098a36cc01681b50366) (ReplayFast.packedGroup 6 0xc8c19a8b1f0d4e1abc0fd82a1062d0cd61dd93db05de19d436e87c90d2246a437a81e30e320c4c150811686470c1426486dd05de12e40a681510cea00ac19184e1112d0c8e18284c90dba0bbc0e68367163e1a9c3579039117e07ea182d36f27b60bbc36e83711f66176c13481cd01fa13249c7863d1032069a180c247148507ee177936f0dba073458f86af03f50b2666580c8848318840e686ab1a5507ee08b82ef062e0eec00581f72932115c383813715b1045e177837102a21b746a380e9062e140433a811703f64edc0fb94990f2600ac109832b0d2e090422a8457112e13847f442418c4234ac2db83f109e1045e72381171cfe0bbc7b283170a020edc1dd800b208e0dc409f8d470592239412088f08593391c8bb856305920e244dc89a7138a26d429d86851ed244c2164c9eb147609061d9829f1c45045e177831703424fa41b8800b208e09048c9400b85de0edc1dd800b11ca045c0d082c880170bbc18b83b70542391c280817b1cfe0c041b893d51a8e06540d08c83098a198c0058173193231b464688bb18d10c0617783170dba17441b383e7143e09fa08bc2ef062e0edc15085010cea0eec08b830105930dc47d982c88603391c0bd8e7f27aa065446b88f104e645841d98c990a0e3232164c2ef062e0a84aa285912a2a51a448f88f11e92246208bc6dd033e04ac073811706e23ecc2a185db04d255142b7863c85430384908423b9cfe344c99f82ef1186071c89782a1047637149e2848711390a861b888c704c6121a11dce7f1a2644bc0e388c327aa08ec045922084770d6c73f8e4711ae09cc65842258e32344c73f41b3872e39fa0a4c4a1123d040e150891e81cb004400c40d9828629ea050c019155a028406c840725ed03662008914814300645568aaf0cb2101c558867925ee02844f18301153a036409f89150a7644c206cc019155a101c97b8aaf0142278ca0786d4814302848f98a9c81432ac432c8a331f0a20bc38f8915002214eca9290e713763b2c554401981b201f4050909512ea06cc334810312e6538c4b880e50bd2318400c40e5820625cc84a897500fa06cc06c871712ee25fc072846a820742544ba807d0366230c06c84a50d22052438b897f0b1e3b4c392810312e105260d98691094a19a4834883b18c205220d9c07d12fa0364050909512ea06cc4b990e912fe27542a28ea2836701f44be867901b21bdc84a8975036625fc32c9131027e16b411d8719044908ee4bf88c300fa42544ba886b27d225ec0f687b8836706cc03e86f7124645dc112c33f147906ce0e4897701b201f437b80a1124640b4461833f119e39646d182890dda115c7268173192d040e7eb8fcb12f50366461909512ea14e44bb407d930201f41a7897e80fb01f406c897280fb01f44b8909512ea25dc36f83350d2a12940d9895f0142230c2c79289104620743c08f9d208218b431a822509e64f8c081839b12ca233c19142258d2a12943348715207a1cdc73f41b3a6c225f44bb822512e6129434a856903664f8a112d095044a25d20d9c96d073642544ba86750e6a0b9488888c280fb03644b984a50d2a4cb484380a109e613bc1fa8715014225dc36c84950afe0c1484080bb00fa0a243da88ce81b325dc84a897526c208944be40a192ee4254050833512fe25d406c898111860394235926b0e4a25cc4b88fcb094a15ca072c8c3224a07b407293e921c604fc1cd90c0814342544ba80d913021b5c2a2921d059225f44618539014235bc13b815f06c215fc4b840a1827e02842d6405581d2015206cc0d9098a29da06cd09512ea25fc0d98979097625f406c8973044b107c2c8837881b306cc4bc80d90a1a127c3b241b381b2122484a833512fe13ec4ba907d299d03664bf909512ea03642c881b312f2177c32f94cf10461ea411289731fd648cc4be89710e2a1aac2404225a12a25fc0d989790bbe03642c8833509f6142c4be858712a906ce06c8591212a0cd44bf84fb12ea12ec2d0897d12f60de433d897323f6129434a858e81b303644bc867109923b6206cc97f036625cc285897d0cb2143484a83350bea089427d897510a621442ef94cf1046207441387a91f3a1c840ac897b22b644a44b884331e7214842a8854f0c5a04fc0d889950916255430e859b047603649749116836725fc84a841f12fa1c540d9868d090225c220fd09512ea0de48488979299e164c411897b0f7e542ca134225a12a25d403080650a1210a42168511044a25cc4bb897d12f2107c863873912f625fc2c98378883f230c2848973212a25d44bb8981083e14e4a7188e712e112062858c610a261444334925f0d1248f4240459f83da230a2c7c8c301ca15a489245878cfe25922b9c0fb12f5151e2b2859e8a4b11941ff953c8797097429293e906e2190436e8649079514962929499032a1cb2292d49901ae4612122c2450dba15a4571450791760a7c636817311c914069ed91ba82ef41c40bb8cea884b3c3c78680eb06d90fb6212842d1af506ae0d5812512ed0dfe92d8c4286c704dc78a8525233e22fa184c1671ba90bfe0bd8a86849309246d940d78ef203a406b807521c61f8a15ec91f1126239214bc12d05790a1e18384be841b425448941e58616268a0edc5e1267904461cb803d073101ae29f891306c601ac01e88d7050e22f44768535224e)) (q (ReplayFast.packedGroup 6 0x35fc03988191b7a36ac06080131b3201346d18f11063a3624403855e83a32e3406180cb0f9e0964225848481971854061404fa6123202009c051009e1e1c3c487ab0eaa07ac8cc81d1002636241f785770435030e8d686131ba9030617e81351b4501e603c80c11b86031c64040c18196030c654407980f202f496185f7056902f605e8dc30182332215ac079235a02e41f380cb017a310415a43e780f246b405c8b8d1b86030466482b5a5864fb41408afc80f346b405c83e7019603040638b8d1992320415a807887cf370c05e80c3195246b415a8c41017201e616c807887670c4c6bf436f834e230a079c0e701e50d9e33a8a6a859f0b3c6cc42e181ee29bc2b4412586de04947898248824b1b5c49d8ccb0dda0dbc1b382e1092e0e6c092801886df0dbc1d98bb504910ece66580190e2e0eca166c3af0599024e04989ec876756142fc927e86df174449d8ccb0dda180438887050fca3e7c19f836f0512428c4678531297e1e521b3c93b19961bb490d815e864717f41b3838085c312342b6832305c10e062e98c4707610d1635381cc86734ba46b64335836e3522191c54d02d235aa182ce631b5e05a46b142e18de6123216fc5351fde24fa109c21309dd09066b38f8f1ccd07e6222802a83731f7486b4177a1763daa08bc9ed1ef6279c8b786fd1f3227a434189dd1fae277a033c6070761010618b824b1271007607f82ef00160104310806703720074177800b208e0dc43108b9f1d96187c9ba9467211e17cc26880750b6e03f4210863c803b002c08b801c80cf019c02f81f8822f0bbc00580410c424ac409b81f900be132426281171572118a08bc2ef0016010431092b1026e07e402f904706e237148e684c503722e7c0bb93352672002c0209047022e37120fcc03f0a36123a0bbd093070222ac79e81768373002c020861f0016010431085a50b660bbc82383711b8a17dc0dc8bb5033e1b3416441b980160bbc31085b529d21b741204041801606e40e3804104fa37140fc8bb501920b24121c4c5056507e60058619008306e436e80ff038e002c17784d70b560b740208dc526c20f1c16486ab0399010617786dd06ee01043568316838f0bbc36e89a2837306e426281b9026e45dc00581c71cfe0acc28482df1959071e0dc813700160fb428a41b980160bbc0dc8dc7122a071c9f4837118de09a492e41c7801606e46e3891505de0c0435c8af3127106e61778301038e06e449c41c780160bbc18b81c703e20a2c042401da2ee007473f41c79cfe002c8bb801d999632b2005c24322ee00f400582ef0cea1b740e393db003a07e41b8815508ae125422484530a920ec42428ed9052a17cc0f741f9803a14d40e393db048645dc01e800b03f21b742e8826904ba0c142a582e104fe0d9c930868b03590b8617095851236247446b81030cb2518a182c5d109b5071e00c8243038e002c9e19221057b1b7483c80d50bba02d200ec00b143e00f400e8ad8848700f419c409fa4420cd2005c2ef0cea1cd4005832301fe1b7404f8549276a07dc383409f8486002c76582ef06460dc46e280ff03f200742e78083057a0c5c07481f7013e0f1c0cf830503e246ec90594ec857b4a541a2424380160c8c36e860b0c2e104414a400b893e002c121801d05de0c8c1b880ff201e1b7491d82bc84871b741918dc5176a0ec2005c33922ee0bbc19183711b8a03fc00e86750dba067c0ca93d509e248ec20e86531cfe002c83b803f195a090c125900d196214143ad84cd11ae05cc6dd8c791bad0ce636e832303f219d438c884b0de90cd62cf8e7e853b22d466a829d19b90c8e17780ff03f20c8c38c83352a8a0ecc383433585de038418091b8864719d496a4305a37644a415ed07709e108ee38a8be683f303fc00e86750e0e0ce42da86cb1fba1c540fc8a1f0a7e2b620fdc2bd11e107e63838339003a19d42da8fdd05de0c14828830128a207ec13186cb0e2a0c5c0fb81f90e8207be11d81ef151629fc5468a8117c62a120f7c1ef151e2a6c54c90bb205507be0f7832313da2b0c6da8aa68647113c417871f066a0c8c4f089e5299e27aa19aca31146a533c51d432387561e2c55d8aa1156642ec32f8a1c847728cc55889e315562a0c3c58a9083f716d400e83390d96019c02f872905de1b741b8879701d201a20f7c99f134e27144da878b137d007600e842905de19d436e813703f607bc191803f01b62c7c26480fd09c21cd4a4c833504760dc219ac5db04d2099c31e432385de04dc0fd81ef0cea1b7419185db04d2099c19a83628767092c247436381fa132431e43358852138428a432385de04dc0fd81ef085219d419187350a290c8e00e8fbb05de0c1409b81fb03de007436e85f904c650a416190ed20f216bc11d4305847a08e418b423ba3fa131433a93d50dea1c6473f8c83047507ee180856083df0a8417786af062e1a9c2b886ab0d1a07ec09b801d2a8a52741b880e9176a0f1c161807b0e8e02c475281ef09922b9a150c2ef0dba07320fdc2ef0dba438c6e293c5039a1abc35586a7062e0a84aa2401d85de19d436e93db03f6438c6e291230406176c1348155026e0734264801d1032138418286ab20721a9caa286af06c50c169a7901083f70c141b38429026e07ec16f93b5052a07dc20541fb8dba0bbc0e68305098a04dc1b3814d27b6) (q (ReplayFast.packedGroup 6 0xbdc3cd414180a205041178a7d002206fc135838f03e605846d9426b8e82004a0f9c01102824a2a0f4c1a90185050600987112132004c388868d1396276c0a08011077e1c2a0e5c983052905060288f2111d9049630581248027425400981cb243a0e441c78011039206fc0af8141212a48741c78013072200440af81bf039224bc6a441418022425413581e9140625840a08d48839719ac0e5921d0a8a3b241f4828f03e6170463984d28027246c009822f94fa23b20e5ca7d045e072c53e86410c92195436b8ae084634eac0ae80ef0f95072e53e8231039508a636b8228846329f400881bf0392425436b89a3046227fc484826b8a7215146e74231867e06fc0e48da2845f01443cd42298cca1a441954223a7d205443cc421780a228320e5c05111d9024e166809282c305844ae41bf80a22eea0b0c161036b014450b416f875a01444fe4161874e28020a5d4710e3104c64218aa68213040ca078148819719d487181cb27d102fe1ce82ed04ae1c8c3c282a71e8e0c8419280bf04660b4a047c2d10eee1672028c01305f601442be8aad1582246c0088019011e2a242f690951546050c90c8f6d106a3bc451c408fa96e004c2be8aad12360bec0088019039217dc0db82291545014617d86d700a2023c332868d0e2227e4065408f8296014437b801305f62ab448d8011046201f40e4815f066901460a5805103921bdc03e80130e264d84551891b0286171c7cb9101066a2ab2028c01305f600441dd903d123500d6251867d0ab218dc42e401385f6004c008891500a20bec00980350022244433e84fd029629dc389826b122614d44878fdb21b60ca2028d23f006b042402882fb0026004432e869b2166244c11188f1011e19b409f814d02c220c43be8035121e09dc29a82ac806b0bec0098011122a1a6c084867921661974028822311e2023c0a6816110621ea435184fd12224e5c2c8878122b624642c980350262245c47283eb1e9a162c30241618dae54e47c28fcb121e239448c860504c6085c117410985f6286c009405185f6004c008869b00a20cfc859822302aa517420686ed1cb9014617d801300221a6c116805105f6004c008891109fa1a6c48f865d296e243c2f690b311e20584660816e80a30bec36a8013a12a48741ba834f00260bec84286ed00a206fc88081c9122a25dc36b8a9d156213740fe8e8902ea49dc0da4051a43a0dd41a7801312ee2af454e401382121a6c17d90b305f6004c0e4871310c617d40a582810d361b5c19f8f9707ca44040288d568503230c084c0130dee01f408481b703920bec0098dcf0502150408a4281836e072434d85410b8e1bb414e850306b63e5a084c53514ee004e009809a80ab06dc6d540138026042400c869b05f642cc0e481b714e20452009c1090d360bec02a8013071e486c4ff401382120cc4197801903920d1c0db90b900260a046e4869d09fe374c30986111b32108c1c1885910ae402a140c2fb0392131492a87ec8213006434d82fb039204240db8ad4822b057c2d68d488213006408a890302120ba48b7882f1d820a04a6d8ad285031504a5c828129a9045634d82fb216619b402a86790cba045437c88310efa244c2a082ac822b01542f385ef0bda239413189131232170c4874055803219e434d82fb0392015418085bf0bde17b418c811505fa20c48ab88f0822b14d44728263067e045472e90eb0dda04fca46890e8603015400c81c905f60c0418cc1b729ce3c3c6d14301a9ba20c42a282fd80aa19743be866d055b1bd41ba93eb11e1015600c81c9065a0ab44788517003206dc85c94e71d9a1a7402a86071ba50ab60e485170bca23c40db8229a9ce015636b805483d308a452f81e9239e26e214ec33f13fe368a0f4caa3055a2a9c54f81e9067e27fc51890ad15420a7417e85910b110bf654785f322523cac6f4429d953a13f488d829d00310ab654f826d154627fc51882e705fa164c156869315410bf6389877f06ea218a156ca9f154616442c98aa10e9e200439c903b01c20ab2114c349067e27fc4898011045207240af85ad1a850ad64c289b2853b0044489428b860224e2140c3751d61092e3d4877d272e4f642cb4229803206dc54e42278c424e1430f80290b01086e343895083d714ec0a190a1252d074e1d18a208367344c0d941d19c3237520c8c1a71db616120c5c6e50dce189c31485bd0a460d4a0bfc5cf09b5032e20487b0818f064440540c383160062060c29d044d02e600890b280f30c3c88581e280a333940bf8da2809b13d41b74013809a02f406091ad00260a2c98440138182013405e8073235a004c02880b9171a35fc9848dcb092e09b41408dab00f2368c17e879b0bfe0c5c17883f7207e01a41e48d890aba4664059875308ca156c3d58dbd2a660fba03cc079009b030c66480bf009a3662061c0c1018e030c0608b8d0822030c0608b8d0bb62952063c0732586206447340c381822e342e885f9045103063e78c81018e370c026c6171ba9004e00980cb1b321f3c05f93091991004e0618013199202fc30a8d98802709b4061804d171a032c3e781d125864b8423b84730de21f6c6bf80131b56366411f824b1b12368c0e9831d063234440d18db28027030c21580b90a36032c3e780c303a24b0c23b8b8d08e61bc43ed826d08562ae40958d1108ca) (ReplayFast.packedGroup 6 0x3ac71480cd046a02cc17c877b0c9620e46918037024618742fb85f309963fb47048e5f0af2223c3cf40b39cd239843f98459005200842d885f70be602cc88583ff19d238240638e5f08ce27ba075c7f308b21cba06fc45900a61af47e2824701d6037c12d826081d7004c02986bd1f8a42ac097811d0fe604342ed85d115ca1c5436d86a90d6a1afc07b84b50ef603ac1e0812d1bc21d0c7308e631ab2369c13687a50a9a222464d40eb8bb60aa41558743034a25dc8188e6110d2398a06fc24708b21b6c17c877b0966097c015826505c5014e38a86db0d521ad435f860b08720ec422c80eb01be014c7dc814f02a6476c56c94890c89014e305843901be1b6c1d8815504d2099c02940df8026182c21c80df15ca003c99f40df8e2a037c81883c31ccd037e00986bf01d61c5406f8ad90a6a1ad435486db1072182c21c83b10c2e0c9c00785dd04d2099c15e91a7078e43343dd9481018e00ac259877b05ca0da43a1895312b2253c5ad895a81d71b6c305843907621aa435a89f303c203ac0e2842481d703ac17c40b7900602dc25683e2832b05ec539417780260b7a0b6c3d5096a07e20a2c0131a2505060098aae8263004c55f412580260e6208ad18921ce45cc4de92091359039687193e90716065400e409f85160a62026c0e50bba10ec2fc82630b622d0c2bd86dd082204541db871d00260edc13186dd039201349d98371229a00ac077809e809b004c0e4910119ee013448a900d140e1ccc33a802503ce0e6208aca1f002617742fc82630b6210ec24e86dd082215ec1b990a515b60f34034849f022a186c1608d33119a03fc1cc4115802613dc2fc857b04c60dcc24e90a50b62177421d86dd08222b6c1e6811505b21adc1cc83150ccd04560d6820702561bfa07dc01317f224a429b892c81cb17e422d84630c3e2864a7f409b802606ca028c01300220e545278e7e809f1a3c9a683d30ad100c600981ee804f3ee400993e90dba0bbc4d18027281e032429a806b009e01441818a8b154a2b0c4e189eb001a09442f788330ed200c424a85a50d1e412a028c6dd05de268c01380c927d2503c29a806b009e00c4347856906a20ddca0f8375151a2a042358a7e8063004c90486dd05de268c0f7857f00620ddc35894510f661392018c5f70061013e9048013009e01445528aa713722a7c34185ed0712076a028c01301c63db4413805115862adc4e2865f2a490146009807106061fe2027c01315322a6c0bb8a8e804f4fa403586dd05de268c29a81c90032014402780271522140c5474051a7d24bec272404f9502140c54140278026009c5528aa713721a0c2f690f2804f050ca7183351561006e27a801880270d3c028869b009e05ec050809b0a8a006c02780110cea009c00986d70cde33dc96f9309108a0c2c0d380f31275026e027801b0022425436b854508124e9c31980e90d42182c8e9404fa12a013c0df809b205a057a04dc01b0032009c2a287ec809f009c00d80130032026c6a487ed0a6a10d417f816d009d026e84a802701ca045404d902d028103960139095042e40b408a409ba12a006c0138dd50dae14e46e784c501d2049437d8380804f009c04d8050804f006c0e480e5002240b40d880510026425409889b114be14e40138a5d094a288407d84fb03ba29947e58833106a1c842a98489028a296c83082a5015a275a0a2c01b212a0724008902d14be14e433a91d7028a09da0eec051003607240728131002240b40d8909514be14e40138a5d094a03ec27d86d70d2e48ec8db84ef05e60bc408783f9039e10ec2a2924e81f7006c84a81c9002240b452f853903623b3487a85e701f6296a013c679094613f40134145827e15143c181210a4903ee07d8a64826307240bd80510d360282072c01b002615149e481c90022480484a80e506fa0144228902d0d3604cc15a8a3f146a04c408082530bda178431540e580a2006c0e48011205a05ec34d80130a8a4f24050801b028a1a6c29c82770b890146072857d00a21c4c560405180a2151420441b58d22142c387416f80ba01841cd812d0bf21bfc89c4031a0b200c40ee40e58afa0144072902d14cd039655690951546006c2aa8a3880a30144072801a80a305bc02881b526c2284a0b7c01b002206fc0e4909500a20504509874106ea05bc0fe401b9026014437b801b0026244447684a50fb208a4116806b274d050684a80511415006e00d805111da050490e838d0291006e389909512260144476814107362454009840922ee14d448181f31fc22464343822f123613f44a8890f00363fe2117c39b132507ce02888ed028245dc0a44141a12a244c0a0805111da1f640f9822f12064e9c1c6836d0a6a289a117c22f0692421438b822c845f01444768675002601aca2c41f383e601444768675122a1f5c7b68f430ff2247c9098375071a240c3e188f083e7004c46b805111da094c12889031fce23941c690a48283004c0a0805111da235c035921d274e0dd448194ad11e105863608890828342544898141123e0144476867514ea014447686750026128c84a89030b5a006c1de890f11ca23c40b0853520821f5c7a187e706ea484a0b0c05111da19d4a2c4141828214d453b891e82830504251851f0fae3d0c009890311ae159c4784141923e0144a8788ec802705040e4801300a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5c06d803f0e1a04dc31d411d8cea09bc20e82590bf216bc20883d102d60ff418788ca823303e438a891e822b03e438a8111923e051448188f1295a235a083c2d904b20a440fb8675229a169439e826f083a036c38692e5007d02fe0d8810704da1a6c48188f102220dec11485ef0d0a3e1441b80bf040a082c828891882231f9c7a18829106e41547c292091289041e0a48903028a041c088890111a2234a088c7e71e8620dc7c2891e820f04b40df81b30bde51ea07cc09b26c209b448180f911ca095c34d8a0f036223c448f86851f0a17bc6268833106e1da405f904d0416246207ccc610bf2026c16c8a190b5e096415a84890822453405986c303e205b42b8949f297a02642af839b26c2052a075c2fb0539038e0dd882f06f618bc7e98ec480fb003c8a2405b84a20d043b34035a08e3e1c13e400f8d2a003c34c817b001e1a543248639039200d402d811902363e4402e801f22e202bc0d5405b801e00d402d80eb1466041c0bd81c90db234a468883a9030e278c65a84970c06044201ac0eb001e28cc0838693155605ec0e480350d2a1c0c1dc89e304164984a9788a91a363c1c69a405b8d26003c5558a3302f603ac34a864928520dac88c824b13c500d601a868d001e2ab407586930cee016c0a08a33155644543de880f0d3e05642c1405b801e12aa01ac00f0d2a1a62007c0eb0d2600d4007807d01c603e446188fb167e2ba402d88f7043623ca07cc131006a003c03e80f881c705ec07c407d806a01f44d380eb0d1a1a5427e88fd023a0e2429e8115103a3e7407190951495038e27e811d0a7a038c94b8a41028604ec49b407d806a03ac346807d09fa28e203ec035001e01f407cc8f1039244244b2407d81d61a4c3468b3f15d20a9402d88f711e623ec1aa88fc801f00d4075869309f603e40078b3f15d20a9402d88f711e6086c47d400f8c9203e4346869523ba419403e813d04ba13ec01a80eb221e17d4007818d0e06438c1b9896511e214f40db8dcf1b4614a43e689fe831b3e5c1dc88a912c903e601a89a70d1a03ac03e80f912ca28e4478853d0372462a07cc03500fa13ec0758693167e2ba498f8a371462086c516407d83c200d601a86cf01d61a4c346869501f213f40c6807d034a2cfc1dd8ae921c60cfc21e88ed0a5e395c4988921203e50020d2c07d01d603e427e868d0d2a230c1608107027a443c690803d2165063607580f909fa00d434a807d031a230c160910f212a01ac98f9240831b01f407580f909fa00d434986950c8e2cfc1dd8ae9263e01ac751901f022213a4101407d81d603e434a86f7026213f40e4807d036e1dd207cc1c5034a06bc29a803501d61a344e0918b103a3e7407c8b3f15d22a8ca6f8a8881f307140d280350d1a27041c485e301f203ac34a81c912fa06340db81eb1baa2a8c38184c6838b03ac34686950c92097448d82a5039225f40c681b71baa1c0c1b941af835e00d4346891b0a7a0a940e484d912f906be01a868d034a14f44e08389022239da0d2c68d123505f693081ae81f300d432c868d0cc200f4509403581d61a4c3468695059a1c0c07c8b3f15d2076c01e833f0f3600440cc82e70cba06940e2817d17e200d20edc68d03b604c601e801081f307240fe8db3026213f46e4813d221e03e2166cf97077607240fe8dd485831a5431c88c3020e3a9c69c87030a3a3e446508d6c854b0eec8718010831b06dc0c6424ba996345a075c0eb0d2a2a4207dc2a521460dca075c6950582192407589df022250a2075c0eb0d2a0b044db868d152e19643498a95145e18e407d83750dc6209441187f127622a4c125803d141103ee34a82c101d60b4c34a8a2f0d262a54105829b058226dc07586490e060daca6582cd00322cfc57480fb151e18c453f42cd87520b3470442d3936e39fc166c38912210b0607586950d1a2a5c3498a95145e192431c825d0582277c10582cd21e21c0c78e8e22859b0dd41c58a0912224a2429e88232446092c54942c18d2a1b641dc90e3122200447f984970c0503ae34a80ea856b17e412c8a19082205aa156c6dd10110aae29e918a855327c487142a78bb20a4c0f942a584c6439214ec26b1205044e0d18112829723c44878913123e1a14219846c800b0014354814a85330f0c2ee83c6851f07cc0a2848c85172b146af414b860e0f7a009c013029504460098110844b004c11242818026273a13bc0132655016e009805a84d7004c508426980262b920ccc0130331099e00982d683db004c0f6426580262922130c0130c45097e0098cac84b7004c7c6425380264cfa123c013225508d6009911e845f004c576422d80262b1a114c0132a09085e009941083fb004c82d41f980261c620f9c013072d07be00989c283cf004c44c41e1802628ea0eec01313d5076e0098948838b004c49a41bf8026238a0d9c01311fd06c6009891c834b004c4a3417d8026249a0a9c01314a1053e0098aea825b004c4a64123802629e208ec01314b104360098acc81d7004c54c40df80262732002c6a901be0014075835707bd03ae06f80052626131a06fc013072a0012066cc8118d605f463a40c7818a4092059c0130729014e565815a800b3c3c20686db0d52014c35a800480a7037c3db801301be2b943f980530e2a1b6c35486b50d7e1af434d83c1025a39847348e63082a) (ReplayFast.packedGroup 6 0x12c02482fb004a026400382c51a9a05a46f64099804a0adc930803900b602a427d80e7011e0abc136930904e9009615b926105f6026427684eb00b650940d18051033a0d9c60c802516d1026601c805b015213ec15b80e724c2023c031829b008a011c025803b1bee001c138826d0279023e77c81d70d2e0fe4109406f81b221dc43783a1113d019679682150835018e01c82b70346016c1578051033a00ec71b8e2f1aaa02ac9304051856e065c01d8dbd0072016c1578d9901460a6c004804500960124031823d025e293420d8dd31b720b443b887a300a21a6c1a183dd0aca0eca028c04500920b443b887a700960144037859c80c70adc0cb801f007636f4a988dc90072016c1578d990536068c0ce8045009601246d1809900ca018c0878f051e4615dc6e9869d011d026615b8197003e00ec6de95311b9200e402d82af01460114025804901310146022804900a102666cc829b0132085411f82391e5a374c6bf8db90d3a0146168877700a102666cc8f030836374c6dc869d05a21dc43d3859d00a201be2bb8ef91afd016e04c801f25860adc0d1819d00721b443b0805b00de02da02dc0392376026400f92c3056e068c0cb819d02f6011c01d8e831ace30646528df12a62016c71782711112109c12440b7807635a47418ca702ce000c1a4812c81330adc00f8039032e00ec6de81a31b6601be0d1885f17a621bc3b083ab113d016e977831e8073007c15b80bb0072065c8bf4039807236240378039056e007c05d80991aa2422402d880281330674851405b8072362400f80bb2586322c0b382b70076385c2738e1d09aa386c2a6805b02f603e202dc0391b12007c05d92c31916059c09f82b7013202dc8fa8039177e011c42f81e710fa14b444185f10866016a037c039003e02ec9618c8b056e0114023817b033a35440b381bd0e92404c03740f9808a012c3f540bb856e498401c82b7014a068c70881971b1206746a8803b1c2e02ae2769425004b21bc44f83a110ee0a140088002803f00e400f80bb023a009407c8d51015a02aa05dc039003e0adc05d81311b1102ee01c801f0226383405d8e110076385c23c847b01f2354401281810236000c0a0812d02760e7442f4141909a0e74427411b9786059c0a48c8a822700e400f80bb1c2203e46a882b7069604c46c48169000502ee15b81a3004a0efa00fc2b701760aec00f40bb814a02b405d86d90ec21804a658ef528e6157c30e40bb804a029405682b7032e05ec232803b025a3a0c6d984751d0a02ec3d684911d0d02ee1fd9260815721dc44181470031009601280ad014b44bc15b4025856e02ac05d801f834600940578021003e110411080a50235009602f805d0432009408940bb815602ec1ac86dd007200ec2ad8e16815702ec36e834901f20adc01c803b2a2604c40a08e111c2e35446c480ab0005050607c9513028240dc1c9847508f61872055c47908ea11ec0a4814301ce44bc0b380ab0f3a032419c854d1ad505263ed9308828711d423d92e9195632a4073912f0a9a02ac3ce80c8828303e41a482b7007635a474181311b7a000c0a090e324ed04c606881970261000e022804703021cc4001414182ce04f69848ca681b30aec9f240bb81f2047415b888303ce02ec06c81a3015a2ba4891918510be21bc44f886710b20eac1c28e6681b31b7442980d9107d02ee05d82b6826343ec00f80ae81f3047415b819d01f103be03d80ef033a496c3ce8f90823b0adc21f811c825b216c096886d074a21d2096c85b07560e7443d411d8a6645d208cc00f07764f8a08ac263079a1b7423f41118bee12644398cca821f043c0d440c7800a195c0b240c5818a09cc01680c6820f041c0bd93ab179a03a40ae86fb00d201d442584de820f05ec57881d101f301ec7c940e383e615a409240c78e4e031c3aa87f681b7088c34882ac8087010c48840518826151a021c043120606c448f805111ca036c7ab88d681b7014447289030362010c48f8683148e20bc760871b11da1c7c41887a901b6439c48b912d0b22245407c8feb01c503e60d8865901c72f8448d40db8a6a036c489805111ca240c021891f094e3b5409f882d11e1036e02888e5120606c4021891f0d06291c4178ec10e3623b438f8ecb122e533c48a40518086044416c891500860144489891f0362240c13b923508d6197c06d405180861754088404381c6014402185d50135010e02188c301c601440d889030e2a246c32c85d511ae3f6447840e380a206c402188c31206244c2d6891504ee4a5c0ea8f6d11ae209c16c90e70316036e48b837523fe09aa028c04311ca425448a89131186240c1d181b10dc223c2021c0e30086246c48a90951226038c011890f0362036c1bc847100a24fe448b40e38362245438a891b0cfa13f4011890f212a244c13b837904363f6c2c895031231036e32c85df2466083205fc2d90bf22864352861c80871a3407c401581f21c5448181490362010c00a80bf1606240447d8c2101c628d45f088ec817f03e438a81b10086005405f88e50bf224544818119189a3b94476882f17c21c7c48b90e70b9609da00ac149122a240c0a2801501b614dc10640db83be247a021c0f90e2a02fc47285a5022a0b64a2881190e7a03e438a80bf11ca169408a826f083a010c0d881491206038c4768107023a)) (q (ReplayFast.packedGroup 6 0x1741778027002605e422f8d07122a38fc5cf86bb1275017600c81c9001e018c33486dd003213d40f48161001e0f1c14c82b1021638fc5cf805d0d4a2082007c03d26c2003c19f80a680fb12943ea806100c61a542b480e304a60a2a031c1f91ba10126031835b03920124033d12f0032015602a818280c744bc03080630d4e1acc2ca406380c2072438a80190d36097436e826d00c62b6415b807d000a055c294866307021e5c03381cb0c1a4e3456483f312d204e49d08237083215ac805407d80c2072438a801904ba1b749d9884b020e0d9403e80bf078d01f633480f706560f6403487f508b9018e3ea806080930d6c1af838b00c2097436e82bd092e018c2e7807d016a4de4851805f0ffe0a4c3c8804880fb0b640b594bd0ffe3caa037c07f08e64db2030c06100de00440e4806100de00ee19f800f002200646d181fd007606dc1c38e4d00fa39441179277014d01f651983a9075a278c03e958480df01bc1ae8061001e0cfc0fc8e5c80df01bc045811903f1022e0308077867e003c72e406f83920064030833f001e1b7472e8da303f217d403e806f115e525c472406f921e06dc54140658be616a2031c25d0dba1e3c2d780fa80c301841c58063211e032c0fc406380c209741c58dc505b2018c1dd81f880c709741c58dc5007a0f1a030c0610552168c1c583cb00c30e2c00e405b998e361c14f8d9480ab24f40c740538bb200e2028c35b001500ce84086910a16268c451866900663b447f4938520a23cb200fc01f0392015413280b3003e014400c927701d2014a028c0b300a2007c00c826924ee0a2a02ac015120623b40d8837b01660cfc0078e4c80a3007c0e44015802a010a00fc0110f3609a4481804300a21b64a12869511ca007c4784051802206c4481879b123e3134478401f836219843b68aff0bbe14d400f8916802b1a4400a40138dba15fc2ba850f06ee514435881f8801f0154859817b1212016c36c81990a7a06dc0e48dd50bea373c29f89ff001e140c25286950026174c13c84c30461003e0bd81c91212016c4ff850300a2003c0af405b8172233c859890903f2072485c40558172233a007c8cf1212003c85981c927c601541ad850280a3066457a8051142627f405c88cf121214dc27e8b25216501460cc8387216500d64f180350f42077436e88e5002214f41778061103a3acc08b839b00b6267c1c480511346277a030c9e303ba239429e80110556439c4cf8ecb13c9014601a87a113da0774235880d13c1003629b800c806b00d408c89ec806b018c1cd80610dee239400882ef03f20144005836b003a411c06e803480a3018c37b839b101a01440fc81dd13d2196433c806104aa44c409f82170ba201440ee86590cf2239412a91311d5201dc65884db0611018e03088e503ba1bdc4f4899f0cb20b2c3b5811680c31bdc472801103f2039202dd0e312d5014647289e10a760772025c26104ee2452024d3ab0401011e3528244808b07d49b4403b8f362eea01cc36720bd00de011918e805b14dc98640258fbe454200dc1a70035007e1f486710dd6431200bc017035217d487f9260802f065400c400985de0c5a003c0690bb9000e8978bad0006030c24b800709ca341a003c49706ea000c5d68009225e0a040038235019a05cc7014007892e0bbc1b884cd02c21dba001c00906ea125c03d80e915b6056c294852700063fdc05884cd04c60f5c00b836b0116002c140400380f603a40ad8009175a0dd424b8007003e0a049e28002803f01ec0748adb0a52056c7e4865126f1001e004807b01d2056c00380af00ba3c5426782e1001e0f1a003cbad092e022c5cb837500f603a40ad949906ca002456d8527098a001c01b912f053601f415d81ed0502097c0db8ccb059e07e434d89910d62198c6c18dbf0ad6409a004cbad06ea125c6378d5d0d7201ec07480170056056c1bf808b2932002400f81cd068a1c0c0fc401f9276097a004cbad06ea125c637807b01d2057483c9092800f2eb4897849718d605cc688400380061b7436c8c191e4a000c60c86d90dba083a001d2e10012548c92d805f00ba0354069949900320654851801f000612bc10c8093000e327c6528e2f04e6269a001c01f032a01eca4c925b00060cf46e285d10bb603bc23e8313000e0bec0ca827501d2267c4e2802b0f3a0ebc97c83cf136e32946d98e2f1d0a34a46f88e81020a05cc0ec840f0189007e007930280134b840048195073e09044614009a25e4b847fb93792162006400380091a5e074c4e940098032017403087cf000634a46528db31d0a38bc08f802d02e609cc70c80091ca208cc01280eb003d009604882490026145200fc69b1e5e105420b8e870d763a2a004c0c71d5d001e6928e67030a36aa001c0a50072007c15b819d0346016c003800324c25094004953109d613b47438c4b06ce01ba004c05b056e00ec0ce80390346001c0019261284a19d461a8e831d2603cc185806e800700440038039056e068c028819d0076039c0048c351ad23a0c7498003271e07341a480f080130adc095803900b605ec0238051002201140de87490e8a001c051801f0012012ca98806507b63a3a003c06300b6014414d817b008a011c0248007002206f43a6877305a1001e01c805b015213ec15b80e724c2023c0318051053606740bd8045008e) (ReplayFast.packedGroup 6 0xc54045401b801e03a40b1808308be003c3ae8085003d006600185f90bee1f0200bc015002e04cc00f91d724ea07e450f8f2900d6026a00bc01f002a07e4016809b004a005c80684571dae0a5a00bc01503f200b40128b1f02ee131475440158bea425436c8af7001d0016036800f173e188415984c1096e117403a91c5012e110c8ee400380060f0c001800f01d241b403340038036005c0fc800f00922f3400c80e9225e008402a807b092e000c0ae8005004613142948027057a06dc2468249024a0c5400a4027801e2f342ae93788047003c0748019225e006c02a807b02ba005c0fc802100922f346ae83b5011a0dfc092867500461a9c2ca4023927641e424d4021803214640c4401ba25e003c0748bb506ca0d6c00b81f900922f3400c801b19d6094c12f8051068a0c8c49d401b801e0d6c5e6849700062b5c00780e9176a2f341914017801e2f3400d8017001e006c1ad80928037006489781d0802f023c1e3400f801e00840088023060e0c4409a801b098a19d400b84bd06561b64032872b0065005e00d84cd0022008c1838313062204d426280170d221aa439582c8802f190c9648041004e115c005809f044a09fc3818016804f38fc3108fc508ba07e42fa846e80474254010801b098a004433a80fd097a13340138569006e1b642fa84070476008c968832b06ce0c34178806900720a24147848d005e0214044826d04ce4b0c3d289d107e60b3c3fe825b00b604a410e40398036004401384bd006e1b641868ec906ce3eb42b484cd0c2e115c3088039028a12c201bc011003612f401385690042131433a80370d8e01940168367004a115c13f40378022006c25e80270ad2133407f8021098a19d429a81f920721b242da85b30c26135c30386110b4a05bc5a7803724c2228c03b90750052117423480cf012a52ac0718145051e07fc1618317049e0b9402b81530246053c08694a501bd015e85d86e7103a3ba41a68a60806f069c0f480a30781009e008801b01fa008426286430c9200dc02b89a3004e498404385fb034e295c1e08edb057e0ae403f888710960a3a02bc037003600840bd81f900ae115c01280a080af00dc0fc802119620c246b940378c92190c00880fd004217d402b803d004649842fd81a70e060ef401b827f00ba026a010c011003604cc8eb9275143e3ca41e284e5010a12f4266802900420a3491791e50bae1fa43da86a50b6e4e0c0fc869700f900ce34d86dd0b9a1b64630827b0c3a169c0a2822904de0bac04e830518263b3c5be401b81324b3c0199261003604847dc8260806701cc01981f912c6003c019809900e603b405281a71d52026407680a5094a004433a81c105de15a450a80f30a8629b422a8e9704590296090930900c20702019c691001e004433a8099014a129428580ff218a07941868287263a16d42d98ab900650296007809902e2004433a831111961b740f980ff012a135a039c099001e029493081a7019e01cc40240a5a37a003c008867506161cd204cccf70266003c00880990db217d40e78a1f0202136c0688463086e10ec1fb84bf0e061a540be40998132287c8e984da8133003c00881331e52287c08081f91c7e2fcc231843708761a941fb84be8067069c93080e70065022e36e82a680a7014c14a405d81fa064402e936d00de0a0c3fd407f84b2155c249846f276e07c435b875e80b7016c0b48d5312ce353a03bcd8107fe10843644071866e1e3465992eb1c2a34b471a88bb19e501ae1e290471dbe1c02032c1f918c1010e266876f03c60212016d2a9080e003c84a815e804b090c66540159b32368c6408d111afe0c6c13889a6801b06c403f86f7001a010c00a8019005a2454007813f00d60124032891304ee0094472406b802a072403f800d005a003c09f89150032451c0358dcf0eae24443ef86830411019636e808e805b145c1064015805a005401685e300ca196448d4065922a01fc032800d008600b437b81f900ee0bbc09392351226515447285ef246e0dd439f4065801a2442016c00d122201fc48a802d122648d432f808a805b003402181550b3200b403f86f711ae243c83f882f0e3e3b1c47682ef281e0f7c34781fa805b01fc00680430dee00b42cc89a100ca07ea016c00d0086097448a86dd005a15fc487402d80fe01c44894015801a010c03088d6801b083403f86f7002a00b448a8537001a1a6c33c865900c207e489888d700ee04fc2f18109227d003600a86dd00fe23c448d89a305ea0264342800c81332454417871f299e022e9048916801b245400a802d00fe1bdc00694eb02060454487402d80fe00b404582090fbe04fc007408b80fe1a14478401580fe0054971407f8132425403f8099002a247c84a89130096010c481801f122a1b3c011942511e2243c472901505da10cc2f8825701163b2c07a89168133247c01e891f26c242540258061024a01ac1298e76812739fc00e8252812301dc04d82470039023e12c82b505b22864462816129520f0c2b880608117240c13b81b111ae08ac48d407f82be003a03ec6930b19018e07f801e8027319c383400fa25e003c00f80fd003207240f484f500261b6424b85f50862058402e81f3028a0a2a02ec05d00d207c43af405d88ba09341d84013878607a2007c019039201f400780630dba13d424b81e902c2))) (q (q (ReplayFast.packedGroup 5 0x4dec0098015002e046400281f9003a0d8417786dd033a02b4a1f800b09e218fc4358653062a010a005c1370a1200fa003c5f9000a003c00a8013002e04640fc809102a20bbc33a86dd040e1f847a5819d0146001c270800b047e0844a4e8362801707e49588137007d001e00984f10c7e1a2c11340058026003c00b815105de19d400a800b003a0d841ad80050f3206d4199850b00be17a403c85f905ba0b1a002c00f00260054005801d002e001400382db05ba007c30a801a803f005416a82c880374c4c0cd4007802e004c064800f002a00741ad8361029a0bbc36e93ef26524044a6b943f0222323c01286c50a91001600b80130192003c00a800b003a0d84002801b000e004c00a801d0b4a1a3c464401b8bf2004c36e8887088e0132003c017002a004c005801d01920014007835b06c2054417786dd0036001c44380790d1618245939010800b004c0078155002a0014164401b8026032400a800f201a0acc68e9269115a11d458e4019937a13e44df89c51efe07ba005c013002e003c0a681510036007c2b4800b0042008c009925b0031008e309860d002619d42ca800f002615a43f781c306c219d400a86dd0d920cec18790112486507c35b4021838e004a005c01305de1b744d180170026032400f8569002a002c30886bb097a24ea005c01f0016500c009801b002e007c0058fc51b8a38fc2b4800f02a20bbc33a805900421b242ee80788043004c00f82a08017004c33a85950026002c33a800f26261b2200fc013002e046433a86470d221a9c064801f0026003c00a8ad906c21b7449d860b088e134a00fc6a70d4a1aa4348868f0036004c00b8119001e055436e9209003e0d84425857f000e00a420280210c3a17e4018402180261b742bf884b002a18341d8844d24c203fc21786ff29ad001e009800f0dba0d842bf814d02a2001c03485eb006a088497a87ef08064e2c060401f8026080c92d8dc50016480c1f08fab1f89006e00980170232003c0aa815105de1b741db81a1068a006c34786910d4a011484080308037004c2b484bd002e004c007835b002a046417786dd13462b6200cc4a90055005e00a8013007a000a00ac00f114e005400780d70266004c0e48119002e3ca450f81f9173e117a00bc0130392046400a81f902fe04cc2668ace802b003c09980130ef20bbc36e89a30392064c8eb92751e52287c1038483006a030410f85a5009d004e0078633212a003c031801701d2058c041801b0102004c242879710764ca42a48a1f002a127c00c861a8027006c50f8063002e007c321864d18c2184430b802100a605145bd8b0102ea301426280128043) (ReplayFast.packedGroup 3 0x5400b8119000a07e40a8817b000e00040ce800b09e2206400d400b80024c240078017033a001c00982ef0cea1b7427084c5102e118c03784608003001400780150026005c08c81f9012200740d6800109c635e40714001802e004c08c8015000a07e4007809102aa21ac33a8b9d000e00740a8817b062a002c02f8097003e1d94000860f1c8e012c6fd80188003004c00783610dba111c00090c48017004c01a800f002a04640fc809102f6087c15182e301c2007a003c013001e005400b8119000a07e4048817b05de19d436e800705b6002c5ce81ad01e61c1c00fc01503f2006e66580a08017001c16d82dd001e)) (q (ReplayFast.packedGroup 2 0x2b6405e8005001222e43318289097a021428080470f8e37f429584cd00e1001600986dd002a00041c5801d05de01841a2800f00921c5406d899115b1000600a8013001e005c08c800503f20244000800701fe4042003c0170026046400080c9001e005400281f902a203fc01293210d164032000c013001e) (q (ReplayFast.packedGroup 1 0xec0094003802a000400893610005000600a80130dba003c17d82ef00020184871838b1d961a6c028801d068a012438a817b01b60edc0cf81a10192) (ReplayFast.packedGroup 0 0x3400180150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29869 : (runProg 6 (evenMask 217) (s29869,get4 s29869 0) p29869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s29869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u66 66),(R (R Z5327 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1815,Z6552,Z1815,Z1815⟩,⟨(R u117 Z2846 117),(R (R Z7575 u47 47) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4436 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1105,(R (R Z5600 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2026,(R (R Z6790 u47 47) u111 111),Z2026,Z2026⟩,⟨(R u57 Z3010 57),(R (R Z7773 u47 47) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z4812 u78 78) u91 91),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R Z1311 u10 10),Z5992,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2264 u42 42),(R (R (R Z7035 u47 47) u64 64) u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3237 u47 47)⟩,⟨⟨Z708,(R (R Z4990 u32 32) u96 96),Z708,Z708⟩,⟨Z1510,Z6322,Z1510,Z1510⟩,⟨Z2646,(R Z7410 u64 64),Z2646,Z2646⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),Z6602,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z7629 u64 64),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨Z304,(R (R Z4468 u32 32) u96 96),Z304,Z304⟩,⟨Z1137,(R (R Z5627 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2083,(R (R Z6845 u47 47) u111 111),Z2083,Z2083⟩,⟨(R Z3074 u64 64),(R (R (R Z7841 u47 47) u64 64) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4851 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1363,Z6074,Z1363,Z1363⟩,⟨(R Z2319 u47 47),(R (R Z7245 u47 47) u111 111),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3337⟩,⟨⟨Z745,(R Z5066 u112 112),Z745,Z745⟩,⟨Z1566,Z6378,Z1566,Z1566⟩,⟨(R u120 Z2693 120),Z7440,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5461 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R (R Z6664 u47 47) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2934 121),(R (R Z7679 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4733 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1177,(R (R Z5651 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u106 Z2173 106),Z6934,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3098⟩,⟨⟨Z602,(R Z4891 u78 78),Z602,Z602⟩,⟨(R (R Z1443 u91 91) u96 96),Z6214,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u106 Z2380 106),(R (R (R Z7291 u47 47) u64 64) u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3427⟩,⟨⟨(R Z783 u32 32),(R (R Z5124 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z6438 u47 47) u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z7475,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4204 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R (R Z6708 u47 47) u64 64) u111 111),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2953 57),Z7735,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4765 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1224 120),Z5837,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2217,Z6982,Z2217,Z2217⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z649 u78 78),Z4944,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1481,Z6274,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩,⟨⟨(R u65 Z854 65),(R (R Z5239 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6498,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u53 Z2760 53),(R (R Z7509 u47 47) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,(R (R Z5343 u32 32) u96 96),Z930,Z930⟩,⟨(R u4 Z1822 4),(R (R Z6558 u47 47) u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2891 120),Z7588,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z249,(R (R (R Z4443 u32 32) u96 96) u112 112),Z249,Z249⟩,⟨Z1113,(R (R Z5605 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2030,(R Z6805 u64 64),Z2030,Z2030⟩,⟨(R u57 Z3014 57),(R (R Z7791 u47 47) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z514,(R (R Z4819 u78 78) u112 112),Z514,Z514⟩,⟨Z1319,Z6014,Z1319,Z1319⟩,⟨(R u106 Z2270 106),Z7191,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3259⟩,⟨⟨Z716,Z5031,Z716,Z716⟩,⟨Z1520,Z6336,Z1520,Z1520⟩,⟨Z2659,(R (R Z7420 u47 47) u111 111),Z2659,Z2659⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z5428 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6622,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),Z7643,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z321,(R Z4596 u112 112),Z321,Z321⟩,⟨Z1157,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6871 u47 47) u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3085,(R (R (R Z7850 u47 47) u64 64) u111 111),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z566 4),(R Z4868 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R Z6090 u47 47) u111 111),Z1396,Z1396⟩,⟨Z2330,(R (R Z7262 u47 47) u111 111),Z2330,Z2330⟩,Z3352⟩,⟨⟨(R Z754 u111 111),(R Z5094 u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1570,Z6394,Z1570,Z1570⟩,⟨Z2701,Z7448,Z2701,Z2701⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4028 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R (R Z5481 u91 91) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1952 102),(R (R Z6678 u47 47) u111 111),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2938 121),Z7689,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4744 u78 78) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,Z5729,Z1181,Z1181⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z6943 u47 47) u111 111),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3102⟩,⟨⟨Z619,(R Z4901 u78 78),Z619,Z619⟩,⟨Z1447,Z6226,Z1447,Z1447⟩,⟨Z2467,(R (R Z7304 u47 47) u111 111),Z2467,Z2467⟩,Z3470⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5165 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1659,Z6450,Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R (R Z7480 u47 47) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z4264 u32 32) u96 96),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1990,(R Z6730 u64 64),Z1990,Z1990⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7739,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4779 u78 78),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1242 57),(R Z5845 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6992,Z2225,Z2225⟩,Z3183⟩,⟨⟨Z655,(R (R Z4959 u91 91) u112 112),Z655,Z655⟩,⟨Z1490,(R (R Z6284 u47 47) u111 111),Z1490,Z1490⟩,⟨Z2582,(R (R Z7380 u47 47) u111 111),Z2582,Z2582⟩,Z3540⟩,⟨⟨Z882,(R (R Z5244 u32 32) u96 96),Z882,Z882⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6514,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2818 53),(R (R Z7519 u47 47) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,(R (R Z5347 u32 32) u96 96),Z944,Z944⟩,⟨(R u4 Z1833 4),Z6574,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2902 120),(R (R Z7602 u47 47) u111 111),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u102 Z258 102),(R (R Z4452 u32 32) u96 96),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R Z1124 u118 118),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2055 u56 56),(R (R Z6826 u47 47) u111 111),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3028 121),(R (R Z7812 u47 47) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z532,(R (R (R Z4829 u32 32) u78 78) u96 96),Z532,Z532⟩,⟨(R u74 Z1326 74),(R Z6026 u64 64),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 Z2282 106),(R (R Z7199 u47 47) u111 111),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3291⟩,⟨⟨Z732,(R Z5037 u112 112),Z732,Z732⟩,⟨Z1544,(R Z6346 u64 64),Z1544,Z1544⟩,⟨Z2666,Z7425,Z2666,Z2666⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6638,Z1871,Z1871⟩,⟨(R u57 Z2926 57),(R Z7659 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z329,Z4620,Z329,Z329⟩,⟨Z1163,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3089⟩,⟨⟨(R u68 Z581 68),(R Z4878 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1410,Z6170,Z1410,Z1410⟩,⟨Z2346,Z7273,Z2346,Z2346⟩,Z3359⟩,⟨⟨Z758,(R (R Z5102 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1574 u32 32),Z6410,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2706,Z7457,Z2706,Z2706⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4069 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R (R Z5492 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1959 102),(R (R Z6690 u47 47) u111 111),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2942 121),(R (R Z7702 u47 47) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4749 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5794,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6965,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z639,(R (R Z4908 u32 32) u96 96),Z639,Z639⟩,⟨Z1471,Z6242,Z1471,Z1471⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7329 u47 47) u111 111),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3486⟩,⟨⟨Z811,(R Z5201 u112 112),Z811,Z811⟩,⟨(R u65 Z1698 65),Z6466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),(R Z7485 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1088,(R Z5552 u112 112),Z1088,Z1088⟩,⟨Z2004,Z6774,Z2004,Z2004⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7751 u47 47) u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5962,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),(R Z7008 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3206 u118 118)⟩,⟨⟨Z662,(R (R Z4980 u32 32) u96 96),Z662,Z662⟩,⟨Z1498,Z6294,Z1498,Z1498⟩,⟨(R Z2607 u118 118),(R Z7394 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3547⟩,⟨⟨Z895,(R Z5285 u112 112),Z895,Z895⟩,⟨Z1793,(R (R Z6523 u47 47) u111 111),Z1793,Z1793⟩,⟨(R u53 Z2822 53),(R (R Z7536 u47 47) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),(R Z5390 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z6592 u47 47) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R Z2906 u118 118) 120),Z7618,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨Z281,(R (R Z4463 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1128 u118 118),(R (R Z5623 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2062 120),(R Z6838 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3050 u91 91),(R (R Z7834 u47 47) u111 111),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1346,Z6046,Z1346,Z1346⟩,⟨Z2304,(R (R Z7224 u47 47) u111 111),Z2304,Z2304⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z737,Z5049,Z737,Z737⟩,⟨(R (R Z1552 u78 78) u96 96),Z6358,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2675,(R (R Z7431 u47 47) u111 111),Z2675,Z2675⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3950,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6650 u64 64),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2930 121),Z7673,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z334,(R Z4669 u112 112),Z334,Z334⟩,⟨Z1169,(R (R Z5644 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6927,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,Z3093⟩,⟨⟨(R u68 Z589 68),(R (R Z4884 u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,Z6190,Z1435,Z1435⟩,⟨Z2352,(R (R Z7284 u47 47) u111 111),Z2352,Z2352⟩,Z3385⟩,⟨⟨Z771,(R (R Z5119 u32 32) u96 96),Z771,Z771⟩,⟨Z1594,Z6426,Z1594,Z1594⟩,⟨(R u53 Z2721 53),(R (R Z7465 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4139 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z5506 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1968 102),(R Z6700 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2947 57),(R (R Z7727 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4757 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1212 120),(R Z5822 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z6972,Z2204,Z2204⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z645,Z4931,Z645,Z645⟩,⟨Z1475,Z6256,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7353,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩,⟨⟨(R u65 Z843 65),(R Z5228 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R Z6484 u47 47) u111 111),Z1712,Z1712⟩,⟨(R u117 Z2750 117),Z7490,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4372 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1100,(R Z5570 u112 112),Z1100,Z1100⟩,⟨Z2016,Z6781,Z2016,Z2016⟩,⟨(R u57 Z3000 57),Z7764,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u74 Z469 74),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1282 u91 91),Z5978,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2241 u111 111),(R (R Z7028 u47 47) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z672,(R (R Z4985 u32 32) u96 96),Z672,Z672⟩,⟨Z1506,Z6310,Z1506,Z1506⟩,⟨Z2623,Z7402,Z2623,Z2623⟩,Z3563⟩,⟨⟨Z905,(R Z5296 u112 112),Z905,Z905⟩,⟨Z1805,Z6534,Z1805,Z1805⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7561 u47 47) u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u66 66),Z5332,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1816,Z6554,Z1816,Z1816⟩,⟨(R u117 Z2847 117),Z7576,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4439 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1107,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨(R Z2027 u111 111),(R Z6792 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3011 57),(R (R Z7779 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R (R (R Z4813 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨(R Z1313 u10 10),Z5998,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2266 u42 42),Z7178,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3244⟩,⟨⟨Z710,(R Z5022 u112 112),Z710,Z710⟩,⟨Z1517,Z6326,Z1517,Z1517⟩,⟨Z2648,Z7412,Z2648,Z2648⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5422 u91 91),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6606,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2914 57),(R (R (R Z7631 u47 47) u64 64) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z315,Z4520,Z315,Z315⟩,⟨Z1146,(R (R Z5629 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u57 Z2095 57),(R Z6847 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),(R (R Z7843 u47 47) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4852 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1364,Z6078,Z1364,Z1364⟩,⟨Z2320,Z7248,Z2320,Z2320⟩,Z3339⟩,⟨⟨Z748,(R (R Z5075 u32 32) u96 96),Z748,Z748⟩,⟨Z1567,Z6382,Z1567,Z1567⟩,⟨Z2694,(R (R Z7441 u47 47) u111 111),Z2694,Z2694⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5462 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z6666,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2935 121),(R (R Z7682 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1178,(R (R Z5652 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u106 Z2174 106),Z6935,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3099⟩,⟨⟨Z603,(R Z4892 u78 78),Z603,Z603⟩,⟨(R Z1444 u91 91),Z6218,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u102 Z2382 102),Z7296,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3428⟩,⟨⟨(R Z784 u32 32),(R (R Z5125 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z6440 u47 47) u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R (R Z7476 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4228 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6710 u64 64),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z2955 57),Z7736,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,(R Z4766 u78 78),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5838 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,Z6983,Z2219,Z2219⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z650 u78 78),Z4951,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1484,Z6278,Z1484,Z1484⟩,⟨Z2560,Z7365,Z2560,Z2560⟩,Z3530⟩,⟨⟨Z859,(R (R (R Z5240 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨(R u106 Z1746 106),Z6502,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2762 53),Z7510,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R Z5344 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1827 4),Z6562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2893 120),Z7593,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z250 u38 38),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1114,(R (R Z5606 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2035,(R (R Z6815 u47 47) u111 111),Z2035,Z2035⟩,⟨(R u57 Z3015 57),(R (R Z7794 u47 47) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z515,(R Z4823 u78 78),Z515,Z515⟩,⟨(R u74 Z1320 74),(R (R Z6018 u47 47) u111 111),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 Z2271 106),Z7192,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3260 u111 111)⟩,⟨⟨Z717,Z5034,Z717,Z717⟩,⟨Z1531,(R (R Z6338 u47 47) u111 111),Z1531,Z1531⟩,⟨Z2660,Z7421,Z2660,Z2660⟩,Z3583⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3880,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z980 4),(R Z5429 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6626 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2920 57),(R (R Z7649 u47 47) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z322,Z4600,Z322,Z322⟩,⟨Z1158,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6875 u47 47) u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3086⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4873 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1397,(R (R Z6092 u47 47) u111 111),Z1397,Z1397⟩,⟨(R Z2342 u111 111),(R Z7264 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3353⟩,⟨⟨(R Z755 u111 111),(R (R Z5095 u91 91) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1571,(R Z6398 u64 64),Z1571,Z1571⟩,⟨(R u120 Z2703 120),(R (R Z7450 u47 47) u111 111),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4032 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z5485 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1954 102),(R (R Z6680 u47 47) u111 111),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2939 121),Z7691,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4745 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,Z5730,Z1182,Z1182⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6944,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,Z3103⟩,⟨⟨Z620,(R Z4902 u78 78),Z620,Z620⟩,⟨Z1450,Z6234,Z1450,Z1450⟩,⟨Z2469,(R Z7306 u64 64),Z2469,Z2469⟩,Z3471⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5173 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),Z6454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),Z7481,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3732⟩⟩,⟨⟨⟨Z175,Z4309,Z175,Z175⟩,⟨Z1070,(R (R Z5520 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1998 u47 47),(R (R Z6761 u47 47) u111 111),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7740 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4784 u78 78) u91 91),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1244 57),(R Z5852 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,(R (R Z6998 u47 47) u111 111),Z2230,Z2230⟩,Z3197⟩,⟨⟨Z656,(R Z4963 u91 91),Z656,Z656⟩,⟨Z1495,Z6286,Z1495,Z1495⟩,⟨Z2585,(R (R Z7385 u47 47) u111 111),Z2585,Z2585⟩,Z3543⟩,⟨⟨Z885,(R (R Z5245 u32 32) u96 96),Z885,Z885⟩,⟨Z1765,Z6518,Z1765,Z1765⟩,⟨(R u53 Z2819 53),Z7520,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,(R (R Z5349 u32 32) u96 96),Z947,Z947⟩,⟨(R u4 Z1834 4),Z6580,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2903 120),(R Z7604 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u102 Z264 102),(R (R Z4457 u32 32) u96 96),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1125 u118 118),(R (R Z5619 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6828 u64 64),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z3036 121),(R (R Z7824 u47 47) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u74 Z1328 74),Z6034,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 Z2284 106),(R Z7201 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u120 Z3292 120)⟩,⟨⟨Z733,(R Z5040 u112 112),Z733,Z733⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6348 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2668,Z7428,Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u4 Z987 4),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R (R Z6642 u47 47) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2927 57),Z7663,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z330,(R Z4624 u112 112),Z330,Z330⟩,⟨Z1164,(R (R Z5638 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 Z2126 121),Z6904,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3090⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4880 u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R Z1415 u32 32),Z6174,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2347 u111 111),(R (R Z7275 u47 47) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3373⟩,⟨⟨Z759,Z5107,Z759,Z759⟩,⟨(R Z1577 u32 32),Z6414,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u120 Z2709 120),(R (R Z7458 u47 47) u111 111),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4071 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z5493 u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1961 102),(R (R Z6692 u47 47) u111 111),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2943 121),(R (R Z7715 u47 47) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4753 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5800 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2183 106),Z6966,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z640,Z4921,Z640,Z640⟩,⟨Z1472,Z6246,Z1472,Z1472⟩,⟨(R (R Z2478 u47 47) u64 64),Z7338,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3488⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6470,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),(R (R Z7486 u47 47) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4344 u91 91) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1090,(R Z5559 u112 112),Z1090,Z1090⟩,⟨Z2007,Z6775,Z2007,Z2007⟩,⟨(R u121 Z2981 121),(R (R Z7756 u47 47) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4802 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5966,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),(R (R Z7013 u47 47) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3207⟩,⟨⟨Z666,(R (R Z4982 u32 32) u96 96),Z666,Z666⟩,⟨Z1499,Z6298,Z1499,Z1499⟩,⟨(R Z2608 u118 118),(R (R (R Z7396 u47 47) u64 64) u111 111),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3548⟩,⟨⟨Z897,Z5291,Z897,Z897⟩,⟨Z1796,(R (R Z6524 u47 47) u111 111),Z1796,Z1796⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7540,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z5394,Z966,Z966⟩,⟨(R u68 Z1848 68),Z6594,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R Z2907 u118 118) 120),(R (R Z7620 u47 47) u111 111),(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨Z301,(R (R Z4464 u32 32) u96 96),Z301,Z301⟩,⟨Z1129,(R (R Z5624 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u120 Z2066 120),Z6839,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3052,(R Z7836 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1347,Z6050,Z1347,Z1347⟩,⟨Z2313,(R Z7226 u64 64),Z2313,Z2313⟩,Z3319⟩,⟨⟨Z739,Z5050,Z739,Z739⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,⟨Z2681,Z7432,Z2681,Z2681⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3954,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6654,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u121 Z2931 121),Z7674,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4672 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,(R (R Z5645 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u106 Z2167 106),(R (R Z6929 u47 47) u111 111),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3095⟩,⟨⟨(R u68 Z590 68),(R (R Z4886 u78 78) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,Z6194,Z1436,Z1436⟩,⟨Z2358,(R (R Z7287 u47 47) u111 111),Z2358,Z2358⟩,Z3422⟩,⟨⟨Z773,(R (R (R Z5120 u32 32) u96 96) u112 112),Z773,Z773⟩,⟨Z1595,Z6430,Z1595,Z1595⟩,⟨(R u53 Z2724 53),(R Z7467 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4195 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R (R Z5510 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z6702 u47 47) u111 111),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z2948 57),(R Z7729 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4759 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1215 120),Z5823,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2210 u47 47),Z6976,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z646 u78 78),Z4935,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1476,Z6258,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7357,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3500⟩,⟨⟨(R u65 Z845 65),Z5234,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6486,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u117 Z2751 117),Z7492,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4419,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1101,(R Z5571 u112 112),Z1101,Z1101⟩,⟨Z2022,Z6784,Z2022,Z2022⟩,⟨(R u57 Z3001 57),(R Z7765 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4808 u78 78) u91 91),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1288,Z5982,Z1288,Z1288⟩,⟨Z2242,(R (R Z7031 u47 47) u111 111),Z2242,Z2242⟩,(R Z3233 u64 64)⟩,⟨⟨Z705,(R (R Z4986 u32 32) u96 96),Z705,Z705⟩,⟨Z1507,Z6312,Z1507,Z1507⟩,⟨Z2634,Z7403,Z2634,Z2634⟩,Z3564⟩,⟨⟨Z908,(R Z5297 u112 112),Z908,Z908⟩,⟨Z1808,Z6538,Z1808,Z1808⟩,⟨(R u117 Z2843 117),(R (R (R Z7565 u47 47) u64 64) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5333 u112 112),Z917,Z917⟩,⟨Z1817,Z6556,Z1817,Z1817⟩,⟨(R u117 Z2848 117),(R Z7577 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z225,(R (R Z4440 u32 32) u96 96),Z225,Z225⟩,⟨Z1108,(R (R Z5602 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2028 u111 111),Z6798,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3012 57),(R (R Z7784 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z500,(R Z4815 u78 78),Z500,Z500⟩,⟨Z1316,Z6002,Z1316,Z1316⟩,⟨Z2267,(R (R Z7185 u47 47) u111 111),Z2267,Z2267⟩,Z3246⟩,⟨⟨Z711,(R Z5029 u112 112),Z711,Z711⟩,⟨Z1518,Z6330,Z1518,Z1518⟩,⟨Z2649,Z7417,Z2649,Z2649⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z5423 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6614,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2916 57),Z7639,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z316,(R Z4528 u112 112),Z316,Z316⟩,⟨Z1151,(R (R Z5630 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6853 u47 47) u111 111),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3083,(R Z7845 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z563 4),(R Z4856 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,Z6082,Z1367,Z1367⟩,⟨(R Z2321 u47 47),(R (R Z7254 u47 47) u111 111),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3341⟩,⟨⟨Z752,(R Z5088 u91 91),Z752,Z752⟩,⟨Z1568,Z6386,Z1568,Z1568⟩,⟨(R u120 Z2697 120),(R Z7443 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4024 u78 78) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R Z6670 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2936 121),(R Z7684 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4742 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,(R Z5718 u112 112),Z1179,Z1179⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6940,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,Z3100⟩,⟨⟨Z609,(R Z4893 u78 78),Z609,Z609⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z6222 u47 47) u111 111),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7297,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3443⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5126 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1603 u96 96),Z6442,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2732 53),Z7477,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4251,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6716,Z1977,Z1977⟩,⟨(R u121 Z2973 121),Z7737,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5841 u112 112),Z1235,Z1235⟩,⟨Z2223,(R (R Z6989 u47 47) u111 111),Z2223,Z2223⟩,(R Z3181 u64 64)⟩,⟨⟨Z651,(R (R (R Z4953 u32 32) u91 91) u96 96),Z651,Z651⟩,⟨Z1485,Z6280,Z1485,Z1485⟩,⟨Z2576,Z7366,Z2576,Z2576⟩,Z3531⟩,⟨⟨Z864,(R (R Z5241 u32 32) u96 96),Z864,Z864⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6506,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2806,(R Z7511 u64 64),Z2806,Z2806⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R (R Z5345 u32 32) u96 96) u112 112),Z938,Z938⟩,⟨(R u4 Z1828 4),(R Z6566 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2894 120),(R (R Z7594 u47 47) u111 111),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z251 u38 38),(R (R Z4445 u32 32) u96 96),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1116,(R (R Z5607 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2052 u38 38),(R Z6817 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3026 121),(R (R (R Z7795 u47 47) u64 64) u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z518,(R Z4824 u78 78),Z518,Z518⟩,⟨(R u74 Z1322 74),(R (R Z6020 u47 47) u111 111),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u106 Z2272 106),Z7195,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3261 u111 111)⟩,⟨⟨Z719,Z5035,Z719,Z719⟩,⟨Z1533,(R (R Z6340 u47 47) u111 111),Z1533,Z1533⟩,⟨Z2661,(R Z7422 u64 64),Z2661,Z2661⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6630,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),(R Z7651 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z327,Z4604,Z327,Z327⟩,⟨Z1160,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1160,Z1160⟩,⟨(R u121 Z2121 121),(R (R Z6878 u47 47) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3087⟩,⟨⟨(R u68 Z577 68),(R Z4874 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,Z6094,Z1398,Z1398⟩,⟨(R Z2344 u111 111),(R (R Z7269 u47 47) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3355⟩,⟨⟨(R Z756 u111 111),(R Z5099 u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1572,Z6402,Z1572,Z1572⟩,⟨(R u120 Z2704 120),(R Z7452 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4055,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1018,(R Z5486 u91 91),Z1018,Z1018⟩,⟨(R u102 Z1955 102),Z6682,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2940 121),(R (R Z7694 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4746 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R Z5736 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6945 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,Z3104⟩,⟨⟨Z637,(R Z4903 u78 78),Z637,Z637⟩,⟨Z1469,Z6236,Z1469,Z1469⟩,⟨Z2472,(R (R Z7317 u47 47) u111 111),Z2472,Z2472⟩,Z3472⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5176 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u1 Z1674 1),Z6458,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2743 117),(R Z7482 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4315 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1076,Z5534,Z1076,Z1076⟩,⟨(R Z2001 u47 47),(R Z6763 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7745 u47 47) u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1248 57),Z5903,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z7000 u64 64),Z2235,Z2235⟩,Z3200⟩,⟨⟨Z660,(R (R Z4966 u32 32) u96 96),Z660,Z660⟩,⟨Z1496,(R Z6290 u64 64),Z1496,Z1496⟩,⟨Z2601,(R (R Z7389 u47 47) u111 111),Z2601,Z2601⟩,Z3545⟩,⟨⟨Z888,(R (R Z5246 u32 32) u96 96),Z888,Z888⟩,⟨Z1782,(R (R Z6521 u47 47) u111 111),Z1782,Z1782⟩,⟨(R u53 Z2820 53),(R (R Z7528 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R (R Z5350 u32 32) u96 96),Z950,Z950⟩,⟨(R u4 Z1836 4),Z6582,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2904 120),(R (R Z7609 u47 47) u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u102 Z270 102),(R (R Z4460 u32 32) u96 96),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1126 u118 118),(R (R Z5620 u32 32) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6829,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z3037 121),(R (R Z7827 u47 47) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z541,Z541⟩,⟨(R u74 Z1331 74),Z6038,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2293 u112 112),Z7203,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u120 Z3295 120)⟩,⟨⟨Z734,Z5042,Z734,Z734⟩,⟨(R (R Z1549 u78 78) u96 96),Z6350,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2669,Z7429,Z2669,Z2669⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z6644 u47 47) u111 111),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2928 57),(R (R Z7664 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z332,(R Z4656 u112 112),Z332,Z332⟩,⟨Z1165,(R (R Z5641 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2128 121),(R (R Z6914 u47 47) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3091⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4881 u78 78),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R Z1419 u32 32),Z6178,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2348,(R Z7277 u64 64),Z2348,Z2348⟩,Z3375⟩,⟨⟨Z760,(R (R Z5116 u32 32) u96 96),Z760,Z760⟩,⟨Z1579,Z6418,Z1579,Z1579⟩,⟨(R u120 Z2710 120),(R Z7460 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4072 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R Z5497 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1963 102),Z6694,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2944 121),(R (R Z7720 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4754 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1209,(R Z5817 u112 112),Z1209,Z1209⟩,⟨Z2189,(R (R Z6968 u47 47) u111 111),Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z641,(R (R Z4924 u32 32) u96 96),Z641,Z641⟩,⟨Z1473,Z6250,Z1473,Z1473⟩,⟨(R Z2480 u64 64),(R (R Z7340 u47 47) u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3489⟩,⟨⟨Z833,(R (R Z5215 u91 91) u112 112),Z833,Z833⟩,⟨(R u65 Z1703 65),Z6478,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2748 117),(R (R (R Z7487 u47 47) u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4367 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1093,Z5564,Z1093,Z1093⟩,⟨Z2010,(R (R Z6776 u47 47) u111 111),Z2010,Z2010⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7760 u47 47) u111 111),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4804 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5970,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z7022,Z2239,Z2239⟩,(R Z3209 u118 118)⟩,⟨⟨Z667,(R (R Z4983 u32 32) u96 96),Z667,Z667⟩,⟨Z1500,Z6302,Z1500,Z1500⟩,⟨(R Z2611 u118 118),Z7399,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3550⟩,⟨⟨Z899,(R Z5292 u112 112),Z899,Z899⟩,⟨Z1802,Z6526,Z1802,Z1802⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7541,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u91 91),Z5395,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6598 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R Z2908 u118 118) 120),(R (R Z7624 u47 47) u111 111),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z302,(R (R Z4465 u32 32) u96 96),Z302,Z302⟩,⟨Z1134,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1134,Z1134⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6843,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3072,(R (R Z7837 u47 47) u111 111),Z3072,Z3072⟩⟩,⟨⟨Z546,(R (R (R Z4836 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1349,Z6058,Z1349,Z1349⟩,⟨(R Z2316 u47 47),(R (R Z7235 u47 47) u111 111),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3323⟩,⟨⟨Z742,Z5056,Z742,Z742⟩,⟨Z1564,Z6366,Z1564,Z1564⟩,⟨(R Z2691 u56 56),(R Z7433 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3609⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z6658,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2932 121),(R (R Z7675 u47 47) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4676,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1174,(R (R Z5646 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6931 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,Z3096⟩,⟨⟨(R u68 Z592 68),(R (R Z4887 u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6206,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2364,(R Z7289 u64 64),Z2364,Z2364⟩,Z3424⟩,⟨⟨(R Z779 u32 32),(R (R Z5121 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1599,Z6434,Z1599,Z1599⟩,⟨(R u53 Z2725 53),(R (R Z7471 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4199,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z6704 u47 47) u111 111),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2950 57),(R (R (R Z7731 u47 47) u64 64) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4760 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),Z5830,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2212 u47 47),(R (R Z6979 u47 47) u111 111),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z647 u78 78),Z4938,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1478,Z6266,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7358,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R (R Z5236 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R Z6490 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R u117 Z2752 117) u118 118),Z7501,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4427 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1103,Z5572,Z1103,Z1103⟩,⟨(R Z2024 u111 111),Z6787,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z7766 u47 47) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4810 u78 78) u91 91),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1299,Z5986,Z1299,Z1299⟩,⟨Z2248,(R Z7033 u64 64),Z2248,Z2248⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z706,(R (R Z4988 u32 32) u96 96),Z706,Z706⟩,⟨Z1508,Z6316,Z1508,Z1508⟩,⟨Z2635,Z7407,Z2635,Z2635⟩,Z3566⟩,⟨⟨(R Z911 u66 66),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1813,Z6548,Z1813,Z1813⟩,⟨(R u117 Z2844 117),Z7567,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,(R (R Z5341 u32 32) u96 96),Z926,Z926⟩,⟨Z1818,(R (R Z6557 u47 47) u111 111),Z1818,Z1818⟩,⟨(R u120 Z2890 120),Z7586,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z228,(R (R (R Z4441 u32 32) u96 96) u112 112),Z228,Z228⟩,⟨Z1110,(R (R Z5603 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z2029 u111 111),(R (R Z6803 u47 47) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3013 57),(R (R Z7788 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z512,(R Z4818 u78 78),Z512,Z512⟩,⟨(R u74 Z1317 74),Z6010,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2268 u42 42),(R Z7187 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3258 u111 111)⟩,⟨⟨Z713,Z5030,Z713,Z713⟩,⟨Z1519,Z6334,Z1519,Z1519⟩,⟨Z2658,Z7418,Z2658,Z2658⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z5424 u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R (R Z6618 u47 47) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2917 57),Z7641,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z317,Z4552,Z317,Z317⟩,⟨Z1155,(R (R Z5631 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6866 u47 47) u111 111),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3084,(R (R (R Z7847 u47 47) u64 64) u111 111),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z564 4),(R Z4857 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z6086,Z1394,Z1394⟩,⟨Z2328,(R Z7256 u64 64),Z2328,Z2328⟩,Z3351⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1569,(R (R Z6390 u47 47) u111 111),Z1569,Z1569⟩,⟨(R u120 Z2699 120),Z7444,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4027 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z5479 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1951 102),Z6674,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2937 121),(R (R (R Z7686 u47 47) u64 64) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4743 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,(R Z5725 u112 112),Z1180,Z1180⟩,⟨(R u106 Z2176 106),Z6941,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3101⟩,⟨⟨Z615,(R Z4896 u78 78),Z615,Z615⟩,⟨(R Z1446 u96 96),(R (R Z6224 u47 47) u111 111),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2465,Z7302,Z2465,Z2465⟩,Z3469⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5141 u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6446 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2735 53),(R Z7478 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4263 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R (R Z5518 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6725,Z1984,Z1984⟩,⟨(R u121 Z2974 121),(R (R Z7738 u47 47) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4777 u78 78) u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1239 57),(R Z5842 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z6991 u64 64),Z2224,Z2224⟩,(R Z3182 u64 64)⟩,⟨⟨Z654,(R Z4957 u91 91),Z654,Z654⟩,⟨Z1487,(R (R Z6282 u47 47) u111 111),Z1487,Z1487⟩,⟨Z2581,(R (R Z7367 u47 47) u111 111),Z2581,Z2581⟩,Z3538⟩,⟨⟨Z873,(R (R Z5242 u32 32) u96 96),Z873,Z873⟩,⟨(R u106 Z1752 106),Z6510,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2817 53),Z7518,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R (R Z5346 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1831 4),(R Z6568 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2895 120),(R Z7596 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z254 u38 38),(R (R Z4449 u32 32) u96 96),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1119,(R (R Z5617 u32 32) u96 96),Z1119,Z1119⟩,⟨(R (R Z2053 u38 38) u56 56),Z6823,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3027 121),(R (R Z7809 u47 47) u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z526,(R (R (R Z4827 u32 32) u78 78) u96 96),Z526,Z526⟩,⟨Z1325,Z6022,Z1325,Z1325⟩,⟨Z2278,Z7197,Z2278,Z2278⟩,(R Z3263 u111 111)⟩,⟨⟨Z722,(R Z5036 u112 112),Z722,Z722⟩,⟨Z1535,Z6342,Z1535,Z1535⟩,⟨Z2665,Z7423,Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z6634,Z1865,Z1865⟩,⟨(R u57 Z2922 57),(R (R Z7657 u47 47) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z328,Z4612,Z328,Z328⟩,⟨Z1161,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z6880 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3088⟩,⟨⟨(R u68 Z580 68),(R (R Z4876 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,(R Z6098 u64 64),Z1409,Z1409⟩,⟨(R Z2345 u111 111),Z7272,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3357⟩,⟨⟨(R Z757 u111 111),(R Z5100 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1573,Z6406,Z1573,Z1573⟩,⟨(R u120 Z2705 120),Z7456,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4063 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R (R Z5488 u91 91) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R Z6686 u64 64),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2941 121),(R Z7696 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4748 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),(R Z5789 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6961,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z638,Z4904,Z638,Z638⟩,⟨Z1470,Z6238,Z1470,Z1470⟩,⟨(R (R Z2475 u47 47) u64 64),Z7327,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3475⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5195 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1689 65),Z6462,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R (R Z7483 u47 47) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1087,(R Z5535 u112 112),Z1087,Z1087⟩,⟨(R Z2002 u47 47),Z6769,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2979 121),Z7750,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4799 u78 78) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5954,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),(R (R Z7006 u47 47) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3205 u118 118)⟩,⟨⟨Z661,(R Z4972 u112 112),Z661,Z661⟩,⟨Z1497,(R Z6292 u64 64),Z1497,Z1497⟩,⟨Z2602,(R (R Z7392 u47 47) u111 111),Z2602,Z2602⟩,Z3546⟩,⟨⟨Z892,Z5263,Z892,Z892⟩,⟨Z1788,(R (R Z6522 u47 47) u111 111),Z1788,Z1788⟩,⟨(R u53 Z2821 53),(R Z7530 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,(R (R Z5351 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1837 4),(R (R Z6590 u47 47) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2905 120),(R (R Z7615 u47 47) u111 111),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4461 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1127 u118 118),(R (R Z5622 u32 32) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z2060 102),(R (R Z6836 u47 47) u111 111),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z3039 121),(R (R (R Z7831 u47 47) u64 64) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1336,Z6042,Z1336,Z1336⟩,⟨Z2295,Z7218,Z2295,Z2295⟩,(R u120 Z3301 120)⟩,⟨⟨Z736,Z5046,Z736,Z736⟩,⟨(R (R Z1550 u78 78) u96 96),Z6354,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2670,Z7430,Z2670,Z2670⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6646,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2929 57),(R (R Z7670 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z333,(R Z4668 u112 112),Z333,Z333⟩,⟨Z1167,(R (R Z5642 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u106 Z2163 106),(R Z6916 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3092⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4883 u78 78) u112 112),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R Z1420 u32 32),Z6182,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2351,(R (R Z7280 u47 47) u111 111),Z2351,Z2351⟩,Z3382⟩,⟨⟨Z762,(R (R Z5118 u32 32) u96 96),Z762,Z762⟩,⟨Z1593,Z6422,Z1593,Z1593⟩,⟨Z2716,Z7464,Z2716,Z2716⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4137 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5501 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1965 102),(R Z6698 u64 64),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2945 121),(R (R Z7724 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,(R Z5821 u112 112),Z1211,Z1211⟩,⟨Z2198,(R Z6970 u64 64),Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z644,(R Z4930 u112 112),Z644,Z644⟩,⟨Z1474,Z6254,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7350 u47 47) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3491⟩,⟨⟨(R u65 Z840 65),(R (R Z5222 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R (R Z6482 u47 47) u111 111),Z1706,Z1706⟩,⟨(R u117 Z2749 117),(R Z7488 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4371 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1098,(R Z5566 u112 112),Z1098,Z1098⟩,⟨Z2013,(R Z6778 u64 64),Z2013,Z2013⟩,⟨Z2999,(R (R Z7763 u47 47) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4805 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5974,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),(R (R Z7024 u47 47) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3211⟩,⟨⟨Z668,(R (R (R Z4984 u32 32) u96 96) u112 112),Z668,Z668⟩,⟨Z1505,Z6306,Z1505,Z1505⟩,⟨Z2613,Z7400,Z2613,Z2613⟩,Z3551⟩,⟨⟨Z901,(R Z5293 u112 112),Z901,Z901⟩,⟨Z1803,(R Z6530 u64 64),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7549 u47 47) u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),Z5407,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R Z6600 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R Z2909 u118 118) 120),(R (R Z7627 u47 47) u111 111),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨Z303,(R (R Z4467 u32 32) u96 96),Z303,Z303⟩,⟨Z1135,(R (R Z5626 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6844,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R Z3073 u64 64),(R Z7839 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,Z6062,Z1358,Z1358⟩,⟨(R Z2318 u47 47),Z7243,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3331⟩,⟨⟨Z743,(R (R Z5060 u32 32) u96 96),Z743,Z743⟩,⟨Z1565,Z6374,Z1565,Z1565⟩,⟨(R Z2692 u56 56),Z7439,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3611⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5456 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),(R (R Z6662 u47 47) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2933 121),Z7678,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4708,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,(R (R Z5650 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6933,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,Z3097⟩,⟨⟨Z599,(R (R Z4888 u78 78) u112 112),Z599,Z599⟩,⟨(R (R Z1442 u91 91) u96 96),Z6210,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7290 u47 47) u111 111),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3425⟩,⟨⟨Z780,(R (R Z5122 u32 32) u96 96),Z780,Z780⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6437 u47 47) u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),Z7474,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4203 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R (R Z6706 u47 47) u64 64) u111 111),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z2951 57),Z7734,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4763 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 Z1221 120),Z5835,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2215 u47 47),(R Z6981 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3158⟩,⟨⟨(R Z648 u78 78),(R (R Z4939 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1479,Z6270,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7359 u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R (R Z5238 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6494,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u53 Z2758 53),Z7508,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4428 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1104,(R (R Z5599 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z2025 u111 111),Z6788,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3003 57),(R (R (R Z7767 u47 47) u64 64) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z4811 u78 78) u91 91),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1310,Z5990,Z1310,Z1310⟩,⟨Z2259,(R (R Z7034 u47 47) u111 111),Z2259,Z2259⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z707,(R (R Z4989 u32 32) u96 96),Z707,Z707⟩,⟨Z1509,Z6318,Z1509,Z1509⟩,⟨Z2639,(R (R Z7408 u47 47) u111 111),Z2639,Z2639⟩,Z3568⟩,⟨⟨(R Z913 u66 66),(R (R Z5320 u91 91) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1814,Z6550,Z1814,Z1814⟩,⟨(R u117 Z2845 117),Z7568,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29869 ok29869)
