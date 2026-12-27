import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s21559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080332852) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1044956069761974292) (lf 1384489) (lf 1384489)) (lf 131406606491791) (lf 16443547861)) (node (node (lf 13624254603) (lf 1044959918052671508) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082833550) (lf 8560226086891635212320) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 135804653068487) (lf 3244321)) (node (node (lf 12013707411) (lf 6493893502061884063756) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 999920078051590232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 843875) (lf 3408241)) (node (node (lf 15944730714125) (lf 7305649321597894688782) (lf 15944730714125) (lf 15944730714125)) (lf 7047094345) (lf 2056431) (lf 1089660))) (node (node (node (lf 1335443) (lf 113263388508236) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 990900779739562006) (lf 12416524453) (lf 12416524453)) (lf 14027432081) (lf 2007273)) (node (node (lf 112711552835723) (lf 1022418281489170468) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840499) (lf 8560081975002093977638) (lf 12550840499) (lf 12550840499)) (lf 14564384981) (lf 3424567)) (node (node (lf 117110136283283) (lf 846761401736445964) (lf 117110136283283) (lf 117110136283283)) (lf 13624729795) (lf 9003074085041039229092) (lf 3539325)) (node (node (lf 999887088878043286) (lf 7674728318260832927758) (lf 999887088878043286) (lf 999887088878043286)) (lf 6107537483) (lf 8389501005) (lf 1015836))) (node (node (node (lf 1171591) (lf 13825441870) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 120958896783386) (lf 26941055131661) (lf 26941055131661)) (lf 12544308436063486623764) (lf 208915598884972)) (node (node (lf 113811198828687) (lf 1044959919931719728) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447589) (lf 7969876242132420296752) (lf 103916265447589) (lf 103916265447589)) (lf 104576584825607806998102042) (lf 3440973)) (node (node (lf 1253401) (lf 7969822179145682452492) (lf 1253401) (lf 1253401)) (lf 125908377247941) (lf 9076870068535266394310) (lf 116560715481093)) (node (node (lf 12013854883) (lf 7674566191972782178324) (lf 12013854883) (lf 12013854883)) (lf 112713566560397) (lf 13577312605488510992432) (lf 1294448))) (node (node (node (lf 1253509) (lf 126459138850916) (lf 1253509) (lf 1253509)) (node (lf 130304812884109) (lf 8191147090228696973344) (lf 130304812884109) (lf 130304812884109)) (lf 8117540287063797563540) (lf 3211535)) (node (node (lf 10805715087) (lf 1022435875957178438) (lf 10805715087) (lf 10805715087)) (node (lf 3825524759) (lf 122060556173406) (lf 3825524759) (lf 3825524759)) (lf 1827025) (lf 3359067)) (node (node (lf 12416393365) (lf 846758103335731214) (lf 12416393365) (lf 12416393365)) (lf 127007486173379) (lf 15638241481) (lf 14362386518)) (node (node (lf 6641602578041397330052) (lf 7969822183543728963604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535523106831) (lf 2056419) (lf 13691633740)))) (node (node (node (node (lf 548871) (lf 12080611380) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 6493974572352735019030) (lf 7046766631) (lf 7046766631)) (lf 8781650092566125265038) (lf 7986798679)) (node (node (lf 11476885643) (lf 138001327013914) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 1044956070567280672) (lf 7583703081) (lf 7583703081)) (lf 8191327264458147414166) (lf 3227941)) (node (node (lf 14161207443) (lf 7969633027961332547596) (lf 14161207443) (lf 14161207443)) (lf 12685099180) (lf 1859747) (lf 3424627)) (node (node (lf 88521357615255) (lf 846767998940528654) (lf 88521357615255) (lf 88521357615255)) (lf 14564270279) (lf 1859755) (lf 1425436))) (node (node (node (lf 106501) (lf 13690945612) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 1044956069896192022) (lf 15637881001) (lf 15637881001)) (lf 6107619411) (lf 16443580601)) (node (node (lf 7527046280383705464964) (lf 1022435873675477028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 7674674293757002055728) (lf 12550824083) (lf 12550824083)) (lf 1777879) (lf 3424579)) (node (node (lf 954862087049461892) (lf 6789122472035066576908) (lf 954862087049461892) (lf 954862087049461892)) (lf 55530505150531) (lf 57731273252903) (lf 1105948)) (node (node (lf 1318945) (lf 990910674807488526) (lf 1318945) (lf 1318945)) (lf 13893214411) (lf 15906676909) (lf 113262181204046))) (node (node (node (lf 598023) (lf 126458065109076) (lf 598023) (lf 598023)) (node (lf 11068262641749675245580) (lf 990910675612794906) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 121510330785989) (lf 3547567)) (node (node (lf 1187857) (lf 1044959920468590648) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 120958897029176) (lf 134702591025301) (lf 134702591025301)) (lf 52232909938767) (lf 3211601)) (node (node (lf 5972893719) (lf 972880883000999948) (lf 5972893719) (lf 5972893719)) (lf 8412670172895966150788) (lf 1908841) (lf 1523847)) (node (node (lf 55528894341157) (lf 6789140490831622602772) (lf 55528894341157) (lf 55528894341157)) (lf 121510062301325) (lf 958547) (lf 12483657772))) (node (node (node (lf 1646737) (lf 15436054630) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 990893083829141536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9003002018649834291348) (lf 3195157)) (node (node (lf 11879456909) (lf 138003474939984) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245633052694) (lf 8191291225207982391364) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 1810649) (lf 3162463)) (node (node (lf 14564139161) (lf 8191020979543525720078) (lf 14564139161) (lf 14564139161)) (lf 8486430125394151096454) (lf 892971) (lf 737287)) (node (node (lf 1368103) (lf 972880883537870868) (lf 1368103) (lf 1368103)) (lf 100949364644900102929465358) (lf 1859763) (lf 1425498)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228602964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 6789149499130388987926) (lf 3825606697) (lf 3825606697)) (lf 62127843434513) (lf 2023639)) (node (node (lf 24740957921293) (lf 103364831240224) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524526737) (lf 8560081973902582349860) (lf 97318524526737) (lf 97318524526737)) (lf 9076798001593970114710) (lf 3326247)) (node (node (lf 1220629) (lf 846758103201513484) (lf 1220629) (lf 1220629)) (lf 401441) (lf 107598678076773038304280644) (lf 3187075)) (node (node (lf 122606352326807) (lf 7674638246268285353998) (lf 122606352326807) (lf 122606352326807)) (lf 15638012101) (lf 9224444023323630321834) (lf 13690830876))) (node (node (node (lf 1155205) (lf 13691224140) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 990879889286758426) (lf 12550774955) (lf 12550774955)) (lf 14295916691) (lf 1777849)) (node (node (lf 1215980696489771014) (lf 1022431475763118118) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339638464533) (lf 8560118009296671146032) (lf 31339638464533) (lf 31339638464533)) (lf 1777877) (lf 3260741)) (node (node (lf 87421443301523) (lf 990879888347234316) (lf 87421443301523) (lf 87421443301523)) (lf 97926090784102505085681668) (lf 108203214755541699262988326) (lf 1294471)) (node (node (lf 10805829785) (lf 846759203250028564) (lf 10805829785) (lf 10805829785)) (lf 13893197963) (lf 7584211023) (lf 113260301877326))) (node (node (node (lf 598041) (lf 125358687682646) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 6789140497428692369440) (lf 103915728511147) (lf 103915728511147)) (lf 121510599237781) (lf 3260681)) (node (node (lf 5435957263) (lf 124809066807384) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 999920075904106552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14966972575) (lf 3424597)) (node (node (lf 3825475609) (lf 7674737324360576057356) (lf 3825475609) (lf 3825475609)) (lf 98531217785703672605851654) (lf 62129454243913) (lf 13691297868)) (node (node (lf 95119098552483) (lf 8560027921910960783380) (lf 95119098552483) (lf 95119098552483)) (lf 8707854109071898132676) (lf 2056437) (lf 11543461932))) (node (node (node (lf 7379454317793767374980) (lf 138003474382860) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 120958896832544) (lf 97318524477583) (lf 97318524477583)) (lf 52232775720983) (lf 3162391)) (node (node (lf 14027202705) (lf 122060555444318) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 1044956072983199812) (lf 12416622761) (lf 12416622761)) (lf 1810593) (lf 3514795)) (node (node (lf 102815008776339) (lf 6493974567954688507918) (lf 102815008776339) (lf 102815008776339)) (lf 4899528773) (lf 614443) (lf 15301910628)) (node (node (lf 127004935774371) (lf 990899680093700116) (lf 127004935774371) (lf 127004935774371)) (lf 131405666967751) (lf 8389566549) (lf 1425532)))) (node (node (node (node (lf 1204359) (lf 15302344804) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 990893083158052886) (lf 11879653543) (lf 11879653543)) (lf 14027448525) (lf 2023609)) (node (node (lf 81000834017446539126980612) (lf 1022425977802244128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457376912) (lf 8191327236412815376420) (lf 97318457376912) (lf 97318457376912)) (lf 1549287205854937112) (lf 3244337)) (node (node (lf 83417800140907063963435012) (lf 6124994649384040972300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97322144410151951708749891) (lf 134705812644037) (lf 3416479)) (node (node (lf 122606218076303) (lf 8560117990604973473806) (lf 122606218076303) (lf 122606218076303)) (lf 8560262142083443769540) (lf 7584194605) (lf 737308))) (node (node (node (lf 122887) (lf 1026933972255146062) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 990888685379911706) (lf 11745452171) (lf 11745452171)) (lf 48933972369429) (lf 1007707)) (node (node (lf 113810124972175) (lf 124807187660848) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740197) (lf 972880885416919088) (lf 101716973740197) (lf 101716973740197)) (lf 12765696389844703002698) (lf 3227975)) (node (node (lf 711652314142883974) (lf 7674638245168773726220) (lf 711652314142883974) (lf 711652314142883974)) (lf 117111747289283) (lf 135805324288167) (lf 1425415)) (node (node (lf 2617548835) (lf 7969687075554907602964) (lf 2617548835) (lf 2617548835)) (lf 12249124497688531386380) (lf 16040714415) (lf 14362591318))) (node (node (node (lf 1253511) (lf 15301640282) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 846773497706709024) (lf 103915728511117) (lf 103915728511117)) (lf 134705007206597) (lf 3244301)) (node (node (lf 3288604689) (lf 127558584074344) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 972891881338503248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827037) (lf 3227993)) (node (node (lf 10805780631) (lf 990906276626694156) (lf 10805780631) (lf 10805780631)) (lf 118211393167559) (lf 15638257893) (lf 116555749425157)) (node (node (lf 99517413531813) (lf 6789194534027151147028) (lf 99517413531813) (lf 99517413531813)) (lf 8707854107422429315212) (lf 2056439) (lf 11543740460))) (node (node (node (lf 1812062219) (lf 1022408384810631188) (lf 1812062219) (lf 1812062219)) (node (lf 792729753094504590) (lf 7969885240535582031904) (lf 792729753094504590) (lf 792729753094504590)) (lf 119311441649815) (lf 3293463)) (node (node (lf 1812111379) (lf 5460875833932270125068) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 999920076843630662) (lf 103916399583387) (lf 103916399583387)) (lf 1712289) (lf 3457383)) (node (node (lf 102265185853578) (lf 7969714093854136991758) (lf 102265185853578) (lf 102265185853578)) (lf 5436416069) (lf 2056429) (lf 1089648)) (node (node (lf 8486285992611741450374) (lf 990906277163565076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 113813078204559) (lf 7852433461) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 548869) (lf 125356405981236) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 6125012669280108625942) (lf 2751782949) (lf 2751782949)) (lf 8781650092566125297862) (lf 16443547829)) (node (node (lf 10403045515) (lf 1022418280549646358) (lf 10403045515) (lf 10403045515)) (node (lf 1071952929991475342) (lf 990910676015448096) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 122609976533143) (lf 3277089)) (node (node (lf 14161191059) (lf 6789041407241773760524) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1044956074325377112) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1876195) (lf 3457393)) (node (node (lf 18143888187405) (lf 7969732108252646506510) (lf 18143888187405) (lf 18143888187405)) (lf 7047159881) (lf 1958091) (lf 1106044))) (node (node (node (lf 1597587) (lf 116561923440716) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 990906277297782806) (lf 15637749925) (lf 15637749925)) (lf 941365585509941392) (lf 2007257)) (node (node (lf 112711552868493) (lf 124807187562532) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 990893084231794726) (lf 12148170915) (lf 12148170915)) (lf 119311441764553) (lf 3350935)) (node (node (lf 117110136316053) (lf 7969687071156861091852) (lf 117110136316053) (lf 117110136316053)) (lf 14161600707) (lf 9003056068993060733092) (lf 3383707)) (node (node (lf 999887088878043278) (lf 8191237152325639897102) (lf 999887088878043278) (lf 999887088878043278)) (lf 6107553867) (lf 8389500973) (lf 11544018988))) (node (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 990899680496353306) (lf 24741897609229) (lf 24741897609229)) (lf 12544308434414017740820) (lf 3195139)) (node (node (lf 6420178585566483398790) (lf 124807187726392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 990899681972748336) (lf 103916265447573) (lf 103916265447573)) (lf 14832804045) (lf 3457357)) (node (node (lf 1677910037) (lf 990893082486964236) (lf 1677910037) (lf 1677910037)) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 1523717)) (node (node (lf 8338730055520019054755) (lf 7969714097152671875092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121509793849485) (lf 13577312605488510795824) (lf 1294460))) (node (node (node (lf 1646725) (lf 15301738596) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 846777895753285664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 11879456911) (lf 1044959921408114758) (lf 11879456911) (lf 11879456911)) (node (lf 417815) (lf 7674737355146901635140) (lf 417815) (lf 417815)) (lf 14966988961) (lf 3440987)) (node (node (lf 14563877013) (lf 7305577264003856629774) (lf 14563877013) (lf 14563877013)) (lf 127008023044291) (lf 15638241449) (lf 14362402902)) (node (node (lf 8412490009117514285188) (lf 990893083023835156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 52232238784527) (lf 2056403) (lf 13825851470)))) (node (node (node (node (lf 286731) (lf 13691732044) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 6789122477532624715798) (lf 3288670245) (lf 3288670245)) (lf 8781650092016033906830) (lf 974951)) (node (node (lf 13624369291) (lf 138003474497562) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 6789194542823244169252) (lf 7583703057) (lf 7583703057)) (lf 9076798002144061571222) (lf 3260709)) (node (node (lf 12013756563) (lf 990869992742436876) (lf 12013756563) (lf 12013756563)) (lf 12685050028) (lf 1876069) (lf 3473779)) (node (node (lf 88521357615247) (lf 6789194530728616263694) (lf 88521357615247) (lf 88521357615247)) (lf 15638012103) (lf 2056395) (lf 954862082686615580))) (node (node (node (lf 172037) (lf 125358016593996) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 6789122479731647971354) (lf 1400875) (lf 1400875)) (lf 5839151171) (lf 16443449529)) (node (node (lf 918828891447050372) (lf 1044959919126413348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 837768498751226002) (lf 7969822198936891752496) (lf 837768498751226002) (lf 837768498751226002)) (lf 14564384921) (lf 3178821)) (node (node (lf 954862087250813060) (lf 846764700271378444) (lf 954862087250813060) (lf 954862087250813060)) (lf 46734412161093) (lf 108203214782563847118798918) (lf 1294341)) (node (node (lf 2214830105) (lf 8191327224318187470862) (lf 2214830105) (lf 2214830105)) (lf 13758980291) (lf 15906480301) (lf 1523870))) (node (node (node (lf 335889) (lf 14227996756) (lf 335889) (lf 335889)) (node (lf 11068532859376786292772) (lf 999920073890840602) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 121510330785941) (lf 3178761)) (node (node (lf 1140973581) (lf 124807724630084) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 990899682509619256) (lf 103915996881045) (lf 103915996881045)) (lf 192420910907470) (lf 3244369)) (node (node (lf 2214797333) (lf 120958896668684) (lf 2214797333) (lf 2214797333)) (lf 1630279) (lf 62129454243941) (lf 954875276826345477)) (node (node (lf 88253503491431971867082756) (lf 846766899831537684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 130306155323533) (lf 974931) (lf 918828890305691692))) (node (node (node (lf 1384601) (lf 1015920) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 8191183119025716002848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1761367) (lf 3227925)) (node (node (lf 14026940557) (lf 1044959922079203408) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 8560226106682844512324) (lf 1515577) (lf 1515577)) (lf 14832836769) (lf 3244383)) (node (node (lf 7969822190145161576596) (lf 846759202847375374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8486466154191170060422) (lf 909387) (lf 1106010)) (node (node (lf 6912548903) (lf 120958896734228) (lf 6912548903) (lf 6912548903)) (lf 114912858300615) (lf 1728691) (lf 15302246500)))) (node (node (node (node (lf 1204357) (lf 14362820694) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 990883187553255446) (lf 7046832169) (lf 7046832169)) (lf 62127843418185) (lf 16577781975)) (node (node (lf 42334217805837) (lf 124807187529760) (lf 42334217805837) (lf 42334217805837)) (node (lf 797232803100295312) (lf 8560118002699601379364) (lf 797232803100295312) (lf 797232803100295312)) (lf 1777753) (lf 3457325)) (node (node (lf 29139004497941) (lf 7231790286609372577804) (lf 29139004497941) (lf 29139004497941)) (lf 3825606689) (lf 107598678076773038304280612) (lf 3219847)) (node (node (lf 122606352326799) (lf 7305739393590442262542) (lf 122606352326799) (lf 122606352326799)) (lf 14564335817) (lf 7584194661) (lf 13825064988))) (node (node (node (lf 1220741) (lf 116562057658446) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 990882088310046746) (lf 11611234443) (lf 11611234443)) (lf 14430134467) (lf 15638143161)) (node (node (lf 9961593089371192508422) (lf 1022435873809694758) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716797751741530148) (lf 882808892869345328) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 14564368537) (lf 3342661)) (node (node (lf 118207768879251) (lf 7969732107153134878732) (lf 118207768879251) (lf 118207768879251)) (lf 97926681079912863791333380) (lf 108203214782563297027211302) (lf 954857684640038917)) (node (node (lf 10805829777) (lf 990874391325884436) (lf 10805829777) (lf 10805829777)) (lf 1679437) (lf 7449927759) (lf 13825720398))) (node (node (node (lf 598057) (lf 126458199326806) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 7674584212968361459744) (lf 95119232770189) (lf 95119232770189)) (lf 134704738771141) (lf 3293449)) (node (node (lf 2214731789) (lf 14765490275) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 936856487249707076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122609976598687) (lf 3490133)) (node (node (lf 5972959257) (lf 7969885229540465754124) (lf 5972959257) (lf 5972959257)) (lf 98531217821732469624815622) (lf 62129454243881) (lf 13825064965)) (node (node (lf 99517413499043) (lf 6494001592850987663380) (lf 99517413499043) (lf 99517413499043)) (lf 8117504253868195217548) (lf 2007267) (lf 125355869110316))) (node (node (node (lf 1006739467) (lf 124807187382286) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 999902482107449376) (lf 131403519221927) (lf 131403519221927)) (lf 48934106488855) (lf 3211543)) (node (node (lf 7674638256168252850316) (lf 138003609256030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 990906280519008326) (lf 12416622745) (lf 12416622745)) (lf 1777873) (lf 3424613)) (node (node (lf 102815008776331) (lf 846764700405596174) (lf 102815008776331) (lf 102815008776331)) (lf 5436416071) (lf 109412288176133264657432618) (lf 15301927012)) (node (node (lf 127005338443943) (lf 990900779605344276) (lf 127005338443943) (lf 127005338443943)) (lf 114912858267791) (lf 8389566517) (lf 12483723316)))) (node (node (node (node (lf 1204363) (lf 15436562534) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 972880883672088598) (lf 12416524455) (lf 12416524455)) (lf 14027448521) (lf 16577798361)) (node (node (lf 81000834017453136398098436) (lf 138003474546720) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318323159184) (lf 8560289139485441769508) (lf 97318323159184) (lf 97318323159184)) (lf 12691760790363645214744) (lf 3375413)) (node (node (lf 83418980732527781374738436) (lf 6493929530858903093260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 13356277955) (lf 134705812644005) (lf 3441021)) (node (node (lf 122606218043535) (lf 972880883135217678) (lf 122606218043535) (lf 122606218043535)) (lf 1663051) (lf 8389501029) (lf 15301640220))) (node (node (node (lf 188423) (lf 125358150811726) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 846777895350632474) (lf 12550758563) (lf 12550758563)) (lf 48933972254741) (lf 2056379)) (node (node (lf 113811198713999) (lf 103365905178672) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740181) (lf 120958896963632) (lf 101716973740181) (lf 101716973740181)) (lf 12765696389844703002650) (lf 3260743)) (node (node (lf 963853893275631750) (lf 990888684440387596) (lf 963853893275631750) (lf 963853893275631750)) (lf 125907840311491) (lf 128108608413863) (lf 1425543)) (node (node (lf 11208532131) (lf 990876590349172756) (lf 11208532131) (lf 11208532131)) (lf 12249124496039062568972) (lf 131407076245678) (lf 1294426))) (node (node (node (lf 1384583) (lf 15435874394) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 7674638256163890004000) (lf 130304812916909) (lf 130304812916909)) (lf 121510330671253) (lf 3260685)) (node (node (lf 5436088337) (lf 1022435875822960708) (lf 5436088337) (lf 5436088337)) (node (lf 466995) (lf 120960239239248) (lf 466995) (lf 466995)) (lf 14967087265) (lf 3277145)) (node (node (lf 12416393367) (lf 990910674673270796) (lf 12416393367) (lf 12416393367)) (lf 127007486189767) (lf 128108608659625) (lf 14228168788)) (node (node (lf 125905692598437) (lf 846773496901402644) (lf 125905692598437) (lf 125905692598437)) (lf 8707854109071898083468) (lf 2023651) (lf 954862088726675508))) (node (node (node (lf 9597722763) (lf 1022425976996937748) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082866342) (lf 990900780410650656) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 135804250415255) (lf 3326231)) (node (node (lf 1812127763) (lf 5903597691702104670220) (lf 1812127763) (lf 1812127763)) (node (lf 1126003273486450858) (lf 990910679236673616) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 999920078052524192) (lf 3260777)) (node (node (lf 102264984453258) (lf 990879888481452046) (lf 102264984453258) (lf 102264984453258)) (lf 5973286981) (lf 1941707) (lf 917511)) (node (node (lf 1035920284480454790) (lf 8191291198819703324692) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 131406606491847) (lf 2007269) (lf 116560312827956))))) (node (node (node (node (node (lf 90119) (lf 126455917625396) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 990876590483390486) (lf 3288670247) (lf 3288670247)) (lf 8191291231262545068174) (lf 16443416757)) (node (node (lf 11476787339) (lf 1022435872735952918) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8560262115688654241824) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 3178789)) (node (node (lf 10403111059) (lf 846754804666581004) (lf 10403111059) (lf 10403111059)) (node (lf 103916399665325) (lf 8560289168072744091736) (lf 103916399665325) (lf 103916399665325)) (lf 1892579) (lf 3482023)) (node (node (lf 1279039888305635348) (lf 8560027918612425900046) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 13490512069) (lf 1958059) (lf 1294364))) (node (node (node (lf 1597603) (lf 117661435084876) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 990910675344359446) (lf 12416589993) (lf 12416589993)) (lf 1728595) (lf 2007225)) (node (node (lf 774698310208405636) (lf 1022424878559035428) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 8560118003799113007142) (lf 12148170899) (lf 12148170899)) (lf 14564384981) (lf 3522881)) (node (node (lf 810731505810817156) (lf 990876589812301836) (lf 810731505810817156) (lf 810731505810817156)) (lf 8338874188302428700867) (lf 9003074083391570215076) (lf 10603429895)) (node (node (lf 999887088878010510) (lf 7969885230639977381902) (lf 999887088878010510) (lf 999887088878010510)) (lf 6107521091) (lf 7315497005) (lf 1425566))) (node (node (node (lf 1368199) (lf 14227816532) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 990900780007997466) (lf 26941055082509) (lf 26941055082509)) (lf 119311307530437) (lf 3260675)) (node (node (lf 7600770206283894702214) (lf 1022424879901212728) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 990910677089189936) (lf 101716973625493) (lf 101716973625493)) (lf 14832795852) (lf 3457359)) (node (node (lf 2214797335) (lf 8191183108030599725068) (lf 2214797335) (lf 2214797335)) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 1523845)) (node (node (lf 1351717) (lf 990879888884105236) (lf 1351717) (lf 1351717)) (lf 121510062301381) (lf 13577312605488242360368) (lf 11678351404))) (node (node (node (lf 1253521) (lf 15301836900) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 7674674284960909033504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9002984002601856041108) (lf 3260687)) (node (node (lf 14026940559) (lf 1022435876628267088) (lf 14026940559) (lf 14026940559)) (node (lf 319511) (lf 8191246189211708604484) (lf 319511) (lf 319511)) (lf 1826977) (lf 3473755)) (node (node (lf 12416458905) (lf 7969660050658608447502) (lf 12416458905) (lf 12416458905)) (lf 127008023109831) (lf 1049465172316979368) (lf 737285)) (node (node (lf 8412526037914533249156) (lf 8560117993903508357140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 52232104501263) (lf 2056371) (lf 14228504660)))) (node (node (node (node (lf 548875) (lf 13825949774) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 990879889018322966) (lf 3825541157) (lf 3825541157)) (lf 1712209) (lf 974935)) (node (node (lf 7453250302387237781643) (lf 1022407286104293408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 846773497975144484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9076770979996205891734) (lf 3309861)) (node (node (lf 14161240211) (lf 6051198665889813790732) (lf 14161240211) (lf 14161240211)) (lf 466993) (lf 64328477483045) (lf 3252619)) (node (node (lf 122606352326811) (lf 846773496498749454) (lf 122606352326811) (lf 122606352326811)) (lf 14027399365) (lf 2056363) (lf 12080021532))) (node (node (node (lf 303109) (lf 126457528238156) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 846764701210902554) (lf 11745468587) (lf 11745468587)) (lf 14430150867) (lf 1908953)) (node (node (lf 918828891648401540) (lf 1022418281623388198) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 990893084902883376) (lf 1482805) (lf 1482805)) (lf 14564384969) (lf 3195205)) (node (node (lf 1237015) (lf 7674566187574735667212) (lf 1237015) (lf 1237015)) (lf 55530505183301) (lf 108203214782563847118798886) (lf 1294469)) (node (node (lf 2214830097) (lf 5903633724897170210836) (lf 2214830097) (lf 2214830097)) (lf 13758980235) (lf 1957999) (lf 13691502668))) (node (node (node (lf 598033) (lf 14228095060) (lf 598033) (lf 598033)) (node (lf 11068532859376786292748) (lf 1044956070164627482) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 117112149942421) (lf 3211529)) (node (node (lf 2214731791) (lf 124808529936464) (lf 2214731791) (lf 2214731791)) (node (lf 134702322458773) (lf 990906279579484216) (lf 134702322458773) (lf 134702322458773)) (lf 14967038159) (lf 3260753)) (node (node (lf 3825410069) (lf 999902480765272076) (lf 3825410069) (lf 3825410069)) (lf 56630687948871) (lf 57731273498697) (lf 112157702848517)) (node (node (lf 88255274378863047984037892) (lf 7231862348601457147924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 121509793800333) (lf 111830139851395718072385586) (lf 113261241024556))) (node (node (node (lf 1646745) (lf 124807187365900) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 936852087324147744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232775721031) (lf 3277077)) (node (node (lf 11879587985) (lf 120960775381080) (lf 11879587985) (lf 11879587985)) (node (lf 466997) (lf 8191327254005001420868) (lf 466997) (lf 466997)) (lf 1810641) (lf 3277151)) (node (node (lf 1269787) (lf 990874390923231246) (lf 1269787) (lf 1269787)) (lf 8486466157489704943750) (lf 909355) (lf 125351842578437)) (node (node (lf 10847144904496058220550) (lf 999902481302142996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 114912858300559) (lf 9224480056518695862450) (lf 15436464230)))) (node (node (node (node (lf 1335429) (lf 12483264602) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 846773497035620374) (lf 7046897705) (lf 7046897705)) (lf 12396576851988690042896) (lf 2023657)) (node (node (lf 80999653353768227677749252) (lf 138001327063072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409704) (lf 120958896865316) (lf 97318457409704) (lf 97318457409704)) (lf 1549287205854937160) (lf 3522861)) (node (node (lf 46731190542357) (lf 7969660049559096819724) (lf 46731190542357) (lf 46731190542357)) (lf 175925618933792) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 87421577519247) (lf 7674674275065304383502) (lf 87421577519247) (lf 87421577519247)) (lf 15638077641) (lf 8389533805) (lf 14227767324))) (node (node (node (lf 1351813) (lf 117661569302606) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 990883187821690906) (lf 11745452195) (lf 11745452195)) (lf 14430134419) (lf 1108019664322756792)) (node (node (lf 1216014781417381894) (lf 1044959919260631078) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11363716797751741530132) (lf 891816092124102704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1777865) (lf 3162439)) (node (node (lf 118208171548823) (lf 990883186882166796) (lf 118208171548823) (lf 118208171548823)) (lf 97926681115941660810297348) (lf 131407277777095) (lf 1425413)) (node (node (lf 88521290481808) (lf 6789095454835348815892) (lf 88521290481808) (lf 88521290481808)) (lf 44535388872717) (lf 16040911055) (lf 1026937273877037140))) (node (node (node (lf 79791760605869320014184452) (lf 14362214486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 990883188224344096) (lf 103915460059277) (lf 103915460059277)) (lf 119311307415701) (lf 3326217)) (node (node (lf 3288473613) (lf 15235514556) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 972885284268736580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122609909481630) (lf 3178841)) (node (node (lf 5973155865) (lf 990900779068473356) (lf 5973155865) (lf 5973155865)) (lf 98531217821735768226848774) (lf 62129454227529) (lf 13825531982)) (node (node (lf 125905692565667) (lf 6789149498030877360148) (lf 125905692565667) (lf 125905692565667)) (lf 8707800064226900869260) (lf 2007251) (lf 126455380754476))) (node (node (node (lf 1812045835) (lf 138001326915598) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 990899680899006496) (lf 131403519221903) (lf 131403519221903)) (lf 52232641372183) (lf 3227927)) (node (node (lf 1204243) (lf 127558584336488) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 990910678565584966) (lf 101716906541208) (lf 101716906541208)) (lf 14564335777) (lf 3457381)) (node (node (lf 86871821664394) (lf 7305631307199385174030) (lf 86871821664394) (lf 86871821664394)) (lf 5973286983) (lf 1958125) (lf 15435874309)) (node (node (lf 127005338427555) (lf 8191246162823429537812) (lf 127005338427555) (lf 127005338427555)) (lf 122609573945487) (lf 7852564565) (lf 112162266251316)))) (node (node (node (node (lf 1335435) (lf 1523824) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 120958896750614) (lf 15637749927) (lf 15637749927)) (lf 14027448465) (lf 16577798329)) (node (node (lf 95117487743115) (lf 1044959918857977888) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 6789194543922755797030) (lf 1466419) (lf 1466419)) (lf 1549287205854838808) (lf 3424565)) (node (node (lf 83418980840614172431630340) (lf 990874390789013516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 13624713411) (lf 128108474179749) (lf 3473789)) (node (node (lf 720663361889681550) (lf 120958896685070) (lf 720663361889681550) (lf 720663361889681550)) (lf 5302231115) (lf 7315693645) (lf 15435874332))) (node (node (node (lf 319495) (lf 126457662455886) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 990893083426488346) (lf 12550758539) (lf 12550758539)) (lf 64327403610133) (lf 1711436586065756268)) (node (node (lf 96217938911371) (lf 138001327194160) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996995749) (lf 999902483181191216) (lf 103915996995749) (lf 103915996995749)) (lf 12765696389844702937114) (lf 3342663)) (node (node (lf 963857191877664902) (lf 846777894411108364) (lf 963857191877664902) (lf 963857191877664902)) (lf 117111747322053) (lf 131407143297191) (lf 954862082686615557)) (node (node (lf 12013838499) (lf 6789122476433113088020) (lf 12013838499) (lf 12013838499)) (lf 114912724082829) (lf 62129454063665) (lf 15302115428))) (node (node (node (lf 1646727) (lf 917594) (lf 1646727) (lf 1646727)) (node (lf 103915460010125) (lf 7969786161343779700768) (lf 103915460010125) (lf 103915460010125)) (lf 134704470204565) (lf 3326221)) (node (node (lf 5436219409) (lf 1044959921273897028) (lf 5436219409) (lf 5436219409)) (node (lf 466983) (lf 120960776110168) (lf 466983) (lf 466983)) (lf 14967054545) (lf 3293529)) (node (node (lf 14563877015) (lf 999920072951316492) (lf 14563877015) (lf 14563877015)) (lf 127008023060679) (lf 15638257865) (lf 14227767303)) (node (node (lf 125906229469349) (lf 990888684977258516) (lf 125906229469349) (lf 125906229469349)) (lf 1695823) (lf 2023635) (lf 12081020980))) (node (node (node (lf 10403029131) (lf 1022435872601735188) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 7969930276531855818784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122609976631495) (lf 3490077)) (node (node (lf 10134659219) (lf 6051171644292049518604) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450842) (lf 8191327260602071187536) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1859683) (lf 3457387)) (node (node (lf 18143888236565) (lf 8560009904213916385294) (lf 18143888236565) (lf 18143888236565)) (lf 7047028805) (lf 1941675) (lf 1106032)) (node (node (lf 1035923583082487942) (lf 990910675210141716) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 122609439662223) (lf 2007253) (lf 8412679166894570913844))))) (node (node (node (node (node (lf 155655) (lf 12080513076) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 6125039690877872898070) (lf 3825541159) (lf 3825541159)) (lf 8781650092566125297806) (lf 2023543)) (node (node (lf 13624270987) (lf 1044959918186889238) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 999920074293493792) (lf 7583703085) (lf 7583703085)) (lf 9076798002144061571270) (lf 3195173)) (node (node (lf 12013723795) (lf 7674485122781442850828) (lf 12013723795) (lf 12013723795)) (lf 12685099188) (lf 1859779) (lf 3359091)) (node (node (lf 1279039888305635340) (lf 6789149494732342476814) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14027399367) (lf 1859787) (lf 11543085084))) (node (node (node (lf 7158066364012550996100) (lf 112157702963276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 999920073622405142) (lf 15637815465) (lf 15637815465)) (lf 6107603027) (lf 16443580633)) (node (node (lf 918813498284261508) (lf 1022425978070679588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 846777896827027504) (lf 12550824099) (lf 12550824099)) (lf 14564384969) (lf 3547567)) (node (node (lf 954846693886673028) (lf 6493974566855176880140) (lf 954846693886673028) (lf 954846693886673028)) (lf 1613893) (lf 1892455) (lf 1089564)) (node (node (lf 999886538786652302) (lf 990906276760911886) (lf 999886538786652302) (lf 999886538786652302)) (lf 6107521035) (lf 15906676941) (lf 12080889908))) (node (node (node (lf 1630343) (lf 125358553464916) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 990906277566218266) (lf 59926403915789) (lf 59926403915789)) (lf 119311307530389) (lf 3514795)) (node (node (lf 7600842263877932630150) (lf 138003474743352) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 999920075367235632) (lf 134702591025317) (lf 134702591025317)) (lf 1826911) (lf 3178833)) (node (node (lf 3825410071) (lf 936852085981970444) (lf 3825410071) (lf 3825410071)) (lf 8412670170696942895236) (lf 9076870067985174806694) (lf 1523719)) (node (node (lf 55528894308389) (lf 8560009907512451268628) (lf 55528894308389) (lf 55528894308389)) (lf 114912724033677) (lf 13577312604388730732592) (lf 98967589650476))) (node (node (node (lf 1384593) (lf 15435956326) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 7969822190140798730272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9003002017000365523092) (lf 3178773)) (node (node (lf 10805715085) (lf 120960238510160) (lf 10805715085) (lf 10805715085)) (node (lf 974871) (lf 990906280384790596) (lf 974871) (lf 974871)) (lf 14832836817) (lf 3490139)) (node (node (lf 14563942553) (lf 990873291411587086) (lf 14563942553) (lf 14563942553)) (lf 7896134315035445444742) (lf 909421) (lf 1089626)) (node (node (lf 8412526040113556504708) (lf 936852086518841364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 100949364581849158054887438) (lf 1859795) (lf 14362722390)))) (node (node (node (node (lf 548899) (lf 1026937275756085332) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 990882088041611286) (lf 7046766629) (lf 7046766629)) (lf 62127843434573) (lf 2023655)) (node (node (lf 1155085) (lf 1022408385615937568) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 990888686051000356) (lf 97318524526761) (lf 97318524526761)) (lf 9076798002144061472918) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 6789068428839538032652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 466977) (lf 57731139018789) (lf 3449251)) (node (node (lf 88521357582479) (lf 7305703364793423233038) (lf 88521357582479) (lf 88521357582479)) (lf 14564270277) (lf 1663147) (lf 1523740))) (node (node (node (lf 565253) (lf 13691125836) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 7969714100451206758426) (lf 11611234467) (lf 11611234467)) (lf 14295916739) (lf 1908921)) (node (node (lf 1171471) (lf 124807187578918) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 8191183127821809025072) (lf 29140480991253) (lf 29140480991253)) (lf 14564384921) (lf 3227973)) (node (node (lf 10256777027746147745798) (lf 7969714092754625363980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 55531042086981) (lf 108202919607636519910162470) (lf 1294343)) (node (node (lf 1297054836503805968) (lf 6789077440436839301140) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 13893198019) (lf 7584211047) (lf 113260301598798))) (node (node (node (lf 335897) (lf 14362034262) (lf 335897) (lf 335897)) (node (lf 11068532859376786243596) (lf 6493992592248802672672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 121510599237829) (lf 3227913)) (node (node (lf 3288473615) (lf 138002669469776) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 990910677626060856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14967038111) (lf 3342673)) (node (node (lf 5972893717) (lf 990899679556829196) (lf 5972893717) (lf 5972893717)) (lf 98530627489893313900199942) (lf 57731273498665) (lf 13690830853)) (node (node (lf 88255274414891845003001860) (lf 990882087907393556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130306960629901) (lf 2023669) (lf 117659287601196))) (node (node (node (lf 1646761) (lf 138001326899212) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 972880884343177248) (lf 97318524510351) (lf 97318524510351)) (lf 65427317923927) (lf 3326229)) (node (node (lf 14027071633) (lf 1044959922616074328) (lf 14027071633) (lf 14027071633)) (node (lf 466985) (lf 8560262135479863541828) (lf 466985) (lf 466985)) (lf 14832771233) (lf 3318163)) (node (node (lf 50029725442067) (lf 990876589946519566) (lf 50029725442067) (lf 50029725442067)) (lf 1646665) (lf 811083) (lf 15301640197)) (node (node (lf 96218610196643) (lf 7969876226739257507860) (lf 96218610196643) (lf 96218610196643)) (lf 122609573945543) (lf 8389566565) (lf 1425520)))) (node (node (node (node (lf 1138823) (lf 1523802) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 990888685111476246) (lf 11342766245) (lf 11342766245)) (lf 12396716465226405969936) (lf 2023641)) (node (node (lf 81000833945388945089052676) (lf 1022424878290599968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 8191246171619522560036) (lf 97318457409680) (lf 97318457409680)) (lf 12691760790363645214744) (lf 3178801)) (node (node (lf 46732801187861) (lf 990873291277369356) (lf 46732801187861) (lf 46732801187861)) (lf 4765294659) (lf 130307766132901) (lf 3391869)) (node (node (lf 122606218076311) (lf 990893082621181966) (lf 122606218076311) (lf 122606218076311)) (lf 15638143177) (lf 7584194637) (lf 14362001436))) (node (node (node (lf 1613957) (lf 13825163342) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 846773497304055834) (lf 12550791339) (lf 12550791339)) (lf 1744981) (lf 1024123)) (node (node (lf 1216014781350232070) (lf 103365904982064) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103916265447603) (lf 936852088397889584) (lf 103916265447603) (lf 103916265447603)) (lf 1777817) (lf 3211591)) (node (node (lf 118208171532435) (lf 846773496364531724) (lf 118208171532435) (lf 118208171532435)) (lf 97926681115943860034904068) (lf 135805324288199) (lf 1425541)) (node (node (lf 1335331) (lf 846761402273316884) (lf 1335331) (lf 1335331)) (lf 12249124497688531386436) (lf 16040911023) (lf 14228373588))) (node (node (node (lf 1187975) (lf 14362312790) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 6789194540624220913696) (lf 103915728511141) (lf 103915728511141)) (lf 134704738771093) (lf 3195149)) (node (node (lf 5435957261) (lf 16846127292) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 120959433932868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14967087321) (lf 3211609)) (node (node (lf 10268893333) (lf 7969930265536739541004) (lf 10268893333) (lf 10268893333)) (lf 118210990497987) (lf 13282128667113555558440) (lf 1026937269984591877)) (node (node (lf 125906229436579) (lf 990883187419037716) (lf 125906229436579) (lf 125906229436579)) (lf 8707854109071898132620) (lf 2007219) (lf 11543642156))) (node (node (node (lf 5033271307) (lf 138003474399246) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 7674737335355692335136) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415303) (lf 3277079)) (node (node (lf 1543675923) (lf 1044959923018727518) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 8191327255104513048646) (lf 103916399648923) (lf 103916399648923)) (lf 1777825) (lf 3359079)) (node (node (lf 102265185853586) (lf 7674566188674247294990) (lf 102265185853586) (lf 102265185853586)) (lf 7047028807) (lf 1941731) (lf 15436144742)) (node (node (lf 783718705347707014) (lf 7969930269934786052116) (lf 783718705347707014) (lf 783718705347707014)) (lf 131405666967695) (lf 7852564533) (lf 113261777895476)))) (node (node (node (node (lf 1597579) (lf 1523836) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 990899680227917846) (lf 11879653541) (lf 11879653541)) (lf 14027432137) (lf 16577667257)) (node (node (lf 112709673787531) (lf 1022408385884373028) (lf 112709673787531) (lf 112709673787531)) (node (lf 434227) (lf 846773498109362214) (lf 434227) (lf 434227)) (lf 1549287205720621080) (lf 3506485)) (node (node (lf 83418980840616371656237060) (lf 6789095450437302304780) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 14161584323) (lf 9003074085041039229124) (lf 3506557)) (node (node (lf 8191075032088930599054) (lf 7305793436785970806798) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5167996995) (lf 7315693613) (lf 917532))) (node (node (node (lf 581639) (lf 13825343566) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 936852086921494554) (lf 1417261) (lf 1417261)) (lf 12544308436063486623812) (lf 208915598884980)) (node (node (lf 113810124955787) (lf 138003474677808) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996995733) (lf 1044938479454978096) (lf 103915996995733) (lf 103915996995733)) (lf 12765696388194831515674) (lf 3375437)) (node (node (lf 963857191810515078) (lf 7674674273965792755724) (lf 963857191810515078) (lf 963857191810515078)) (lf 125907840344261) (lf 135805189808295) (lf 12080685108)) (node (node (lf 11476983971) (lf 846764700808249364) (lf 11476983971) (lf 11476983971)) (lf 121509793849541) (lf 13577312605488510992464) (lf 15436333158))) (node (node (node (lf 1187973) (lf 1015898) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 990888685782564896) (lf 130303739076749) (lf 130303739076749)) (lf 9003002018649834406084) (lf 3162383)) (node (node (lf 9731956877) (lf 1022431477910601798) (lf 9731956877) (lf 9731956877)) (node (lf 466967) (lf 999917877149286488) (lf 466967) (lf 466967)) (lf 1827033) (lf 3342681)) (node (node (lf 10805780629) (lf 1044956069225103372) (lf 10805780629) (lf 10805780629)) (lf 118211393151171) (lf 15638257833) (lf 14362001413)) (node (node (lf 125906229502117) (lf 846777894947979284) (lf 125906229502117) (lf 125906229502117)) (lf 52232238784583) (lf 2023603) (lf 1523886))) (node (node (node (lf 11476770955) (lf 138003474448404) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866318) (lf 990906277968871456) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 118211661586583) (lf 3211553)) (node (node (lf 10403094675) (lf 6124958620587021942796) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486385306) (lf 1044956073788506192) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 827491) (lf 3285391)) (node (node (lf 18143888236557) (lf 6789140487533087719438) (lf 18143888236557) (lf 18143888236557)) (lf 5973352521) (lf 1958115) (lf 1015813)) (node (node (lf 1035923583015338118) (lf 999920073488187412) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 131405532684431) (lf 2007221) (lf 117659824472116))))))
set_option maxRecDepth 524288 in
private def p21559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc00846b18dfe1ac2345c6ff0d15196e37f865a8d9b1bfc37d46658dfe199235dc6ff0d991ae637f86ba8d5f1c3435746758e1a19d2335c70d0cd51a9e38686b88d2b1a9c34a46d38de21b4a33ec6f10cf915ce38285728da31c1438143198e1e0c6234ec70f0d391ace38786d08d471a8c35946cf8d461b7a35ec6a30d9d1ab635186bc8d1b1bbc34646438e26190a354c7130d591a3e38886e88cab1c4434745cd8e161732329c7070b990c66354831880ab195402a464d8ca60152325c64d00a9191632580548023191400846438c8600425b9c5af0a022dca320c6370c8112f631c84bc898318e426044b98c7212e225dc639097512fe31c84be8a2b13fc28a4bcd808e2f325c4c04117112d8610b8b6096c701145b14b7b8a062dea5aec04716b92db62dc8b6c96ab18ec5aa4b3780662cda59ac21d16692ce60198b3884bf03ac12f4bd580fa2c920fbc04503ed07e602281f883f701140fd41ff808a07fa1b5c04706d50db6023836c86d3011c1b44367808e0d9a0fec04503f9078e01a81e2961b011458643038c760c0a055c0310155029e01880a6838714240e143258a0e0c92094c0330251049e0198126824b00cc09240c78082031a2a3c5050a8d04ee021813a827f010c09f413d808604f2061c0410185031602080c4815300c405440ad806202b209cc043027104ae019812a8a43140c29045238a06148a2a2c5050a89150e28285428a8314142a041e1806a07820f2c03503c9079e01a81e6868b00dc1a24343806e0d0a1a4c03706910d1e01b834685f718ec17d42fd8c760bf217fc63b05fd0c0631d8300962318dc58845258a06149240ac63710292f2e31b8bca96f301145bc4b09806e2c22043c0870b210c8e1b58507064617b25e9c589047a08ec2f68bd1886610d40134bab829e00bc5d54bcf953e2a9c1708a14979b0c841b448158c7220525e5c63910bd2f265e48047091112be09a84af17952f2630884891792122a5e5c6110912122c1c38bc986460da25e3c42d08c92ece2fe8bb2978b0ec405f808c975b12d45d64bc382fa060c4924bc182d20bd24fdc4af091127d64ff818312b925a64fd896907c227d25dfc32f177b27c45218181129d2ee6019803717712eee2f7859b0c7b18dc31e46938e0a1a4a5dcc4b108c124ae1d18b0a8c7f18dc31f425184a21642362c7050d892486490892b030228b2490c17d030624825d5c43b17552ede10188b4975309bc181409b80aa2ea404d4bb5894a121a37ac7050de92ece25884648cbf00e4388865f0165193e386864f00a9144e2f7859b09fe0b540e285130c7a1bce379870f0e352ec60ad8070975f1b54338c7110ce12eb625b8070973f05945cf4ba3835e2e8c33a4bab9756046c36b86698e2619a25d5c37b093d2ea65d0864c96b303dc097465796b2195a350c70f0d412e9e2fb87098e1e1c242e646d98e1a1b625d2c7110cbd2e8e386868097431c4c32b4b9f81da01c25cec0ef00e12e6e02a81cd0d0e19325ccc2c3060d2e5e36c870d0d95194602a86510dfe2e5636d849e9727010414146898e1a1a223b9c7710ee601c20bcc5e30bb22e4a0bbc179003605da5c9c4a909152e4612c830888d3082c0e5446188c217542344b8f86460c6c22f4b8d8b4619025c5c2a9054e2dda37cc7050df12e2607180c4970f0d342954b7f872201c25afcb5f00a91bf62508b7e8ae71bf42b94b85881e170a5c1c0c1080d2e061a083d096ff10b424546e18bae17ac231448f8e461b8214bc42f0862009a14ac29700ce0a52244c48f0bba12221d7c3b1075e009a299c5010a652df628285b506ca184c2a34b7b843a085c2904b798a0a14240fc46e78a06175c5868b1f043a1482323c6470dcd2dde1d683ab004d2dd614385c096e7152c2964b718a0e14240134b6f8e3a1b0e38286c287731664207839d01260ee238cc17102e6009a38bc5c10e031c5c38c8700968316ac5a04b6d81822dae11b827e96d3140c2d48b4096cf12e41dc86bf8dc21c8c35f4b658dc21c8c38a4b6383ee16dc0fd4b61808a07dc2db8b1e96bf1bfc3284b5d86360da216cc035042e06ec0f242cf859e175c16c4b5b8cd22d66389867e96af040c08085ec96ab0a8417d4b53806617f42ff812a96a30e1c1f8842294f3177c2f5848694ef29dc53c837314f92a065408a85070229f2540c38306fe2a0253bc37506fe29da5a7c03302c201c259ac53b07162cd25a6c5050a7a16425a5c60305a52d262ff82d2968f0b4c3028519068d2d16023832107520d9a5a1c385070e0f425a0c63b0462164259fc5b5167b0ea42c8425f8062097c1e580a8966b011459a4b3b808a086c0384b3981fe049259bc0ff02c2049259ac1fb004a0daa599c48108fa17b2598c16503692cbe023838b00e12cb62ac81e49657096414d4b298646009a593c2c70bf60792592c25d01492c8e17a85ff05ad2c8605280a70b560992052c03101491a1e3898686963f085c02281bb03f50056022821b03f600540384b1d808a08640fe46b58e221ad258dc41f00e12c661ca8070881716e420544ad8c2212b424349cb86be009a28fc5030a3d1a9608b89ca8c9319243524b178676009a58ac1df1627140c1a08524962317cc2d1863c961f197c38886c6961b0a9c0fd4b0b8c72109c25c4b0986360e142fd85fd068d2c1e032806b0535) (ReplayFast.packedGroup 6 0x99a68bc22103c911462288c569a2b0d344714c238c06308a5facbf50829344e2ba857d04fd344624d86b90db5343e2d4851e9a1b03f40924d0b823a342633786cf092d341e18d83469a0b04ec681c47f090a17b2680c21b03f533fe07e8157027533f607480a499f70a9c11d82fa97cf151c5f3854099f31494111851e99ef169c19d852499eb16ac13546198c3218942f64cf3808601040d34cf18a0a184c6204cef88ca0f342314c41885a3102382c5010e0933b65b284be99d718f45b28b2699d32ea43808b7499cf0a7c30686528aab083c2aa4ce594b60c345324ce382b604f2670c71d0da216fa66fc3650c26121a66ec5a904d12cfe2828b3e962718045894cdb8a9616bc5ba424b850e092a5bac59916e917362b985cc99b32fe41a1831b090d335e2ac863499ab152414285c0962b16ac58a44678682169c29282cb08cd334e165846099a316543204ccf8bbe0c02666c51d08c9332e2d383d107b2147c07585630ac201c2664c26d04d2074c1198026998f152c2884cc58bba18d2611c5a91845324e08381090c35189e64983428c37189c30d41338042006c0998c5c99872d5c6584c518562072a5a2c36b06ce2d146284cc18212041c2f64cbf80f6037c05280a718ee030c65ec3a90b722e6a65dc1f50b6e09ea65cc43b01ee047265bc5750b060f521edc3db0af60f4a65ac3cf07861642659c2a704760c02351c371062e046c35183309963057c09346ad84ee2e6a348c681035d047e06980290296047c336865b16be001404b41ed8a5207b41aa86ad0d212cf61a383430b4e2cf2657c02901ae191223bc53708ee0daa656c57d0b1e0f5a655c021003a05ea654c1830235329e07c817d0235071e0e383348d0b180c292465588760c5c198440980ca029a202c4050811155601e802d037215440f686550d0a19142aa81cc989301ac6244ca58b9e17742314c378aea160c1eb4b9b8b5630da351c6a30cdd154601685510a962e6a32fc0790cbd328e62b81270bfe2d5a650c59518dd327e1bb864e993b01bc14c4c9b8b2a3092229c3bd07961642222c44508a617b264ac14301ee046c64a80b299330fcc0634c97821601f417b817a992b19ac3314c9388320d9a648c51d068d323e08585ec991b06f40f242cd844600845ab82cd1917146c0f24c89842e07da643c5fb0a41186e30d85ec990b03fc0934c83895204ea640c0f90302046a63fc559068931f603e80a68cc32e843304c7b80e602ca63cc51908a60d1a63bc07b01be031263ac07f18e703ac05349cb97a231742438137139531c610f81e498df1c5c31e4c6d875e3142635c29f05da0aca33ac14518c603ec3318675025d2dfe01b8b7e98d3181414b846498cf1bcc2884c65819e033452d4c6380f202ca630c0db01a225c2560c37f06f22b0262fc02b005e00b44e648e186fe23aa459c8e1116614a44774c5d97a2122a62dc5df0bd6122a389c3850e2531660dc81ca98af058c0954c5584620bfa629c159027931462da8590989f1a7415a4c4d85da0a7c08b82b498970a7c6104c4980ca0a62623c3a1077531165af86db0935310e2d08640988318142f64c3f8b6a184c1b28540987b17c431f4c3b845a09fa61cc6030bd930de1168590986b07241594c33884e12ea618c1df05ad30be17b85ec97af180c5eb4c2d84d60f342924c2b97a60c025fdc419075216d45fd4c298bf62dea613c07b004d30962f9863c8273055c09c4c2383be1482610c5010c161c2260fc2a105f92c563008b14983b17cc31f4c1b8ca61c5260cc64f0cc5305e2c78268982b086c0fe4c13885a118a57cc47315f1304619c845e981f0a841694c0d82b204e2605c1df181316a42924c0784620bea602c2a10bd9300e1188b54980308ec11e829697ff01fc0524bfd83a609925bdc60f16f5061e1da871f0cfa061a5fdc36508052fe618f834297ef05b41814bf58d4e1b2a5f6c01d05552dee2ac85410a8a15d42db8b7b17da07da5f9c5b70a812fc6369871e97df07842914bed837614825f5c31b06cd2fa6216845e97cf08740fb4be5857604925f1c3310d46015219fc5a7067e147a5f0c23705052f7e11282f497bb09fc140823503f52f6e0b0812497b308dc17d472396ae04922cec59d0e452f5e0ef82d09753168c31e4b9f89860d0421684a10c02117a5c0c4190752169c2618b80971b020c0624b878b4218f25b3c5a70c020d0428f4b598b422cb45a3cb650c792cb621483a109712cae1138564964f0e8c25c4b218912121c21a81388e470cbc28844058b061012389c31b06d51c461d08b0a813700a404d45138c6e144a387c63916cd1c3601b8b468e17088459644af80b212ba383c03116411c163048b868e07088459346ff8c762ea237dc03b16b11bde1128b9e88d300b423446f18c6e2e32373c0450dcd1bbe0ad82f48dd303a459545318a0214c2297c5010a5d144627f8510823300ac08c452b8a0214aa0e6c02d0399073e01681ce839700b40e54333805e0cca198c02f06610cd60178334813300a404c40958052025204bc029012d04be01d812e823b00ac08e40b1807202c2059c039016502de01c80b6816b00e405a41ed807a07b208fc02b023d0cde0178336823700ac08d4351807e0d421a9c03f06a50d3e01f834e86ab00fc1aa452d8a0214b2329c7230ca51b7e39186f68023)) (q (ReplayFast.packedGroup 6 0xfda0adc04b054a2d22027c253196a029a025c203157e083c54680210402013c0f081e50b52082454f81f7045a09a40258b670036102417a404f840200841018abf04122a7c0fd820f151a0064009801b00960a5c21b804f01ea22e445e82ad02420ae44ed853f023a2ad433786cf02b612c455c415b82b62854029804f038d080e00c80130042006c0258297040222e445e862913b60f0455a8703153e080c546870b0c3a0ae2385c63303ca322c666462982c22d4c6ca43c18032004c010801b00960a5c0ad8a15022218cc55c8473078218a423243c18c662ae408880190026008400d804b052e10dc029804f01ea22e445e85fd0c3a126c23185ed0dae042c3348a370236329c6c68a58838f11cc24d404b82b62854011804b156a071c15682a5078235ac4ed870b05ae32445598d090c662ae26b5c3c1038e0a941008021117222f408182c91ad617b46cfca9f0a7314e40fd4d0988e6014c0278cb9087634221e0c04b0402008455f83c104122a7c30781fa96f7006c05241c780960804010870b038e2afc1078209151a2a7c0f28b7b03f5071e385804b156a056c50a80530402008401188b9117a18cc55c8473038e142c5bd81fb153e080c5468c9115660c5c6ca89db08760cd435586b503d60d4a6cac61d16ad071e0ad8a150402008401188b9117a07945468203153e07ec293853916ae276c6ca831700a611cc1a986b70cd21aa40e3470b809600842e786290783080455f8209153e07ec5b1854080970804010870b157e083c546804b0bf617fc0f2404b840200843858abf04122a7c0fd860f03ee083c54683c1117222f45ab804b03c207946c785a9045a0e146bd82690146359a025c9db040200843858abf04122a7c0fd860f03ee083c54683c1117222f415682b9086a043451b804b1a4f18c455c404b82b62854029804f00960e14559843b197202ee693866e8097056c50a804f0096080407a80231ace0d9c1ee80bb131a318c331866b1972047408c8ab31afa06046cecabb079a24da385c15b142a014c02782010026008401188b9117a18741c586290c661c0c5ab8ab9153e276c1018a8d19222acc21d8d9d0ab21c2c6ae82ad1972199c3378ba50d9e367c24d4d9d9572056c029804f0096006c00c80130042008c45c88bd06d20dac1ee846b17a2122c24d85ed07fa1b54085898d174a36721e0c62f07811c0e29d81fa87830bcc1008013004222f455f820f04122a3454f870303c207946c781fb03ee16a411683c11af5367e0ad8a150096008c45c88bd08d611c46c88367157a14dc1ee8d450bda26340868d9d98c628da1e0c26907822d326cdc1f7153d071e029804f197210ec0e34d99879a24dc6cbc1811aed36565598d9387220d1a6c8c38b06d5363e0f08d0f03c936360c0893701ce35261e680a69647363449b415b84023524553815b16460bd25cec01900260e345ce4d8d8766362e07380a69b1311ac236813d03222af26a4c20d151a085455f88b9117a08040108207153e07ec29c8cc10bfe35226c3c17d14b1360630f862b19812c8e6c38109117222f45918a9f040636245464b2382b6362c55f8d8701fa041c10088b9117a14e46c08b229b17361c08488b9117a083c10a8a8d154e362630782b89b0f08040108d87157e08246bf4d87917222f46c385ff1981361e07e81070b9e18741694d8587660ed46c1c0a7126d3606084802119820ae46454d7f83f62a7a6bec43708760d0c5594d7b86360e141a14d7981ae0ed404b4d7780ea025a5d1c145174604ba227c3b51576113c5594d75956e0fcc4c64d7384360bd26b8ccbf131935be082813a9adb01ec06f80a68e631cc439680709ad7081c1018aa7058a2a326b4c07d0e0d327e01f8c9e9acf004c00c8070855706f415542c796ae049a15cc2c7057217b26b2c37307be105218ec31d0689358e0928b5316ad35861e6844f0685357e308860f06d52f8e01f831717c5357615c81e4975b10745d64d5b8b6a150a6acc2c317b5329e0a58ca680ff01fc04085909aaf14741a24d5587c602ca648c3911921354e1f080b29a6f00ac69b4d518056053c1bf8d369a9f063c65f4d4d862e14a41a84d4b80e60ed404c43f981be02921fbc03101ce01c21f6c3ed07ee16421a4c31f069109d61fc83ff0b2109be13782750b2115a61b780690d5619541d980a6849f11cc09740f981f20ac408c4249849215a41274bcd871614ec5e64d498a360b626a3cd09023535161fe83669a87080c0dc81ce9a8308a411085209a7f10b425285fd08c90216042826f018d2d6e0d78b5b02352c660788b1883f309c40fc801d018d34f6017837b16bd34ee1c683c508b60d0a69cc079016121ee132826b01d2029a43cc8790a5221ea5dbc08316e119d606686748533010402b82830531227e44f8bb7115534de5af866d023534d601a803104d534ce0ab80fd024d34c603581d9025534be1e480a6913f083c104889e914b00bc01688a4802f005c02b80a69a5b0b1468b488580f6031a43ec14502962214686887c9a57057c0954baf825e2ebc24b4d2981fe04a2693c6cf093d34360ab8d0c8caf195c0d74d178a06142468b4d258036029a44bc50f112d348e0a2812e9a430fd463b4d1f885212ea68ec38d0689346e0b0812a918b140c28288471096152c42448a19142143c4624d198442) (q (ReplayFast.packedGroup 6 0x1d403b8a37021a042c2f686070b9a105c2d8841482b7047c54689db117222f40b48115022e14e430e8937030228dc55d8105021a042c50a851702b600ec21b802b0096008401188b9117a10ec6be8ab3078a0d1c55b850b0a32035c1bf85ed0c961a1c6a18d9e8c3b006c00c80e7014e080c55c843b15660f3455d4203872e080a29cc023117222f452c817d030628dc49b8abb020a04340858a1502b6072c28b426d81d60f2463a8706839710ec6be83cd156505a64ed801b02d20b3450a81cb14b205f40c18a37126e2aec086810b04da2ae4204853906fe0dec55b8ab3078a31ca29cc143007600ac02586508813032406d8c7d07922ada136c8b9117a186a0e5c9db02d20b3450a811f151a22e445e81cb146e0434085826d1ace102428bc61b157110260778ab70192050c01d802b009603d41bf8b5f0cda0474158862f154d09b64ed811f02d20b3450a8409126e2aec0a1803b151a00ac02580f50042059c0b28ab9154e0ac408e866d0d1609b462c8a9f19161c0c55a426d809602445af837f09de2ada131c2630afa09b2204c143151a012c07a801b003200841fb80e7014a0594383823f154e08b4158811d0cda1a2c62c8d9a83970b3450a81430096006c00c8181126e2aec1fb80e7014a029c1e48d8d02ce059411f83b3156e2acc55c8aa715820ac465c866d0d161ac40e5800f06610b3600c8105146e05f40c08a59126e05641fb416980d20dbc1c58395072e0e4455a8ab715722acc0a7815b142a04140988d87146d056e1cb8ab9029e0e2c55a836f01ea14e40ad41318056012c00d88b9117a041451b8181126e353c053898d0766187208fc9db0056012c00d8019117222f40b48a15020a28dc166811f14b2056428b84090262060449b8abb07ee039c6a780a7079236341c5898d07662adc5598ab50c3b03445f14409804622e445e843719221024559413193b605a450a85170572047c52c8159059a012c07a801b0032004c0988d37156603240388b2f072a2ad455b86a301ae0ecc6c14517917222f40a7832a857300845a5413182d2285408f8a5902b20b344ed804b01ea006445c88bd0c3a2dfc55a80c9007e34da08fc2cd02d228540828a370212276c0258021004605f40988ab30722324428e8d57057210dc0f283b3055a181408f8cef126d04c64ed8169142a041451b817d02960b3402580f50032004c01088b9117a30e428b8ab7072a01c40ae8131157210ec5a58d3701a603346b88936969700fc01e8ab50e062a7a28bc169142a041451b89db1696145c55c4b4b81b605f40a580f5169530e64ed8169142a041451b817d029603d4064851715722d2e21d8b5a8a2f05a4255ca15117222f4649440988760cae6498ab8859b05a450a8023117222f41b78409156a1874559837b06f22ae455b815d08f2359c20e836682d3276c07a8013004622e445e812d059a2ad41c5861d1566145c1bd837915722adc28d8a5916962cbc0b4832b131a0fcc63483688657050c1bd8ab9002603d40118379156e0e2c28d8a5916962cbc64c86770cca19cc23b804d0036008445c88bd065624dc12f84ab07ba0fac1f88c630b2228dc129810d0216078461c81e28957004c597838b004612aa195c07306552d2e1bc8ab7009a050c07280eb131a24dc0c18073065619fc0d7432b830601345d08669012e0cac654451b82ce03bc6b34517917a22e41668ab50c3a2acc1c589db028600ec015804b0032008428b851b00ca0324322864f0ce219643198b4514b20fdc07780e1126e2adc4c68d4b047e07840f182a51695146e0a1803b0056012c0098023165e326433b851b16bd32660b38a5902d22d1607a8b4498d314ec5e74b45825a348c2358b35179d146e0b38a590716036c0668ab7131a0fcc255c4ab06cd145e45e88b9059a2ad430e8ab313b6008455c8c690a36078466685170a1610ec1c58143007600ac025801b004622e445e8d09066e1aa436b864b1932094c0538b4508d6126a64cc93704d2035c065822d156e32644c64d0980360ecc0538937076a2aec2768ab6999b10ec0a1803b0056012c06486508a3731a428d850b13b622f445c82cd156a1874559843b028600ec015804b0036004c15682a503be32e4169866d0d622d7c19b80c907662cbc0548165126e034c52c4c69917a22e41668ab50c3a2acc4ed8143007600ac025802103ca0ab41528cb90cda2d7c5a4801301922cbc01082f303c91c3600d801900260084634461d8716006c00c80130042008c648851d052e079415286050e1a18742f642cd93b6050c01d802b009603d400d8019002600840118409059a2ae419a8ab30722324428e8d57086e0a5c0f282ad0c0a04742318cef0cda0f1449b8b5f0d57035c55b4335828603d401083170876322c65c82ad03ca142c19a85390d55322e07a86670a7319c412742cd804214e40f282a505991c2e00c8013019201c40b4862985be2a9a29cc12d004215640fd8633179d10261ba837115720ae455943c188ea2af426b8aba859b18cc5a442b9872e0084011851d03ca0a94319870c82b7050c01d804b00360e541c88ab7156632bc2b489368097012c5538215157e08345468207153e080401088b9117a056c29c82cc82b7012c5538207153e080401081fb00962a9c1068a8d042a2afc010820102b615640f2420382ce) (ReplayFast.packedGroup 6 0x11ac2388473157a2ad41c2836704060f741f7864f1a6e2adc3658d7d0766105218cc01b063224dc073840889cf0f1455d439985ca2a7a19ac60f0a810c660088abf142a057455c816913b60c6406b8ab707322e7218cc03b070600ac02583950c89066629385291afd047e50a803b00222afc0ae8ab902d2276c015804b023e2ad4239819914b20cd455983190192039c07080ef193e24dc4c68ab70cc60f8463d433582ba2ae40088abf070605a44ed833519162a3465c82ad05622a9c0b282f486330c64249cab7089f13bc55d443d878e029a18cc011157e057455c81690632276a21cc9370813352455d439982ca18a218cc03b0706012c00d8abb1a9224dc1ca8cae83332afc55c83830036060c18c8409126e2aec1cc80691a91047e50a8011157e057455c838302d2276c00d811f00d20e1c1c28ab7156610ec6c2843908e22af421e80db0332296221ec15d1572276c21d803b00222afc1c181690056012c0108b5f0c9619b43548cb9066f0cdc156850b0a1e07945464439892e1b541cac6710df5066645c88bd01ae034449b898d032632fa08fca150076004455f815d15720e0c0b489db0056012c00d8019002600840cc846b081229641ca8c5d0c2607ec21c867716be032408f443982d21bec4ed44098056012c011817d030628dc49b8abb0812072c622432d825e19ec367849c833328541968198873f29641cac4db1575047e08f8070865b008c01d8011157e057455c838302d2276c015804b0cee19ec5af86cf04062af423883830939080e1b383ef1a8a071e55b80d113190666011836707ba285401d8011157e057455c838302d2276c015804b01ea04bc2388abd07de351455b898d01a219145d280b482bb05a40088abf13b600ac02580f50042008c45c88bd038e29640cc8ab50712080c55b80db070205741668183142a24dc01d8645174a19c4097846b06ce0dac1ee85b5065a07dc05a898d018232fa196cbcf0c3e150a0aec011157e080c55b8381038e296406d8199156a0e240b489db0056012c011839506ce0f741cf8a15020a057451b8d67065a10ae4c6803907833064631439f8056012c06d832a872b036c23c832b14290cb652c80db13b600ac02580b90e4a0aba195c03b055f2d7c34181ae8407139c55d419982d2004455f89db0056012c0cc8ab707260abc50a815d1ace032464f868104050abe0cc8ab707261c2c0e38a5903322adc00d89db055e0c660c18937157603ac697424787ea03940624199848e22e445e8199142a0ae631186171981066601f8011157e0ddc4ed802b02d2012c0e38a5901b619143388c9f0cc61bec23a8abd055e05f451b8199131a0f8405a42af807e012c0088abf06ee05a44ed802b16be19b407a8119055a0bb45e08aa6848f012c0088abf02d2276c01581c714b2036c64f86810046091c0368065055e2acc15c8183126e358455d42b9838e296406d8169035d0abe4ed802b007e004455f8377009605a406d864b0d52006c157424793b600ac01f8011157e0ddc0258169038e296406d864b0d52006c1238d67071e2acc157c3171b0a0ccc01f804b00222afc1bb816913b600ac06d8b5f0cda191435a80f50036008445c88bd0a16143c54681e503c60ab408c8183126e2aec65f804f131a0f845b18d4d153d091e01f804b00222afc1bb816913b600ac0e38a5901b619143388c9f0d0201a41018a1507821bea101c1c714b205a44ed82cd035d071e2758aba82d3276c0a1814f029a285455c8aa702b722e445e8d8080ef0f741ef83e1157a26340cd80c48023276c00c801100ee052c0a78a5904062ae208fc15902ca2f3a04dc437013501de00889db004601dc21b862d1572026e21d8ab315760e441e6834280ef01dc3168ab880ef056c07a89db023619bc3678011004601dc5598391093e12641ba837f08d62ad455b8d91078e31fa03bc9db023e056c07a811b0c42124c33680110572012c69e862f0192276c546801b0032004c0108aa7059e0ac43c580a7052e33ba008c62113b622e445e80110286053c1958a14802324dc03b815b13b603d400c80130046046c00880c9009a034c06b80cb14b22adc4c683950a3601c455c8159038e2ad41f9809b02d1071e50a866f0d9e071a0b4c01b0032004c01183f306ce03140c98132802324dc03b815b01ea276c08d866d0cb6199c33882b9023e2a34015804b003600640098021004622dc45c88bd1a6e0dbc0b483b3055e35441bd8375156e2acc55a8343052e0cb466085ed142a042c51b870300ea2a7c04a81b9048e00441cf83b70d820c64215812e865b22e445e85df0a6e0dac1b48d0307ba0fcc50a898d00e63252157c9db02b624dc03b816907660ae407a804b1a6e0dbc08d86690cfe199c338802315720abc5598343089e2adc28d81af14b10abe1b78023117222f41b88379156a2adc23b851b1982296450a86331689090e1d9836f0a160cb41a28ab282d30ae407a811b0cda196c45c88bd012e01d40398a37131a0414086810b142a17b428b80f5009634dc1b7811b004635446458ab7156a0fcc04dc53706d101de15c815b023e2a344ed802b009603d401188bb116e22e445e84370c5a2ae40a7843b087a10e45598abb07220d1c1a1851907660f1455b80d706fe2d7c325864f013619b45d086cb048e090c08c8097055e)))) (q (q (ReplayFast.packedGroup 6 0xc1878aa704360e62004c02f06f22d7a001c0f5001203fc07e8a37142a004452c8003156e06644c680cd023e2ae40e380eb126e05fc0098ab5174611d426e8abc8027004452c800901fe28dc0018ab7023e2ae40e380eb126e05fc0d78199131a03f450a80f50032004c011816908d62eb41b34169819a2e8a08fc1af002229640cc898d019a000c55b800901fa28540a280ff146e00ec02580f5004605a455a8abb1a762acc017837b1a7a191433b8ba5023d093e1ee836682d3004452c8199131a033400480fd142a051401d804b01ea093c33b8d3d02d22aca0d7c01114b206644c680cd00062adc00480fd142a051401d804b01ea0e1c1c9838d156a2ae4559824f1a7a19da0ccc003156e03940cc89371ada0f2455d4199801203f450a801114b2051407f8a3701a605fc0cc81ae838f00640098163072601c20ccc169156600bc00480fd142a004452c81450076012c34086830c9e34f41b78ab902c6359a0b4c003156e00240118d3b1575000e0088a59001203f450a80ff146e040c080804b0036008c0ae8169126e0c640178ab30006037c20440038632000c0e38abf00460024080810302ba004452c80db01fe28dc010898d06562ad416683e10cc61a9c0cc835086570c640178ab30012008c1c2832b0686116c55d432b863200bc559804b001203fc51b80fd142a004452c80230202040c0ae81691b390c6601180090202040c0ae801114b2036c07e8a15028a03fc51b803b009619145d283191a72263218cc00901fa28540088a59028a00ec01181010206057406d804b0c8a0c6455a80ff146e05a449b80190026037c1958ab902c60e24038432b81ea012c00480ff146e03f450a801114b2008c080810302ba05a449b80df028a00ec06d864506322ad4338812f08d6006c45c88bd08e22af41fe80a7014a2aec1b68885079e08b41e185b70b210c6600480fd142a03d40088a59028a19c40e380210696093c55c82df05ca2a9c54f8b6303f6187c2a042cd80f2354a0e3c02300120404081815d0022296406d80fd142a051401d804b01ea22e445e82cd0c8a19c40e38ab5049e145a166c0090042008c017802d15662a34648851d024207920e3c38b01ea012c00480ff146e03f450a801114b2008c080810302ba05a449b80db028a00640108ba50ce204bc235870306ce2f3c1ee8b4f18c6037c4c6415d86de0e041b98abf02ba2ad20b4c17f0052036c0a2832a82bb22e445e837906fe2acc55c8c7908ee17b208fcc63025e0f7423583668233187c3158b5680eb13dc55c401189e22aea004c04b01ea006c00c801313b600ac0088abf02d2057455c8383023e041451b81c7063205640048ab701de2e740388ab3070e10ec55a803f17c634dc1d981811b05002608f831902b2057455c89db001210ec5598075007e00e455a898d070a03846b340758036276c08f8105146e0c640ae8ab9001210ec5598abb1b1a071c0088abf070605a4015804b0046192c5d0807500d2039c6be8937076635da03ac9db01ea006c08f8105146e0c640ae8ab9001210ec5598abb1b1a05a40088abf0706012c0e3802b16be19b408c82ad0c962e840108d49126e01d404a823f03c22a3415886ef154d002618c81c7023e041451b8011157e057455c838302d2276c015804b01ea006c01088b9117a0024166818100d224dc55d8d8b1a9e35241d9898d156600e45af864b0cda1aa419b811c8013047c18c8159038e004455f815d15720e0c0b489db009603d400d8019002634dc08d803f00720014004866d156a263432d86b101c201c41c28ab31af22c8c1984319838e047c0828a3700222afc0ae8ab902d2276c07a8a5902fa0c645d58ab28633041451b817d01ea2d6c0828a3702fa00ac0258319070a2ad464f869086332aec0828a3702fa008c6be81cb076624dc03a8657012d071e08f815d1572276c01181c708762acc55d831914b2036c0698ab7126e0e340e543198192006c0ac8b9d1a920c621a9c0db019a034c55b898d0a3224da0e3c1c7156a032408f8011157e057455c838302d2276c07a801900260d4c03882cd02b2296406d80cd01a6351c55b898d126e11b428c8abc86a7047c27581c7156a047c0828a3700222afc0ae8ab9070605a44ed801b00420e34559831707ea24dc2b486b50a3606641a9451b8036276c0b4815d1572004455f8383023e041451b81c7156a0c5c1fa893708da2af428c898d019a138c52c4519833634821fac0c901a6032c6408a59131a199c0c780c50d6a0f741fa834f08da2af2275c8b9117a2adc06d80d701a2296449b8d4f1319071e0ae8ab913b6008c0e383c5886e10ec5598abb070a35ec0e583c506331aac49b41c7823e041451b816913b603d445c88bd0632046c6538c81059a296449b8d4f070e071a1cac0d1156d0c660088abf02ba2ae41c181690175047e0088abf02ba2ae41c1816913b6012c07a8023142a00ec08f8319156610ec69b839508d611c42398abd156a080e1018387156e036c06b80d114b224dc4c683fd032631da1cac3831a8d0c6608f8a1500222afc0ae8ab9070605a44ed80f509d60c6452c851902360e5433345198706146c275803b0a31146e275803b0056012c1c68ab701b613ba28ccabb070600ac0258023039624dc06984ef96be1b6c24e44eb807600ac02580f50046) (ReplayFast.packedGroup 6 0x365a027c00f156a013408c8011142a03f44ed802b020a28dc001806f009603d4011804f157201d455980770152085c54f803d1a8e0f146be864b07662aec5d08d98815301d45598077009e2ae40078ab5009a04640088a1501fa276c0158105146e000c037804b00462a3405483c51afa0ecc55d83cd126e365c32c866b0c9e03e401e8aa704362a7a054c075156601dc0278ab9001e2ad402681190022285407e89db01ea351a03bc011142a03f44ed8105146e000c033801b030210e203ac04f1572003c55a8011142a03f44ed8107117222f4193843b00ea04dc6818077151a143c69f85fb0f6901de0088a1500ea04dc0278ab901fa276c21d800f156a013408c802b020a28dc001804b01ea085c54f803d1a8e126c0be81c70db629644c68b5f089e0e5203ac04f1572004450a80fd13b610ec011800300de003c55a836706d616d40278ab90a92013408c8011142a03f44ed80f5117222f46af8d471982150c0dc85fd0bfe086c54687f905622a9a027c549001e2ad40088a1501fa276c001806f004622e445e815b08f22a9c1b3836b1abe16d46608543161217ec2ff821715662a3428782b10ff901360088a15020e0424001806f004622e445e815d156e013455f838306fa2ae455984790c4e357c222404d8046004450a8109020e057455b804d023203f44ed8105146e000c033804b01ea006c10e822304522a7c5468aa70562004c55c811f023a19b432d868b18b2350c11f82431b2e0dec49b8ab3078e02a2009c0110955003e0088a15020e042445c88bd001e0dd41bb8012801f04640088a1501fa276c0828a370006019c00d81af153e085c007817d0302296455d89371b1a09b45598ab700ea04c2007c011142a03f44ed8003035e2a7c10d8aa7042e2a34158803f023200ac0828a37020e01ac037804b004622e445e80f90cce19b433786b50d162d7c3678077157a06441a7800f062e073c559850b025a0d1c4c68437009e126c09e8ab908f611120c8c03f0006019c00d83dd07ca263402780c480ef004450a80fd13b600ac025803f0232000c0d78a9f042e2a3410d8aa7020a28dc07c866d16be019c00d835314b2064403b84e3156d06460088a1501fa276c015804b007e04643368b5f06a629640c886670d6a000c035806700360d3c18b8ab3025a263406284cd0279071e0088a1501fa276c0828a37117222f40c08cbf126d06be0d782dd154d06e60088a1501fa276c0828a370302071c49b4075887601d20d7c1af131a006c0018067007e013c06283dd009608841148a8d157e06e40f6404f8232004450a80fd13b600ac0828a370096063c52c817d15760abc52c800300ce006c06d80d3009e2ada0d7c011142a03f44ed8105146e000c033801b035e01dc1f28ab7157a080c0be82cc8407004450a803f023203f44ed802b0096138c52c80cd055d06be0088a15007e046407e89db0056012c0d7800f069e1ad432280cd01a2124c52c41af807e04640088a1501fa276c0158105146e000c033804b0036080c1aa834f0a520c5c55f8ab3044608a45468aa7025a2d7c326866d0d1a03e40d78181126d04b6001806700360344065812c8407004450a8105146e01e401f811901fa276c015800300ce012c07a801b0d6e1ad43218645062e03440658ab3025b2adc21e89368233004450a80fd13b622e445e814f029a2ae46c08aa6802322e445e80110286051c0a489db154e046455c40118c520044693410d86ce356c1b5410b821a323a008c01108d6000c037802308e611c455a8abd06ce0fec1b5810b043608a46af854282172a9c0088471157a11cc55a8023000601bc235836707de2adc1bf804b0076080c18c8a3701fe276c0158b5f0cda042c086836b025a22e445e8bcf042e14fc54685ed056232e45848ab2863300442388abd08e62ad4011800300de11ac1b383ef156e0dfc6a2898d07ba080c01d812d0096318c331864f005a2a341108217179d005606589368023005400882cd89f229620b4c5a71625047e001806f004610ec6be84e71565013e6978936802b2adc00a8143028e05244ed8aa7157222f445c8118802b00ec0018067009603d400d8023002a276c080810302ba047c09786770cf619c40048b5f0d9e32bc559802d126e02945468d31086e1154027411f804600544ed8101020605740018067009603d400d80d701a224dc4c680a51ada08fc1d9812f0cf219cc34686a905ca2a7c10b821d151a2afc55d8d491566143c199800f0399013e24b8ab8802b000c033804f023e035c0688937131a22141cc800303e6005208fc04f00761bec33986770cd200ac025800916be2acc001806f01ea008c1c08373157e2ad4111822906d22a34553855b0562364c21b811c809f00ac01d8003009603d4011811f0d16013c37d800916be19cc55983810cd22afc10e822304522a7c5468aa703720ac40e7811d0a1610dc6c9404f81a2263406b8937009a047c34586b90006019c00d8abb1a922acc0278a9f043618a2027c00300ce006c052823f07ba22e445e8169151a088c0278abf07fe353455a41698006019c025801b037206bc0e68aa70a1e05a20e3c00300ce006c45c88bd014a013c55d41af8562316411f80a4833301ac03381b482d308a455f401580d6019c03780150c51047e33b86fa80272ae430d8abe8023)) (q (ReplayFast.packedGroup 6 0xea4249455381d202b22a8c5590a87183c2a145458f8214fe14387a280ab015435e84148a4317ec2ac8c290a3b148429183850636169c1a1451b80d201b40da450b8a161f120f3c9e3147a06044a1400f8a36003c0f38c030a3a21920f3c51b19f6003c21b88650fb21fc411b844505fe20240f381c90f4234a43524539808e0d8c013453781d6013228dc00f10ca146c182851d901214743d045278a9621a228ec117046217d427f87830f0218ec176829f0fe20ad434d869f1796217c24786d3084e110c329832f0c1620c443485ab167e14142db884116820e8c5c58bf7097d146e0078865061617fc15087d910d6164c3c187810fe21f0c23b816d02e205cc42f8b71084e126c42085b1074612fc37286d116ea336c2a4886908f3183c23c81308a332c1c28bc0ed0369142e14387ee87930f24186830f14b913ae1da879089cf01bc0fd44dd959e278c21d8aca87932aac1888a668677010c02081a482bb216c42984c91079003e21b800f19f61f0c0ae85a90462300c69a82fb05fe175c154817302521e0c3d08809004e045c17689eb13be13141e4862f1a820cec6c7415d801e1f0c67d84370bf61e043c1886b0fb20a1c3f88bd9046e111415482ff101205cc3d08129004e045c4f589db098a0abc67b400f8bf62f2c42f800f084e16a418288090f4217e408b829f05da0ad434d869f0da6110c193851f0ab221a4280860b0ca5003e3e1886b0bf6140c31d843710be1fc411b84dd0b5a16bc2d8886910821564614860f0a86126c61f800f06c20d6c0ae81f305422fba26ec7f109ba0c2a271c4d10182068a26ec4270fb221ac3c187810bf6140c15087a108ee05b40b88173093621041d184bf0dca1b0c36883b916ea20c42a484ab8b4e147c64381d7162d126e23b8171046e18ec2688b6d01820b245838219053603c407681a51a0a101224cc52519f2078224acac513ba10ec56144938b722e0a23cc23708ee16dc227817102e615040fa8b2888ef08dc181446780fa02aa22ac22f17f9113e2db827b19aa150a222c23716a90b4e671813d02ae0b4a21ec1d3038510e62108b1a88570ffc65944098b5633d4638826887ff0074010817487f70074117887a87f31a5439043f58aa615421f8c5fb19950fbe2828c6c87a7134c4e543d18c7630aa1e4c5a71859003e1c2800e8533016c14c43c58c762f4a191c0470645080e1d0870e82670dfc101411b8b2a046a030c061026504e607e8138876f180c23343ad81a235521cfc15310f907e607181f887330dd432a4395841a3142121c38b048506fe1c581be80970eb4025439382421c321c4c2211ab90df610e870286ef16cc382436d819631ea1b5c0d118c90d9e06e8c6086ab050c37d4353844a1ba21a8c07b07f10cde0af8c8486630e14683432b81be221218cc603181506ee0dd8b60859b0e145ae42c98b72030414141af854a06ba15cc18313bd0abe10f81e08503058409582c9058d014624a8051093109e607580ac84db1804291425f889a11742f6425388da344423683df069d093e3098544810b038c0638085010d090e29d8368846715ec203421789521222101c3e3082907b6074804c839f032c03983e31aaa2c3c20a41cb81ca031a0e3c227163106fe29a83f106d106e6075843c835f0a8c0134191837632220aec503037e06ec59e852282b716841d083b6826318ec602412d85460a941d7411f873a0eda08dc2871752046638085c2821b309414f8c1a82131ee43d984c90f7503e60af81b481cf118422f8605167102ee140858504f1004600883d0816f07540e140a987a60f5c2d38d0681372dc4584831b0bda0a9c013408d8e3a1bd428a40798a0e140c1a340778b26331a03ac0e11719013e073804d80fa0292025c0a104660232009c9ab15fa0f8457b40118b5602941ed400f97d60c6c59e4003917222f40088a1500060ae455c4003801e11ac08c8011142a03f44ed802b020a28dc001806f0096008c0268013023e35f455b83b31576072c49b80d71b2e196432e864f0d7a00fc20a824f156901361ba804d1569004e00781190022285407e89db000601ac02580f500262ad401f846d157a013c69b83531b122962027c011142a03f44ed8105146e05f41cf4013801e11ac08c8011142a03f44ed802b020a28dc001806f0096008c1b383dd002610ac08c8011142a03f44ed80f5009e02ec08d404f8022285407e89db020a28dc0be81c7031e2962009c003001e11ac0088a1500d6004c55b80db01a229644c6818f0279004e011800300de003c2358367002624dc0088a1506d6149c2da811901fa276c083804b01ea006c01088b9117a0fac1f9898d00ea2afc0278221042e06e412f810d023616442e7866d04a60b4c36681e70a16155a027c00f0046004450a8075020a28dc03c800300de11ac1b383dd023203f44ed80f5151a01dc10d804e80ef000c0378023001e11ac6af810c80eb008c0088a15020a28dc03c800300de003c235836707ba046407e89db01ea088c1148a8d009f2a9c158811d0cce2e9405b401381ae032c6ba400f8232004450a80fd13b6000c07a800f156a01340278abf044608a40098a8d154e2ae41588d0b0006013c55f821d153e00f40078ab500262ae402681190022285407e89db0056041451b806f0096008c1e2809b1afa192c49b83b31742) (q (ReplayFast.packedGroup 6 0x6cc40581a7080a101c6998d7b0af6162c2c78587076204b416480a71a062efc59a851f103102be0078097102e17c42ca863d0e2a123c3ef87ab04561c6c34e878f189a1fcc2ff87210c921acc38e86d10d26109c3a385b10cf2204c2548611015e1f241438b7502361524208863505d60c540bf8441041e0922057c00f012e205c2f885950c7a1c5424786791026184425483a30b621c6c34e878f189a1fcc2ff87ab0fbe0bfc35b87210c921c7436886f90d8a109c3218819022a06a405785c1062a152421f40af850a02bc0c78c3b017616dc0f4881b0c162dca057c611095216c43a48745034e122c10b80af017a2f441a5843d03ea0f9c0f4881b0b7a14ba08ac097001e205c2f885950c7a1c6c213869d0f1e31343f9864310321c7436186d10956202c3ef822d0e2a123c33c88130c2212a42d887ab05fe1adc37a87490e8a1d0c3a384370346068405e8d33026e04d408a85c10a92152c40d85b7089e07d429c8540822b0a14144828b061a0c4419984ed022a15243178511079210ec4de4115950204542de8a85138e10ec2884115938229f408a84ee866713ec53482f108710bfe04b8817001e17c42ca863d0e2a123c0b681770fbe08ae61985cd0c52131c40585571019025e00785f10b2a18f438a848f0e361a7404b84c705fe0ccc26784d1045611dc14e82a10cb21512199c63b0f761e94388892b046e1eb43d98303088617a465e42ff8be2165431e8715091e1c6c34e871d0da21b0c263816d18661dac3b387990f7613440b881730d4e20dc3608b710bfe0a8430385b1074a1f4216dc1f5089d025e04b800f0be2165431e871b0d3a0b6c11584770542151423b823708860bfc67985f10b2a18f439086490e2a123c38d871d0da218dc199846f084e0aa415082a7053a08dc34e863b0be218dc6268c210e7e20141d38b6d04b60fba1d3c5f10d3a31341508637053a109c61088050b6e1cfc15482a70bd208dc31d8595074e1fdc12d85f90b222e2c3fa446f88ee0a843c682ed0d2a0c542fc81a909c61e4a199c47705520a84153829d046e110c2f885950c7a1c54247871b050a2db419983a7884e0a7434e85f10c6e313461087f70e7e201449585b7099209fc3ff80bd09521a0a199c4270be2165431e8715091e1c6c34e871d0da218dc21b878d18d6308434a81c50f3a1674290879a8457003c2f885950c7a1c6c34e8789074e0ccc28587c5088608ac21387e888870c0c17f82a1061508ae00785f10c7a1c6c359871d0d2608ac2be858f0b4a09343f0808f0302110c19383d509da0f621d3c5f10c0e0e9a21fc2eb0c690e9e62687dc85b717c42ca863d0e2a123c38d869d0e3a1b4437c86c302da05c40b983a706660b6c3b587670f321a9c3e88b710bfe0a8424d88370b620e961dc8b7508f220a216dc5f10b2a18f438a848f0e3a1b442138629097e0e6c2b583a50b861034249879305b61f321d2c285050e2db43e643338a161e243e287e905b717c42ca863d0e42192438a848f0e361acc38e86d10d2618dc2138c330b9a18a425f85710ad615bc1d285c10b860e04126824b0122199c20a86cb0d5e0ccc221843f030611bc18a82db0e111a0632a8aac874f181c34e85f1074e15163538798874f08c43484097801e17c42ca863d0e361a743dd87a5046e025c0b6830305421a943c240978be2165431e871b0d66109c33687a5046e1c54247871d0da21be434985cd0c5212fc2b8856b074a0e9c34885450f4617042e1824d04960e0410780d7082a1b2c36486af1742025c1998443087e045439786808667143c1994691884e12fc2b5839b0c52173431d85f10c6e181c34d86908cb317c431b8427161624ac2b7865910691b063f1892b0fd112de25b8c828d7b17ec24c46b7898e24ac40684d10f551ad666d87bc8d63175466246ab830224c2255c5b1081e16fc08f8549065e308c40c44798a9212ac42c8cdb08f2216a353cc4d10011a9662687a68b3b1b0c37a85f10b3a0cbc2de815a888319b40d5817d0882110c351c37b09dd155e20c85568d3f08dc17f4695846218ec21387270e521e243c88695053e16ac2d8892b099230843cb879d08ee12a43088a79089e2e2c5a6469b884e1a743148c4d0d2b1e443c9829f0b562cfc610879c8d2308c431d87f50fba1fdc2d585b908322cfc5b48403100a200c1a5854b0c1614aa321c5a90bf61acc2f886371846077c31785590c86206c14e8c208d170a8423b46858fa6152c3ea46838a7229e2340c64f09de1b2c33c84148cff175c2ef86348cf31324495467385da0ad22a3c045008e151a337c34b0a6519b6015802f0885199e20a84cb0d1e1b1a007c00f103d197664886348c571404315465b881e047a32cc60d0e1119561878a5e8b3f167c37a86930caa0934193808f07b5195e21d8a828cab167c28846338b6218ca329c07d02f5193600d81268c871a1416a83270222110a319c40f0b7d18b624784be8c571824384443d854610f2314c427074612fa21ec22f0879189e11a81f5038502a61ed83850151188e1d483d68c07180c618462186a2068a2d2c0930b4a093230fc06b00ca0a4a30ec9eb1296060c538461b82c23212180c23105420c141804607860a300a2fcc5b1170917d64ee8a39030224ea2e6c4270ab516ce308848a8ad328f4534817f1285156e1d084be8aaf) (ReplayFast.packedGroup 6 0x18bc28280070a0e0da402f84fd0a062f2c04f886110d2216c429829f0bee2eec214860d1835027e3178505000e141c1b4805f0a0606b40468327051622cc04f885510a2215c2a58593193617dc633409f813e238c2398d0d110d027e281833d0a96027c41f834d114d0cf65e5886310ca216464d829f0be61c0a04fcbcb0a1a152c435885d17760a7c381405f8a0614144018805100e1fdc3ff854b1a29001e036806f05e9000621b828b0c5e023444f81ad0bb615fc2c385e70a06141c15682f105e618c402f834506de0e341c2809f09e2136422d8403090e0f5c45983a503d6054c24f80db067a1b6c003800116bd0f5e281850510c221a4416885b107a214c2f786a6867b22cc24f86d70cd2047443c8880813f179c2e98463058a235202fc1ad006e18bc2c385e70aee174c19e84c308c60b1409085310842017c04f83d68a63140c28280710ee61ddc3be854b11b10e961d288de83d707ac44c45298a520e0c1c088e48a53238447743a591d614a445841eb911e14a444e408d8c6234b40d685e70ba6023403c873b08c502360d681eb0c6234b40e2862f0bce174c00783a5011a136423188c511e902361c2838d0afe161c201808d118a20cc47183df11ed02361938503067a0234431883b081e20aa1d2c1ad071a345c16088cc83d718c42818d2d035a18bc2bf85870bce141c2e9800f109a118c27684c309b20d14418838508062104435840f03d623aa046c59b0bde02345dd4329801e211a162c1610e1d0a2e28285091a0109ae4368476835b06b468b82c50bce2ecc3bc81ad1a2e0b0419441eb8a06141429341ad835a179c2e981eb0c620a2c298845f09da13c4261826b0d0a0a1c1d2426b8b1215dc2828509047e099413582251ada07ec43988d11146233444988af01a2054c2aa43a58a06228c46588b90a1e154c1d2882a85171de40f5c1ad0c5e140c28288dd001e1534423875d1092164c2d7860b11b2094c440884d0c622eec477871d06f6053c37c86d1093e2dcc2df85c10db607ac14580088a9b18bc46c85318bce16242bb853117660584161870f0616019c11287fd04cd14c62f385d30c62117a194c62f11b1094e1618d1a835b140c431877b0a0a219c452862f0bce174c007884b04a6153c2a6863108be13c4304879f035606b45af86db093e236c28788a884a7003c31788dd10961414433860b0a06218c3bd85e70ba618c443588ef08be0dec27684f109b2130c5dd88eb0c1223dc417871d02a6036c19486f9093e094c36d853103d60022304c609113921b60b8817316e11ff60958bdb0986349239dc5e70a06141c3fe8bb28e3316242f485090a0e1cdc39d87df0e320c0a0f1c5030a12078a1d2c86d11960ed4466405f8a12141c02f83a48e071c0c38d487d801e213243dc15903691ff626183448c13225c44645278a4e21922e6c6090a5914462e685108ff316bc2d8883c8feb16bc67447d584320a6a342c5030a0a1a123e9c38f00f11f2e2ed857f0b0e17a42f085050ba618d43e584b509e6137c1918403001e231447b88431066132442247cb8bb6174c25486348f6b176c2e984b10c69078e10f81e28f1704145db4779801e2312158c2b115291d1e26784888e4f12a426784fb0e4e03940d2412d825a0bf2119c57504651d0e2d48559190d1c9e26784a909f6085c0d283f3018d1c9616d863c8e1f0b0c17a470d883210121fdc5a903aa0fea385c5510b5215640c88c8687d70e1c5a8842307d61642269c4d303411c2615d8cf08e0b2b5c4f5843b15b91c0e214862a84770a9c11d83028df7168461246e9822e26fa301c30506020a843018bd7162a186a369c1a10106069216bc5ff05a20a0416b4075831601d22d2c4d108090cbe2c9832f0b4a0e22366c54b06ed1b2607884228b4b2dbc32d43f987f21692295c6f90a551b0630886348d6f03b414d46af850e17e2353c4c916b11a961ac84048d3701cc05841ed84b207b234ac15f16711a46074829a8d07019409246798b5e14aa333c42909922c9a32cc16d08ed190e0b4834119a518a62a08001188915ce1d0857282670344099406180b201821c4c5f1170d06f60de8388821b17cc086409b808e026a302c9f5150d0cce26683328bf3165c2fc45cd8de618f22cec31b0689155e3008d0e8a8b165c3e5454182922eba297c60508be118c19e812300e114861c1864e8957122c24dc6130599119621684a10912122c2e78613059a119223cc4cd17f50a4e1188cdc827f08c4149411f864e047a083c107027d11be2ca863c889f13fc60d8bba833b010c020819c85b7313c38d4235846a0b6a221c21d03f9110606081a4887f161413441f9843207e215ec2bd0bd910461b286130b6a2f9a063c1a50342020c06343ef80e6032c04c43e780d23272096c12d06050ec61d483d4874f0da424443a580ae009a17fc313158908ae1898a3a812f0e0c277400f801e17c404b82ff100e18fc38d869d04550cce20c84fa85ff025c40e800f0bfe025c42e87790efa17c4150863f0e2a123c3e087ef08ee181c0b6817102e618a45b8849b107d08ae626879e825b08c4185411589a2155a057c0af09b2139453840af94e613c4570409785fe025c40b800f0be2165431e8715091e1e3c35b871b0d3a1d243a28437189a1f7c3f987ab0bfe02bc40684e30aae03042dc84f109f2))))) (q (q (q (ReplayFast.packedGroup 6 0x81c10a82111541065e0cb84868ea309c410c81f68e9f16ec2c84509924214223a6c205042228423a5c1c30d8d0ce619c80268e8b0a843c747418dea01dc3ce473f8d562d0215ec5ff05791cf607d837f06591cee2eb85eb08bd1cde0a7815302aa26f2399c083011209fa0e0c1c103f5127e1bf849e8e5b2574525818113fd0876022821d00e11c6608585ed17da05ea20ec41d083601c2388c94d13da060c53946df8c221bf234cc47106591a5e58e81c28d130a7c3f94469800217b218fc06505e908a6111822905a902de11780b681630e4418f83468017033c34c86970d122e94234800b01611ace16882a303ed1a0e0a4837508e61272281c5030bf617b232fc5a9190d180e1f180b48ae7087c1684515874233b45c344998c7215ca1d5c3ab064900b6014802d005e00ac4e7890d079a2732213c77f0eca109c24c85150ed9126634186030e9a130c24c46038d661d62213c595084e1c54320458983aa197c22f44278eea109c28a876e884f109c341858916ce1d3a2c4c6df084e1a0c2a4874f173e2e043af83770ea5109e341802d084e17cc3888c9a884f1654014802d084e0a1c12486930b11109e213873d0e961ccc21385150eae180c3a044278be2109c5f8846e8e1f0bc45a7438d871a03ac211422184420bd224cc02f0b4e18041a0849915ad1ace2f884270d661c6c61e46838b421c3a336c1b1036601c224cc029005e00ac1a08169129e27c412e82cb0932007401086831649109e213866c8de719045b286668a2b166c5dd86f30a291c4638d869d18d51456016802f0bde1452387c029005e0e843208b6f077500ce019886c8a5f00cc2974539806614e221cc033087106be01981ae813700cc04d41c78066071a381c03319911bfe0198c0087e300cc1f843d380660f4a1e8c03307a11bde0198c5c8d8f00cc5e843c580660f1235cc0330ded0ebe01983ae8d5700cc5bb429780660a5a353c03316e11a6e0198b3a8d0b00cc59740278066009a038c03300e1113e31d817688070814108898683d700fc201408583d602121f9c5ef089d002601c800886e303941f9431786e20c5a2e9c2a10ba519a62ff8c0e826317fc09842d18bfe0b42086c6370219113e31b844e85a717fc169407980f22cf2289c5ff0a25092e2cc824a8cab0c3432a4299808a0a6232dc5970cb5100e06d84028cc31844620465f80660d04218829716ee02841ec4447885a111a32cc42d094a17da223c04700861294308848c85ab17fc16a434f869e255c1ba8950869f0dcc1bf89528167058c2238ca2801b199435c80b3001a0d3a32bc16117c9191601480cb0c890fce1f980c48c9b10b43088bb48c1303042dc8be08bef17f423145e78852132467545e1803e008c0bd45d38bfe0c14168412f829204ba2cec23704f5164e01980431761162638e86408b0f163c1ea403380661cda2bbc429097d15562fb8c3485170a2c4d089a307be267a2a6c29f006d14362f885a1168e1c42019c0330ecd00de27f8ba68067143401b80331a7e1d842148bb91766130c2f587510f0215342a7c6470e3e310a2a6c55b0cb21d1229ec9c3125e06045174531938a1aac518452994ea195c4e245118bf63022286c00f0eb5142648889bf02fe26da04ac0730196025434d41f981ca07e2283c21d071614ec2b244fd870a167213ac171055211da0fcc38707e6108a042c27104ea07e429e80848013034400444578c760c1a223c44708ae17b2145c28b15d20f84572428b87ca0f8c571403180621424283828a862f0c5c1a7440386e62d7a1ebc0fb0a810e961148b4e873f105432f86c6869b05242398c44868b17bc2cd8510812b198404a432d82920cb219ec37f09390c8e07d812e85170104613426b8c9a02920f5c21904e22de20f1c16517bd06b60b28516811b032c34d406384ba0d42000c001011a07aa000c57f0b12018c3d2828303c606b400085e90f561cb43d3830305da1e2c44182e51159078e2bf858900820114141406380c606b400087f305da0c1c46140638e3200d60d680010b1217a428185770a0a0bec135834500c600dc01a80310e7e0c2c176826711422cac46441ad835a1c643d241ad8afe162428281ad163e09ec0f18607064506b6000857f0b1206b4303832304f6023414543238a06206440f85ef0b36141440d8285103a152c2d78c6e835b00042f485d305aa0b442bf8589067a0114191827f035a0c0c184433d800217a42e982d505a215fc2c4827b0506010419e43458a061dc413587bc867b06b437f830885170a2c464830d11810c8e2828509043207ea135c26b008a15fc2c48b9304d507ae00081ea84d717a4135428b8002152414540f981c203e2145c7b50ef107ae3da87ca835b00cc2848507010603fc013409f82fa1c92046c5050a12017e10e81fa80030a2c317808d113e06b42ed85e70a0600043e9807906620dbc1c68779116a22ac47788e311d600f4016805f013e121c47b846d07be20d204fc4e5113a054c06d8b5f001e2e5202fc57f0b0e100c26c88f4800306b4145862f0bb615fc2c385e70bd2178428185050a0e174c21b80010c62001c1a283b30986118c02f83dd0832027c191840309ca13443df8529116607ac1d2839f01b610545cb849e813f133468686fc80bf001c2ed85e70a0a141c1b4805f091a121c267813880bf) (ReplayFast.packedGroup 6 0x21742d8859519361c7437c86d10fd209d4344885b06ee1b342a488e08d13183c2db82350e7d155e41b88291002168437d85f30e3a1c6c36186d10d3a003c422885d0b62103c32d85bf064e15242ab88590a1e31aa337ccd11886209a2f3c00f106517162db827e87e710a42ca83f30bce20ea2d2c0d700a9157e37184b88a87003c425409f813e207a0f9c5b90c1e151c2dc88b503e619b21adc56316fd0cd62da835b0aba0cd218ec60f0abe07c46ad41f383e6157c2a1409f903a027c086c00f1021027e47287df09621654409860d102e10a46688715091e0454405855b013e05b42dc871d0df21b0c268810d0f920c2413c82870126311c4a58937064e13c458381a1072604ea086c4b1022a202c0608813102e10a4306874909a2043440c83f3053a1694337841b09da13e418e85c508c119be0608493080a0ebc27e83928b4b074c21e862703d22dcc40d410d91c60c6419387130b4a056a04fc7f30d120c1c176810d11a6027c27888908b4b10342d242c981821344468822d08360b2420281e90cdd23be2a48b67106123b6207865b0b7e0c9c2a4854b0aae2142472c8e5102523ae19388ea91cb239440f48eb8a92147a472c80d103a1654379881691c7077c3a148e196ce2162407c5f10bde203a46fc287023111b6238846d144123762a583448c7b0bb4392462d8c1a04322b7c5f30c7a043438a856f0c59236e23888ec91b31404086439f81a20e7a46ac40d0acd232630785fb19ad0af615e88c88817102c53d413f846e04fa415ca7f148e05fc4ac422b905605f411548d1818216e41488c3a919b191c38f8cd08ddf1bbc0cf48cb860e0c2415181d305a923264de8929030228aa462c313118d1df63be81a2918717ac460436d80720db244ec5810b16101a246c48d113a2a4c1058ab0913b084c44e48c18dfe0c0a45ec02b0052244245dc2270c690e0e1c1837f15fd22e601f803912e90ce619c8a62845708ac51b48b7852e304401348b58aba183c1ad8bf291672bb4582850f153122c60a98145144917462e885d90c6922be2ee845e915b03ac63e48a985e622a2387c70f17b50b5e0e982d690e331245ef427986a202ac13c8081080d1dfe44d817f10e11a063bf897a8cab195453483110d0122ae0208047080922a61788070914f14e42dd48a586be009a451c7fd05051c5e2ca871719a104662ca811919a1228665d80c6913f2e94046489d841e085410482d915151e062eb878090ff022c0bd460381a2180a32bc1010cad1236108848c83b7158c0ed4629829218a204fc5f3013d1c962f98724813718ec04d487990fe21e444d4899834a0cec082802687db0d4412a83ec912f2fe46bd8490912722141f1857e8eaf18ec61745db8c760bdc01985ec87530b7c16e8a12814b176c2ec8757014900461d480108f0317942f48780900b0f7c1f189628eb71d6c527820d14ad102e40289f2863b0c7427e840a8ef71dec557831114d5223e3cb879909921e4a2c2c585148d21e60be888a8b8b33fc0cf429185220a3c038458f93d629c40be8a408b0b28e42de8a4c83b7076c32f457f92ce242c0c0896e87b30f642c781c30d5515d643c8a8888df165408c846e81b303642e242bd8afe05fc0be890e855716142ba8267057a0aaa440c0671ad11d5e2d582550b21036606c87568c8b16ac134436786ce1912416c88114e114c64168530911b291c4fc817d14fd221e2af8070910b27e44ac8181148d220e5ff8cb48b0f29644ed8183126d15f62be85868ebf3394188875e9103252c0bf8a4083832c7c0e082d490f328040c1895e90e71b4c0bd81a090db21b452f477f8efe259a436c93b0306277219cc30d14b1090635583390481218e1868aba90c30c3c564484d82c63212417c2a305a9094612d8250905b2f0c4dd817f122d15fe48f818313690af62ba85850afe0af4133478181660afc3c0482b93b60c4c4ef480583062552401c0a1014600423fec21903811f4e59c812d060d1f2e03e80ff02f51ed600880a68f17279c0be8a3e887f15ec60b436b8aea10fa0a3c36b028d1e060b187228eff060c485477d9ade06923bdc30d061e2982120c027052e0c9204ac241012915162ca85990a891de62ca8ce119351d9e015802f0052244a06ec76701b91dc6532820d14a5051e3b889ad028e26f23bbc20103fa08223b3c0d90ecd03763b380dd01aa24b23baca1f1452143c507477385be0b94551436781b20d9a322c64506cd0dae0a5836a8eb7082c1088a508c8b03743ad448d841a0854548436d8c8a2e941b64045808a086403843ad875a279410789c8875b083410a89d0832f065c246407380e60eb23b8c14d0296050c505476f808a01c23b6c5ff05e218d23b3c76701a6036c49c4767924e035c52d4765875e102a2e2c5c512e2032c49347618ec21d9406b80d111f51d9649680cb12ed1d8606980db019a241a3afc30f15511d76187899486d705440a289ae86cf0dac1b389908b8f087c11282d48b8b034c06689008acf171c2b385c487230e4418d84fd0ab20da213ec5b70a8d021e11c808704f91d6e06789768eb3011c1c280708eaf033c06a88fa869b00ec1a644b38c6a12cc252813a87e31aac1f8451f8b5217ec28f43978bc617641cb838b090d1d4e1068211151d08263a982090426081455242098ea62a741048ab08ea7)) (q (ReplayFast.packedGroup 6 0x68a293c55d110d04b6261812d05310af60c18964825b000c26184f1088a1844030812d05da0af214cc00f0ff504b613784ed0616000c183844509e212a42618625025a08c414c412d860e092c003830b0b5611dc0d0812d14f2164c65b8d4106610a6600185ab053204d40d045058982141411580af12e628b41f1839e8a47000c0cf81350d3e11ac003824b10e21bbc110869b06ce080462f84c106730e5c28283390297052c4df814f14dd14161bf837915a90e5e01e80391311052e0a9814b13d10ce6277805515be0f8c4cd426f89e2000c22286110986018428483cf078612a40d08cf3034604dc09a835101be01ec1958031045a132419c826f05220e5c2e844c997be088438344c18f1629b2237c889112a05fc4374451804e1b1c1924445899e000a16cc23717b202ec58686e705b222021fac22303c10fce18786e910210ee610d8b62867308ac19c43b793d2060c4a4439b8a6a16ea1c7c4a5085a18440cb817301350d86535818312890cfe686845109150c7e01f803913250b2653389e10306250215cc4a10dc10ad651d89df02fa298a030c12b0252315c03042b390da0c3409d42a9982a1d2c30c429990e20a3e68c82f484f30c342fa419d89122f24245838b0d6104b60ce812c84a306044f5424b80ce0c7a124c14f136104b6183830b025a08ec2f482a90e7d08d60c089fc83eb27f4541818312b507ce2fd8561067d07ae2fd85610a3e0e3c31a415d817e012a0a0ca5f147205fc49d413b93c629a40c18942812324f415c8a6280ef003c4224037813e00dc00180770c0e13443f880c116da02443044077800600dc268809f00ee03045b686090c0e024658382190d6e1df203bc09f0bfe01dc303850b0fde16543f687c5001e16bc3f287e90c821c7436186930da2170466d85490fd62e043f080930492311c0e283270a4501de000809f0542183c09886070fd21fbc2da860f0a8e0f743f387350e721f14048800f02da23043f24003800600dc04f8857101221ac5e5885f027621a42d787f116da182408a87fd106201dc58f81e910d210a4306828f03f608ec0b6855b0dca1b8c37c854d0b9a21942a4865e82771fc42da860f0a8e134409d4003800607cc04f815d046e00dc2dc8b6d053209d431d80030c1208645868bd9006a0c2c12883af036e0e6c23b816d03d20a14213823f022a0f740fa8cd10e3a1c6c38a87210df21a7424786490aee12fc25e87ff10a617242e584cb05da31ac2d782c90a5a14cc23786ed062a083c0a081ea83eb216c3b488010cde16bc2f9871b0e420a7c1768ca108de1a7432482b3056a0c5406d811307e90576001815d03e718dc403885510ce17cc42e84290c7e1c6c14f862a82bb1f9c00187e90852165430687ed11b21f72001c003006e027c2da84d10c1e151c09d87ee800700dc2da84d1013e183c2a38003027709d4060860903e607d40ae81a280071f9c04f80370b6a1414268863b046a0c2c14a850b157a000c55d84f109d22ae42388a151a1a04ec2c38065110609e211ac5950b6a18dc3f484290e16190438d87dd0fd60726306854c8357003c3f2415d82e622641b087648123168c21482870de21c7438a871f0e421a4c368848f0cfa19242bb855b0ae215ac125824d16ea170c1078091070201540d58185029a0c5203bc30b17b100de04f8037054207240ae8857108210a426483a30c0e1f643f88275088a11dc0b6817309821b943688235106221f426187830bfe21ac25885b10b322dd445b864300ee149a11ac84110ae132421483a309821b9436183b910d505760e4809f006e0a84000860702ba0e8c11a87cf0de21c7438a86d1091e1f9c222847702da12fc2128131001e210c307885510a61abc66d882510a2130c1db42358de6168c2ca87d682bb0a842ff87cd0bce1d5441a86f108521c7438a86930da2123c3f18275088a11dc0b681730aee156c25d85711042130c41f84b10496190c45b81c51076189c66d815c8393217c04f80370c0e1f442d1800f108a1dac41b82a10bfe12c442e85b1050e190438e86d10d5e17043f488290a9209d423b84c316ce05cc42c88b719b6216c03bc60f046900de04f81c900ee0fcc42b887d101221043ec84290992183414f886b074618e42d882870abe00dc43284b90dca1b442fc88ef16e90fce03b830b013e07241f987c70fee1ffc2d186f287e7003c2f98c1d0e3a1c6c38a86d10d3a123c1f986670f9e210c176829f18d615540e2885102d22094357885487e71f3441a85a3085218342b7816d0d3e1f8a03bc09f00ee072442b884108521e0c404887d0c7217f4258886b0c1a0a7c33386e50dc61b0c368803710ca16a42ab83f31061155e2d8840f0cb6165c47585be87e7130c0b483410b1101de04f81c900ee1fdc3ff86f30b2a201a03bcc1d0e2a123c1f986670ec6003c4218c1d0e361a7438e86d10d861bd42f98001096221542d885950fce09d4176829f18d60ad40e281110aae2094261868902d211844298851064e01da2abc1c50b2a16c420788ed0cb61de4429850f0e8621421f9c8350852307438d869d0be618e441f860d053e31ac61083f3038a1d0c41e41c98aae217c41b88010fa2003c422885d16221c6c34e871d0da217cc2d886af19d220a42a48b6710b20724635455790be155c41b8801109e003c422876b0002) (q (ReplayFast.packedGroup 6 0x7403380c90496052c0fb81e111920e5c213822b14de1d6c1bf865080930c6c27e801703b60fec3ac809d004d00fe2fe80ab015a02041258493072212ca016c07d053100262788005088a000c30884a909da131436f842d0c9a17f409b81351a1a34fc27e802d03b60bd43ac84b3088e0e4405c8009006b0c1c2ed81a2805b0c2c004cd0d0002000c69f81370bfa10b421b861108d60244388850900a20e3c0ca86d50e322e9443788cf00e621d2002c44500060ecc308803509e212a427684c300c2013422b8307061605c40b982f905ee0cec3538005079a07b4051825d196a00b401f8479022a0f4c15481c308861ac42458195001100fe12e81ed067605cc0b882f705f2184401f81c30dee1b1c0ca84870176229a01fc25d007e09dc195403f834a04d4009800987921cdc3af83670c2211ac1bf833d01121b6c35d8417001211fc281850706fe12342778039007e0c3c4b885bd12f900fe4c585bd133100261b3828b00121dec14483e307be263a004c33d0db60dfc2778009007e0c7c186898e8027001c34d400589e2111401a804d06760c2c2d5830705ee0be40b981710006130c27684a90026001423c8115076200f40ea8331042e0654386403d8d2e099a002c003088a12a4276804d060e00d40b88173061616ac278833b00261a9c17b82f908ae18442618061076611ac02f803d026a065412b8bdf000a070a009c6110d561b1c1ea809b090d001601685ab047e0ecc0248cb707aa001439f82c9036e014c009895713ee060c53e4053829a05444e14013812e00e43b08013179a0154042820d00a5025e48482bd12f101561bc838115dd014e042864b00aa1a1c0e6839511660f8c4b240138ec2014c042820d002600fc01c89a4810b2a644c181cf1265014e53b834f06f2060c4f740138c9e015436580131aca0f8c4d2404984320efc2c8827316c62c741f3802511920d1a002c7370ec216ac11f83b3196e0f5439f81b7000a02145e68053012e00e4024809912ed014e02980990ee1025e277809706f62baa042c761010a026445c877109dd026624e86d717421d7418783ef127d02161ba837b15c5001639b876106fe0cf404486dd0dae1b6c3468ba10d521aec0428bcd018e13bc01c8005013223e4481839511f9031e1d680c707c603744bf821513090376106820f1331031e1b0820d042a2a6a042c761051602146b283e3100a264c1ca8980810b25a41b0839507322a5a01ec035088a0ecc27884ed09860134183817305f20bdc18585ab00be06540018135067605c435384570c220184254846b04ce03cc11080850176031c01e83c8818f0efc2c885bb0a4e2324198824e807b1cdc0798761047e0ecc65b87670e7e0744038836f093a1b5c5d080c709de00f401c8005013223fa063c36f093a1b6c35d82090ef60e2c3af81331aca100c4c74085832206ec5b5405f8676000c18584570c2201842548217034a067437b805f04ae02140e1405f847e000c235826701ba32ec0c881d5018e0cc412587670ebe0f240a3833d00be1b5c01e803b000a2e8404c891880bf051c1bf833d09de1b54338805f02ba276410389d282bb0d5448d81831411017e108874d040a0d544ea404d8006111430884ed095200d402688ab00be01f41e98cfb053102261bf8415172e0cf202fc003009a13b42228115098612a427880351156000c308805f02e633ec1e9405f80061844030808904dd0136001844509da12a4278803500be0ad41e7804d025b08c4051817302e2184419d8cfb180e00cc0ae80270dee1cfc53c867f06c60d5c117839a809b0f3c1e680030c22130c030804d049612a40a5804d00ce01a41a8817319fa0d9c1d9846b19f604b435e842703f6159416c83970eee0ce413e8ad8856b00d402f817302e2000c22286110986018427684a909e20ad4000833b19f6301c39f802714f20c6c65b42b5800612a4308809102e605c41d9846b067633ec37b86c7004e04d40ca848706c60c6c1ab8cb70afa0bec15a88a316d50ad63b088bd029607fc14a839701e601c4100827d867213bc1bd8ad280bf000c25480350c22111402f807d02f6006414c405f806a130c2768003095213c4222805f011316ac65585e10c220cec14c808901161b4c67a840907aa04d411085fb0cb902461db8a6e80bf13c401a8003088a184425484c300c209bc02f827d053216dc3698733026a024214cccab0dee04dc0bd405f89e2000c22286110986018413780350bc213b4254819d032a017c2438369059a01a40378cb705362f720cec6111792001c0ce405f89e2000c2228611098601841378035195612a419d805f160e02465ef809107e60a6202fc6c701061ccc05d83b900be1ac2137c2950a16161a117c135032a0a4416c415d8c2218c426481350ded04b60b8833b19f622643638539075502fe01d803912d500d622280350006184427884a909da130c455815d079a04b40ae800300c222ac08a83b3045e32cc1e980bf0142148c14a8504845f000c03084d3034604d405c80bf06a20f4c11784c9056a0fcc3ee415d800601844558509025b0c1c185815d04760f4a01ac003088a09bc22b8307061612a426185ab025a0f341e1825d0a5a00d423b8b9b0bae29e42d685b70a4a14ae1a5829910fa003c60e88471096212438e854b0c1614aa296c4f10656) (ReplayFast.packedGroup 6 0xdc2168611026220720e5cb2d16ca1902090c4c50396075409081cf099e000422580330c2204c43c741cf89b21e5c3cc8429039e05b467f81a0830b138c3c44121898a072c0ea8037099e17f422580370c22000c09181d1103e0004668871d0da21be42ca85fd089600dc308800302460744326834b101604840b681850a9218d45cc82bb034619846b6846e830b18cc0c2880d0c16337c40d41858c66203466f8679103504862fe844b0c22000c09181d10e3e19f438e86d102220614090831103461f7c2fc80c1101904862fe844b0c22048c0e8871d0da2048443f83110fbe17e4249880c83ab13140e584d903aa04e436f41d588961eac00085fd0c7604443dc87bb0f861eb42148cd10b2a0e8438e87150da2123c2bb816d03aa04c42f687a7053a18f20eac5950bbe183c30a82fd0f7e140431687a706020b2c3d1826d0d690746000863b02621c8a0e5c4c50bfa2f1c0e58037176610940e8816d039f1e843c88799074214540e784be83a300dc461878e839f17cc2f786470f1a1e6c38f83190de21e1a0e6c2890ca1072e2628bb3084a1eec3d687c30742334438a848f097e05b446187aa838708a434241bb8e0218ca0dcc00f0f2906de00787b6820f041c169419d8b020aaa0cbc5fd096505761ba834c82a3063c09c414784460b4208ec43b023904ee267809e825b000c0da4117832220bc0fb40f382fe24d206ec29708c5031e4ad8235149102c62ef8780815f0b7c16e8919140605fc50340ad86d6098c21f8b6903c902265248089150502ae5a18368814f0f1418140a59a7e0e44326409982e20e3c69f4097894e122202ac23117fd006600c817319f60bec2ef805480331224023801880ff279c4a3818314d9005e6898016806b00d429e400584c201fc0028321004d02260bf895a8033333c00c4085885a11a422f849b09110206095812900ca2dea03ec7730752286200cc48b002217ac1e840099a1a0022002c25504c21642001c003003200146958d0d099e1b7a030c8ab114a101202ac489008e1bda026c35b016100462e785d5091500160088019000a000c23584f709f206a456d89eb15ba02bc0a7804d0daa0cf2026cba50ce20d5450e8189031e29044ce80d107c6318a015c94b04a22902008c019060e0c2c11880110006133c30884f70056122c2f58302805700640d881b3000a000c32c830b099e13dc183823100220c0c53c80730bae08ec0c781370086184427c804d00c20f741ac83d311a219b45e2820100aa00ac31787e5008200fc24a85bd0fdd0186039805f00fa001c5ef869b00c202ec3f2407d8c6a079c1c58527014e007c1b440738662076c3ac406189ba01043178bdf0442147c01f80bb0fba045c4ff89cf13e227744b3850f0b7a0f8c41c405f87b61aac401404d85d618d41c5821d0d0a089c05d800f05da1f6a020cafb13f210ec573403f94022c0c21d8af0807b2814018c2e1146900ae5668a3d13c62b3c4cb802b029e0dfc01c80d10781005e116801704cd004600c81b109ee13e400184cf031606242448047002200c4119835906be0d94336861109160c1c18585eb086a0be40b988d1004e074401e4031803213dc00184cf03121224023861109160c1c18585eb05f205cc0ce86c706ba19b40e881f10385004e01d86288023006427b8003099e062424481b3036213e4002804f00fa31f4009801106b20d7c3ac865903b60d1a009c25517aa325c03e8489008e18440ce848b0dee149c0e180130d61006600c80050006133c018858f1a1a0682018c003099e00c4019cd0d0c220022018c0050006196400c85310616097413083070462115c267804d09e60004019804100f635b41f681b9077a114c0e585ad0b6e09d411d84af00620fc429540338006133c0d140198006133c02f8033009a13cc00280030c3a01843298019007d01860268033000a187429b88ad08320f2c2798003099e04b2019c003099e00cc02fcd0d0dbe34a2019c033060d00fe2f084cf115a194c0168419083e017a019c457009a13cc00184cf000a00fc185806100661104393403385ee13cc30884cf067605cc1e9841b00660be409a841d11a2074418e81c3055208641594061800618440b982f705f2133c19d8061033a1bdc3938cbb04ae189a030c003099e0cec01982f908ae04d403980610276001c125842280c30bac03080f1038e1b2412d83eb0d6212b2039c003026a0be4267833b0842107c21c85ab00e604ec112828e80e716ac09a861105ee05c4175806104ae01140e383d90d6218d4584819680c30c34436403f8006133c19d803302e60bdc17c8457009a13cc00288ad0a6e0f2c07581ed077a0f1c20c825d0c2200fc0ce88a10ded00fe00184cf026a065401f80130ca9017e3098137074d015612c835311761a42029c37f06e62bd2026c0050006133c25484fa809327cc0be8a44807f068c09b833b038622643638325090a0cec05d81c311320f4c29c83210e9d00d601a891502fe26e201ac18302fa248a018c255006201ec53c80350386114201acd6d00f6037c13b86ad014a178c2434017987606ec05d40098dfa0182002c005098a000c2228611085a17f400484f11ada005c01a80050012111400184c50c9a1844216833f1a7e13b427e86df026a04dc252843709e235b40248467015602b42a9803f0982)))) (q (q (ReplayFast.packedGroup 6 0xb7c50e41178016035c05782c3011a01f206bc0af001620b406b82c305ba15a2079c1e519fd02be0058d0d01e6045c0b080ae822f002c092800b0202040c079877f1a1a0614057c0af0ad103ce005815f01c204b206bc0f314a9032e48e817f1419023e0c78193004208ec65887df0942030411940458bba10b406b400b801614c4070808d011e03ec02282df05ca079c0b2803708d6032c34d836f094e0cb406340cb926a06044eb40458a620114272872c808b14c4070800b011a023c02284f91109023e4d981811239011629881b502ce0884063400b93762494088808f0a62060400580e1008a031c0658a0501ee0b7c17281e7146a0594598869b03260dbc34c872c81970444047800b0a620236070818f10f5011627b853080170444047857f008a023c088802b0a6206040b28117036a000c15682c11466002c51c805d096a0dbc0638037029e11ac24e889f0da9002e065828504160914005828d09f2023208bc08f0a62032c07680ef049617d415682c11466082c122800b051a02363178584808b023c088857f0a62079c02280ed04f10116088808f0a6206040f382df140a056416e8a35029a06d4001830d1472011410c836f022e1a2c046809f0cc611ac25386d9093a031a106c53b0a0e0b342884203849606d2068c37301a1076623d80a683771b7c30d411f8b8e0a6a08dc611085a19640908d0c81470a0411685ab0c8a099405181d900ad025604a825d0f2616c42cb87a10f2a17c419783890376046c3cd871d0a921e1c361811f0a3d025604d84b10bfa1e4c1ce85b104ba0aa41018be908be1e5c3cc888f084a2cb4478809484071e8419382030f2e1e64447820c840712c41d986110cb2193410182cd072213f43b688c9058a235c38442a9898e1e4c1ce85b104ba138415487970f322cb421488e7012b1b9436286d1012a0fa2154c4cf0f0906ee2cb81bb07110976207879283070a840c1425181f61a62101c42d0466343412840a18c3e145a020c0a104b900fe01f80410b7a125204ac597040617e404a8498847f12a400241dd8ac60774643409b89b213b427884e90009016e02d809a8087010c11f4005808600120e6c043039900b6021802c80ff010c03f40dd80860372000c04300010136021804c8533010c293405f8086017a14bc0430cd90a4602188c2851f010c45b428b80861c3a144c04311510a0602182908483010c120427d80860fc2139c043083909be02183a484db010c2974261808610e20d7c043035d097e02183f6838f010c0e3425d80861c0a12dc0430dfd095e02186c680e3010c1e2405d80861ae202dc0430d5501660218296804f010c013405780e2010e021872900b2015c02d805d006e1cc2021c05900b6015c02e8731099e010a023c3e10ce9010e0238043042d09466528c1308c2121c30084fc849f285c5638471158908fe2ff81af08d107c62088b7d06ca0cd40f8876f026a27ea11ac3b50b4908ce2448011085a12ac5f4422f8b9e22ba115c2bf08d1089e0018788844311c439e421d82a6148210ac2bb0305041608281891819007e00f83210f69083e52584e1148d08360ad86bf1659082625486c0840b16e42db82cc832308640c8420186e60ed45fa8316839b136c0e641ed9af6025c44b4005800a13ea0f2c6110bfa10b423441e181761f7a0c8c1910d65077e2f982db1621073e250833281a303441f0800c839b135c00241cb806e1e7a016c6110d8e0482002c4ed005900060008004833b000416b418580021862043c001010d02ce00080b283070004330414b8002097a098c001050104860008130822b00046b141138002353a085c0010215035e00082c68173000468140a780023102052c001197d02760008cc2813700045cd40998002114a049c00116ad02460008b32806b18245b686070fa900b601a802d098606e203fc5ff0542029a01ac02d098621f401a802d098601dc2a185950c2219040db800f00061c54247807f0bce0e8c048816d10221a2c3f24091800212fc2128131102101fe08a81aa806b00b42618037036d00b62628035005a1e3a01ac00100fe18ec0908459089200b4193803509b2024432686110dbe04c4660809b047a1e843c887990f3e1e342d083a119361c74361865b07761e4c0478bc481231e5c3d087910f3202440c2888e812316840e5407f8242116c016803502da02643cf87970f421e443cc806188520e8446684be806b1e14016c4c509b2048422d8449006a000401b86df026a04dc00186110262193427e8437103a00b40ed8c2303be2dfc2a4862f014a02e416a82cf11960ebc0308493080e02742d6819d050a0242016c037061200b42848d6d034500b62358195005a01fa048c7170fe101fe0a5871100fe024424f86d50d1e132c1f1890512e6060c4b040358f56048422c844908b610dc1938093039e0c043e087ad0e561cbc3e187bb0f4e1654668829f05da1c7439087250d8619240898c4702b6023c06b8183082600d40e68314839f10dc193800102da1f043d687c30f7616541d081cf0c821c7438a86c3091e196c62385770996023c3dc86eb0c221b643ab80510121024e09083270f821eb43e187a30f761514668809316de311a0eac4cf006d0746094812b004601b41a141cf8742153c25e4187830e310a090c4c502421e7c00087c10006) (ReplayFast.packedGroup 6 0x11ac2418139009222341b980c102fa27f4059896681830dcc524896f0167054c24b80d10db5006e227801a80eb01d400540b187c21eca057c4330baa122412186c0815b129c1ac86a5031e122201dc6d111aa167a016c30102e600b2012c025003a00ea04ac23b012a0c0a053c3c70719029625484cf0b65028e005897a813b17fc1154099815235ea037c06f00ce08a402b826f028d025e048813e812b08f40134091844a15ca01ac4a11099001e3c281b3000e1e3c30387450f1208dc181804f03160594178808f006a1e7c35b809516d61e4404d8c36811f09cc13080858f3e02543c840078f121e3c0b282031ae6001c5ef824b017609d411b818b05160c0c2f5809b0c6217dc0dc407d82ca0212010c0030f19007e00181b501c2066428b801f0d2a0494080810316a61f4c01082fd03c207dc5b181fb04fe183c2c68468803f000c0428517003e13c40b3401f8006021428b801f09e21394563830d15a1007e27884f7000606d407780e10192146c0cc825f010a145c185801f020a005c1ff81f700f9007e0f3808f03ce131c30886591642007c1988cd90636169c464862306d1023e09e810907ba00c444285f5018e023c1bf821106da2494128891c811f05540a689fc803f1d9c01888850bea007c5de80c7007208441bd8155046a194421d8916810b000c101407b85622b2203cc0790462191425884c509ee18c432a407980f2098c67d8607180e02b4111867e80f3098c1498231037a0bea036cb3717b6040417e40658576052a031c1e5057e196202dc34102d2075c2308393024609f2022c11b0dbd005602280cf002901164c680d5120900f630881ec8063002c2bf40298baa0112011c14f0239007e00588928037002c445801f0efe235c43c889b0c76115c5c8801a803f139427c887711e6162c2c0863b080e23a41f187a88017002c00f80a50c761eaa00fc00b06a2008c12c801f011a00a444d8311117d00a601b800b06a2008c001801f011a00a40cd825500c601ec6b684a90c2200c42f5825705aa10f4178803d04ee026427d403d81be0cac0f881fc8063002c0118003003e0d4404682590bfe11a415b865480530d4400186070bfe01ec06f8d6d01fa055c69982bf19fe01140ec826d051e1f7c0f7843c803f002c1a880030c0e04ec01e80c10342002c6b683510046000c303825904aa018c03d80df036200dc00f80310c22016c34d84a7091610940d8869b0052205410b81f3041a0e1443e832909fe1dd45dd85ef05c60b9c60d405b8bfe10f413d82570b0211a2018c00b01be01ec00181a100460d4412c8037003e17fc03182d5011e095c018861108d100c601888be803f177c2f581af0922122c27a801e807b002c1a880030c0e1f7a01dc1af0086029c0ce8256803f0c6c00f4031861a231a011c00b0046235c052402380160d4462a802300621f7a011c8d7004500c6032800b1ada00ec1a8808d0062162c01e4031811a0d446b685ab000600c42ff805b00da024c308803680db000c152810f086a00da032c03b00160d446b685810b06008c089803d8362000c2d580a31686025c01b40238076000c005835118aa163c01181a08077002c1a88c55027500c622a82710879008e2ff835101be35b467f81571a66011401180a30fbd008e03784a304d9006e16188c5117d002e04280231462002c00d8003105a0b0c1878a3c8047006c0058085000600dc0118a3900621f7c18082948063222c0a881930bfe03040148611013900a625082328047002c042801b00060c3452082c31479006e00580f900460214005882d00360b0c51e8a31062628e40718271018600743a84023810a002c416801b058628f409c803c803702140058139140a008c00d8bdb147a00c400580850046006c5ed8a3d003a28c43a883130281008e04289251462034c0058139140a00a40118bdb024a04a451e806502c610dc06280c3149200ec1038211146a09c451c403b8076291c1b8815d148900ee0a2803b06fe05746228a4508e20ff45254023810a032c52180af048e291c0588a4906fe002c07a8023111604e4502809107fa1004522847300da10dc2a0406d825607440368cad00f1024604280cb148602bc51880b11492002c0808023124a034c4458139140a00a406280b300d20194095843708ba05740488a44819702140578247148e28c40588a4900162494069888b0272281419380cb018a0194095822f0229032e1ee83fd148a11cc10040b380160404081808511162e240a08185042228f2057c00b01ea021409c80af01630214005882d111602c2057ca4b140a2924238812f0cf613ec36783710d062912048c0911a890216042808d001603ec0428d0d057e34cc3bf80f2810b03ec057800b010a086c16240b18162185c0594085815e03ec042856905be032a042c00b01c2057c27b81b50326000c2ff82bf006e02142ec85e3091502160af80e1036a064c27b804508d2184c04280c1011e07fa042c15f008a11a43098489010a32c4011802109ce0da207dc00b105a03840af812d01f602bc0b38271032103ee005882d02be038405786570d36023459884f705fa0dbc50e809f15ba035e07d846b065902be00580af01ae038408b8c1f02a2287407d8161166213e427b809f15ba11ac31783830659059e4318ac882c3045c56480d7011a)) (q (ReplayFast.packedGroup 6 0x1dc3fc403b8bfe122462d8387051208240b581c2807300ec075809b09f2187401c830901e2039400b87de8073026c01d84f909c203940758063000617fc2798037182611ac340803901e221b430281f50c3a14c421080c900ce01a431d81a505420be404980b90b8a184405d840b084e33640e0837507ca003431780b50db615d4331805104260874294403b807606cc031403b80c600860ea823f006d001e007803b0f2e1e3c3d08059013606e4003807b0f32008402d8791052205b4030403b80b21e3c02981b8804300ec3cd40138082078c031804100ca01742ef8cfb0d2a03b40d88013043e0abc64681eb00ad004e01084f1002501760328bd9180e089c050404181da0104150809716a901060378189031a020402081bb00de020427b818900821d1c02e8385031a0216056804108ca13c43828810810301bc02084f700de06240d8818d01da316c3a38b4901221d6419b802909e2039a037c06f02ed01de1ae8bf280d717742f5806b005901be0d6851702be19a2036c611094a19342fe819700da2fa45c7823f066609cc2b18d1c80db184425281e50c9a065c39d82cd07220a64210823e80cb01bc031404382b2007a00ec4cf047d002603187df0bfe026c3c783090962075401b864d0012184432c842d171e235c10285ff008611a4032801d017a08e4042867e801312845f4822f08c217fc0044063801e018c3e186370f4e17cc64d871b0e2a1a74350848f18d6020414f82ed0f4a0714088809b036e12c432c85f70f72023c03684250c1a16e40e48c4b19ce1ef43df81690aa21eb40f48b2d11b60ba2031c7ab0f76003c0db87c300c612c431d82a103ca165404d86410e2a2b7424787b90852041c17e8a1d02da11c425d4063801e06dc18280a30a3213dc3d182870c76026c03187b918a601da051c3050f0a026c05884c7000213541ee87a3050e1f0c2d1878519a21c7438a8693091e01b43dc84291a3e2cb425c816d0ae215ac12688df0e2e05fc1c0839f014502c604d81b7060a1e8c14387c30f0a18ec03184b1011e001420c840d0f5a237c668856d07f1024e3f880b30f8a02c404d86110c7606ac21681e50cb2048414e811101261f72059c607044d02c601b8788815b106c05640958986073a01ec6df007900a62f18028805f00bc351400f903a003c3e087d70f3e00dc0128002801f026c3e0881d039618ec007884b10d6184421681e50cb2048414e8111100e024e17681de811f1ecc3dc87bb119a199a044c4cf0341021e1848121061501be001878e805b01bc3b64025805a1844012408586fa0a0a020c0370f1d009e2d584550082009a02fc2a5054606bc18d824080b712c402d40258c760c14012405980b201ea01dc1b90f4217bc2a4862f00f610942f584310a261e64226812300761e1c02f878e80771e842cd85ef01360a1c5d48ce9068a1c742b686930da200ec12684eb0acd017e3d0809b0ba60c0411181d302da023c02f85150f21001e03d8059037210c421785eb096217f43cf809b0d62001c3cd878f04b61e842f787890c0e02545aa87850f0e05cc16082c317520374230871d0c4e0c9c3a0400780f601640dc84b10bba1db435882f3011e2d9c042878509a2001a02cc1b90f3210b43cb843109621e7c3d0809b0f1a17cc64d871d0d8601643588bdb08c20c9c043879b16ce1e440ad8b59081a131c003c0070009021e3d08c9b0e3610b43cb84250c6e072202cc79f0f42326c38d842d0f2e109431b805903921e6a02cc7a10a921e2464d871d0da21be42f9842d0f2e17ac2f185950ab21e742d783770fea17042e687930f0e0a140f485b9016e16a4043805880f71e843cf81b90962026c2fb811100f61e342f98c9b0e361a74040407b80f604843c7407b837212c404d85fd08be0c9c2fb87a10f3e18443078cff0f3a1c4c03d88dd0f3501ee3cb81b90962026c1a080850f0a134403d4081853e19ca036c06d0f7501f6254803680f701ec512846d144d01ee03d8b0108ea2bd203dc46d15f101de272824e80db1e64001803700ee205c029c63b03050126161807c808f12c42fe84cf17d219343ac81db09f9006e00d8a1b028627a200dc1490491004e03d89ea8003133c0db84cf000205dc2278013099e00040bb844f09ca073453881e505720a84036886080270bdc0f240018002138427284cd039a133c005897b14fe004c5068483016229ea009c00109ca07342708a7f09be2a0c1bf80d71461000626781cd0016138427284df099a131c23580930002120c09c80b30092014c00980b112dd004e0be896707c21ebc3d8850d073d000623584c7099e073426f84e509c20004049801b001603040098a4901122b740be804713fa120423e8253013a2b3c040825905fd03065028a1d02fe05f448e89b304a628641898a1701d20964583826a80271cf400780128127002c1078afb134e22340a980cd0272030c5114001899e073400d84e109ca137c26684c708d610dc21680b30182083c5118afb1056223456d83d707060dec1ba8ae715e61174166848108d2024c29a809d060e0c2c1538000818322c423584370026036c00580c113522894061c3230cee199469c40c181b60dfc24b83d70daa25b45d28d388027036c5248a41140a0dfc2a0801301ea03dc4dd8d5905de28f2023c9a9144a011c57a40b38016) (q (ReplayFast.packedGroup 5 0x13940af804900c6007c5a98037036618440148209090e029404e8087053234cc04685790b1622740238b8f0155000e000800d0136000c27b84e502be018c00f8b53006e06cc3088029090e02940908d3301fa02340048be9008e2e3c025802700be02443ac40038006075403140038136000446b800d00c6000c01b8005033e34cc07e8014800b000403180030bfe00dc04d882d001a35b40088d3309422fa404a80a7000900460008063011200da000c013001a03fc04d8001006a00446868d3302ae04142ff8be9000a005430880450c9a15e42c685e50f96002400b82cb058608240e38266802f00b413480f10eb100560ab821500d90046000800d01fe1b7c254821719620014031801103f20692008c00d000205e430886df026212a42d980ff1962001420c80af0866085c01985ff041206fc093809b10e60094583859d0e4d003601c800d0022018c0018015013600dc32c810c802b181c02a82a1009e0c0a008c00d09ca005c00886df002500460088013806e018a008c00d002e018c00184e509ee184462d801901360a5c05680750b6610d40d3816d00260094008817a802700e4006801700c606c427284f70912184462d800300321a1404d84f9002a00f42d984250d6e21f46688715091e00fc422855b1045004600680170026018c272809b007213e427b8489000606c400a861118b6006414b80ad00ea069c0b680110d0a0824160851d0b6610940b9880b102e21f44078514803308a43b6401587b602a419887590af60772009c017001a139427b84f90072026c00e863b003600ac00980791576008c23580110c22122462d8071021600640ba8b310856022c041820916922b2404c80bf002a2b5c56e83f50ea600ba011c0370a7d007600b800d09ca13dc01c806500c6027c0d88747014a01ac14b87590109005e006809b020a00ac00e800d020a139403180370086184403f809b0cb21cb415684f709f206a40188885018e2ef440b887d002e180c1da81870cc6245c0b7866b0045007600681050072139403180370086184403f830901361964396815909ee13e40398487009a308c1a483b3002f00c444280c702662c3c301400d80c6026c006800b001a00dc0ea80030072065400e807d007500360068017006e00e400181d5003a01f401d81370ca6068a00bc03703aa000c00e80250a6e1882006c03708d6000c2ff81d50072026c298861d0c0a1a0400b863b02e206941508305096e02e408f81f5081603641ba83e5001a1b6c24e814f02a6271200bc09b0c3a00dc0ea800300720c2400e807d0cb21844206803b026a1f7c43e8017050a071c14081190836) (ReplayFast.packedGroup 1 0x1c007809b0002002c0018001000a13840d18062800b018c01080038006003404d84f909ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21559 : (runProg 6 (evenMask 217) (s21559,get4 s21559 0) p21559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h46 h64 h78 h91 h96 h109 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s21559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z7168 u46 46),Z970,Z970⟩,Z2023,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z208 65),Z6162,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),Z7477,(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2232,Z3471⟩,⟨⟨(R u65 Z421 65),Z6719,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,(R Z7843 u46 46),Z1498,Z1498⟩,(R u57 (R u53 Z2518 53) 57),Z3827⟩,⟨⟨Z657,Z6952,Z657,Z657⟩,(R u4 Z1837 4),(R u117 Z2743 117),(R (R (R Z4730 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5662 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z7274 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u112 Z2071 112),(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z264,Z6358,Z264,Z264⟩,⟨(R u121 Z1268 121),Z7576,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 Z2269 112),Z3575⟩,⟨⟨Z476,(R Z6769 u30 30),Z476,Z476⟩,(R u65 Z1698 65),Z2608,Z3879⟩,⟨⟨(R Z754 u95 95),Z7010,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u53 Z1879 53),(R u53 Z2761 53),(R (R (R (R Z4903 u63 63) u78 78) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5752 u63 63) u126 126) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R Z7358 u30 30) u46 46),Z1079,Z1079⟩,(R Z2159 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z327,Z6486,Z327,Z327⟩,⟨Z1325,Z7662,Z1325,Z1325⟩,Z2321,Z3674⟩,⟨⟨Z546,Z6834,Z546,Z546⟩,Z1755,Z2660,(R Z4381 u29 29)⟩,⟨⟨(R u65 Z851 65),Z7076,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1957,(R Z2881 u64 64),(R (R (R (R Z5053 u15 15) u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5856 u63 63) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1122,Z7431,Z1122,Z1122⟩,Z2184,Z3384⟩,⟨⟨(R u68 Z365 68),Z6634,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1349 27),(R (R Z7763 u30 30) u46 46),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u128 (R u112 Z2488 112) 128),Z3733⟩,⟨⟨(R u68 Z586 68),(R Z6891 u30 30),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1803,(R u124 Z2706 124),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z911,Z7123,Z911,Z911⟩,Z1984,(R u121 Z2939 121),(R (R (R Z5257 u23 23) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5417 u63 63) u126 126) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z7190,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2028,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z218 65),(R Z6256 u30 30),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),(R Z7484 u46 46),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2237,Z3491⟩,⟨⟨(R u65 Z428 65),Z6726,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u121 (R u117 Z2551 117) 121),Z3837⟩,⟨⟨Z732,(R Z6961 u30 30),Z732,Z732⟩,(R u68 Z1853 68),(R u117 Z2748 117),(R (R (R (R Z4783 u23 23) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z7288 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u57 Z2095 57),(R u124 Z3093 124)⟩,⟨⟨Z277,Z6382,Z277,Z277⟩,⟨(R u121 Z1280 121),Z7637,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u124 (R u112 Z2274 112) 124),Z3625⟩,⟨⟨(R Z491 u78 78),Z6782,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1718,Z2623,(R (R (R Z4048 u63 63) u78 78) u127 127)⟩,⟨⟨Z758,(R Z7027 u46 46),Z758,Z758⟩,(R u117 Z1900 117),(R u117 Z2786 117),(R (R Z4968 u15 15) u29 29)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5782 u63 63) u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1097 u30 30),(R Z7388 u46 46),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2167,Z3339⟩,⟨⟨Z334,Z6526,Z334,Z334⟩,⟨Z1330,(R (R Z7693 u30 30) u46 46),Z1330,Z1330⟩,Z2412,Z3690⟩,⟨⟨(R u4 Z555 4),(R Z6843 u30 30),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1763,Z2666,(R (R (R Z4420 u29 29) u63 63) u127 127)⟩,⟨⟨Z882,Z7084,Z882,Z882⟩,Z1965,(R u57 Z2917 57),(R (R (R Z5114 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5868 u63 63) u126 126) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R Z7440 u46 46),Z1126,Z1126⟩,Z2188,Z3413⟩,⟨⟨(R u68 Z372 68),(R Z6660 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1365 27),Z7805,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u128 (R u112 Z2492 112) 128),Z3750⟩,⟨⟨(R u68 Z592 68),Z6898,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1814,(R u53 Z2725 53),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨Z917,(R Z7132 u30 30),Z917,Z917⟩,Z2001,(R u121 Z2943 121),(R (R (R (R Z5291 u23 23) u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5550 u29 29) u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z7216,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2040,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z242,(R Z6309 u30 30),Z242,Z242⟩,⟨Z1211,Z7510,Z1211,Z1211⟩,Z2241,Z3506⟩,⟨⟨Z440,(R Z6738 u30 30),Z440,Z440⟩,(R u32 (R u31 Z1614 31) 32),Z2581,Z3866⟩,⟨⟨Z738,Z6976,Z738,Z738⟩,(R u68 Z1860 68),(R u117 Z2752 117),(R (R (R Z4848 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5707 u63 63) u126 126) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z7303 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2119 121),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z6426,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1302,Z7641,Z1302,Z1302⟩,(R u124 (R u112 Z2280 112) 124),Z3637⟩,⟨⟨Z520,(R Z6789 u46 46),Z520,Z520⟩,Z1734,Z2637,(R (R (R Z4120 u15 15) u63 63) u127 127)⟩,⟨⟨(R u112 Z791 112),(R Z7043 u30 30),(R u112 Z791 112),(R u112 Z791 112)⟩,(R u117 Z1913 117),(R u53 Z2809 53),(R (R Z5010 u15 15) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5806 u63 63) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,Z7400,Z1104,Z1104⟩,Z2175,Z3355⟩,⟨⟨(R u4 Z341 4),(R Z6550 u30 30),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R Z7727 u46 46),Z1336,Z1336⟩,(R u112 Z2436 112),Z3710⟩,⟨⟨(R u4 Z563 4),Z6863,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1788,Z2672,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z891,Z7093,Z891,Z891⟩,Z1971,(R u121 Z2931 121),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6016 u46 46),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z7449 u30 30) u46 46),Z1161,Z1161⟩,Z2196,Z3422⟩,⟨⟨(R u68 Z379 68),(R Z6689 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1435 124),(R Z7813 u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u128 (R u112 Z2496 112) 128),Z3763⟩,⟨⟨Z637,Z6934,Z637,Z637⟩,(R u4 Z1822 4),(R u53 Z2735 53),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z947,(R Z7148 u46 46),Z947,Z947⟩,Z2009,(R u57 Z2952 57),(R (R (R (R Z5312 u23 23) u63 63) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z7244 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u112 Z2058 112),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z251,Z6322,Z251,Z251⟩,⟨(R (R Z1233 u96 96) u120 120),Z7558,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R (R Z2265 u48 48) u60 60),Z3547⟩,⟨⟨Z461,Z6751,Z461,Z461⟩,Z1680,Z2600,Z3875⟩,⟨⟨Z746,Z6990,Z746,Z746⟩,Z1865,(R u53 Z2757 53),(R (R (R (R Z4882 u63 63) u78 78) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5739 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z7339 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2140,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z316,(R Z6454 u30 30),Z316,Z316⟩,⟨Z1316,(R Z7647 u30 30),Z1316,Z1316⟩,(R Z2316 u46 46),Z3645⟩,⟨⟨(R Z540 u91 91),Z6823,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1743,Z2648,(R (R (R Z4251 u23 23) u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z7063,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1948 u46 46),(R u117 Z2848 117),(R (R (R Z5028 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R Z7424 u30 30),Z1116,Z1116⟩,Z2179,Z3375⟩,⟨⟨(R u4 Z351 4),(R Z6562 u30 30),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1340,(R Z7754 u30 30),Z1340,Z1340⟩,(R u128 (R u112 Z2483 112) 128),Z3727⟩,⟨⟨(R u68 Z577 68),(R Z6870 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1796,(R u124 Z2694 124),(R Z4573 u120 120)⟩,⟨⟨Z901,Z7107,Z901,Z901⟩,Z1975,(R u121 Z2935 121),(R (R (R Z5192 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6118,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1176 u95 95),Z7469,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2224,Z3428⟩,⟨⟨(R u1 Z392 1),Z6713,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,(R Z7827 u46 46),Z1481,Z1481⟩,(R u128 (R u112 Z2500 112) 128),Z3789⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6941,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u4 Z1831 4),(R u117 Z2739 117),(R (R (R Z4718 u63 63) u120 120) u127 127)⟩,⟨⟨Z966,(R Z7159 u46 46),Z966,Z966⟩,Z2016,(R u57 Z2956 57),Z5373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5407 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z7175,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2024,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z212 65),Z6190,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),(R Z7479 u46 46),(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2233,Z3472⟩,⟨⟨(R u65 Z422 65),Z6720,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u95 95),(R Z7844 u46 46),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u121 (R u117 Z2538 117) 121),Z3829⟩,⟨⟨Z663,Z6954,Z663,Z663⟩,(R u4 Z1838 4),(R u117 Z2744 117),(R (R (R Z4732 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5671 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z7279 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2079 u120 120),(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z270,(R Z6362 u30 30),Z270,Z270⟩,⟨(R u121 Z1270 121),(R Z7584 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2270,Z3613⟩,⟨⟨Z482,Z6774,Z482,Z482⟩,(R u65 Z1700 65),Z2610,Z3881⟩,⟨⟨(R Z755 u95 95),Z7013,(R Z755 u95 95),(R Z755 u95 95)⟩,(R u53 Z1885 53),(R u53 Z2762 53),(R (R (R Z4920 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5760 u63 63) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z7373 u46 46),Z1082,Z1082⟩,(R Z2161 u46 46),Z3319⟩,⟨⟨Z328,(R Z6494 u30 30),Z328,Z328⟩,⟨Z1326,(R Z7663 u46 46),Z1326,Z1326⟩,(R u112 Z2385 112),Z3675⟩,⟨⟨(R u4 Z548 4),(R Z6835 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1760,Z2661,(R (R (R Z4417 u29 29) u63 63) u127 127)⟩,⟨⟨Z859,Z7077,Z859,Z859⟩,Z1959,(R Z2883 u64 64),(R (R (R (R Z5056 u15 15) u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,(R Z7434 u30 30),Z1123,Z1123⟩,Z2185,Z3385⟩,⟨⟨(R u68 Z366 68),Z6646,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u31 (R u27 Z1353 27) 31),Z7797,(R u31 (R u27 Z1353 27) 31),(R u31 (R u27 Z1353 27) 31)⟩,(R u112 Z2489 112),Z3737⟩,⟨⟨(R u68 Z587 68),Z6894,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1805,(R u124 Z2707 124),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z913,(R Z7124 u46 46),Z913,Z913⟩,Z1986,(R u121 Z2940 121),(R (R (R Z5267 u23 23) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z7191,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2029,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z219 65),(R Z6280 u46 46),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),Z7501,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2238,Z3493⟩,⟨⟨(R u65 Z430 65),(R Z6727 u46 46),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1552 u78 78) u96 96) u126 126),Z2560,Z3839⟩,⟨⟨Z733,Z6971,Z733,Z733⟩,(R u68 Z1854 68),(R u117 Z2749 117),(R Z4789 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5697 u63 63) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z7296,Z1023,Z1023⟩,(R u57 Z2097 57),(R u124 Z3094 124)⟩,⟨⟨(R Z279 u78 78),Z6394,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1282 u91 91),Z7638,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u112 Z2275 112),Z3632⟩,⟨⟨(R Z492 u78 78),(R Z6783 u30 30),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1723,Z2634,(R (R (R Z4117 u15 15) u63 63) u127 127)⟩,⟨⟨(R u32 Z770 32),Z7028,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u117 Z1903 117),(R u117 Z2789 117),(R (R (R (R Z4978 u15 15) u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1098 u30 30),(R Z7392 u46 46),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2169,Z3351⟩,⟨⟨(R u4 Z335 4),(R Z6538 u30 30),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1331,(R Z7708 u46 46),Z1331,Z1331⟩,(R (R (R Z2426 u15 15) u48 48) u63 63),Z3691⟩,⟨⟨(R u4 Z557 4),(R (R Z6844 u30 30) u46 46),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1765,Z2667,Z4473⟩,⟨⟨Z885,(R Z7085 u30 30),Z885,Z885⟩,Z1966,(R u57 Z2921 57),(R Z5136 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z5871 u63 63) u120 120) u126 126) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,Z7441,Z1127,Z1127⟩,Z2189,Z3415⟩,⟨⟨(R u68 Z373 68),Z6666,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z7806,Z1394,Z1394⟩,(R u112 Z2493 112),Z3753⟩,⟨⟨Z595,(R Z6907 u30 30),Z595,Z595⟩,Z1815,(R u53 Z2728 53),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u27 Z926 27),(R (R Z7133 u30 30) u46 46),(R u27 Z926 27),(R u27 Z926 27)⟩,Z2004,(R u121 Z2944 121),(R (R (R Z5302 u23 23) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5558 u29 29) u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z7223 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2042,(R u121 Z3039 121)⟩,⟨⟨Z248,(R Z6310 u30 30),Z248,Z248⟩,⟨(R Z1229 u96 96),Z7520,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2242,Z3531⟩,⟨⟨Z452,Z6740,Z452,Z452⟩,(R u32 Z1623 32),Z2582,Z3868⟩,⟨⟨Z740,Z6985,Z740,Z740⟩,(R u68 Z1862 68),(R u53 Z2754 53),(R (R (R Z4858 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5716 u63 63) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R Z7316 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u121 Z2123 121),(R u124 Z3098 124)⟩,⟨⟨(R Z303 u15 15),Z6430,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1310 u30 30),(R Z7644 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u124 Z2284 124),Z3641⟩,⟨⟨Z523,Z6801,Z523,Z523⟩,Z1735,Z2639,Z4149⟩,⟨⟨(R u112 Z793 112),(R Z7049 u46 46),(R u112 Z793 112),(R u112 Z793 112)⟩,Z1924,(R u53 Z2818 53),(R (R (R Z5011 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5810 u63 63) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,Z7405,Z1108,Z1108⟩,Z2176,Z3357⟩,⟨⟨(R u4 Z345 4),(R (R Z6553 u30 30) u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1337,(R Z7742 u30 30),Z1337,Z1337⟩,Z2445,Z3713⟩,⟨⟨(R u4 Z564 4),Z6864,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1789,Z2673,(R (R Z4549 u63 63) u127 127)⟩,⟨⟨Z895,Z7095,Z895,Z895⟩,Z1972,(R u121 Z2932 121),(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6062 u30 30),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,(R Z7450 u30 30),Z1162,Z1162⟩,Z2198,Z3424⟩,⟨⟨Z384,(R Z6692 u46 46),Z384,Z384⟩,⟨(R u124 Z1436 124),(R Z7819 u46 46),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u128 (R u112 Z2497 112) 128),Z3778⟩,⟨⟨Z639,(R Z6936 u30 30),Z639,Z639⟩,(R u4 Z1825 4),(R u53 Z2736 53),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z950,(R Z7154 u46 46),Z950,Z950⟩,Z2010,(R u57 Z2953 57),(R (R (R Z5339 u29 29) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z7252 u30 30),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 Z2061 112),(R u124 Z3086 124)⟩,⟨⟨Z254,(R Z6336 u46 46),Z254,Z254⟩,⟨(R (R Z1234 u96 96) u120 120),Z7564,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R Z2266 u60 60),Z3563⟩,⟨⟨Z462,Z6752,Z462,Z462⟩,(R u65 Z1689 65),Z2601,Z3876⟩,⟨⟨Z749,(R Z6996 u30 30),Z749,Z749⟩,Z1871,(R u53 Z2758 53),(R (R (R Z4893 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5742 u63 63) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z7343 u30 30),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2151,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z317,(R Z6455 u30 30),Z317,Z317⟩,⟨Z1317,(R (R Z7648 u30 30) u46 46),Z1317,Z1317⟩,(R Z2318 u46 46),Z3647⟩,⟨⟨(R Z543 u91 91),(R Z6825 u46 46),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1744,Z2649,(R (R (R Z4252 u23 23) u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7064 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1949 u46 46),(R (R Z2857 u120 120) u127 127),(R (R (R (R Z5035 u15 15) u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,Z7428,Z1117,Z1117⟩,Z2180,Z3376⟩,⟨⟨(R u4 Z352 4),Z6610,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u31 (R u27 Z1342 27) 31),(R (R Z7755 u30 30) u46 46),(R u31 (R u27 Z1342 27) 31),(R u31 (R u27 Z1342 27) 31)⟩,(R u112 Z2484 112),Z3729⟩,⟨⟨(R u68 Z580 68),(R Z6874 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1797,Z2696,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z903,(R Z7108 u30 30),Z903,Z903⟩,Z1976,(R u121 Z2936 121),(R Z5198 u23 23)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6142,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),(R Z7470 u46 46),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2225,Z3430⟩,⟨⟨(R u1 Z398 1),Z6716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u95 95),(R Z7833 u46 46),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u112 Z2502 112),Z3797⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6942 u46 46),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u4 Z1833 4),(R u117 Z2740 117),(R (R (R Z4719 u63 63) u120 120) u127 127)⟩,⟨⟨(R Z967 u91 91),Z7160,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2020,(R u124 (R u121 Z2974 121) 124),(R (R Z5381 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5411 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z7184 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2025,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z213 65),Z6214,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z7481,Z1182,Z1182⟩,Z2235,Z3488⟩,⟨⟨(R u65 Z424 65),(R Z6721 u30 30),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1531,Z7846,Z1531,Z1531⟩,(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6957,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u68 Z1848 68),(R u117 Z2745 117),(R (R (R (R Z4750 u15 15) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5679 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z7283 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2083,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z275 u78 78),Z6370,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),Z7586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u124 Z2271 124),Z3619⟩,⟨⟨(R Z487 u78 78),(R Z6775 u46 46),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1706,Z2611,(R (R Z3975 u15 15) u78 78)⟩,⟨⟨(R Z756 u95 95),Z7017,(R Z756 u95 95),(R Z756 u95 95)⟩,(R u53 Z1888 53),(R u53 Z2763 53),(R (R (R (R Z4936 u15 15) u23 23) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z7379 u46 46),Z1088,Z1088⟩,Z2164,Z3323⟩,⟨⟨Z329,Z6502,Z329,Z329⟩,⟨Z1328,(R Z7678 u46 46),Z1328,Z1328⟩,(R (R (R Z2399 u78 78) u109 109) u126 126),Z3684⟩,⟨⟨(R u4 Z551 4),Z6836,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1761,Z2663,(R (R (R Z4418 u29 29) u63 63) u127 127)⟩,⟨⟨Z864,(R Z7078 u46 46),Z864,Z864⟩,Z1961,(R Z2884 u64 64),(R (R (R Z5072 u23 23) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,Z7438,Z1124,Z1124⟩,Z2186,Z3386⟩,⟨⟨(R u68 Z367 68),Z6654,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u31 (R u27 Z1358 27) 31),Z7800,(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,(R u128 (R u112 Z2490 112) 128),Z3738⟩,⟨⟨(R u68 Z589 68),Z6896,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1808,(R Z2715 u120 120),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨Z914,Z7126,Z914,Z914⟩,Z1995,(R u121 Z2941 121),(R (R (R Z5276 u23 23) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z7198 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2030,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z225,Z6294,Z225,Z225⟩,⟨(R Z1205 u23 23),(R Z7502 u30 30),(R Z1205 u23 23),(R Z1205 u23 23)⟩,Z2239,Z3495⟩,⟨⟨(R u65 Z431 65),Z6734,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 (R u31 Z1611 31) 32),Z2575,Z3854⟩,⟨⟨Z735,(R Z6972 u30 30),Z735,Z735⟩,(R u68 Z1857 68),(R u117 Z2750 117),(R (R (R Z4798 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5701 u63 63) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z7297 u30 30),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2112 121),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z280 u78 78),Z6406,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1288,(R Z7639 u46 46),Z1288,Z1288⟩,(R u124 Z2276 124),Z3633⟩,⟨⟨Z493,Z6787,Z493,Z493⟩,Z1724,Z2635,(R (R (R Z4118 u15 15) u63 63) u127 127)⟩,⟨⟨(R u32 Z772 32),Z7038,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u117 Z1907 117),Z2806,(R (R (R Z5001 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5788 u63 63) u126 126) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),(R Z7393 u46 46),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2171,Z3352⟩,⟨⟨(R u4 Z339 4),(R Z6546 u30 30),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1334,(R Z7719 u46 46),Z1334,Z1334⟩,(R u112 Z2432 112),Z3692⟩,⟨⟨(R u4 Z560 4),(R Z6845 u30 30),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1782,Z2669,(R Z4497 u120 120)⟩,⟨⟨Z887,Z7087,Z887,Z887⟩,Z1968,(R u57 Z2929 57),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5990 u30 30),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z7447 u30 30),Z1128,Z1128⟩,Z2194,Z3417⟩,⟨⟨(R u68 Z377 68),(R Z6673 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z7809,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,(R u128 (R u112 Z2494 112) 128),Z3754⟩,⟨⟨Z599,(R Z6913 u46 46),Z599,Z599⟩,Z1817,(R u53 Z2729 53),(R Z4677 u120 120)⟩,⟨⟨(R Z940 u23 23),(R Z7134 u30 30),(R Z940 u23 23),(R Z940 u23 23)⟩,Z2007,(R u121 Z2945 121),(R (R (R Z5306 u23 23) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5564 u29 29) u109 109) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z7228 u30 30),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2052 u48 48),(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z249,(R Z6312 u30 30),Z249,Z249⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z7527 u30 30) u46 46),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R (R Z2263 u48 48) u60 60),Z3534⟩,⟨⟨Z453,Z6743,Z453,Z453⟩,(R (R u32 (R Z1632 u30 30) 32) u64 64),Z2585,Z3873⟩,⟨⟨Z742,Z6986,Z742,Z742⟩,(R u68 Z1863 68),(R u53 Z2755 53),(R (R (R Z4867 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5724 u63 63) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z7328 u46 46),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u121 Z2125 121),(R u124 Z3102 124)⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z6442,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1311 u30 30),(R Z7645 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u124 (R u112 Z2285 112) 124),Z3642⟩,⟨⟨Z526,(R Z6814 u46 46),Z526,Z526⟩,Z1736,Z2645,(R (R (R Z4249 u23 23) u63 63) u127 127)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7057,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z1937,(R u117 Z2844 117),(R Z5015 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z7419 u46 46),Z1110,Z1110⟩,Z2177,Z3359⟩,⟨⟨(R u4 Z346 4),(R (R Z6554 u30 30) u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,(R Z7743 u30 30),Z1338,Z1338⟩,(R (R Z2453 u109 109) u127 127),Z3725⟩,⟨⟨(R u4 Z566 4),(R Z6865 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1790,Z2678,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z897,Z7096,Z897,Z897⟩,Z1973,(R u121 Z2933 121),(R (R Z5186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6064 u30 30),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R Z7464 u46 46),Z1165,Z1165⟩,Z2207,Z3425⟩,⟨⟨Z387,(R Z6694 u46 46),Z387,Z387⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7823 u46 46),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u112 Z2498 112),Z3780⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6939,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u4 Z1827 4),(R u117 Z2737 117),(R (R Z4705 u63 63) u127 127)⟩,⟨⟨Z956,Z7155,Z956,Z956⟩,Z2012,(R u57 Z2954 57),(R (R Z5362 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5583 u29 29) u63 63) u120 120) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z7253 u30 30) u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u112 Z2065 112),(R u124 Z3087 124)⟩,⟨⟨Z257,Z6342,Z257,Z257⟩,⟨Z1235,Z7567,Z1235,Z1235⟩,(R (R Z2267 u48 48) u60 60),Z3566⟩,⟨⟨Z464,(R Z6760 u46 46),Z464,Z464⟩,(R u65 Z1692 65),Z2602,Z3877⟩,⟨⟨(R Z752 u95 95),(R (R Z6997 u30 30) u46 46),(R Z752 u95 95),(R Z752 u95 95)⟩,(R u53 Z1874 53),(R u53 Z2759 53),(R (R (R Z4897 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5746 u63 63) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z7349 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2152,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z321,(R Z6456 u30 30),Z321,Z321⟩,⟨Z1319,(R Z7649 u30 30),Z1319,Z1319⟩,(R Z2319 u46 46),Z3651⟩,⟨⟨(R Z544 u91 91),(R Z6829 u30 30),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1749,Z2658,Z4273⟩,⟨⟨(R u65 Z845 65),Z7071,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1954,Z2878,(R (R (R Z5046 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z5834 u63 63) u109 109) u120 120) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1119,Z7429,Z1119,Z1119⟩,Z2182,Z3380⟩,⟨⟨(R u4 Z353 4),Z6622,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u31 (R u27 Z1346 27) 31),(R (R Z7759 u30 30) u46 46),(R u31 (R u27 Z1346 27) 31),(R u31 (R u27 Z1346 27) 31)⟩,(R u112 Z2485 112),Z3730⟩,⟨⟨(R u68 Z581 68),(R Z6878 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1799,(R u124 Z2700 124),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z905,(R Z7114 u46 46),Z905,Z905⟩,Z1977,(R u121 Z2937 121),(R (R (R Z5207 u23 23) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6150,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,Z7474,Z1178,Z1178⟩,Z2226,Z3456⟩,⟨⟨(R u65 Z415 65),Z6717,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u95 95),Z7834,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2507,Z3806⟩,⟨⟨Z653,Z6944,Z653,Z653⟩,(R u4 Z1834 4),(R u117 Z2741 117),(R (R (R Z4720 u63 63) u120 120) u127 127)⟩,⟨⟨(R Z968 u91 91),(R Z7163 u46 46),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2021,(R u124 (R u121 Z2975 121) 124),Z5384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5414 u63 63) u120 120) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z7189,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2027,Z2999⟩,⟨⟨(R u65 Z214 65),Z6226,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1197 32),(R Z7483 u46 46),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2236,Z3489⟩,⟨⟨(R u65 Z427 65),Z6725,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u121 (R u117 Z2550 117) 121),Z3833⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6960,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u68 Z1851 68),(R u117 Z2747 117),(R (R (R Z4767 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5683 u109 109) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z7287 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u57 Z2089 57),(R u124 Z3092 124)⟩,⟨⟨(R Z276 u78 78),Z6374,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R Z7633 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2273 112),Z3620⟩,⟨⟨(R Z488 u78 78),Z6781,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1712,Z2613,(R (R (R Z4046 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z757 u95 95),(R Z7023 u46 46),(R Z757 u95 95),(R Z757 u95 95)⟩,(R u53 Z1891 53),(R u117 Z2785 117),(R (R (R Z4951 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5778 u63 63) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z7384 u46 46),Z1095,Z1095⟩,Z2166,Z3337⟩,⟨⟨Z330,(R Z6520 u46 46),Z330,Z330⟩,⟨Z1329,(R Z7682 u46 46),Z1329,Z1329⟩,Z2401,Z3689⟩,⟨⟨(R u4 Z554 4),(R Z6842 u30 30),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1762,Z2665,(R (R (R Z4419 u29 29) u63 63) u127 127)⟩,⟨⟨Z879,Z7080,Z879,Z879⟩,Z1963,(R Z2885 u64 64),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z7439,Z1125,Z1125⟩,Z2187,Z3412⟩,⟨⟨(R u68 Z371 68),(R Z6657 u46 46),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u31 (R u27 Z1360 27) 31),(R Z7804 u46 46),(R u31 (R u27 Z1360 27) 31),(R u31 (R u27 Z1360 27) 31)⟩,(R u112 Z2491 112),Z3739⟩,⟨⟨(R u68 Z590 68),(R Z6897 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1813,(R u53 Z2721 53),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z915,(R Z7131 u30 30),Z915,Z915⟩,Z2000,(R u121 Z2942 121),(R (R (R Z5284 u23 23) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5545 u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z7211 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2033,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z228,Z6298,Z228,Z228⟩,⟨Z1209,(R Z7508 u46 46),Z1209,Z1209⟩,Z2240,Z3498⟩,⟨⟨Z436,Z6737,Z436,Z436⟩,(R u32 (R u31 Z1612 31) 32),Z2576,Z3861⟩,⟨⟨Z736,Z6975,Z736,Z736⟩,(R u68 Z1859 68),(R u117 Z2751 117),(R (R (R (R Z4825 u29 29) u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z7302,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2117 121),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z281,(R Z6410 u30 30),Z281,Z281⟩,⟨Z1296,Z7640,Z1296,Z1296⟩,(R u124 Z2278 124),Z3635⟩,⟨⟨(R Z515 u15 15),Z6788,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1729,Z2636,(R (R (R Z4119 u15 15) u63 63) u127 127)⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z7042,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,(R u117 Z1909 117),(R u53 Z2807 53),(R (R Z5004 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1102 u30 30),Z7399,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2173,Z3353⟩,⟨⟨(R u4 Z340 4),(R Z6548 u30 30),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,(R Z7723 u46 46),Z1335,Z1335⟩,(R u112 Z2434 112),Z3696⟩,⟨⟨(R u4 Z561 4),(R Z6859 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1787,Z2670,(R (R Z4509 u63 63) u127 127)⟩,⟨⟨Z888,(R Z7091 u46 46),Z888,Z888⟩,Z1970,(R u121 Z2930 121),(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5992 u30 30),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R Z7448 u30 30),Z1158,Z1158⟩,Z2195,Z3420⟩,⟨⟨(R u68 Z378 68),Z6682,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z7810,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,(R u112 Z2495 112),Z3756⟩,⟨⟨Z606,(R Z6928 u46 46),Z606,Z606⟩,Z1818,(R u53 Z2731 53),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨Z944,Z7147,Z944,Z944⟩,Z2008,(R u57 Z2951 57),(R (R (R (R Z5309 u23 23) u63 63) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5565 u29 29) u63 63) u109 109) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z7234 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2056 u48 48),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z250,Z6318,Z250,Z250⟩,⟨(R (R Z1232 u96 96) u120 120),Z7549,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R Z2264 u48 48),Z3545⟩,⟨⟨Z459,(R Z6744 u46 46),Z459,Z459⟩,(R u1 Z1663 1),Z2599,Z3874⟩,⟨⟨Z744,(R Z6988 u46 46),Z744,Z744⟩,(R u68 Z1864 68),(R u53 Z2756 53),(R (R (R Z4875 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z7333 u30 30),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2136,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z6453 u30 30),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1315,(R Z7646 u30 30),Z1315,Z1315⟩,(R u124 (R u112 Z2287 112) 124),Z3644⟩,⟨⟨Z532,(R Z6819 u30 30),Z532,Z532⟩,Z1738,Z2647,(R (R (R Z4250 u23 23) u63 63) u127 127)⟩,⟨⟨Z811,(R Z7058 u30 30),Z811,Z811⟩,(R Z1945 u46 46),(R u117 Z2845 117),(R (R (R Z5020 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,Z7423,Z1113,Z1113⟩,Z2178,Z3373⟩,⟨⟨(R u4 Z347 4),(R (R Z6556 u30 30) u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,(R (R Z7744 u30 30) u46 46),Z1339,Z1339⟩,(R u112 Z2481 112),Z3726⟩,⟨⟨(R u68 Z574 68),Z6869,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1793,(R Z2690 u60 60),Z4565⟩,⟨⟨Z899,(R Z7103 u46 46),Z899,Z899⟩,Z1974,(R u121 Z2934 121),(R (R (R Z5189 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z6088 u46 46),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1174,Z7468,Z1174,Z1174⟩,Z2223,Z3427⟩,⟨⟨(R u1 Z389 1),Z6702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,Z7824,Z1479,Z1479⟩,(R u128 (R u112 Z2499 112) 128),Z3784⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z6940,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R u4 Z1828 4),(R u117 Z2738 117),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R Z964 u91 91),Z7158,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2013,(R u57 Z2955 57),(R (R Z5372 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5586 u29 29) u63 63) u126 126) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z7268 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u112 Z2067 112),(R u124 Z3088 124)⟩,⟨⟨Z258,Z6350,Z258,Z258⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7568 u30 30),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2268 u48 48) u60 60),Z3569⟩,⟨⟨Z466,Z6768,Z466,Z466⟩,(R u65 Z1694 65),Z2607,Z3878⟩,⟨⟨Z753,Z7009,Z753,Z753⟩,(R u53 Z1877 53),(R u53 Z2760 53),(R (R (R (R Z4900 u63 63) u78 78) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z7356 u30 30),Z1076,Z1076⟩,(R Z2157 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z322,(R Z6480 u46 46),Z322,Z322⟩,⟨Z1320,(R Z7650 u30 30),Z1320,Z1320⟩,(R Z2320 u46 46),Z3671⟩,⟨⟨(R Z545 u91 91),Z6833,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1750,Z2659,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7072 u30 30),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1955,(R Z2880 u64 64),(R (R (R Z5050 u15 15) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R (R Z5837 u63 63) u109 109) u126 126) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R Z7430 u46 46),Z1121,Z1121⟩,Z2183,Z3382⟩,⟨⟨(R u68 Z361 68),Z6630,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u31 (R u27 Z1347 27) 31),(R Z7760 u30 30),(R u31 (R u27 Z1347 27) 31),(R u31 (R u27 Z1347 27) 31)⟩,(R u128 (R u112 Z2486 112) 128),Z3732⟩,⟨⟨(R u68 Z583 68),(R Z6879 u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1802,(R u124 Z2701 124),(R (R Z4617 u63 63) u127 127)⟩,⟨⟨Z908,(R Z7118 u30 30),Z908,Z908⟩,Z1982,(R u121 Z2938 121),(R (R (R (R Z5234 u23 23) u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6156 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),(R Z7475 u46 46),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2230,Z3470⟩,⟨⟨(R u65 Z418 65),Z6718,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u95 95),(R Z7838 u46 46),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u57 (R u53 Z2512 53) 57),Z3823⟩,⟨⟨Z654,Z6948,Z654,Z654⟩,(R u4 Z1836 4),(R u117 Z2742 117),(R (R (R Z4729 u63 63) u126 126) u127 127)⟩,⟨⟨(R Z969 u91 91),(R Z7167 u46 46),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2022,(R u124 (R u121 Z2976 121) 124),(R (R Z5389 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21559 ok21559)
