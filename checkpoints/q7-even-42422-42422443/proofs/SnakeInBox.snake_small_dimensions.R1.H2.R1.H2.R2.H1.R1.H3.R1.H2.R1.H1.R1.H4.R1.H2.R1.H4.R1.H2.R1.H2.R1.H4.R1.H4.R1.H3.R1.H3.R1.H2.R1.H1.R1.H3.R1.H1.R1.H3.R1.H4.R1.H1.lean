import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 999903581887250468) (lf 90117)) (node (lf 1319065) (lf 15436128358) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 981886979791339578) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 855787289937690684) (lf 15906676933) (lf 15906676933))) (node (node (lf 1384601) (lf 3227975) (lf 999906882167013438) (lf 1384601)) (node (lf 3959808043) (lf 1117012563415990362) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 1117004865827668044) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 7674521151578461880332) (lf 2072813) (lf 2072813))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 1035923578652377134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1022431474018287628) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1153003977911222292) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 927840488345157684) (lf 1269907) (lf 1269907)) (node (lf 34638307581975) (lf 1035930175722176566) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1022418281220735008) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 1153011674895384602) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204359) (lf 3506467) (lf 1153025969352065062) (lf 1204359)) (node (lf 55528894341157) (lf 981896878013235276) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 13825114190) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 140754334220348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 140752388128836) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1135033558861054054) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 9298194954321929224270) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 7674593209172499939340) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 136351119769646) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1022405086275698708) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1153012774004375572) (lf 16980549861) (lf 16980549861))) (node (node (lf 1319067) (lf 113258757996598) (lf 1319067) (lf 1319067)) (node (lf 136901614280857) (lf 1144026463994478646) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117012018962432152) (lf 1130507971080994852) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832141374) (lf 1153040262198132762) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1351813) (lf 3522863) (lf 999906881227489328) (lf 1351813)) (node (lf 30239724199971) (lf 113258758144078) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687948871) (lf 17046683732) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971))) (node (node (lf 9961593089371192508422) (lf 3490139) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304812884133) (lf 113261241024556) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480325) (lf 9298194958719975735382) (lf 15906480325) (lf 15906480325)) (node (lf 1941681) (lf 1153040261258608652) (lf 1941681) (lf 1941681))) (node (node (lf 118207768879251) (lf 94566926155820) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 9150620984139798331438) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 140752723279892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130791) (lf 1153006177068728342) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805797015) (lf 918836587625283642) (lf 10805797015) (lf 10805797015)) (node (lf 103916399648939) (lf 1135026961187029046) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072781) (lf 1022424878693253158) (lf 2072781) (lf 2072781)) (node (lf 17249050873) (lf 7674674284960909033504) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 335889) (lf 3391803) (lf 999907981276004408) (lf 335889)) (node (lf 3288670245) (lf 136348502523988) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 16643981408) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 140752723837016) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 61026049777679) (lf 1116987273641623596) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 9372081032898448162936) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 1153012773601722382) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 927837189810274350) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 139650057355316) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 140754333909014) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956283577) (lf 1153025968278323222) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12819030159) (lf 1089620) (lf 12819030159) (lf 12819030159)) (node (lf 139100906021045) (lf 12483035194) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 140749300523056) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326217) (lf 1153035864554209312) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 1153035864822644772) (lf 548871)) (node (lf 87650737709102135901454371) (lf 16643981319) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 3457357) (lf 999913479236878398) (lf 1138699)) (node (lf 11611234443) (lf 125351037239303) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 113256140800078) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 7674539165976971395084) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 8043618181331607306286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 140752723214348) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131109) (lf 6789122476433113088020) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 98965106982964) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 13825065014) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1022431475360464928) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 1153018271965249562) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3260709) (lf 7969930279830390702118) (lf 1335435)) (node (lf 99517413499043) (lf 1026932874287022156) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342723) (lf 125358150811726) (lf 112713432342723) (lf 112713432342723)) (node (lf 16711999689) (lf 124809469476926) (lf 16711999689) (lf 16711999689))) (node (node (lf 9887797105876965343236) (lf 3408215) (lf 1153040265150922822) (lf 9887797105876965343236)) (node (lf 103915728511147) (lf 1144050653854679160) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 1144031961552699476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911055) (lf 7969786150348663422988) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 8486430111093989425198) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1022418280415428628) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 1153022669609173012) (lf 2023543) (lf 2023543))) (node (node (lf 1269901) (lf 9060483126) (lf 1269901) (lf 1269901)) (node (lf 1116994424494424216) (lf 1135020364117164086) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547387064394) (lf 1130517866685792292) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141304358953151) (lf 6789140497428692369440) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 188423) (lf 3260721) (lf 7969930285327948841008) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1135020364721520718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 126458199326806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 140754334302278) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 3408225) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 11543511084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1144034160576036954) (lf 1695823) (lf 1695823)) (node (lf 2105521) (lf 6124994650483552600078) (lf 2105521) (lf 2105521))) (node (node (lf 1253401) (lf 94564442800135) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1022413882503069718) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 999889287296352278) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805764239) (lf 963872583899070522) (lf 10805764239) (lf 10805764239)) (node (lf 9224227824150620029082) (lf 1117018059967332406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070935) (lf 122056931565606) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 1153024869437767712) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1106053) (lf 3522875) (lf 999917876880801848) (lf 1106053)) (node (lf 11879653543) (lf 139647037456468) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 136354743648356) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 17181925598) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3441003) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 9298122878036193493036) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813078204559) (lf 1022398488668962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 1153024868229808142) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 95666572099630) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 981883680853753908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1130507970409906202) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018073) (lf 1153030366324899862) (lf 17249018073) (lf 17249018073))) (node (node (lf 855771900466610318) (lf 14362001415) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12685058221) (lf 138550948364346) (lf 12685058221) (lf 12685058221)) (node (lf 827491) (lf 1130506872911527992) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 6936804525309719674918) (lf 286739)) (node (lf 11476983971) (lf 16912449543) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 117661435084876) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1130517868296405052) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2885804043) (lf 3440975) (lf 140752388079678) (lf 2885804043)) (node (lf 12550758563) (lf 138547525812320) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 9150548944137946316878) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 112161863598126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 1022413881966198798) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566549) (lf 1153009475469443092) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698373275) (lf 1144013270459334708) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136297) (lf 786486) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048106303450790821912) (lf 140752723378208) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436585663037500) (lf 7674701303260138422298) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597603) (lf 3227943) (lf 1153040263003439142) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1117004866834595916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 139651802185806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 140754334236734) (lf 16711983305) (lf 16711983305))) (node (node (lf 112711552835723) (lf 3211609) (lf 140752388227152) (lf 112711552835723)) (node (lf 103915460059277) (lf 783720898799976492) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 1117018059967332436) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 7969840193544191967244) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 810742494416699399) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 1035923578652622894) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 1153029266679037972) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319061) (lf 136348502523958) (lf 1319061) (lf 1319061)) (node (lf 34638710399003) (lf 136347495596086) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967070931) (lf 140754334023716) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099734106334) (lf 999890387479085088) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1237127) (lf 3359031) (lf 1153040263674527792) (lf 1237127)) (node (lf 8486285992611741450374) (lf 119855693643860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 14630518874) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 138003609157712) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13892968591) (lf 3375461) (lf 13892968591) (lf 13892968591)) (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 1035953265466703968) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974965) (lf 1153006176531857422) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 1144008872278605868) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 12080283700) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 1130506870629826582) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988264583224) (lf 1153012774138593302) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14966595727) (lf 1135009369739460666) (lf 14966595727) (lf 14966595727)) (node (lf 1548349) (lf 1135043453861691446) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 846773493613166640) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 7674728328156437577760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3547567) (lf 1153025970828460092) (lf 1646727)) (node (lf 12416524453) (lf 1035945571099918422) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 138553901154406) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 7674485122781442850828) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3285391) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221927) (lf 9371981911925203976236) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 1022408384273760268) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023651) (lf 1153030365788028942) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 1135002772669693998) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930803) (lf 9371927873127721943092) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191327264458147414166) (lf 124809469181978) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 999917874599100438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581619536014) (lf 786437) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1135011022429913260) (lf 927843784262795322) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 6936768495413189017636) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 7010609516003201613862) (lf 1204357)) (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 124809469460540) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3244369) (lf 999913479639531588) (lf 13624254603)) (node (lf 33538393350181) (lf 1135032459483644004) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1144027563506270286) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 6493992581253686394892) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 119858445107246) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448465) (lf 1022425976594284558) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 1153011674492731412) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698111115) (lf 1105974) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 16912449590) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043033) (lf 1022418281489170468) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445872513900345131196) (lf 999907979262738458) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 303109) (lf 3457325) (lf 1153024870511509552) (lf 303109)) (node (lf 8412526040113757855876) (lf 1144026464598868044) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 15301640276) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 124809469526084) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 918828887084285996) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 9371927891819419615318) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936145) (lf 1153029266142167052) (lf 17248936145) (lf 17248936145))) (node (node (lf 10256777027746147745798) (lf 918828890909671468) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 837768498751226002) (lf 981880382721572910) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 46734814781461) (lf 1130517865612050452) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 1153035863748902932) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220749) (lf 12483338298) (lf 1220749) (lf 1220749)) (node (lf 94905178115550791936065562) (lf 1117010363385823286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698569883) (lf 1022420480646676518) (lf 14698569883) (lf 14698569883)) (node (lf 9408965512754617893054) (lf 999895885037305888) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204807) (lf 3227961) (lf 999902483717783608) (lf 204807)) (node (lf 1384489) (lf 125353251864660) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 138553095848026) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 122060287008856) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3506533) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 7896134299634698403884) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945547) (lf 9298194966416557129828) (lf 122609573945547) (lf 122609573945547)) (node (lf 974947) (lf 7969714093854136991758) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 837765197262700590) (lf 3825475609) (lf 3825475609)) (node (lf 99517816152213) (lf 125356405981236) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1022435872735952918) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130777) (lf 1153022669743390742) (lf 16712130777) (lf 16712130777))) (node (node (lf 14966546583) (lf 13825515598) (lf 14966546583) (lf 14966546583)) (node (lf 68723570810925) (lf 113262180548666) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530088654) (lf 1022431476434206768) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211529) (lf 7969885240535582031904) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3260741) (lf 1153035866433257532) (lf 1646725)) (node (lf 1515689) (lf 119855827910746) (lf 1515689) (lf 1515689)) (node (lf 14564335817) (lf 139654889193596) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (node (lf 96218744414351) (lf 927837185984872494) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 1022420478901846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 140752387686414) (lf 2056403) (lf 2056403))) (node (node (lf 1270064574753816586) (lf 12080685108) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772698647) (lf 9150620987438333214772) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 140747824128026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 6789122479731647971354) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 15301640197) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 1135009369000935482) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 124809469427768) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 7969822192339821985828) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 1153025969217847332) (lf 90119)) (node (lf 1319057) (lf 15436144742) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1022421581634715708) (lf 15906676901) (lf 15906676901))) (node (node (lf 1646745) (lf 3260743) (lf 1153029269497610302) (lf 1646745)) (node (lf 11745468587) (lf 1135026961791287386) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 1026932871938179148) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 999881590043754508) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1116988373153005614) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 1022435872064864268) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056518695862450) (lf 1153006176934510612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 98961684070407) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855654) (lf 1116994970222805046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 846764697520144416) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 999890387076431898) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335431) (lf 3178789) (lf 999906880556400678) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 112156629106695) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 117661569302606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 1022424880303865918) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3424597) (lf 999913479773749318) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 9372081009808703979598) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958095) (lf 999890386136907788) (lf 1958095) (lf 1958095))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 138550143057966) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 1022407285298987028) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 999895884231999508) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094669) (lf 9060384822) (lf 10403094669) (lf 10403094669)) (node (lf 101716906541208) (lf 113256140750902) (lf 101716906541208) (lf 101716906541208)) (node (lf 1117012018962432152) (lf 1022424878559035428) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832075838) (lf 140752387784730) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1613957) (lf 3178801) (lf 1153029268558086192) (lf 1613957)) (node (lf 56628540203047) (lf 1026933973798649934) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 119861129461846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 124809469542470) (lf 909411) (lf 909411))) (node (node (lf 9961593105863866925062) (lf 3539291) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 11543412780) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 9298276023513268551766) (lf 13758931085) (lf 13758931085)) (node (lf 17248919761) (lf 140752387670028) (lf 17248919761) (lf 17248919761))) (node (node (lf 14429659287) (lf 94567060373548) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286629) (lf 9298194936729743179822) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486509076) (lf 140754333892628) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130775) (lf 6789122477532624715798) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805797007) (lf 927843786880041018) (lf 10805797007) (lf 10805797007)) (node (lf 105015911276715) (lf 125351037239350) (lf 105015911276715) (lf 105015911276715)) (node (lf 16913219788) (lf 1022425978204897318) (lf 16913219788) (lf 16913219788)) (node (lf 141304291885304) (lf 999900283083882528) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 598033) (lf 3440955) (lf 1153030368606601272) (lf 598033)) (node (lf 3825541157) (lf 138547391594580) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 16912449632) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 140751984877656) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3539303) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 1144008871808499756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945487) (lf 138001326563388) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 1153018271159943182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 95666572001326) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 918833285667848244) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 1022405086678351898) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114393) (lf 999906879482658838) (lf 16712114393) (lf 16712114393))) (node (node (lf 14966513807) (lf 688135) (lf 14966513807) (lf 14966513807)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (node (lf 193520556703776) (lf 140754334122032) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178765) (lf 999917875270189088) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 1153040262869221412) (lf 155659)) (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 891816086956720188) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3490125) (lf 1153035866567475262) (lf 1006739467)) (node (lf 11745452195) (lf 125353386082400) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 1117005965339295822) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 1153006176397639692) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 837765194645454894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 140754333827084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131093) (lf 6936696429023057936404) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111123) (lf 1026919680147488820) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813353) (lf 688182) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 1022435873407041568) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065756220) (lf 999900282681229338) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597579) (lf 3309861) (lf 999913477626265638) (lf 1597579)) (node (lf 125906229436579) (lf 1035940073407561804) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 126457662455886) (lf 125907571876035) (lf 125907571876035)) (node (lf 2040037) (lf 138003609010238) (lf 2040037) (lf 2040037))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 140752388145222) (lf 9887797121270329483268)) (node (lf 97318390292621) (lf 1144052852743716988) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 126450683084884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 1153018271025725452) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 9150512897748741242926) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 846758100450377748) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 1153024868632461332) (lf 8523817079) (lf 8523817079))) (node (node (lf 1548443) (lf 125353251864630) (lf 1548443) (lf 1548443)) (node (lf 136351858360472) (lf 1144027563506122806) (lf 136351858360472) (lf 136351858360472)) (node (lf 1558312547387064346) (lf 1022435873675477028) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304358887615) (lf 6936714450018637217824) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 319495) (lf 3309873) (lf 999913478297354288) (lf 319495)) (node (lf 88859811120685952419553286) (lf 1135020364855738446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 136353804124246) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 972891875365814352) (lf 811083) (lf 811083))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 9371972930014716657754) (lf 44535523139599) (lf 44535523139599)) (node (lf 1712305) (lf 999881590177972238) (lf 1712305) (lf 1712305))) (node (node (lf 1677910037) (lf 94567060471852) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 9371783757939645825076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 1022418280549646358) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1144050661371723990) (lf 1153011674626949142) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12819112087) (lf 981886982408585274) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150619963546) (lf 1144039658134208566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612367) (lf 140752723427366) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326211) (lf 999903581618815008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3195197) (lf 1153040264211398712) (lf 1187975)) (node (lf 12416524455) (lf 981902375571374166) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 138553766936676) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 5903597691702104670220) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3457387) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 9371909854331165917228) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 1022399588180606988) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 1153025967741452302) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1035923580867362862) (lf 12416458905) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 98962489638964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1022424877887946778) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018041) (lf 7969930271034297679894) (lf 17249018041) (lf 17249018041))) (node (node (lf 999887088542466190) (lf 14362402902) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 139100905971885) (lf 139650460008506) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 855785090914435128) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 7010510435711887654948) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 7010591501604692099110) (lf 548883)) (node (lf 12013854883) (lf 16912539772) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 119860458373196) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 972880880249536572) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3457359) (lf 999907982081310788) (lf 9597722763)) (node (lf 12550758539) (lf 139647037456480) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 1026933971449806926) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 6789122472035066576908) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 113261375242286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 846754801915494414) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 102263507337270) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 15301640246) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297584074776) (lf 140754333990944) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17249050869) (lf 999903581216161818) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 140752387883046) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1135019265209892940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 14362001492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040009) (lf 1022425980218163268) (lf 2040009) (lf 2040009))) (node (node (lf 11611021453) (lf 3227993) (lf 140752388292696) (lf 11611021453)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980293) (lf 1135043453861691476) (lf 13758980293) (lf 13758980293)) (node (lf 2105583) (lf 1153024868095590412) (lf 2105583) (lf 2105583))) (node (node (lf 810731505810817156) (lf 810742499986800684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 1144009971320127534) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1022424877485293588) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 999907978860085268) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894349) (lf 138547525812278) (lf 12684894349) (lf 12684894349)) (node (lf 33539064422427) (lf 138546787287094) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967070923) (lf 1022413883576811558) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099734106302) (lf 1153012774809681952) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1368199) (lf 3424567) (lf 140752387964976) (lf 1368199)) (node (lf 1035920284480454790) (lf 119855827861588) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 125358956118106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 140751447810128) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3391845) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 1144039658134208608) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 1144008872412823596) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 117659824472116) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1130507970141470742) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 999895884366217238) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966841505) (lf 1144016568994218042) (lf 14966841505) (lf 14966841505)) (node (lf 33539064504365) (lf 1144050653250650166) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967038159) (lf 1022420481317765168) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 7969876233336327274528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3178821) (lf 1153029269363392572) (lf 1187973)) (node (lf 1384613) (lf 1117010364392734806) (lf 1384613) (lf 1384613)) (node (lf 14027399365) (lf 139653412798566) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 7969633027961332547596) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 9298276000423524368428) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491791) (lf 1022413881831981068) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023635) (lf 1153035863346249742) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1269787) (lf 1269787)) (node (lf 31339772796951) (lf 1144013269855109172) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 138003608715290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 1153040261929697302) (lf 2056315) (lf 2056315))) (node (node (lf 999903581216882830) (lf 1089632) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564735) (lf 9150512904345811009594) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1130517868027969592) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 7969786163542802956324) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 7969840207837843128358) (lf 1335429)) (node (lf 24741763391523) (lf 927853682484691020) (lf 24741763391523) (lf 24741763391523)) (node (lf 46734412128323) (lf 136353133035596) (lf 46734412128323) (lf 46734412128323)) (node (lf 16577781927) (lf 138003608993852) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3260753) (lf 1153035866970128452) (lf 10403045515)) (node (lf 26941055082509) (lf 1144039658604183652) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 8486529207877977800782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 6789140486433576091660) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 11677728814) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1022431474152505358) (lf 14027432137) (lf 14027432137)) (node (lf 16980582645) (lf 6789149498030877360148) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 112159112134710) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289750265880) (lf 17046683702) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136354006221000) (lf 846766896543399972) (lf 136354006221000) (lf 136354006221000)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087)))) (node (node (node (lf 565253) (lf 3408175) (lf 999903582692556848) (lf 565253)) (node (lf 1368103) (lf 113258758045774) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 15435874388) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 140752723673156) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 102266124582956) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 1026938369496318038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 1153030365653811212) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546404981246148614) (lf 918828887084204039) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 9150566940944269787182) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1022435872601735188) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 999917874464882708) (lf 7986798647) (lf 7986798647))) (node (node (lf 1548437) (lf 12482723847) (lf 1548437) (lf 1548437)) (node (lf 94905178124557991190806554) (lf 1135024762163740726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 1130506871703568422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304359002361) (lf 1153018272367902752) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 335879) (lf 3277113) (lf 1153024871048380472) (lf 335879)) (node (lf 2751782949) (lf 125353386082388) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 139652607492186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 124809469689944) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3359079) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 9150512896649229615148) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 9371981942711529554020) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 999887087736193038) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 11678031918) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 126455917625396) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 124809469149206) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130745) (lf 7010609507207108591638) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819062927) (lf 13825064967) (lf 12819062927) (lf 12819062927)) (node (lf 1423171021246464044) (lf 12482936890) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 1022435874480783408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 999907979665391648) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3293509) (lf 999917877149237308) (lf 1253521)) (node (lf 1400875) (lf 1026940570734198874) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 9150512914241415659596) (lf 1712329) (lf 1712329)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 3473779) (lf 14027071633) (lf 14027071633)) (node (lf 105015105904783) (lf 95663149203502) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 1022424876948422668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 5903633724897170210836) (lf 2056371) (lf 2056371))) (node (node (lf 1270064576834265106) (lf 12080021511) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 65424767508503) (lf 12482723894) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 140754333941786) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7010483408616565243930) (lf 1007675) (lf 1007675))) (node (node (lf 158336117121048) (lf 15301910628) (lf 158336117121048) (lf 158336117121048)) (node (lf 69823216672815) (lf 1144016568389894202) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134604257418382426180) (lf 138003608961080) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227925) (lf 1153022670682914852) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 1153029267752779812) (lf 155655)) (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 9298140900131284402234) (lf 139650796044462) (lf 139650796044462)) (node (lf 16443547813) (lf 1130507972691607612) (lf 16443547813) (lf 16443547813))) (node (node (lf 1646761) (lf 3342663) (lf 999907981678657598) (lf 1646761)) (node (lf 11611234467) (lf 1135026961925505114) (lf 11611234467) (lf 11611234467)) (node (lf 5167996939) (lf 1144026463994642508) (lf 5167996939) (lf 5167996939)) (node (lf 1941677) (lf 1153003977374351372) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 1135002771930923054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 124809469067276) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 6051252713483388846100) (lf 2007157) (lf 2007157))) (node (node (lf 1532059) (lf 981883683873701940) (lf 1532059) (lf 1532059)) (node (lf 93696104730989123407855638) (lf 1135009369000722486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1022420480244023328) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 1153012774407028762) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3195173) (lf 999907980068044838) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 112159246516300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 119860592590926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999717) (lf 1022431477373730878) (lf 16711999717) (lf 16711999717))) (node (node (lf 42334217707533) (lf 3473749) (lf 1153035867104346182) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 1144040758250029158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 117654187327572) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 1153012773467504652) (lf 1958063) (lf 1958063))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 139649654702126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107603027) (lf 1022408384810631188) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 1153018271562596372) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269909) (lf 117656804573238) (lf 1269909) (lf 1269909)) (node (lf 136351858458792) (lf 1035941170838618166) (lf 136351858458792) (lf 136351858458792)) (node (lf 136354006106264) (lf 1130511269615927332) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544902529086) (lf 6125057710773940551712) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3211569) (lf 999907980739133488) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1035941173053407310) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 14362083414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007727) (lf 140750776721478) (lf 1007727) (lf 1007727))) (node (node (lf 11745239183) (lf 3318163) (lf 11745239183) (lf 11745239183)) (node (lf 130304812884109) (lf 117659287601196) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 9372062999808240975958) (lf 15906480269) (lf 15906480269)) (node (lf 15906513073) (lf 999880490666328078) (lf 15906513073) (lf 15906513073))) (node (node (lf 14429642899) (lf 981879285692973100) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286613) (lf 12080037940) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022405086409916438) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7969714098252183502870) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819112091) (lf 102263507550266) (lf 12819112091) (lf 12819112091)) (node (lf 105015911211163) (lf 138546787385398) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 1022431475763118118) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162371) (lf 1153022670414479392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598057) (lf 3473723) (lf 999913478834225208) (lf 598057)) (node (lf 3825606697) (lf 138547525812308) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 17046683744) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 140754334449752) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 8412679162496524402732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 124807724097604) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 999900281875922958) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 963865986829303854) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 9371873829932193398836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 846761398985261082) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 1153029266813255702) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966841495) (lf 1106004) (lf 14966841495) (lf 14966841495)) (node (lf 139100906021037) (lf 126456320278586) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401054597152) (lf 846777891659677752) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 1153040262600785952) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 140752387866660) (lf 286731)) (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 113263388508236) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 936852083230507068) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812045835) (lf 3359055) (lf 999917877283455038) (lf 1812045835)) (node (lf 12550791339) (lf 126452897726560) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1144027563506171982) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 6051252709085342334988) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9150422825756193669166) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1022405085873045518) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131061) (lf 7969714097152671875092) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627467) (lf 1135006071204577332) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813337) (lf 14362001462) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769417) (lf 124809469231136) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065690684) (lf 1153022670011826202) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1153035864956862502) (lf 1335443)) (node (lf 99517413531813) (lf 1035940073541779532) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 136353267253326) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876169) (lf 140750239850558) (lf 1876169) (lf 1876169))) (node (node (lf 11610988683) (lf 3490135) (lf 999917878491414608) (lf 11610988683)) (node (lf 103915460059301) (lf 1144052852877934716) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 138546787385428) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 999900281741705228) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981059645284720644) (lf 9060139013) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3959873587) (lf 9298086850338686091310) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1022420479438716948) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 999903580813508628) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 125353386082358) (lf 10805747853) (lf 10805747853)) (node (lf 1116994424494424216) (lf 117653516222518) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547386998810) (lf 124809469263908) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304358756543) (lf 6494001599448057430048) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 581639) (lf 3424565) (lf 1153035865627951152) (lf 581639)) (node (lf 127005338427555) (lf 1144027564110495822) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 138552827412566) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 1022435876628267088) (lf 811051) (lf 811051))) (node (node (lf 13892706443) (lf 3490145) (lf 13892706443) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 9298276025712291807322) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248690353) (lf 1153003977508569102) (lf 17248690353) (lf 17248690353))) (node (node (lf 2214797335) (lf 1026915281966759980) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 112162266251316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 846759199962005526) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 6936723451720333836310) (lf 2039929) (lf 2039929))) (node (node (lf 14966595735) (lf 1026922978548154426) (lf 14966595735) (lf 14966595735)) (node (lf 9224218816401005428890) (lf 1117019159478976566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070927) (lf 140754334040102) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 1153025968949411872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3309885) (lf 140752388030520) (lf 1253511)) (node (lf 1384615) (lf 117656804655190) (lf 1384615) (lf 1384615)) (node (lf 14027399367) (lf 139653278580836) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 6493893502061884063756) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3506539) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 9371927868729675431980) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491847) (lf 1022405085738827788) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007219) (lf 999906878945787918) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1116988374160179246) (lf 14563942553) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 1026919677798547508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1022431474957811738) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 999913476552523798) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 999903581619568790) (lf 14630821978) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 16980091061) (lf 9371864826031473524794) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 1130507972423172152) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 1153012775078117412) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 13690994764) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 1022435875286089788) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3178833) (lf 1153030369411907652) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 1035953267681312868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 1035941170838765646) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 7674566187574735667212) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842846736) (lf 11677630510) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912858316945) (lf 1022420479036063758) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564565) (lf 7231862348601457147924) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111123) (lf 1089590) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119913) (lf 15435874358) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 1022408385884373028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17249050813) (lf 1153025968546758682) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 106501) (lf 3309863) (lf 1153022671488221232) (lf 106501)) (node (lf 8412526037914533249156) (lf 1135019265344110668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 14630469716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2039977) (lf 1022431477776384068) (lf 2039977) (lf 2039977))) (node (node (lf 13758505101) (lf 3277145) (lf 13758505101) (lf 13758505101)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 1144050653250650196) (lf 13758980237) (lf 13758980237)) (node (lf 1958097) (lf 999903580276637708) (lf 1958097) (lf 1958097))) (node (node (lf 1237015) (lf 11543814188) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 963865984212058158) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 1130511268542185492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 1153030366190682132) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319053) (lf 139646903238710) (lf 1319053) (lf 1319053)) (node (lf 34638576115739) (lf 139646433132598) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070875) (lf 1022418281623388198) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099733975230) (lf 6789194540624220913696) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1630343) (lf 3473719) (lf 7010609525898806263864) (lf 1630343)) (node (lf 1035923583082487942) (lf 6443139079) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 126458467762266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 140752723771472) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 7896125292435443646508) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 1144040757645852768) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958547) (lf 6789122473134578204686) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 810743599498428462) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740181) (lf 119858847760436) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1022424877619511318) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 1153018271696814102) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403111055) (lf 13691297868) (lf 10403111055) (lf 10403111055)) (node (lf 68723570860085) (lf 1144052852273938486) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 1022424879364341808) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 1153029267484344352) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3195205) (lf 1153030368875036732) (lf 1253509)) (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 138555109113976) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1152999579327774732) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 98967723868206) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297862) (lf 1022418279878557708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 999917874062229518) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707979) (lf 98964972421172) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930791) (lf 9150611980239078457396) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 140747823931418) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 140752387751958) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 786439) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 963872580610719802) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 1022435875017654328) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 1153018272636338212) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1153024869840420902) (lf 1597573)) (node (lf 29140078338083) (lf 112159112200268) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412161093) (lf 138552156323916) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 140750105632828) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3342673) (lf 999917877686108228) (lf 11476787339)) (node (lf 33538393350157) (lf 1144039658738401380) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 9298185947122674466894) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 7969732107153134878732) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 125356003328046) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 140752723230734) (lf 14027432081) (lf 14027432081)) (node (lf 16712114405) (lf 7010510426915794632724) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797013) (lf 112159246352438) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 1035940071326974006) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311374549144) (lf 1022420480512458788) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141422) (lf 1153035864151556122) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1155205) (lf 3440943) (lf 1153025970023153712) (lf 1155205)) (node (lf 30239321546787) (lf 963883579015348302) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630151028807) (lf 16643981396) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007725) (lf 140754334285892) (lf 1007725) (lf 1007725))) (node (node (lf 43433863553039) (lf 3440987) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577741) (lf 9371783753541599313964) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432077) (lf 9298185951520720978006) (lf 14027432077) (lf 14027432077)) (node (lf 2105581) (lf 7969930265536739541004) (lf 2105581) (lf 2105581))) (node (node (lf 10256777044238889312262) (lf 918828891043889196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339638579221) (lf 1135002771931267118) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 124809469132820) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 1153040261795479572) (lf 7986667575) (lf 7986667575))) (node (node (lf 1548429) (lf 12483354682) (lf 1548429) (lf 1548429)) (node (lf 105016045559987) (lf 119853210615862) (lf 105016045559987) (lf 105016045559987)) (node (lf 1794253) (lf 1022421580158320678) (lf 1794253) (lf 1794253)) (node (lf 17249067261) (lf 6936804522011184791584) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598023) (lf 3309881) (lf 999903583229427768) (lf 598023)) (node (lf 3288670247) (lf 126452763508820) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 15301640288) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 138003609223256) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3408231) (lf 5435957263) (lf 5435957263)) (node (lf 34637770743823) (lf 9371873825534146887724) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945543) (lf 9372081021903331885156) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 1153009475066789902) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 11677319175) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 138003608682518) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 7969840199041750106134) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966546575) (lf 13825531982) (lf 14966546575) (lf 14966546575)) (node (lf 103916399665325) (lf 117660227125306) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556769360) (lf 140749300326448) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260681) (lf 1153030366995988512) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3342661) (lf 1153040264479834172) (lf 1384593)) (node (lf 3154485291) (lf 1026940570868416602) (lf 3154485291) (lf 3154485291)) (node (lf 1777865) (lf 9371873843126332932172) (lf 1777865) (lf 1777865)) (node (lf 7315497005) (lf 1153002877862707212) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 105015105872015) (lf 981880382318624814) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 1130511268005314572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 6789077440436839301140) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265098) (lf 12080701492) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638307680279) (lf 981886979388424246) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 1022407286104293408) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 7969714100451206758426) (lf 2072827) (lf 2072827))) (node (node (lf 1297089471455625232) (lf 15301927012) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 8412679170193105797178) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426148) (lf 140752723574840) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277077) (lf 7969840206738331500580) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286727) (lf 3227927) (lf 1153030367264423972) (lf 286727)) (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1144016568389992506) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 882808887701962812) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767374980) (lf 3375437) (lf 1153030369009254462) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 1144034161180262490) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 963883575726997582) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 6493947545257412608012) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 102266258800686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523155985) (lf 138003608600588) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389599349) (lf 6493974571253223391252) (lf 8389599349) (lf 8389599349))) (node (node (lf 1794203) (lf 98962489376775) (lf 1794203) (lf 1794203)) (node (lf 93696104730988573316399126) (lf 13690830902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 1022424878290599968) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065756268) (lf 999895884634652698) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3227941) (lf 1153030367398641702) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1026932874152804428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 13825212494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040039) (lf 972881979761164350) (lf 2040039) (lf 2040039))) (node (node (lf 9887652990688889487364) (lf 3490133) (lf 999917877820325958) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1135043454599921784) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 1135024762163740756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 6789194529629104635916) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 927837187193028654) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1022413882368851988) (lf 5704933395) (lf 5704933395)) (node (lf 1135043461982748852) (lf 999900282278576148) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12684845197) (lf 119855827861558) (lf 12684845197) (lf 12684845197)) (node (lf 136351858458776) (lf 1117005965339246646) (lf 136351858458776) (lf 136351858458776)) (node (lf 1794139) (lf 1022431475628900388) (lf 1794139) (lf 1794139)) (node (lf 141304358953183) (lf 6493992592248802672672) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 122887) (lf 3244337) (lf 1153030368069730352) (lf 122887)) (node (lf 88859811084653856798556166) (lf 1117005966346223694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 125358687682646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 140752723689542) (lf 909387) (lf 909387))) (node (node (lf 13892722831) (lf 3375457) (lf 13892722831) (lf 13892722831)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1035947767908532314) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105553) (lf 1153002877996924942) (lf 2105553) (lf 2105553))) (node (node (lf 963853893275631750) (lf 981879285827190828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638464533) (lf 1135006070465806388) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1022408384944848918) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783959) (lf 1153009475603660822) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966595739) (lf 102263641767994) (lf 14966595739) (lf 14966595739)) (node (lf 9224227824150620029098) (lf 139646433230902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 1130517866820010022) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195139) (lf 999902482107170848) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869320014184452) (lf 3506491) (lf 1153035866164822072) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 139646903238740) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 126459138850916) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 17181728990) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3391851) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510375) (lf 9150548925446248644652) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 1022395190134030348) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 1153022669206519822) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 981880385338818606) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 963869282075836468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1022420479841370138) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641107641) (lf 999907978994302998) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14966841487) (lf 14362386518) (lf 14966841487) (lf 14966841487)) (node (lf 16980091067) (lf 136351925076026) (lf 16980091067) (lf 16980091067)) (node (lf 1859683) (lf 1022420481854636088) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 140752387833888) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 1153018272770555942) (lf 548875)) (node (lf 12013838499) (lf 16912523388) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 13690896460) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1022431477239513148) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1812062219) (lf 3408207) (lf 1153040264614051902) (lf 1812062219)) (node (lf 11745452171) (lf 138546787385351) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 8412679181188222074958) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 6125039685380314759180) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 9371783754641110941742) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502259728) (lf 1022408384407977998) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566565) (lf 999887088138846228) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 1144013270325116980) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 14630469686) (lf 66524279136309) (lf 66524279136309)) (node (lf 103971162662587912732344344) (lf 138003608764448) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 1153024869035114522) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3211559) (lf 999917875672842278) (lf 1597587)) (node (lf 125906229502117) (lf 1117004866700378188) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 138552290541646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876137) (lf 140752723623998) (lf 1876137) (lf 1876137))) (node (node (lf 13758472331) (lf 3178841) (lf 1153040265822011472) (lf 13758472331)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432139) (lf 139646433230932) (lf 14027432139) (lf 14027432139)) (node (lf 17114718383) (lf 1153022669072302092) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 810742499852582956) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 963865983540953134) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1130506870495608852) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 1153025968144105492) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894357) (lf 126452897726518) (lf 12684894357) (lf 12684894357)) (node (lf 1531963) (lf 6443139126) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 140752723410980) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310257855) (lf 6789149504627947126816) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3473717) (lf 999917876343930928) (lf 1171591)) (node (lf 783718705347707014) (lf 117656804573268) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486173379) (lf 139652339056726) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 124809469624400) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 3514795) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 9372081016405773746266) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153052362329948336) (lf 5903651735997144842254) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 3825410071) (lf 1135001673023848492) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 113261777895476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1022420479572934678) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 999890386807996438) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819112079) (lf 1135009369605242938) (lf 12819112079) (lf 12819112079)) (node (lf 9224227823600260169882) (lf 1135033558256894006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 1022418282294476848) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 7305793446681575456800) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3350935) (lf 999903583497863228) (lf 1384583)) (node (lf 11879653541) (lf 1026938371845161046) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 136354877866086) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 6936615359831718608908) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3539307) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 1144008871808598060) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 1022407284762116108) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056439) (lf 1153029266276384782) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 1116991671688134708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1022435873004388378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16711884985) (lf 1153035863883120662) (lf 16711884985) (lf 16711884985))) (node (node (lf 999903581619568782) (lf 14630838362) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 16980091053) (lf 927843783457488954) (lf 16980091053) (lf 16980091053)) (node (lf 811043) (lf 1022424879901212728) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 6789194542823244169252) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 1153022670817132582) (lf 1138821)) (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 125358016593996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 122058407960636) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3211601) (lf 7969930296323065118788) (lf 11476770955)) (node (lf 1417261) (lf 1117018060974129252) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 1135020364117311566) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 1153009474932572172) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227708629008) (lf 117659421818926) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027448521) (lf 1022424877082640398) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 7969732111551181389844) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 442375) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 16643981366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043081) (lf 1022413883442593828) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549821) (lf 1153029267081691162) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 172037) (lf 3440941) (lf 7969840213335401267248) (lf 172037)) (node (lf 8412526040113556504708) (lf 1144026464464650316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 786516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1117019166727536808) (lf 1022435875822960708) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 13758734477) (lf 3342681) (lf 13758734477) (lf 13758734477)) (node (lf 130304007577765) (lf 11543167020) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 1144052852273938516) (lf 14027432133) (lf 14027432133)) (node (lf 1958065) (lf 1153025967607234572) (lf 1958065) (lf 1958065))) (node (node (lf 10256632912558071889926) (lf 11543830572) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550824083) (lf 9150548926545760272430) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1022431474555158548) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 999913476418306068) (lf 8523800631) (lf 8523800631))) (node (node (lf 1548449) (lf 139647037456438) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550665770) (lf 1035945568885194806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569931) (lf 846767996055027750) (lf 14698569931) (lf 14698569931)) (node (lf 9445881521099197104318) (lf 7969786161343779700768) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 139271) (lf 3522871) (lf 7969840217733447778360) (lf 139271)) (node (lf 1035923583015338118) (lf 9060483156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 136354072559706) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 140754334384208) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3457381) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 9150503889449974857772) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 1144050653250650208) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 7674566188674247294990) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 95666571755566) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995749) (lf 12080382004) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653084887) (lf 1130517865746268182) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018103) (lf 6936804516513626652694) (lf 17249018103) (lf 17249018103))) (node (node (lf 12819062935) (lf 13691314252) (lf 12819062935) (lf 12819062935)) (node (lf 68723570860077) (lf 112162668904506) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587343) (lf 1022425978875985968) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 7674737335355692335136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3227973) (lf 999913479102660668) (lf 1384581)) (node (lf 1450153) (lf 1144031962157006934) (lf 1450153) (lf 1450153)) (node (lf 1646789) (lf 139654620758136) (lf 1646789) (lf 1646789)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221903) (lf 11677384750) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 846753702403866636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056419) (lf 1153040261392826382) (lf 2056419) (lf 2056419))) (node (node (lf 1270046982567772170) (lf 98965106638900) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 34638441930775) (lf 9371972909123995729972) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 140752723329050) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 6493974574551758274586) (lf 1040507) (lf 1040507))) (node (node (lf 158331889188880) (lf 1106016) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705591) (lf 102261024522298) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 972878682836893752) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 7231952429390097743908) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 999903582021468198) (lf 1138823)) (node (lf 29140078370853) (lf 112159246417996) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 139651667968076) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 140752723607612) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3375445) (lf 1153040265016705092) (lf 13624270987)) (node (lf 33538124849165) (lf 1117019160485757030) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 9371972923417646891086) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 1153011673955860492) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 126455514972206) (lf 11879702673) (lf 11879702673)) (node (lf 941365585509941392) (lf 140754333843470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114357) (lf 999890386673778708) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805797005) (lf 113258623778870) (lf 10805797005) (lf 10805797005)) (node (lf 136901614280873) (lf 1117004865827602486) (lf 136901614280873) (lf 136901614280873)) (node (lf 136354006220952) (lf 1130506871569350692) (lf 136354006220952) (lf 136354006220952)) (node (lf 14093884496544902529086) (lf 999917874867535898) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1220741) (lf 3457327) (lf 7969876242132420296752) (lf 1220741)) (node (lf 30239724216359) (lf 981897977524863054) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630151012419) (lf 16912449620) (lf 56630151012419) (lf 56630151012419)) (node (lf 893003) (lf 1022431477910601798) (lf 893003) (lf 893003))) (node (node (lf 9961448974183116652550) (lf 3473755) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 112161729380396) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 9371972927815693402198) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941713) (lf 1153035863212032012) (lf 1941713) (lf 1941713))) (node (node (lf 10256777044238822162438) (lf 927836090164428844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33538661834773) (lf 1144009971320225838) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544182333624451366932) (lf 138003608666132) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114800375) (lf 140752387735572) (lf 17114800375) (lf 17114800375))) (node (node (lf 846764701211852940) (lf 918836587491065914) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559979) (lf 1117012562409111606) (lf 105016045559979) (lf 105016045559979)) (node (lf 2072795) (lf 1130507971215212582) (lf 2072795) (lf 2072795)) (node (lf 17249067257) (lf 7305739403486046912544) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 204817) (lf 3359035) (lf 1153025970560024632) (lf 204817)) (node (lf 3825541159) (lf 126452897726548) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 15435874400) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 140751984681048) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 963864884029325356) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 9372081023002843512934) (lf 131405666967751) (lf 131405666967751)) (node (lf 811091) (lf 1153011674090078222) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 11678048302) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 138550545711156) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 140752723296278) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018101) (lf 1153024868766679062) (lf 17249018101) (lf 17249018101))) (node (node (lf 14966841499) (lf 688133) (lf 14966841499) (lf 14966841499)) (node (lf 12685107381) (lf 119859250413626) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 140752723509296) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293449) (lf 7969930276531855818784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3162439) (lf 140752388063292) (lf 1646737)) (node (lf 3959791659) (lf 1035947770123173978) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 112156629172300) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 5903633720499123699724) (lf 1941733) (lf 1941733))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 95663954509870) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 1022425976460066828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426299748362) (lf 918833289090400308) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 30239992635415) (lf 102261024309302) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 1022413883174158368) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089211) (lf 1153009475872096282) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 15435874309) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 9298122885732774887482) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 140754334187576) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 1153024869706203172) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p38173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23421980a908161f94724890f08c2225c2864a7b94fa29ec043520d8486289e3bf8783080a289a6dfc8250fb1289e12a8dbe923f1dbc319862b123e289a905c1b71b25289e32f86cf1cca30e40dd8d430a7638f402184b7086d1f763ee812911e21ff248fc62b0d96289c63583d1123d48263ed89011131247e313863304f21dcc4fe8c67123e2484488878b0f1a1c4c8fb9115240f0c8c043491f8efe31b448f91d4944f395c3348043007a131c71e8d0b094a289a902c66b0cbe44940439203809e0c2a413c901104d2a6e54d8a9d010d48060788086a3ff06f416551fd924e47848e951fb82de021a8fcc5130bb147de635867b159547d618d86a5060d47ce85f87110c7e1e1a8f8c52b0826114a8f7c185219b0f8c86651ed866e0cd48ba518f8efe1abc8c751eb8efe1d1435387b2a3d31dec1fb88cca1e743cc45c51c5a38a1eca455c909115543c687888e6a3cf03f404351e590e221a28f1c85523c323cc47051598ef60fdc8ac479f923e217c3bb879f0dba0eda8efc8c90bc1477687b8910a3b714a42d451d98dfe19ba8ebc915119145762f5915ca3ab1ccc349879ca3a71104307516f8faa45ba8e8c2750759473e28984f8a31311dc04348e79176239c8c451cd82ee205c407c90d101d472e40e9147a28e019a42cc90110b1472623e808690bb231442e51c78a5215328e2c6f5078d470e4758650a3831a843d851bf8d0a124c8ce51bd8e8e1ec28bbc7830e020cd419b91770b7546ee3888b6e8f9b1f3448951658ef2120c33c9164a3730a3433751b7891246d606884faa3631a3c8d851b3850e0f8c8d8c0b7059946be49088b8a2df1de42d685ab0c8e45ba3d1c7770f4546b634c87a2a3571a843db488da1e62232466c7370f411f563ba891f12461f543e68911117646aa3e8c7d1119946ae2d685ab0c7e1b543c351938afa15322cfc67b23261e722cdc59b0106167a8d4c78308021ee28d3c277234b031c19251a384ee0c928d0c783033645aa2bbc3fb233115c62bb86f30ae1467e34d87770e6e0fec3cf519d8d4619ba8cdc495092200ca8ccc7770f0e1f3c8cbc7770e661a4c3cf51958bd6184a3c8c6790e221e428c9c7cf0f1946463de87b2a31f0ffc3d9518d8be617dc128518ba18a1e728c4c5a90dbe1942472c7d511ca19428c3c78f230b1944488892111c923063e888c0a30719e48c0c77722fa1e1c8bfc9110faa22e448f90e0a2fb121c34c87770da21b543ce91710b5145ee48a88baa2f312648bbc497006545d6247848b006545ce3ce9171a1e222ea46fc8df124945be36d879ca2db17d42fb8032a2d714ac2e485baa2d31cd43ce488991e622228b3c68f2255459649187cd1176247c3ea89110f0e1b542d451638eee1e7a8a7c783229d4586068828d07fa0c1a420c5f10d1644aa3e7d14b123d133e2f5886110ca1f343e7883b11ba23ac1728613099e19423e9c7d31081237e48488dea2bf0a0417143a7874e19428aec4410c25456e05b82cea2b30cb41db515785020cb41dd51558a46152a3cec7770f39454e45c8921110d45460b783aca29f06141e7514d9172452e4908910907f23cc41f5149821a04ca42dc39b00ce216c8a3c8f10fb9185e205845485e3014c30b82f104a145160208267041608d21b7c03b02ae14ec096436586ca1bb41b7514380a609a4176824e83f7054c082812703f645063fc817d921e20620bdc17d001605ea89fc0df03ed044608981110e0544f6001800502ed44ee19783c69faf3f5c7ec84611fbd3f5e23184691fad44e601f8167010d159e30e84710acd44de2f9861f0cdd44d61058232a2670154208848908a544c60298283050a0942897c26904ce0b227e7cfcf08c2117c7e84fcf9fae11947e744e789ce1044229512d84220a5285bc4e7216d44ae3c182870cdd44a60b7847d2249449e35484890cdd159e0298566a24b014c1358086a24709941cb512185061a3c88fc48d0cdd159e129803108ad15862b385610e05447602a8471010d3c3e78887ad1e1d446e1d583a30e3e0db288cc35b0745445e48a88dc904b243c412510f80a6443a888c267222144561d091138c562d62888c0530416094a886c2ed2219443e129801b010d4436029826904a9442e00780030002019c22187d710ff243443f51098faa24443c751078efa1a1c3908798a20b11ec0435103a2021e3c48887d510be23d41db864d0dc5440631d86410dc60edc87fc8f91212218a87ec07b0b3923b644586510fa223b287dc5230afa152a87cc6b109fd43262958781219216ec24b8454a1ef248442f50f5a1be1772879c921118d43c63e68922a1df141424084a8a17342e42dd50ed889a00ca875c5050bc5434e2f487170cee434a874c32f06d9439e0f682f303d543962be85dca1c7201c48087f0a1c31ddc34c84870f3a1b6c2d450dfa176231a86ec7810a56171424985baa1b71c4c33d83d90f11436649190d7922a218286ac32b076d434e11085fea1a314142ee50cf8eee22e445d87d50f9a244449187870c721e72866c2870795432e3bb87a112461f3445d84830cfa431c36f85a8a193124c29585baa18f1ddc34d827d0f3e43163288923074f245447343a5874e02041d250c38e0e19e43c450c1865a0ee285fc779217b14942d450bb9242247a85cc5310a6600ca85bc41108b542d6240844109a1) (ReplayFast.packedGroup 6 0x243448788b30fda1f942ca85930a8a1fe422b840b1c7a00ec210853b1a8644e40dc80ef1a16347c04580a88ff3392402685491ac2058c04380f501de342c68f808b01810dbe37386ef0c6618d432f8d390d9e247c45d92152462189c3a684c91cae364c07392130ee23994234815b0bb60dbc22c92331c9203bc02680872272058c6a1922d1ac10dbe72b8e6508d2132437c86ef0a8a164c45988b11202243c44c87f90a220dbc919857501de48d60b1808686df127422a8617005638f42528d0b01ea02e40de82b5037238846d88d4306920dba909d2130b32021c07792330aaa39a2909c4c9242548c690b920f0ee148b608185490b2604e4457c8af10072434401520f82d6483a90ac65f0ce619a4027805509f248543b7922d246648c247bc91511ee1b8a919ce571c92133468f52318df2014402a86ef0aea28f473285491c9148b60288d60a42b19a4027865f00aa13e402887810efe48546b0922d06f237fa916c0531b9948564d389a1230226da69cc91f0c66485469c522ba4562aec1ea8ab2a4570f5c1ec8b489b532abc1eb8b069a731bbc3738d390ee21b2c31386350bf2378c732922b010e44e40a483a102d6058c6a18d931ac200dc08180e5009248b46d48253228a00c46d8843304c238f4233853b0fbb1f74033522f83f2371e6e38806a45b1dfc3c18255080a3734718838105aa2bda915ce651bc61be4377866b0cbe0144027805300aa358468f8dcd060a39242ba82d70a922592914d225025222c4913c90f0ff14856319891f117634e436580d501ee03ec0789214a44b119c2ca52158e1e19cc2f487731bc639946c98d0b1a3e056c01a808b008e1e1c48c88f311ae17f42fd82610536119c03380a724232c143ec5205903607fa69cc781244a1dbc36586350f02170c2898d390cbe013c3358053060a01446ff8de31ac2347c6e6837905ae255a6bdc103027134e63c0877f010e166490848bb8c4e18d448f86330f021dfc3b986ef0cd6197c37388bb0d9e34e43b89215240a48a404385991af6489a914c51d244f1e042e152258a3a170a910c3150736211e42c884682fb05f43f252058bd2013c0298aad15460c14349873312e226cc12192050c2134e690a8d3893a3274463c52158efe1e0c88cce1118f143c6399873b17a937ce195832d168d214e48488529a731dbc32f88bb0d9e189c31a863321e237cc0368d390f02485269ccd391b5238c417e9220a1e3446432f88bb0d9e189c48f87810efe1dcc3c1851918f231645f48ad118e230bc349873304fe19dc24390f10f494886718866b0cbe34e418282530062115473487810efe1be437781e50aea176288cc65f11761b3c31386350c6619ac9108df301ee0b3488c82caa4471c5c47cc90911f21b8a910c66b00da34e46d48253041647fc164521f920222ca90ec817241b24343f6511583f222cc6e3c901103536a6335865f060a0c0c0f38e689a731dfc3c191149177189c31a891f0c661dfc37787830dce1b2c45d87711b8e34e403d81631c2236a418d9115880a38c26d4c7831c220c946d48c709c2344545f44da99c620bcc2f487730df21bbc334865f1c2247f46d48c4c9c231ccc3498e110ae9481646f87a4a3fb1ccc34984f91c2310e43d288df0c1d36a639986930f4a249c47988e123a630ba69cc6350c4e1bbc37387711b8e1b2c2f487730df219a432f8d39063e4814043911d07e60bcc0288aa30aea13e434987331b5229d269cc6350c4e371c3c18be9142634e46388b9907f248326f9ca13010d22ee45d8dc78efe31e26d4c7a523fa292a582c90f0fc922ee3c08783117630145428b049177189c3c1865f0cd21dcc36588bb17d22c1658291151c6134e6043831f16452c16319891f0bf21b2c31a8e69160a189c3c0877f0cd2197c1768251006234e42cc8087086603d426385c29a73176422b81e709f12c1631a876f0d96189c3c0877f0df61e0c373874d222a38c490f85d9160a13bc0f284570062102c90e814902d2101418d823306d60fc469c8dff1b9a36c471e8d611a3e097c025803908ca0de406e885a9aaf0de442d4d398df61b9c1b48e111be6355c6e38da91a720d241bc8b46a43f166490ec08724370c7c202521782da483e07c8086a22b0fdc5cc4b058cd2197c27a84f903ce034471889d187ee0fe458248bb809e01544e88aa309f21a4c39989b314960fdc24387a51246245445d90bd14c9247e31586330c6a445448f921b18d61e0c710920f0646485a90dd115123e19ac32f87830d9e31ac710920f01ee0b3490bcbe307ae2b2a907c9fb13fa021a905c0fb010d47e605982cca22b247c37d86ef0f061b9c3158e21222a1dc46ff816906d2350c1a28b58a22b18ac635862b222a0f545f1491f923e482a6bdd1f91cd1247e37386ef123e18cc3b88dff02b2483c90b8e5701ce39a43c085c30b3a12740de81bb035615142ac8d0b1a8635ec6b08035011a041402480a9027248663f2890f1009485e0ac86330f021b2c6f180e50b86167424e84bd037606ac2a28d0b1a8635ec01a808d020a39a405485590fca35844878049100a04e2907c6e70dde247c31987710c561e0403a859902d2350c01b920f2426485628985c2a4271e043bf9210a41f1e043bf8e5701ce483c26492118bb239a2907ce570f0219a42e181ab093a06f46bd8d0b098e)) (q (ReplayFast.packedGroup 6 0xf2a1e6c783079942f63ba90da8c1317c430447998efa1e626ffc7751bfd36d63ba8db495070104541493f8d0a24fa809c05323193fae14e82991d3d1f163e280149e6f027c3374f3388ae17d420987029e3b1c0c08f8e568a5f199c14982910e0614b6296852f00653b167e490790bb641f272bc6671cad28760ab803b1439395e33280a122d9184634986109c930a0c07880f7060a444416544d789ae104620884549c7b013c02983049bff1de43bd8c049b9b19dc11082a29b6b1de43bb8cce9a7334e46d8c0550ae133662f485eb19b13696240850509a5364e191896e99831ccc39a8cc09a873bac16b902096871a6c3498b429a731d0c2b885730826115269ac495019a0282692c16502c61dc267ec16f07452aae351848909f52a86638844118992a0e03780230469299e79b8ec5099a3cca531c6a30a261b3a4b7c6a30a321b3a434c27f07ee4564434887112dd217e3ba885e94a317ac34b873b14a12976339870f14570a041fc8a2a9227475c4894a5184861842515c69b0f3f1dd43cf49458dd6154c3b848e78bd223442fe48618e1e19cc3c4c7750f1120e614382ca80d3283c3ba862b047601a449f883913f625e449a86730e1e26544a789b904fe0f5c43088e1142a217c8ac48e18e7e216a430c32d127e24d41eb827f0c5627ec38786730eea0fcc515483980d224fc507862b00820cec4fd893507b208844a2883900ea0cec03b80690c5627ec49f893504420e8c4ca8073008201e48018ffb06ea3fb4313910e90730ff4034478f909e133e479883886df3ffc795834720b501a650787750c5600fc020836f0dd217cc37f8069099e27ec4ad89b9140225e4339870f06da0dac4ca83d107120fd419682430e761e3c1c18853122d184e24390be80d301a403b836f231a17cc039803d0082256c50084cf12f2239c1ee8995064a24d41218db319e20a6c6ca44cf86de17cc500895b00d201dc8c68075007e010419d89950746090c6da8d25068e36521b7ca0f0c5600fc020823b06de184c26789fb12b626e44bc85e90d360a041fc89950c4e1cdc1968a010486184446e88e1122a23cc430885522b20e0c1e8838906c9253e1ef88e7807e010438f90e88c271dd43158627099e27ec4ad8a151372265450085e90ce61cfc8e082810d2e1cec12187a50bae173c4f389d913da110424388e7222e184a267c03f008225e438f894e86df18ac31384cf06de1e6c03a833b00ee0e8c034801b049e00fc020840512b626e44ca8a0107f2090c528436f86de27ea528d0131e3a0d1c7f5436f932a256c500824300d201dc00d824f00820dbc49a82211fd913664078176899f08ec2678a150e7e47040e9885a899f189c507862b0476136450a87750e7e470442d83f30bae27ec4ad89b9132a28044ec867307aa0a0452486970e76090c267478b8eea1e2a524c28121a9136603b807304760dbc1928a150e7e4704350885b0d9e005c00e8a49077e19bc2d984d8949300fc01e8017003a06fc2da83c50cde136626c84af093528de154866e946714a42d5479f8f12452c3cf489391e6224a515c3b710bf442442f4a1d8a7648a24e7c5510e05271619c8702937f1dec14083f5076d25be495919686df00f4020836e92a300fc020894f865e0f7c1b648d78696235c479884e928b0fc47ff493f807a010418d8283059524e646a8909106d24be33186ce923f43fc37148eba422019a45dc2eb05e60f3a45cc067242202aa1b7c28706dd22ce03980770649216e35087b28f4b17548e047739172248446385dc86df0f8c167423b86de00f40208627123e1e043bf87730cd6197c3c1885b0a021b2c16588b30a2608ec3d2893912a11e963398781127224fc8c08944847717a45418aab139e2a844a78a4904fe1ccc3498677090e239c48a888f11ba248c26986110f4a02ec16f823b060a25ba459c6270bd21e043bf87730f0624bc33a88b315062aac4e78aa1129e120c13f86930ca223ac47988bf090642f453148b38cea17a43c0877f0ee61e0c38788b3117524e601e80411271250647988d69273378c6d8829b1a1524be51b8a2b137e28cc49c87330d260f5c2cf485b86de00f40218669098e216a45dc9c5128228745338a5d14a20f5c13f86930906461a459c70f0ce600fc01e8041008617a43b986fb0dce10842fd8cfd1a6a369446a8909122e1e3c1e8829f06920db4497485b807a010c4ea8e571c7a129468547ed808e24343f680c0903f1a4c307450f8ff2143a3edc9010fb6019a3fcc89d03f221bc40f47e5a412019a1b7c36f0dce1bbc31986350cbe34e4367891f1176485491886270bf21dcc37d874d1cae364c3f2876f0ff2021c2cc816502d2350c9098e4908c248cc01b8d61009237fc0ac8e5701ce197c36788b3052e0c6c42d8031040a10cc6e68db104c60d1c6dfc0671b7e088a6e6ce3d1ac237fc72b8669228a0ad46e68d0b098e0de42528b86a4671c3c33985e906d60da410c83d10bfa1e24916c8d51212245a459c7831165484e6a1803701ce1bec3c186e708ae00c42058e3d08ca216c18d823306d622ce1f8922b1c41216e6b080491bfe05641288dcd06f2097c42d47f99bfe056472b80e701ea03bc6858d1f0116011c06087ed121a205c89f47e59cae1b9c37792311b26039c3a687711cca11a40ad85db0a1e226444a88971202) (q (ReplayFast.packedGroup 6 0x1f543d052cb8d3a4322964c29307951306260866ea58f18ec3c352c58fc224428e5d1cb03ed4b0e04280810b494b061219020a57f1cc492651938a46464a95ec707241d4aee07984c6a57309ac12a490f8ca6196c48752b78dca1bb43d98663078d4ad6357828d121d4ace321879ca56345342d652af82d60eaa423c847062d4ab61978368a4ab0f8c92a42c1858219ba955d2270fad4aa6117868b0c114a9e03d85a4a54b1c44907914d1c914a8e358866ea543148c29e529f850e0f1a94ec32f0e054a6e45188c511f2150419e87528fcb1f9428652998ce61c3c3c35297850e436a94ac229059149f6292927ca52705ac043529188a213d2943c7110e6a15f494385e0a51f103c217528d8e8a1a9c3d8528ba19e16a431f86470f0e1f3c3ce52898e3223e293ec7112462433c2d4892324f94a1e46488c70f9a42ec942c7870c721e72941c5890e164a063a78905120645ec93fd0bb0b5249f6323879ca4f723042d552798f9e1e2293bc8a7123549d62058452a4e7483c28291dba3b6246a452c6750afa1c5429184210a7a129c44488a4a4e322b44744fdd9fc23f742668edca4df21d4212526d84da093a935c167074549a629d8f3ea4cf45ec2d452658e22483a931c42310de019a930c89b1205497e46088e8a4bb108491f525b8f9a241292cc16f0b49495e3848750a4ab0a1c1e652538afa477e91891dea4a3231445e524f87be0f32926c7070b1248c44828752a49709d41d15249860e0c241458252a48f152c45588bca48b0a341e352438442239a920c7d910960c528adc67522b548fe8e08e48a47b08bc1b3523b924645ec7245239a29a1e2291bc67b0f1148ce12f8610a46345ec3e68944a45310842be85230e2a14f290ac7c70fdd484e39f87b0a147141485150f3a1e61782908c53d114e2362907c6790f0d24262828908a4131c1c8fec67923ae47d68a68786a3e71ab489a51f18b0a42ca8f7c5890bb9476e3e885dca3af14a48e9c4830b5147161378238a387121c2d451c18a7a46f645188bca3671c2c8d6c5890e9d46ae3ec884b062d464633c9198a2b710842fd51578b0a1d3a881c73f22031ab43d84891912222ac2a550c984fa235227bc66109ed43062058456a1730b6c46a50b58b021d3a724c483217d239e38b88e69af71ddc8fe48b9806a22e2524c7752465167e3ba859e94671dd48814319863239224a2c77523e524863c090b88c7b18f488049158e72474a487c77f2389243602a90c892131a5485a46118bd61842483c6f3128922ee3c188ba92031dec52448ff809235ea40fc5eb103d1e963bf87a491fb09d490748fb8eee28ca47ac77923b523ce0b183a291e31a3c8ad48ef8efe464246dc3f522ad23363bb88cc8bf717a42fd4127806e049a307c5eb0c1d089601c8224844f00e411342238072088a212c03b0849108e01d8422884f00ec21340a7806a029a054c035015102ae01a80aa8277012409d4139809204e209fc049027d04f6024813c826f012409b412b806e04aa05fc047017d030602380c08187011c06142478096091a124c04b049109160258244825b00dc096424b8096092a094c0370251234e3bd90c0888b01342224447809a111a221c04d0885112602684488f431ddc3d048a1922a2282467c91511a51f8649087e09137248446d4851924221423e4c8f10f9121e64788878906723c4419482991e220a23f4c8f10fd1212647888488fe723c43f9488391e2226a440c8f1110521de48088769063240441848079202201a3fdc9010ff521c6480888090af21c442b48ad919e22b2453c8cf114d222e467888a91ab23cc8e148c59212241a426c9091099228e48488a290fb242446a486f90de21f245bc86f116d2276437889c910b21bc442486d918a21b2425c8c5109520d646288349057231441547c7921e1f1a43ac90f10e921ae487886a9023243c40847c5921a1f12416c90d10591b8e47f86e291d323f4371482191f61b8a3f0c8f50dc5194647786508fbf23a4328420990420822033c7e100cd1f663ef80668faf1f6403347cb8fae019a00ac7cb00291f263e480148f8f1f1c00a518d8eee46b21dbc77b076d0eee3bd83ba87731dec1dc47878eea1e1a3c6c7750f19430e3ba90c28b5b1de42d645a98ef216a22d5c7790b5516be3bc85ae8bfb17a42fe45ff8bd217fa208c0550821135e02a84d69b271a146c948e18efe238242dc77f10b52aae2898aaa94c71a0c53151878d1e46ca11dc77d047545ae02a91f0a19b1e0c86651618f0647ba8a5c28323e945263bf91aaa2771dfc8e051358efe46f2178c26905e1445e01f91488c2f015430b510f8d624582884c69922d143fe3c0916aa1b71e0c89d50b780aa42da273c05509cd435613391348acf09b42b3424f80a6093a128c05304a1094e029825284af014c12b445780aa115a22dc05508b5115602a845488a70154229445980aa11623dac77f0f691ece3bf87b28f6f1dfc3db47b18efe1ec23dcc77f0f71095602982548467010411943cf8f060f3a2ddc7810b75085e2fb8216882f17d420b40d3809e034a310c5f30c41051e0288146817300f405c4133807e04ca118c041046108e60208238846b010411a4237808208da218c043086110be021842e886b010c21a4433808610ca21bc043086d0f1e3c183c687931e0c1e443cb8f06) (ReplayFast.packedGroup 6 0x18229cec885101913f629d8409084513de27b84fc909701340248f668fb31a9c3dc43138fb2212c189539b8bb642ca9ccc423272f21bc3f55395826e4e4e0088244a72311c422c4ae78d5e100c3db4ae195c216242c28ade95c32b842be8ae6a5f71a3c97d538f90de20029c6c10524551fb604787eca71709bc16753898cb219b41645387896212fc337538584c600e4024814f228d4e0e8f088208ec303ac3b053818c0e10ca08dc11b0e054dfe0818128a6df040c9b7537d841e08d2302c60504694dee133824ea6f3049c00580a6a6ef15740a353758a8a16729b9c10502514dc626e856908a54dbe47f9367900a4d869138128a6b7002c0545359905a208a9a4c82b0ffd4d161bc820704914d0e20590c10c4a10ca984c08b26114cf658287eea657049c9958138a67701ec28f530981824c243f75335821605e409c880710254c2658280a8a45702340538179101e1f8a8fbc6d90dc246268b190d9a1b20eda876c4930b9a16ea80dc52d26a215bc0a290ec9ebb09bc11a4b8184e208ca5b7c04323112cf63c1877d114348ac5af8ad107a62fa23b0c09301710dfe3b5935b06fd18660688404878714ac2b9437f8d46144c244934309f61a0c59e866f05f613d43b5827908e20dfc31b83c30ec2027430c90c108ae131c01880b705291d863d484048c331a8c289868309124d0c27a84fb0ed609e459e866f013a4d6402a933526a215cc10682150dd60e9435185130d0612249a184f509f61dac13c8471167a19bc1bf863707860bec13d88a1080a0fcc3de83890756059c1b683d118de31c4383878b122e244446290f70ea21b7439883b717010f0e02a8489266a0f0c1d2933b0e4a1ea42978f3286ff1a8c2898489268613ec3418b3d0cde13d423882790ed60154228844f0c321874311934901d644e42de876106fe0bec04e8b6f0e0a0e9405b8295005a0cc45e2c5350e052dbe6348c4707121cbc3a889050f9a10143de80b718d647dc3c34ae58e2a1c5c3848b6e86ff17a404e82fb26b20e24572933d0f7a0e946ff80b7037a0a54198820d06da1c1498493610e5e1d4448287cd0f164dac47b837f268a32b21bfc58126ce406c7ae837f17894d8661e936718c14c26984936126db2b3c1eb8be6a6131cbc3a889050f9a4c249b0cdff26c24dae2948c58a6d31cbc2c2854aa6cf15f483d53458b0a41ea3b0d12b08020efc14883c3074a1d849a24ae5989609ec1f98389267a1ef405b81bd15ca2f7462683d715892b965ee8c4520f62b942c48ca6a6cb18e48b15363923e24029b0cc4d173231d46318be918d61cbc19685850bd21c243a987e112054d7e1968a32978748b42fd4ae58e0e2f0c2c28ae50f12245c48888c521ee1d449aec6dd076d2f0e3838c450e5e1d4448290d70f9a0edc430832d17854d6e3be877f0f854d0e3d69342a6af042c09b534f811e030281fc46908ca40fa78ac037007600e478a4b3d8912144c35185f30be21dac13c863708e21fe2485c16706d9228628984890d4622843fcc4f903ce13d23c9c7f90a191d863c987610f85228602a860b09121a0c28986a30ed609e423886370be24d3c27d93430efe1ef43d4866f074a1c9445090c11e660d4c30448a1a6b2027417d83a50e4a015421c8489266a0e242b993510a424d5c106872d0c12106445087070ea2242c48291e10f9a183c31c8786914330fc396870b0ea2242c48291e11142183c29e86970b122cf29acc16307554d5e04e83a50efe122499a83f30dd61484380852d0a5e0834063913906da0f445cb8be718ea30f419687110e7628ca9aad25b0f154d462968572903f1ccc8cb88df103d4cee244934f09f617c402a9335074a0eac392816302ce4cec22693510dea1c042b95351a6a21bbc379866f013a0bec20281db05224d4e08f8032a6a315cc37c866f05f614bc202533b874a1c94860874b0c120d4c99d87c2a69f1eb43e18721074a174c860874b0c120d4c99d534d80f60eaa9a5c0830755430623590c0a69310cc2635347918a24929a2c23306d94d0e3b5933ca683081c111533f856a08ca99ec5c10f854cee3be80550f263cca99cc2f301de0c9299bc70f23312b96339867b15c94cd6021803d098d4cce2c49272a3b31e0c14686b123b20f32998c67b0f194cbe2918540a65b049c995d22710094ca639183e1065e1e6432d83cca64f0ca496852ef851a4bba992c7070f154c8e3889236a5e719d497953218fd21ff298fc28d079d4c7639587a0a56b0ffc95a531b8cf21e3298cc6db0c8e16a2974c28d25d2491298bc28707c60f1a98ac92912361e8c3d0863926271b443c353118e564b92987c2210e2e17f2986c32911f14c2e3d086490dba0eea984c6730f0d4c1e1ea8900a60b1a6c3d153038e221e2a95bc7230f31243e95b890f0f314c0638d8770a5ff1cb447c52fd85060b3297dc2830cdd4be606f80aaa5ef08841a552f58a4a16aa979c4210bfd4bc6117836ca5df0f7c86d52ed87be4b3a975c32f0a5e436a26ac4870d3a1352974c1ab079d4b9e8cd866ea47b1c9491e52e58f0e1f3c3d052e38a5e0f32948c6a925214b8632585a8a5bf024c01952dd8cf61e1a96dc7410c414b662c0854ca2df19e491c50cfa19e45ba96bc24305c54b5646f8a50a3c71cec1218a5123c60e0a969c73724f94b462f5873b11f14b3e19783c8a59b)))) (q (q (ReplayFast.packedGroup 6 0x4e020fec5db03f94d86871813681e705b407948b18b224d84458551f8c0e18daa8ec16f0755546e23b8432aa3311c422b551782de1dbca8ac47d0b414eae9d581f6a9f753ec0935513881611ac2175511899253a2a87c4bb0a3d543623a859caa17038c25280a8aa13023405455078e8e1744a6b550588c2110a917c14d245e04e2a81c279010d54061cd94a390ba202a9b3c14b26ce528aa7fc08b01ae0302a7ec12929f7489ca7cc81903ed23863df88e0a9ef040ca6054f584e64472a79c279075953c623c85a2a9df083c19c54ed802e007c0435379960a4de2a75c049239553a623c80fb0a3d539e2068430a32b23dc46e9194a9cb0134204926286a70d4c11a537384f218da1b0c13306aa0d84381409982a64dca04bc097013219baa71c47902ca15642ce54e18c0e10c29c0c4772701537e16f80bea867099ca1954dd903607daa6dc4cd01811f7601b87dca9b300dc0ab84690fb903ce01e80f3010d139626d84e50cdd535e35687b8a3e717448f94435881e10d2278c4e909e219baa6ac2eb05ee19baa69c549027153460828347024d528612f94a0a99f11c430e8410a99b0534085922f026d532e3ca87c2a993116422d807f298f00ac06950fd80fe43f2a62c25b040e089a9b7c14b26dd530e04e82eb01a553060fc9141025152fe23584ef24e9441607e9104a97b0bbc128802901a552ee01d8467228d52e604780bea96f34042ed8d02a96b026c8b64d6f9ade176c6b654ad8cce52b2a03c525280d52ce5f083f7172134a66f885db1be9348e6918d991bce0d2469454b181b2346aa57c7c10f3152b61678f5d059952ae69081571b1552761f7868d0dd21e643e0949ca953129407180aaa94f0d140aa8126a94b052ca51c103026d527634686e907de1e64364949ca9430dd41cb549f86924d02a4ec5f10d1a1ba41f786670dfe17cc16682c903725194139836926974d2c31b4d3b82b6054c69d512fa25e094aa4dc041007a0b3aa4cc0df292f02340534f5d8be217dc7ae549582d21692a49c1d10615348ea498d2d0686348aa49c345068e3672a48ce0f0bb63852485c3a512160eaa6dfc2071b7d5236a4687d6a91f037c0738d00a6f3489c9bc548da44e04b2a45c35f289d343e02580471a1d522604980d2a8b711bca2d54879b1a521672785db1cb5520e69d85db1a6d52060828a1ca8ff020c04283aca8fb04e4457858ea8f7035c8a3547996a22d642108b4ca8ef483405f547581be0234053947382fa07e29d5d3ab102d51c62f885f304f218dc04183aca89f17c42fb944ea8df1294684546d9be237bc2528cf4a8d7053409c54698de21bf42f985f50aea15cc26e8454a8cf031c27d54658be217dc1398234a8c738ec29d8e60a8c3361c29d8d8aa8bf14a42d5545d8be217d4219545b8be617d42aa8456a8b30b5c18954579cc239542ed8d90a89300fca24545581ee147aa29c82d0f9551460cc819522d9513e1388234a89b36046be83471a41512e13c83a2a893043c04a916ca88f1ef489d418b831e062c0195439809250e4766537782ca4ddaa22c1650aba11bc2d05439809a3bc4a1c85691df1510e2058432a8831874129456d892613ea2b2c5650ada1c0aa1fc26d04a550f60fe88192877489c093543980963b8402685671de150de1358252a86b04340af8146a22f057c88b5433841608c29b4c52926d150c619a8291078d50be9368620a85b09cc304542ba342051a216c689085a1822a14c68f059d509e07a80fd098d4aee07d92ba88531a0c28d8429098d509636286bb0cdd508e028804f03e550860cd9177283f066ca0e83cea2ef1c048bb541d8cda0a441498920a83712242899290a7934f24481541984e208e29f2c26927c9477e2c491dea82f1a04a0ac3e1256d504e4818752a8231cd4294928aa2df45bc8eb540fa4f21e72a06c529281524562f58914a8171e1c8a691c2a8131ab42eb91a8a80f1dcc8e154058e5e1614a01c78724b61d3aa00c6910f654ffe016824ea7fb171c3dc489b913624428bbc5bb093245da9fdc52b0add4fe622887490add4fde3ed920489a3120426853f5a342066c33683cea24f17cc8935269a14249a485953f3a17647529f8d1e51256458a9f7c48d21fd4fb60cd90eca7d71ef43cc53e984de0c929f3c0e10622029c5828844a4c31d3c930860ea7cb03f419253e3a2c619241db4537909a231447c834d0a6e1d4a9f0c8d510414d1e9a39162a7bf250445f488b911623629eec27304714f6e23b8436a7b3230448d878ca7af09fc1db53d584f20eaa9e9c22f0d160b229e8c8cf12094f3e85d9162a79b0ccc0978368a7970b441668229051200ca9e4d0bb0f394f1e38983d50f114bae3c192eaa78b1c443c353c38c6a01a40434117822e04643acc7630eb21c0a0a0c02d004e05049a853c181b207da3b3c34704451d760b187670eba4efe0a38119022e1c0a97dc4890d624bea9dec4430feb22143fa53bb8a76040c09553b98ca6198426353b7898a12d4337479381ce1e4a9dac33505220f329d9c127072e4ec642e87fea75f117c2048129271e108a8e4c27923914eb60b1826b07514eae40181368c0300d407187ca8973180425c8430a753037c01a804902061f728e4c023003605bc8e453a78d7e1ad433753a586be04ca9d1c76f08fa18dc304876f274319fc31b539f8e4a) (q (ReplayFast.packedGroup 6 0x1b841db4a338a4628cab0bc689098d585638e942ca49f0cbc92756138842554ab08c28d2c1f0ff41e5560d89022352b05c69d11a928ce39e8a32ac13014c02a8620ac0f19b41655605848a20ce4198808a6bf1cc49af5603810a0942b00c20b04a1487690e81f8a8e7023406f9472a65b4cb409b55ff820a049aa1ec10502a650f2afed14103f157ee1f987d8abdb17acaf649c5805e00c44e255f9892646d2afbc1210a8157d629e88a711d157ce2f5869511a94bc62958702a47b1a5447240b387d24aa411792f1247a09e423b82c7016644e285ac70b2169571638595c4abd31c2caf455f18d62124c33750b58e5e42d2af7c26b060157b639c88f8abd74aa4ae5842d050a544ca1755e98bd61cb4adc55a78662569a29bc70b0a6d579e23a842eab9710b4ae555a7850a569aaf2c40f2bc1572e2f8868b2552572caf055e3808200f416355dfabbe4e7a96cc72f25b1578695495df88ee10ba978c72525e157761fe92eea23f1a0c88f530d8e624c32aedc08100f60c92aecc0f50171575e33e88d4a52f09d4192440d881a126a1eec3dd252d4d3603e934cabab0a341e555d3a83a45dc1e655d1879e198c33687b92b9f1bcc2dd531f87fe4c7a2d7c525090616baae6c7e111a1572e206866eab9309d41d5422b845600caaded42d2b7a10baae3c3fd2b5d142e033889d0a15571639785810ea5570e0b48132ab8319842dd50a78882429aadfc051009e07c220ac4150a6956f623b942cab7706141e555b98ef2149447b55b787560daaadac0d103dd50b6304942d046146d635891b4ab670a341fe83cea4cf45a42949267124556c634286ce90ab0a04196824305c70e0c171883f10a94a561429294ab5f0a3486d55ad86361a1416482192b552ec63958737176156ae339870f0bf945e6380833322f216ea958c48325624a62ad4c90b06cd569e1148216ab4b0614ad1c32f24a956869da92550465567e34088ef0dca1e62acec2830d0a19baacdc47108a549e693c9162a78f4f1c8ee9306a7af0cac1e993d6ab330e3c3988750a32b17ac8ca53c38c664f0a80dc5d320354b8e3c192e29af717ac6bd50c58eee431220ec153083953de0a694f69163055c45854e588be53921b0c16706c153060a994c0a76705549d9475d8be61d72297c7830a5d3cce02a8f32a7e31cdc9f854298e4a50a2216c3e908594a8638892a0a45f042c91750ad8e5642b2acbc14d03f1050603a8140a75305349d4559582b24f029d1c279274547de32191f6a47f149491f525d8e2a49720fdc03703f5562e196958aaadf0554ab7556b88e655aa905c051241553460aa94d0aa770374a9d54db81ba536aa69c15129a5527e12d949eab270534a3a54bd81de52f2ac8c15302514c2606b930889fb118c27e53bb82a24eea3b3c2630ecd4d0e23b9342ab1f1cb492b42098bde0822ac0c1652b01547e139951eaaf711c4abd557584e655d225cc47b0971137e23884de8c0b09cc30240b1891e02c21a9c27106a5538613c8cfca95b11dca70544184da51029a0c25b268110a62458428a8ef1954a5653a582ce4e9248ac69512294dc62369370a67f09bc99f52338e6648ca308c7330c2123fe0a588fe8f4b1d1c3d248ef8d4223ba46dc77b11b5210e06d831528ee210aa61c0ef298550e60239438a88711aca21548981d65222ac6c47528b91f663a287d8a5531c94954527588d649d226bc46d09ad08ee32b823a8c2f11ac30b50d5808243529f8c3f727e24562ac5c27f07ee0eda862c5eb218a465aab1c3332ac506268ba91ed03120f32a14c22f2552130ca1455898f7a441a97ec31b25f94ade8f2891d0f1544ee39f913a91e3080c1008086885b1c9411788f1085a0a241428033066604bc1b643eb87d64adaac3c6390c8246228fdc27523f55616218802b0171560e1378230ab03157c0a3557f88da137422c551f88ee547aabec04902a21f6a112c20704493cde07780d329863cda9cbc06500c202ac9cb8424aaf7187422a55798cb213eaabbc6b109f155d63038234aae700ec43b87db0012108aab8c17d227d55be1a3812caadb0094219556b808603dc25d8087004a10c2ab4c8491039559e3a18578aacb03c4069411d81ee0472882c2772209137e30a84df08a9558e1988032aac300c4119537b84164deaaafc4e32abb03c428f555b8d461224341866ea417058490555598e8e216a89dc7bf22754a763c1929caaaf1abc20187b2aaab0cc4199919aa2574954895818d831a06248b655538902129aaa8c6eb0de61dc2483c5710e86241c2b7536188da1152184d34f02164d82180c3090cc60c02aa7c92b0f45553648c89410bfd507e38085b1283d42b6383940e816302c414480a09deb3bd485684cd214d552e0bc880f0fed4d9e0819366a6ff052c9bf5549885e544c20684f4aa8f2c14a84411d897602e208dc11d0235551604580d70151544624e9510aa870abc337550588125412aa0c207048954fe01d8465228d0066010801902d211e4043553d88de021aa9dc08f29b554e601a80e729d70534a755537893a5422a39d473015154d623684e108a554ce24e80a8aa630234a85552f88de05b4a96c5550b3954ae24e842eaa530d1c1ce42d182da1692163c2c70cb60b42a93c47d0b4910760458063160a489c054841d0251549625e9454aa474e742235521805e) (ReplayFast.packedGroup 6 0xa0cad68c5d0be21a2cb6c8c510f0257c461386992dba0f44b5156ddab0e49e2b6cc525279d5a8e34585f105061e04af896532d4556b619683f30a9a2b2433995ad07a2218493c96ad9222192487b9158ab5b0a0c94c8919128256b2b2fc2812c69573e3e792988ca30084b6c45278b96124cae7965e8a0f0a04196877b0bd2108433a93e10fbe2394328852710fa221c8f292f32aa612ac46d8507076d58d642f83b68a0f141c14f922a845f08bcb1a53cfad5a18ec32193cf0f0d5b6e0a185a4adb301b409952c58bd24b1494c56d7889a105ab6ac051009e07a2b69c3fb2cf15af638596bca7e309fc9f856d18486218c4298382ad9f24948b156cd80fa031492452e1922e244447c91af25c15b2e90787cf22115b263a485c90a5615e42b796c58286549aae2c30104da4922addc163028d505623d851ea5b3061c6e350db830e4372713c2812c15153613f83d72d4e47741db437d86fa15346f5c5a72d6123a61f090db0cb650522a6c8e918a214943bc854d06fa2e44398870b07ce1704b6491072d8a3052487c3e7121d23a662885250ef22e44398870b0e9a23a463295bb1bd6166c62285811c4e233449288ab118a23e496c83732b8956ee4748c650a9a0df45c883fb16364bae14691f787ce56ea6f5cc510a9a0df4b64874d11d231942a6837d17221cc44fb89f30e1647dc62f874925d62d5c1d2838f1bd656e44829598ad930f9c19396c7830a0f22aebc77b04fe251624095d68a9b15344a256c598ba17a4ae6915a8a9b2f842a696c2ad031a64b409162ad8714945c88c650e621c2c196877b2d5f47a449288f90c8659f2b54c70b22b5251662885bf06f915365f0837d128a31442a6874711dd58b61368254928b14945c8832d11d247ac62f95e9115245245c887310baa175c622962d184d23a63de837c8a9b1dec3a6859b11d231121d9c1b703dd0df61d98c63128a31943a687c30eea2e4439889f713e61c2c93e8c5103364fd4a0f90ed0b363114b578c270a461604b5491091cbe1534492837d11f14fd60cd85c922ee4fd21d9cc63128a31943a687c317221cc43858be1065a0fdc71696af0766314429296ac8767318c7168775030e16f486e90ff1f2a3054613847f0cf2483c34c927912320ecc46a56ad8eea23dc47c8923122e4d924a2d6c718a25b0c62285810a461d342cd8c6317221cc43859231115224148e3854b128a1d1462f8441184e175cb62908c928b318c4a28be12d8e5024b1d96acad8f25145f089f313ee173ca1056a991521f3438596a8928b5b1c6288b91065a5b0c622852318c61dd438596c90e8a317c96888bd122e2512b64d6c3188a5b1c62896990bae309c30996ab11795b1eb618c450e9a166c631877511d32e4419685810a461cc438585cf1cb2423447487e1115a240c96c96c586ee1d4ab61c7470baa5a62b60c6990f394bae39183e125d559f63bc879d124a59f449156bf92723732b5ec7e1120642d28c4c3f90d360a048c456bb91f222f42d451bd8a8246f42d456b98cda0c1ab5bc7770bd61a4c9f056b5a1ee2342b59c72307da1e62b58c5bf18a1582e34e848111c956d6243960a9b8f1734ada413d9b8e04f2856c69b21594d969b28786ad5f1d342cd87c3188a1604847418f831e12642dd523d8bd648f2b56c70b18a2309c564867b23eb47d430956ab918a42d2b54d20f0b7a3052b53c3d726454ade1ea92b6a29b453497a54bd84d252f2b52c19124a958ce12186972c655a8e34582830d4a0c6c36782cd0c5a5152b4fd65d030e5a7ab50c2832b595a7e3309696ad3b17ac34a91848457577c115435786ae1c0ab4dc1ab0b755a6635087b8ad2f14ac2e385baad2b0644927866d23415a4e0c890dcad23172ca6b53fd8e8e4ff2b47c70b10fa456a354c4510e921aa4a17568d8d264312b45d23b0f415a263a492e2ad0f10ac3639548a2e745cc724568581a20c02b41c8c11c915a068b88612acff066cad9567d91f245ec97046e38eee1b8ab3dc0d1155559e634d9162acef1a6c9e7d3cf122159d63e6878aa2431e043529120ace745c48e1567190c659c2371c64d0dc623e48f29671924a4f8a8fbd1972bd2248a326c64d23ed59be05d82e4a56f4adc48051b98d4a46e2b36d07d20e614ec795559d8d4a5672b35c4750b4959a62388570accf09a419256658bd6121c91e5663836e3882b30c19125d9597e2e591008a6f14dc48b565d8b8e44d2ae8c5cf0802066cae8565b8e8e17548d4565987d2594a8dbc6a10bae144c8db5245865e0f7c92256578a26595624484c6aca70c6c14191b0aca311cc21b4c838cf2320a879d0f30c254cb6081814b2659593e201964d8bae535ab16c5812c59592e1f2929ea48b0ffc922564988ea10da476c8ed2aa5591e28084f6ac6f1d1c3579636ac8b17543dc56438bae1f62b1bc5d52c6d590628287731c91577e02180410c1108ae11595deac7f1004b11563d8e8e15bab1dc40122c158e6357963788061ee2b1ac2c703720d9292ec52524b958ce2209194ac6351fc92c562f80d600cab16c4410a9558ae10582caac530644146924eac4f17ac34a848711a94bfe2f592feac4b01542968565023d02ce36480b2ac4706149765621a2f2587e332870294670cb43888a32ac3b1d0c38f832f0a5e493a8bcc33122f1586eab18702abdb148caf656198c9a))) (q (ReplayFast.packedGroup 6 0x11fc34e8507265631aa3d5cb632dba1c2c1178c7916c21eac9aa4b6396c619fcaf4822f14324caa5b1d6dd045e1cc463c8c6d25322d8c48b55538842554a995c18721fe125c2e4852b0b7a063c39295df22f204940a2932aad535aa49e891b2a54f01fc95350f981a243e2476c48111d9554e2829552adbb16fcaf456afa3ba26fab19d6c9117957a638596dd2bd2048c2c493552c661cc41968b552dbe2c641fa854d158e5abc62996e1ada64a62b57c70b2da65abab6fd6372bd15b76af4963318b25b0e3de87a49137226c528563382465b0c38587312dba58cab61c7a50f7a048cb19892b8bd217ac495568f871e2bd29aac731071e0f549aa8752abd308bcaf48c5b0e161cc4091968f2d865b7631d87872da7245cb64c8c523655b0e38587310a4a1dec19692c50b1208bcadc88f9120a245c3a9920f25ba0e3caf5568f845e58cc2f485eb19ba188c66f56338e621c2c19695b92be957ae50a8a1918da307c5b0842d15a526fe19689beabd3048c1178c5b045e1cc419685c12bd6188c63995e92beb24148d955eb8a4a1624385822f0e620cb43bd821d98da087460f55998b8e14ac0c790db2c6e034c9fcc18703d54cae097811e995b040c9954b6985020eda4f9c31b080916be3a485ae8bfb4f442fe422f845e47a2495cc710c4631aa117c22f0e161b544f9892322f617042df892a845f08bc398892516c723148d98122845f27cc2e0822f124a248c8bd88c5124e1dec2df8c3512562b0c60785210dbe14a413f867d09062514b398c3311aa30842bd85d30d264fe461d422f93e6248c8bd85bf0b8208bc36a870b125730d48e98c0e845f27cc5b1868d2d6617042df8925118a24ac398822f16d257ac629968f18252da6398892b124a23145b189f30d1a5acc11785c10b7e249c4a08c35181e30e42419671162a0a0c18d82c9043217f2117c6c90ea20e241174b6393e6248c8bd8cad0daa1c2c38685c116c616fc8e98b68995b32b4398923b124a2314acc8b50995b24944628731195a30d45aa838f0ea616246284cad8b7e27ce49187cd07ee1cc41968cad0e0e57d44f98ac32db2483c56385bd157d27ce6568707065a1cc41fb89230f9a27ccb1996c32db24a6461c56c3ac66248c3e696c32532314ab61c5bd2c661c1c49187cd2d63483c94c8c16ac671c1c49187cd124a23141fb8731065a1c9434595df0e9e5ac4b5796332db227942168c0ead631c1c2de920f182a162460756af8e4a1a2caef89ef241e10b460949f3995a27cc1ea870712461f341fb8731065a2d44b6c920f16aa16f45a656a3881610c2656d6a3024632b2b51c925118a5a8c61f56ad8b0a329aa49c1d329255a8e39891b2ad3f1a8c27c49458d322512268c50509a159ce398874ea6cb241448187cd21764d9218bc0e5062e55a6ab481f6a5cf1a8c973547d82a251f2b06c6792c1959c62f486752b5958ce33c92e4abeb0f5c4f955eb8e621c2c91d55ad8ef61a6c14088d4ab17174c9fc523b865a1dec29296aea35b48ec8b149f1ace6149a2fec7090cea17f21f5c68d07d524ae1e889f113e624acad691ad16bd24ae1e8958b23ca24ac8f455ad87a20fdc19687312ce2552646293838e1a56629afc4512d914aae14186a506360c0a8d6c3e915a137ae3528304965b19b418249f38e6227ca4fad2ab025527ce38384aa93e327cc38689f093e70f441fb832d0e6259c44f888c52b3127c61f68b5107a21c2c39883f7065a59c446291ad02451eae2c481228b5f11442bc45278d32458a1a5c69b069512ae19683f72b0e1e24b5696dc86fb0a0c182434d854e0adc337434b8d322cb2115c5eb2706294210ec5e9084257d20c0c181028a07b20bacb9102470df40918401043a048c1f3822b18a214946328777043a05d4091873106fa1c2c8838c5d0bd20ff458d96d3124a4c34a0b8b56845737ac10e421f850e0c9210ec21f043a319210fcc6302461cc41be870b043e3054907891121765b4c1fe8b1a843f1cc493e85bd18a105d6091817507ce087a0bac12306fa100410f817518a23194398837d07e61704b458c14843f1d343e1821d824610041be41759bd6048c4fb89f306fa1d343e187ad0322574a092c7250455048e3d583d10a4e2f8419689f513e21cc41be83f30e160fbc1f68ac916ae0e3c9eb886510c6219c444884d118a23041a6834b0246049410c821f0442087462e87210d0e18242df85c1083211dc6288c150eaa10bc2d784830cfa162c20381750956129c3e286008f574d7c293910718ba17a45f0832d0ef61cc438585c1182a1eac62885250fc22344b54535f8a4e1ef4ad647ab8b7e149e3d58c632b5a2f844fb89f30e620df41f9870b08062c6c2938c510a4a4d7c1ea83d716ae2b24aa48c5d085a170aaa4cc630a4a2f84196877b0e621c2c962452797c20cb43bd969f0b9e061c622928d0a4e148c62f9633184d1eae6318be1065a0df41f9854d159256b43d487ad0f561dfc3bd89f713e61cc4385840316360a04b518c510a4a4b1495b8c5d16ae4aa4af5842d0d8e18b462f8c152a9217ac33c8c272b6a2082b51c40316360a041f9854d15921eb43bd89f713e616f40c38c15256e19e49078b57122245e40598c5d0bd24b14b05852121da309aad6cbe106fa1014ad696c32d6156b6632832d0e620df41f9870b0e9a318c3e1854d1592) (q (ReplayFast.packedGroup 6 0x4d763d187a10c924d72274c66d09d20c2ab87d70f0e4a5ca433987750bd21c7c37297452e6230f42e7963916424f1434e8281123258342de8c1aae635cc4b9b48ed884223b2ba2d7310e3e315c38f86eb2dde30b2b87d7310e3e1bacba38c572e1e5d14616570fae8e1c7cb988c572e1e5cc438f8c57187a31843928c4b0b7a229460d57478e3e2f9aba2c5cb092606442dd57438b9e58e2b98d7310e3e5ca439286730e0a47d461e55b5850256d2b98c71f187a1494b98871f2e521dd439287050dd61b9494c89170bae50245cb8be7065a4b14968873d18de16bc6255741a5da2f9a91cd2390c255cf621086752e795cfe39b9162ae7b1414476573b9c9222fc8acc94122b5247e3bb832d123e4562b9cc57d19855cde38f8c56ae6b1cdc5cb523b8e6e48eab99c73524f95cc638f8c2cae5f1cdc4f8572d8b7a2efab95c71f18c15ca638f872318e95c9e38f8c3ca29b45349e25725a2b648b43c457238afa4142b90c7750bd256d4b8fc91925315c762928673281544062eb9100ae070414a7dc15329f51c9638f87252e0631a2b85c5cb2e355c2639b84aaae075c0c3928c38ae075c743928b1d2e065c2cb8f870525ba4994392872b24fa1ba4b84571fae161cacb698174ae3b5c2c34d81750e561e74b64d6c912495c6e24985baae334424b558924ad8b244c3c5558b8d8e4a422d7d58b2d8a16bab85d70b0e4a5c12b85d63f2e155c3e2e3970e8777245c48888c521ee0eec36e91b2ae2f1b043375715889a15e2b89c6a123515c46b3087ad2e1f1bb437583df03220f3433685ba89b313643fb570d8d0646e2b82d70517c55c2e3928c6cae132b2c6299121182d5c1e0918be4ae0b048c5c956f9890e5be2b81c7250e4631aa452c505090222929efce4927be4bcab80c6ad09e95bfe2378456adfb459498a87a111821b6c8e956fb9226178a8fcc68523f1540e23d9502adf31a6493356f7892643e2b7ac5cf2275591e2ee84392c8d440e2eb9102a1cb141487256f3a1fa577ab78c6f32ddf061c87656ed8e561e72af8c28b2be15bae194871911ed5aa63d19231124559062469696ac1f034427c55eb8e7e1ee26dfc25b1b7d4e564038831272956ae04580bea8534144792853b20854cce1f191eca49b3f547f2853b1e2127d60ab810513e942d63fe812a8fbf090c63946a98ef2475c294925e843b5af45f581850d5231e4b5e8beb0e62170460f8c410e1631942c4821d050e2b4c33e828d04f616fc62d87df2d5231b23efcb25183e120c62087792d92188c63985eb0d2e1f7a10eca15143216fc62d8525183e31941f393b50ef21e0c1e683270dfe0cdc10e86872c824b9c61846a9a16a307c354870718824ccc63251ed851a0614b0751d98d0656cc37f91ed237142d685a85bd18b542d685a8ad30e0e4b7448891af0d52184c62050b58d521324b5e8beb0e620a1c1f185bd18b63194620924d2bd650a49274841830a4952354c7070d52307c9078917118a1cc462091b318c91aa661896bd17d61c1c24486a925ba4a645698c6d0d462102354c7072d7a2fac3988919122e25048f088c527061d445b0838907be1aa432d8689249e31b4ad58219034a0d92354d6bd17d64e0c5b083df09121e0c50c8a150d520a3435891d9031a19ba354d6bd17d61e0c5928a5118e6449c14886a9189e42d462052a3851a4a8ab74c52923855b9ead5922d253150a662d81731862121c2d688c12852246c94c8c6cadcb232c2ee56e391d65262b6fc1030fb95b7624188d4ada32b4c1108b60accb0f545b056578ef259928dcc783237157c63c095f0a23f1e0488f414180da0502293c7350a4d4bce38a92f2abf31a0cb2b515b8e2a456aacfc5cd2bf14c3e33b930eab1f1ef4acf4353841e0d4a94dc70d253517f62fe958e91af19dc987822111ad5af6091822f18815ac633a9552ad3b0cb4b6889be881b027c20655f58dca511aaf5c38f16c1577e23c851e9257144c27a450784e60d92091c92b0a4614942838c43024616f4608870b0e62577cb69920eabd3084412b55df8a0e24ac2918525189a16fc621535585da599a495c70b1256572c39895df0c76500a495d3551256577eae5870b0e620cb43bd95dea6ab572c9aa85070e9a1ef42cd870b0e620cb43bd8e5f2bbf23dc4829672ab9716240ba5355845e141c9aa8523189d4d569aa8507045e1cc4196877b189e307cae58c7902465af4b64864b117a16fc47a8c5aab9708bc2838c4f0e161eac9075355abbe08bc28395cb065a170424e870b0e621dec63c92c526aa57ac3d596a6abbf08bc2838c4eab9716046275599a2f623d2995c70b11ee57d23d5d6ab122d141e19687312bd21eac28381230e1616249aa932b0b7a188cacc89172d61566639896c8a6571a849fe83f30a9a58dc385877b0b7a061c86e90ff08fe5b849958af516b62d34ae58b4ea657061c87f84970cda11fc32c90dd0f025664aef932b2bc224daaefc77b182e2c7461495cba41e19e4140969cab3328045018acd2b96319a5b1c6872bbd214603b8041007e01d41d583648a0f141caf487ab0b8e1d1c295870b0e621d3419686a1288e4ff40918b5f07e616241c78753120621441c281350ae615e423785a500f605b4acc4507abd21eac38587310b8e1d1ca2385bd183a1a849fe83f31426169cb1b81871646437487f8c2f0cb2) (ReplayFast.packedGroup 6 0x5bbc8c7926115f2229430785af0e3e2f9409185bd17391c7e25386a10dd21b94b8c86210e3e49fa57cc43915f1463e5c48e2782462f6257cc72f0b02455445487cd2e924bd21ddc60f0b5e1c9438295cb231e5d2448b88c52ce60eea38fc211223d0eee39285af0c1e05d48c79749122246bc48c88891c4e2be4253871f0dd61b942ea91df0d421ee41f996e116562dec5c483bb2d62184c0b9927f2c822e3ab70c7250b5e183c8c781752d422e529afc5e92e7924ae244892aa3bf1754b89518f9c4e129c37285d52e26183c2d7872325e9389e253963f0c1e16bc5ffce2717b92be657c8bff162e1e942534bff894e2be4350860f0b5e1c945ff91f32cba05d48c787312dc25ca28c7c60f0e4a5ca4ba48911235e2e3c3098b8897ff2e3437285af094e183c57c918f02462f7257cc60f0b5e2be45ff8e2782462e325ffcaf917fe183c2d7817523be1c943079749122246bc48b85af06761c147138c42a3bf2be4253971117b92be65ff84a72e5658dc57c4b018b7a2e1a57cc7250c1e16bc0ba974912322224b5086730e3e5cdc580935f15f2554c8ef5737894e183c2d781232e222c1ab95cbff0c1e16bcb9597372e822bf40918b08ae831c9430785af02ea5d2448891af122e0cec3828e278c26389ab9bd637094d5cae25392458d42596a5ffc723248a2c8a5ddcbff17754916253860f0b5e1c8c92292f4ae53183c25385af0e461b94591918f25eb2fa40918b9897ff048c5ff51ef8b7a2f5a003c007044536fe0258dbea3bf16f493f43bb85020eea2fdc41f0bf5389e2c48525114614f420f854124ba4a648ef92311222054c46491af23de4bd40738105024e1ff4586c8830a19183eb948bdb161a1c942d78e27253224643398775094e17a438f86eb0c1e1cb4397972a8c1f2c3439285af186e19cc3829405161a1c942d79299122e231448c91e1094e1c1437597370e9e15ec3078a51186658dc58a460f975a58dc2ea8afb2c7a10e43075737961a1c947139299123219cc3ba84a70bd21c7c375972b986630ecb1b8b2b162a56d46104e27ae522f6c2d78b0d2e561c9433985e92e6e308461a85bd181e4af47138910ab8357043dc5737894e1b9458a974318695cae61a86eb2ddd5c7e46a971ea3bb477443052618e5e110434a9260878b0f14a0e5729ac7e129a8abc72f22ad5c9e1eb8ad2ae331a7ca17460f8d2e183ab87c6752e8a456a97ec68525f9389e3bd8e26ad431cb4b70567f841a0a52b38c4192ccd2f0e3398bc32531599e0de84c6acc306f4afc44a78b5e129cae7c21d17352f56605812317a9514e07782ef2ccd4a860918b86a4ff303c93f85af170e048c5eb527f8e4630742538c1f0e4a303c9508401253224448d7927f25e94a862009661182549fe0b992ec980b0fe493f4bc1980a08bc5e052778842499493b92a0a4ff0fec5bd5279a176467a601c3fb24f12ebe5fb822f175d1b9e35184f4894f16bc37387250e56129c34c8c02894f49fc2d786e70e4a19cc253872b0e0a1ba4a29822f25ca0fec6108bdb162a1224b865453a4fe2e2a151c2a501c20a8a93fc5af0dce1cac392867302ea5b4c9e251a7a35e49fa373c7230b5e30fc3738c4d0a46469c62c872b2506318a8d3c7230b5e30fc3738c4d0b021e6c38f87c30b3642cc2e69719185d1b9e25385bd0e4616bc5cc822f17d2316461f84a70e561e6c38f86e90dce1f0c63d8c2f2ab6174c5558a63051a0a1c8d34c7b8c2645c4b6044a78e46129c5cc8725094e31ec5c392b1a4ca456448c4c7b9716129e2d7822f094e2f6ca298c7b094e1c943768c0f186a4ac48b28173233e56cc58a54538b5e31ec39284a7045e1bb45ed967f2532244485d919f162931ee58684a78b5e1c9439184a718f6307462c95cb24b931ee25385af045e1c8c5f484a70b5e1cac39285e90e461bb4375967f0336568c876834b28a6458c4938777183a2c8c5688c7b185d514e1fd8b22894f16bc117872b0e4a1c14376867328a6129cae7967f25ca0fec58855cf845e2f5a253c6730e0a108493292e5123224441fd888921761e743238699094e1404ae78bd92b3e2c1aae7c6ed0dd659fc0cd90ed1625514e395927d0ce608bc97283f307f62f7c9778b1898f709f44a2450f82b6039c287444d889a13d2601d5cf0f392cee2409670961b1c8c61f4a2ba8a6092a2d7ca2b2e521c94b8796a110c2244485d86730e3e1c14aee9747161a4604a0891d523d22cec616871f0dd6174c2d78bcc96771c7c6254b0d8dd62c34b779736961b1c7c62b871f2e525cac39296a110c224644a086730b7a2c3459d915b18f52cee48c88892aa6306a586d7290e4a5c3cb5086730e3e1c1464586991762503a515d7290e4a5c3cb508861122242ec339871f0e0a1bac8ea8a2b161a2cec601941116822cdc595c5d30b5d28ae5158b20961b300c5868b2b030a46341f992ec98071a6c3d183f32e8206145f34b3badde2cec60156a1ae525c3c39286730e3e5d2cb9393c5122242ecb508b2117ce5cc634d9730ad435d2c38f8be72e521c943399727278a24644a083d10e3e0f5cb508aceae971c7c61e83d12e521c94339970f278a244485d871f23da2c848cf8b96ae9319cc9e257459116554a997c57d265d5c3e38f970f18ed12ae1eb84aaae630fe43d15315a17e230498a4b3b87be47b45df919f1675))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa17ec2fd16c10e364da8de70be617dc1bc943f1b710bf64da8de7113617cc2fb838b071a36e412b82fd221a444468a8dd31b3a348c4218d67289233e414d808b27cd210e0478842871b26d46f3838d06f2353c0eb81cb03c2359c6c28d1501b252e4678d20d196f205c0fb489b80a2014c65b4197936a17c40cb889b004201b454189910266348a44dc1970fbe527450a8b6115a60f4c5da8bea8fbf44ac63c4197803226d437f85f10bee1ba41b38369164a49fca4e8c792f2a4bf200cc5f30bee0b4c12b8019080a5c3c6de401985a6199c37f819700320f34bb785f30bee095c2f88c6d0fbe36541ef92552da1065e50c8a150319006616985f32e1e285450c85f30bee0b4c12b8db3032e0f444da86f10cba1bfc2f886550bea1ba46369725003200ccbd68ad311361b3c3b8847d24fe18d46ca822105362d84678836b01ee05a4a764019832e0f4400c889b8be631ccb9285f118da1f0463c889b10c1233e8f08a5080335c942f98c730be231b42fb82d304ae36cc4da86f10cba1bfc32a86e90ee2294446e88cf2f5a2b4c93f930f0d9e18d46ca8b6105360dac67880f700315eb637f8840832f199c37f85f70bea0f340cb8193143228540194cb79a9e0de46dc4bd597aa32da42ac73b0d2e0fd442a57ab810602141d557a9810602141d1554d8ce61c3caa69298aeb3059cbac57a782de1db41d5577f8be617dca1b577b8be617d422b85c508a95d8e0c695b2a8c351846905725ab9e31dab87c7df16494d2e38a972497975dec6ed4bb58cce1bfcbbf4bab83be0f323efc7df173526d64da8c64974319743338655063e0c1407886ce936b26d49a5876b0ede17cc2fb827904a62e8432e866706061b2ca2b94931ccd2e864da934b0ed617cc2fb827904a619743338ba10d960c140f38e6697434d2c3b5876f28ae074c7334b3397d60fd45cd49b598ca4d2c59983a10ed61dbc2f985f704f2094c2f88655164a5d8ca2b8dcb08f61b2cbd38bcb136e26d45da808712de14745d5970f17415d8e9a583a10ed6197432a97630d9e03ecb5997a8aec74d2c1d0876b0caa5d8c07c949d2f5328649e14b338bea17c4a8d934b0ed61dbc2f985f704f2094c1d181671b965ea4bd3946316655ea69a5876f0ed617d42f8951b28c62ed2bd3c5f30fbd4d2e2f982790be24d2ab5ad30f2d6a4f5abd2c47d2f415e8e13c976aaf4309dc93c579f8be217dcbb6579d9b4e33bc2528da2af3735fc14c8d84af3331e4bcbd66517d55e5650c803f0cce1bfc2fb85f528920f345f583d715a604bc0568032af27197432a876b0d9d5e4667c8e09094a383ab92c6732e49518ea318d40af1f33b46bf829b1af958be2fb85f500e658babc6d30f2f1721f448b90bca2572d8450a865d0cca1bfc32a966507b22fac8958ad2af1335f46c083431b095e1e1e783f0af0b36746e9829b19f133d66e78d99053633d26cbc26304ca365abc1c6f10dd21b1c3b852078be217dc020826f240e08cabc0c5f30bea157422b577f831a0f32bbed4911b0938fe71f8e33094a33fabbdcd270a763752bbcc22115a55dde0da84c6aeeb36bc6ef829b1a115dce0dd8366838b1bc437e86ff0dee1ba40e581c51e395dc61f38be4aedf17c42fb82b32edb09bc11956e39b0e33ec6b580df02a65b8aa5ac115296932be6578c60aed711ec93c576981be5d9e0a981f6995f05d465757658906121c606576381f24a5a900c47924014036806905305363b0abb0c17518c15d7e826900905363afaabcc6532af15d763ea91d4a8271cac38595cb234e504abadd5cb0ea55d661ae83a2aeaf18cc31a8086a15742c485584cd1df15d563a3852b2e895a76249969caea701b4038913b0b495d468ea8be4a39f1a8c02a804f0912473aba7c6992dd95d3635387452c1146968da91a4ae9711bc23c84f4ae9346d4b3990f8a9eb0104a7a574788de4ddc2ae802f08a55d1602880550af1485690a80c0aba3061c87f55c18336574437a87012b8127864f089e5010d09261bc8248aa7b0154a9e574183224332b9ed6970cc24ff2910c26524415cde3cf8926ae57487c2ca572987ae09fc1fc97118d361b5a862c69304fe19f48625707a35e1b7c8e152eb87fa4baab70d3f312215a7635684fe8c23465c46f8610a2b34564493567388da115a8aec73922b9586e1dd87810cca1264b0d561f8f02587c2dd562187761e0429585c70e8e5884b4b46e38a461cd437141258a6214cc32c8124acdf1cecb4e52898a4a4a22b20d66f09fd56de24a80cd09fd4f8e488878c90bf217c1dc52798be617c431b50d9a4f224423cfc941261d1b5e3cf93e30dae43629f1d1630da21e7a99bc73727c54bc634096b291a705cc469527f84e608ca36dc33505220f3a2d6c3bb06da0da413892ae8b5746bc85d85ad0b56191c36d9162a2bb1a548ae52618e66503a85cc4870b590b8617090b8a3bf02540194cd78ce64cda662c78125e11c96ae58cd70afa3312391c3bb008200fc1b5471f8a2a519a307c185249d16be1dd8077008200fc03a95b6824b12642468124894f5c1c5ca43bb894e0eec30785af15f21c92253c5af0c1e129c39186e50e3e502497a471f8e460eec30785af2d5622f438f918f8c2630ba38fc7230e3e316257cc7ab2e911c7e25386ed2ba2129c37297430b5e183c1dd85810e4a1c8c38286eb02ea) (ReplayFast.packedGroup 6 0x4140d38def02aa211409387ff10ba04842f8912f228a37546e0912306f20dd46aa81cb1c45339604680e1014d21160d38def0b170d1ca328da2820f041c0d08d86820f041c06c8d1703ba38e2083c1a71bde055408381f6821309944224107834e37bc67285e70bf6368ca32833b034e37bc09085e719ca17ec6d1912f1baa099440d88591032489c0aa8037024e04b41ce8397000a042408387310e161f6c47b858b11a324143a745fb9036216440c8825244e055401b8263068e55bc093839d072e00140088109020e1cc438587db0446089c3f0867711a217ea0d3ce3b0d8e069a5d0c1ab1c112e0604580a6936b0b2c1f8489b8d9a38ea422c6cb1ba9069e09080370dfa1bfc2fb85f523fe5dfc6e0804b2892069c6ea825d108a361c0a989b51c462e8416b8d17009e380c5c0803d0126226c0194b819c062114bbf8dc1034e375412e804b23fe00dc67d8b812dc5380e0d38dd52efe370401b804b289209744228d8702a647fc4da8e2317420b5c0ed8d16974347fc92049b584ba012c16a9240908b069c6ea884528922c147018b81292e26d25c0c5f10bee0a5c14d8b811b45069e42288252efe3704a248b0526f2345c0d38cfb01162e846c380a7052e5e7cab48da297434de468b81a719f6022c422977f1b82512402591ff1c6a2c1401b81531742368caa2825b0fb6206c3f882b9818214140fc41a7a6f2345c13a977f1b82512402591ff006e17c42fb933f01ea368c12d96350572069c1928d6b05a6023c0d98d8702a61f6c3f880beac6b17dc2f8933f1b4621149138e09069206a40da8d6b1b0e34560828d14a6f32114a249227009e4de46d196351b0e054cb68803d012645b408081bd1c125c3e1a48126ada300dcbbf8dc128924de46d1825b23fe012cb1a8d8702a61f6c40d913f19f54de60278275108a2c142f885f70082513c119933f06760a5c67d9379292e052c6b594b51aa958d642288252efe37046d181b519f655a60db8e09053e527aa24ce352407038c0738cfb036a361a8ffc45d24052116bbf8844936b06846b54845824200dc6e0804b108a35540a591ff136a1f5ca248e3501c658d467d5449908a35540819449100a11e423695691c6d58d637f85f10bee03a40738dd51b0e09d499f81b302d6446aa24c8451aaa201408186f10dfe1bdc2f986e9289238dca348f332ad3534c71949b588ba480c4da944984f21dbcbb549b588ba1bc437f86f70be61ba471b846328d226d2901c5f10be6480c71a53e781ae56aa9a9c1cb1b0d480e2348e370ede4dca422c8451c46079471c484582c637041f988450fbe0b5468b8dd501de480c00c827505a60fcc94b83a307ba3012901c8e12b9121166e088451b7a375412e92031c6a03a418a52038d8e38ea8ffc25d1b7a37528a7d7811c6544be37f86e92ede0da47ae512b83663822701c1b519f536f63648e3a9a2b054c0934ba1af3e0a5c05349b59e6638ca474c29f268122ee12f837904891f7e2f985f705a60b7c12b8dc08e47314c1108ac686230564072956906210e3606c80e51a210bf64fd930f12690636136976a819719743338302803306341c6801907e619743338b2505fa032c181c04f00a60c2a17ec65d0cce17cc8888f5d0605032e065838d0fbe2e6c00c86670be219542f985f711760dd43918d9d1b7244bc17e4723871a1c8c0c68b250196199c32a83f1063647fa45dc0cb071a1f7c391818d00320fcc59289b51bce0fc418d912a8e4700641f986670dfe453a0c6cb9b00320fcc33386ff07ea2fac50c8a1503190e365cd801907e626d433386ff0e460e341fa8beb143206360c683ce871b2c9400c83f30cba199c2f9838d22220c0c18d979e871b26d437f86e92ee60daa065cb9b00320fcc4da865d0cce1bfc2f885f70dd252741c688bb17d60fd4065872314325c94592819724fe0c0c185836b01de0222065c5f7293a17c411b80cb003122ee2fb949d0be200641f9838d11d208dc065cb9b136a0bf4065438d8f825c92065cd9906ea065c6ca40898de21ba43b881692ead00665cd972500322c94065838d011228645d086c911752e862f88c6d071a31e4065808907a22fac1968861122243dc1db827f06362b4a45dc65500d234545d086f10dd226d43b886fd0dfe1bdc9e18d2502d2063445d81bd1e3934562f985f704d2094a4c7d35300a6197433383fd24064d4a065cd150cba199c06581970609032e0448d150dfe26d46de898f16c2380c333865d1c7a17dc2fa80cb025e00ca9a9c6ff2ec5263e391898e9c0726d437f86e906d6199c32e8e3d0dfa1bfc2f985f70bea44441b183050606032c0f081db26a536f61c68c791b7a0cec3898775065202241e885f10be631cc6368beb0ce621841f18919122e0bf44a0884d1c064b4204dc03f0bee17d404d810f006544ae32e8667032e0c0a6dec3af06760e3404483f10ef60ca41e885e70be217cc63c8c7318da1c4c39d867310c2246448b8941109a23e46de82191c0717fc1a78539188136f6333865523fd36ce1968d4f84fe58d268ac01916490e3604483ed0719226e0f0811e871b02241f3949d0be22d845f58c6d2d6a2b4a0cbc5f30bee50fa044c019032e022470142fd96c25de46364089936a379c44d86ff0dd20e346a782fd0e460da408681cb03c245b46c28d1501120564421c0d919e2)) (q (ReplayFast.packedGroup 6 0x212e2048067110a4dd422146c19a061a0c681884b0cfe346c6a48f6d00963d3c69b8d030cfe43547a48d271d06129449d829b0d823d4a6a4c6bf1a0534de3428d029a4f340c34280471d96340c32d86531aba356c9db87609a373d8c686c46b2d45340e0238ecb00963d3c4258d5d1ab6343468d82f905fe03246814d1b9a1a01f40258f4f1096187412a4d0d9096012c7a7861d1096012c7a78d0d1aba011c7658d111ab657a42784d1181a600ac014809d013e44dcb0184549a1b011c765804b1e9e212c6ae8d5b05f20bfc2788d03a99e19ba680c193066e56ca67fc0f108da1384a6384548c3f0bbc27894bd0c3e3cda679c035008e51ea3b3c76726925342675c14d2755339e1c792be908b42642669092834f004420c9462814b1cac38893650ea1017e26e9012802f005c0dc80170352005c08786fd0dfe047c02f80a51a1a037406d8ce71b1102960da801680bf00f42fb85f51089005e087805f002210643338655034e038400b8ceb19d2065c6798dd71afe35246ed8549036206dc6938bcb059a040c9d780a515bd33ce3658cea99d31bc437e8ce90ae933ae0d380d701c6043c6c48d1b03a2393a00bc017034e038c675945b1c9d005e00b81a701ae038c6758d1b021e362432e866503a213d200bcceb034e038c0708dd901ae346c0878d8901aa11f444d804f02da005c677c277010d005e32e8667002e034ca498e4e99d7069c07080d708f233ac3658d11224605b437886fd03a215e42ce4ceb834e03840878ce79afe1b346c841a7834e33fc0878ced1a0a516c0e88ce701ba34040cb8ce988da51a2656c29705a60c920d3c10f19da34140d381d119cd069e0d38ceb1a06043c67680db19e633a402f81b719f232b419d83491eba33ba681c0dd1a02043c67685450a92340c42ec16d057d069e08781b119d9043e08781a70d96523a0fdd52311fd069e08780e700be004420c85f10be617dc374803d267e38ec6d181bd1b4e013c049889b1c1e45b46e28101035235b471c81a703c244ac69b8e250ffe0d2442e81fb2942078c6f893a3290938e671d8da3009e00f40498e3922d944ae707803d034e5c3c69b512389c2404a871cbe507ee2e52809c5f30bea4d8271dc6cb021d38e637e86ff1c6d37be2048442871b581409b410f81ca039c37e86ff071a37bc6ec804f012600f48b6810f026a06a471bc1b9023d043e6a481e3021e1bfc37486f10dfa587c25e8761293a170a71ac0df01324c84a844cfb88c2451a096d5fd0259004667d8010913b438ca5247eb902e07e2288c7eb113a1442719d5470fad388ebbf8dc29c1304143ee4e0384f22dba0d3c051034d37be07280df19e535660ad814d1ab1370e026804b1b853756bb08c369b8305646fa4dbda43a52e26d1c0e729612dae630817516d5361e085947c9ad709e489c4d558dfa1bfc0e481c3023d34ce0a58cac9a2f052cb6f4cfb8be217d4a8d4cb786f226925e1c70f28211fb63f688948fbf201ca6941838e1e2f0a087c051022a38da084d33d014d032e06f922e8137042c09c40119c720044699803f0cca199c04d8051021a07640f1916d0372028204dcd55013604246b5409b9c720044699803f021e026c0c181df22da345c7118053019637043ef8ba18702255a084c0111a6606c40848d86908b013c96f458f900632da084c14d002234cc0dd81b91c1233ec06f81092932162e58294f8857f11e42ce422388f252520d3c10d22d9026e027809a832f17cc2fa967282130a5c14f829d1b465e7c6ea41078b1e572c2c940118022069c6f7812104ca098c6ea912f1b45004608381a71bde05540088d550206065c67d8223024e51240844223834e37bc2f885f706760d1c1a28da31c120afc11b41978022355408181071c6a069c6f7815501c60424093833b0b15042608180491c6a069c6f78155006e17cc2fa87f70ffa200c8a3845d08c238cc22b854502760de40cb4011820e38d40d38def02aa00dc0288109108a1ff49018dbd1a2e011c3eb88251c06368c1a394d1024e35ac0808011044638dc67d829f174138de2fb85f5007a477a701c1071c6a480c08481a71bde05546de8d17108a1ff409086ff0dd2380c19d8369024e04140d58d6a9c07069c090912f1baa011c6f78155006e17c42fb9145046e370414b94589b7b21143fe8051034e37bc0aa8dbd1b460104a5a8d6b020a049c19d94649b7b21143fe8dbd1baa041c71a9203021201440d38def02aa00dc1a394d1024e35ac0028011296a1f5c01e882519f60a6c1114dbd834e37bc090912f1b4653440ea8d6a908b041ca248844913709a41779012908b00dc0838e350212069c6f78155228e012c6e081a71bde17c442291451b460d1c4bd484582421bfc2f986e922220daa084c45d08d211848a78e36820f041c6b58105034e37bc0aa88450676049c3ff885d02421bfc374836b021217cc9d991111b8252841bc8e231aaa4d4c0838d6b020a069c6f788450676048437f86e906d605540939227103244bc7014845820e35ac08281a71bde05544228127244e20646de8d871136380e6ea80e503ed36f66de8e031b46041c6b58105034e37bc0aa8845024e1ff43f48dd51c7633ec14d8ce49c7737547018da3020e35ac08281a71bde055442281270ffa20a471d8299225538ee9a08197832e3702701c1071ad6) (q (ReplayFast.packedGroup 6 0x21360b484750ede169241cc0df01ce3afa2a1c44126d114fe00d955104f24a4a29cc7070e2646ea1ffc0df2a110bf62338422846b006c37a87012e8a5b5c019422b82a204e2067c28f019e028203cc5430daa14fa03bc2c7059a083411a40759daa3ebc16b8fb480e7006c677406980364412021cfc11daa13347df40418036014491a403f8aba4ddc0178456807b0ddca52401d807612942329262803700f400d83ff12b626e401f801d00ea01dc1d5403f932a266c021803f00820d941e891dd137d0076034899b00861c3c4598a152276007442687bf0d0a1e942e7893513ce27b41eb916e80d300f44dc4043803601040218069273e27ea034c67f13f500f64a8801a803b00743df8068803725e44598a1500ee01d442883ad07fe01cc00d807913361dd4389895b140e00f44fd862313c2094450089950e5a00fc0218329071e08ac12190150a723c6a01eca0700ee01e42fc863713b226e450786c90d7a0bf401e80411071283e5b1899510c2496c9c149d98e8a19cc1ff895b0e264f1c35083f30f7217542e785d71b8a27624eac3f323d5266e00e8a0e90a3007450788b3142a18ac4fd884d003a1efc034868500ea01cc03b807914b22782426c01d116628544ea87bf10990bf649a978b05f900764cd8f631336214400e4b639e323fda4e6d0391d560a7c7fa499b87da00764cd83ff0036007403c89cd0d4e1d14a1787bd288e44042ea8452939b01dc4e68b6300f218da73bc71725ed27364cd87bb0e7e1c6c03b807507461dc403c87a50b39266e4598a14929b5ac48a98612908b211477648b3929a283c459899b00ea00fc01e804100ee27341e88299053a3d247b18e7712f20eb41a28e9a939b2d8c4fd899b139a01d4039807700f23c4c3e08a070e563d3c4bc83ad04423ef44dc83e71e2e2782789c99b139a1a6c78989791e920f844dc93f113293c4e5b189fb133601041108fff1e260f9c4dc4f13939a3ef43958733140e189c50048b393363ea41e88f5316c63d247b18ff1052e0ffc03a803f008201dc45989fb075a08847f783451e253c6601f804106860d1478c4ff7807e01047fd83491e513fc67d483d11ea63d244bc4fa9929a3ea45074fbd865646227d4cfa913362d8c14b83ff008222cc4bc89fb04423fc43ca8ff49f533d4c7a7c3ed1e913a0e1f38f62933725347a78a0f0d02266c7418934933727341fc8f4f129a3ea45078f4916c601d4039807700f225e44fd8a07065617a4384872b2cf2248c4f095b913353ea67a7894d141e3d8e340871b295d3d3e4a68f4f141d3d4e4a68a0e9e9f0fbc49a4f498d020eeca5788509a2f0f541fc8d169d07526c14389b89a931cd4a074d1785025c4236bc3d70dad25366a4894d1329296649f8934945f0fe4983494d87fe25344ad49cd87fe256a4a6ca59233e248c3e69265139a2754021862b0e221e1401e848d0d06131c03486cd0f0e4c0c4a683d12bc5273652c8a2f139a3d4a517d19f12461f3493287371d06345c2de8a2e9d07467c49187cd0c564f1433989fa9a2f24944628711071e5d6a52cca590e6e1c441ff895b13da25e41fd83292db125461dd895094b329641dd87370e220ffc01f804112b626e41fd967921d2248c1e8967494b30cb41fb87370e225b644f649cd845e281a4a7c3291be124fe2108992909b1a0c0344537ae6e47521ffc93f0a6e21346a483ff126a265452c89cd141e253c255c7370955296638a871113f62d8c50749cd909a14dc4d5c7c125e1267e9f988e6909b14dc4bc893f109a18ac4fd484d926a08844268a0f0b82352429b80410086275421087c12009213649a82210bd235241ff83d910c2246448b89111282213486989950e321ddc39b83290fc214e41a7499b8b7e27b24c9d0bd245a434a4a7c94f137125d60248d168b5f1c3c90745379a9226ac7a48f6307fe281c29b85af13265a9c48890bb2562266c01e80432bf25d3c4cf45af8a6e26ac7b18f490b5e5e344ba453787fe281c1178f4f1e92281c1ff872b135617a43bb8f6312f242f41ec838f065214da4d5cfa9122e23147a48a070e0e0ffc39587511d0625e45038041008616bc4d5867f273d26ae52c89ab024627327d4cf491ec619ec50387070f120f444288f491ec642f44bc4f63927e24d27a4ca0f1e923d8a48fc737123d3d8e2e089d49e2f01d401f804100f21694ae58f171ffa0d147fc4f49941e2d8c4fd8f49140d3d4e4bc8f4f8b5e26e27a4c93f126a352403b8075075600fc0208f4907da0d927a4c42100ee01d41d589790082010c1108ff71d070e3c4ca4e4f8906499a71dd74f0f9e4af271cd30f27a24e0a2d7c32f0b5d389686890df2e9d383e34c940e9be317a49114ddb8cfe18226ebc5850e5e1d4a6e2c9e7281a27b26d1c4a52a8935767d483491f790ffe1ff8d5d142935b60d590dc9abb100c47043c38e8e0f0a6adc44121510ffe1ff8a069a9f11048aa43ff87fe35244dc812313290ffe1ff8d4980f201d403b807313c10ffe6a483e7141e352450a83ff051a06ac1e786f52e8628541ff92ef1a9d352650a83ff25de0a341e592b5032235246a7cd4f2ec12536339867b1299353e4ca89ed12f2339c5034d498f7a283a69bc7072809349e33d8d4e8213022c06b81092b55346e98783d32d7d340e21090d296c71c845b1493b80a6013c33686610615) (ReplayFast.packedGroup 6 0x19e49ec91d6a61b18ac636530b83de07cc10081469be30f5c55b4cb1ac122a7a5bac32b1be12b965728b750e3232c21adc35b04614736085814d076247340fb527b853652628a6c477224f103c2194f91811a05da7bdc27504e20b1a650c3670662093a4f6c9ed29b922be0a88593115e08aa602c0e32a112fce1e693b50dfe0cdc9114bd18c8e190cb5d4bcf980a2bdc1fb8b069793542c2529398970b042c0bc4b838be21c743814b79a4f60d2a5a1d68306950e361a587a10f46230498c400d84ba4e543f880bf001600341c64b3782d254324f8c1ed0c3207aa466c26f06cd1e5e39b834b11821ddc29285a90c8e192c8b196eb124516ae23684e12ab90f962aa85d886970f942d583d1069624a48cb886726ba189cbb845ab86963d8c1f2456196822f944808b7886970d2c4948bb10f410f96494931d07ca246c3d087a3119a1b4431c878717a10f963138929119a24a43d18929123618e41f293130f410f964949197179d0d2e494931d232e246c1f288cd06962f443138c70869724a4466834b263a3d8c2b085c11791158698e930c87cb5aa431c93c48697158448d83d126060d2c0b98929263a465c433935d0f421e8c46687290e6a0f945c18be487cb4c742d39351239e47649a886830b562d0c3cb879507c916ae9a891cf0d061e0c34d9349224e1e5c1e086270a5e2cda2b0c91b07a24c0c494931d232e219c9ae918d119a15849908ba48ac32f943138bf286971494494891b0b4e16ac44f930b170a0f44981914d26a227c42b081ab037a06dc650834b0f4532863c185132bf21064008955b077e3dec7c885db0f421b4429e4561970a4c2c1f3914c87cb0f943c186a30912144c5318277064a01fc0779427256a2aac27c945d2ab60f042b049f18b4e4d443c1828d0d0627c4aad84890a2659c400849f1a642465c1f38525194227c439b8bcea6a30f9c2e15321a63a23341f39348a29b24a498e919717ca23345c1c62717052e169858929263a4c8498e918d0f46233431c914d26a22e147b18b82a6a31a6c3c1934926a20a347b18681174e449c5e4c623173e5cec5e453519ec62c0a9a4c62717a14c86494919726162f943c185a726421e8c31c86991ec6170c8a68b43154632841468bb52ab54c86494930da32e23345e6530b9252219c98589290f454c1e89d8c6084cf099cb0052f78a32519a977c09701714b9e30d9110a56b1224a1380ef218213e2956c7792db9122e2458416941b0de467549f9940a27e450687c11ec600d401b81bd256927e6956862b13f117fe01c803b0ce617fa971c73f0ee14b867428ec10a923aea96fc27107454b1639f955691bf245446f9108965b2cb4abb52bf87e64c1a95bc1112b85497e3ba852524be184a891c3fb22454ad60dd8e7ca55b00e401d954c80f300ec01b95cb00f1222e44590d28f1f0d3c3c782a48bff1c3c2ff52a397ae0f545a6529d821605da949c2d91f5d4a261bc932c91d7038412e88eb19c91156a4f834910521ff400e408984aa095c042803108a9006e00d8088a403006c900498f8036263a0e2c01b03892ed600d8bb4a483006cbab52398036588291ac01b2c3523c600d88f0a45b006ca9e43c580360f128ecc01b23b1488e00d92e6a42f006ca10520b8036574a901c01b27e947fe00d9688a3f7006cb1251f5803658728bcc01b22f1479e00d920a8313006c0c451df80365552216c01b0859477600d9562a377006c8fd519b803650720c5c01b0315462600d9450a2ef006c9e55175803645da80dc01b203545b600d92e2a2bb006c9a8452d803614b2297c01b0a5d3c7600d8f1c9caf006c72b51538036485a47ec01b11f9453e00d919aa28b006c8ba5139803645b2490c01b1241449600d9124a253006c894511d80364472019c01b0065021e00d8086a247090c89151379d660a6c7ff512b80361bec19b8335050e4b9a891d15d11be149a86fc6990e6a1e7486f90e4a22b006c23c91e6a20b053c09b450f88d2143a874c6732e4133ee0268cfaa1b31de494449ed870227b230fc89b0c3d33ae0858cea9b7f00e46df50d18cea584a84cc7152e392ebe0ba8baea1271de4ada50158e2248e2802c71123e93c663878f189fef1e0c9514d1b84fe346a38fc4890e3d13a635884e89fe30fd4b37401d829600727f7c105294d37be22f8dee819f1254067403f88de00fa7dfc25b2a810f0e2e383c29f7b1734b7b4faf81b252e27d4c4012b813d9e2e5969c9ea70eec9564f4f87764a727a4c3bb27990d9e1dd836686db0eec1b6436987760da2393c3bb0e4d1b0602486c09e37171cbaa46058776181278cc77525893c5e3bc92e09e271cccb5b4a4987762922776c7752c1925163bb894491af1c5c46b4e9b8e264ada719c70d2619371601d94e49b7b006c23e8277242d00760818126801f1294ab987e70152000c007801c99f7039c67d4cef894a0ffa5b1d0d9241d296600d941e942b1d24b044a0f8ca6196427c4a078e8615d2500c05500a214acab349fb9ece13347b647678c4e4442279c2070ecd13ae27984eb0cdd27b616a825d27290dae1dd836a93cf445408349d98776445a4dcc01b2a05266e01a8e32932b03646de497982aa037c2fd913e92b71fcc44080c1001e110a4a8c26105aa550249ac40908be109a459c26b02ce0d541d1485188ca00ec07381590fad)))) (q (q (ReplayFast.packedGroup 6 0x516c20a436386c60b2a167c6550cce0b3a7a1c2ab057a19ba77ecefd1e854156237845885830ab41604fb5868e36fa66dc5e90bd6336a7d6c3d9157d3e9e48b92d118bd3d5e5a283d9156d3c2e7ab905507024042161c2c32a853c2632c96069e0b054c8e54aa1954230ba6aecd5d1e0a3c241a18f0a9eef5d9c8a080989e0f3ddc7838fb51f4e13cc7d64e0982a63822a94c271075939ee01b803b006a39ea7a1cf431df6053c784552386ee33aaa87c08f19e1543608f9138938b17d44e24ec980923b22a81c6ad09f613dc2488456a9db1f64a67c6af249152a62c7946a9dfb054c77e413d829a04f40fb548da44e2064bb35289868e4a22764c04b008e3b227d5c05304d2021a6aecd5d068a0d1c7d554058de6535a9c5c5db209d4aee07180d71de54a4601b948c9ef7039c7bd4f4382aa054c0a58f4297033afc5c08ef29daf52a4053808b1ddd3b4e02794049d2b3e247558cef20853a46a7680b89ce3014c043439986f20e62736ce6d1da6035c7484e6b9ce23a5407180dd1cd53a5674a80d71dad39c606f80e701b239c277ec159029a3bf2931c04f01d6021a7bdc0d91de53bfe137827506d50476239811c9cdb037c06c8e6c9cd32f945ec891517b9047607b811c9cbb1aacb044d8f82a6363a728c4bb295938c6138836c93db05344f64e1b81b603847354e05820604ea6fdc2d9299d363e0ab814b1e8933c667880c09ae705340ad8efe823b53b408e412d82a604b26a9c37901ca33aa69fc8192ed1214691388509a0f2f3c592400982a6026470487fd001221e42114b7d8fce042c403946a967b1da4a9346f982ca168a32fc65f1aa639a232fc65f1b1e39442ed8e5c8ddf00ec931465f8cbe394437c86ef1c0a397424e81a1036206d40db8d731a7e341c70d810502ae038c04680a90fce1feca5381271bf60cec0b58e3107451be63c086690cae1df4bbb85c28ddf05b4a86465f967a598c3be877f0f86197c5be86f90dde5d1433486571aa615bc31392410c2e4aec702c7810efa170a59ec1b116fa1be43779745036a080c59e80870df21bbc23e84710add2cf61e886fb0cd6195c71883691c0a4e2c59e4e3187a21bec1388f7b06da2cf2702c3d10cd6195c16686fb06d22cf26a9c77f0efa1da43e14b09893a544a32fc6690cbe1be437784fb0392073c2b98545161238c46a981b71c0a1dfc3be87c30eda06c46f68d31068a34ca584c6692522197c27d91b50392073c0e195030efe543c5848b9aaa1f1dfc3c18beaaa071be437785730af607d43c18e2b0bc235cc46381b72176386c8ea83b117c92df637c86ef02c205b42b94b098efe0fd45924afd95fa2df41fd8b0895fb0fdc1fc8afc8f5b1eb43e154e78caa199426354e5899a54ec3fa8deea9bb038c3e587db241a1f9ca7f85050151533e14e810886b30eec1ac8702a98f0ad4aec54bd8416450aa5ace8f04be3a4aa58d3870171528e9c78934a8270594916486d84c654a2224c54929a64e7422447ffabfe0ec43ff886d07b50e5e0a58377007a528c1cb52c9a59200ca767c52528250e4e2928b78870b0e4c1c281510ea53256018942c801b0b5c0064bf1811a022c7674bc985b20e040064ba3992a2fc45938ff11745287650e853b0016004c5e454af8f62074c3d954a19d82129484f549f9dc61334823549b9cea133475d4f359d8e133479a513784c609947fa400f88ca003a7f5c1b71ec527364e68feb226d525e35685d108991dce2c287732dd1523e38a95b8a90b2f44b3e547d8cf609f43ba84870d3a51f446a88bf1232470c36a92dca8fb1b7c369940a928b1a6433c83d704fe167c3c686d9128a2462a3dc04f0ec2024ca34d145082e00ca923c529248e5ba2477c74511dd519e3899190a8b305ac07d89b88d170a0c2f8868b0cdd51463138b1e8daf09fc36b5337a1ee42ec19683f7266d0d5e1dd8356a89319ecb9452d5a5aa467a1f5c7bd07d550be39a87a0a403013c90042af855e361e1068230915f042c2348d870a6b572c45744158cca197427c440f8b8614d420a81b9081e131aa10c4cd2a761fd42224bc581ee11cca8743538c0e0d4c8a6870285e3082c178805308ee181c86a834d228a539a304c16d0b39083e2f886092c2a00b41078bc4a5e700b40138294927308846e6893925e5507e358960ea2ab16d40f448a9888223dc45491548427084c12943399e660ce422b4bb78e6e1ccc39a8bb6a83b07a40f680d10bb13e762ed8f9ca81f176c79c540581de021a9facfc520d6176c83353f39e723c442ed8f3ca7e3181c9ee4afb87f22bea9ecc3f70f2d4e6e029826d010d3ac6839965120f12f1e110921091175ac4210888a95bf14a42928ade96ff1c5438c8b76967f4e6c8584b0b8e7a1aa257dc3f715f5194e14d8eb08607196c329830295ff2bfc6038bc707ea2cfa57fcaff16160fec5bf4aff87f20fdc57f52438cee490a19cc02f00620ce29e8c085010216729e6d1af23ad4f2e93f8366a76718fc36a85a88adb1a8c2b653ab92521f4487553a38e260f54b84539fa91207a29ccc33104654de686c88bca46b125c91a49138bc6244c3c653778b9a485a9bac07b0745064e19b819307914d76385975aa6a70e3c3988752a423108490892f28dc71c6419586e2a69339f42528f389fab3a5c7ea84a51fc14c8628c831f01924c6650786cea627) (q (ReplayFast.packedGroup 6 0x24e46044b73adae284a5b8c3570b32165c91e8b732cc22dc28efc31d063e021a5b8c5970b3248f43a183d10af630fc5ed8c3513ca4d7c5b88321184214041f88ac30d46174c1dd94490cbe2c5406891deacc3165c2cc8357247a2dcc1e896d12cc20c843158a13137a5b5e4af8a5d13f95b4618e831f010e189c50989ef2c6a280ab30c3570b32165cb3056c58c4e2f9291ec7430b922804190923c96e72dcc6205661acae03e4039806f0649595e2cc8597228206ac2028cae86430c841918086a47b14ac91e83f08eb3153c3ac56258b8e44ea1abc3572773175489d523da46a0bd2642c6790a0a244a1abc3570f06321429585c90336443e50091750eb132161ab8c85247a0f9c9dc910ea7671e349d9878aa21f2e2c61a8c21187e443c66e8b15181e0fecb7e53b987a24d7e61a917f187d48f61ab83e7190a0d5c91e935f27722e446138c1518c6443c3888b6316354ee61ab8c85247a4d7c1e892610c4e443c9dc87112606244485d962518262e3c5b18b18ac4b4a948ea8c18a7732e6462c8c1d16460fec5a1535f99ba49865c48c2f25a6309291ec35707c648f2669ccd318b23154b709302a47b0d5c91e8c84a02b4054564867b18c548f6313869907a248f41ef8cd2a47b316462a9625158d334e30988bd1182246c9818b9918e22d7c39b85eb06524362642cc4106ae0f9c5b9c57b18f2598462d4aef890e1dec1f683ef0b822dcc577862b190a09fc669867d247a490a8e0c4af0d9d33763b48a6292df333c66e871512dd463e9dc86ce9e132184339909312312f1e1cf808692df14948e0861286af2f1c1ab868107da0fbc3e085bf0c4e06ac0db85c10c5625bc6b68c21186a2f6c5a88ac31876303c61c827f248619f4b2b4d6d8eee15ec7848d6d0a4a5d942d488c1235e24a446391d50bba30642828c2a9e13314460a925d18b935b65ef8ac718aa304c6298c2504fe1a4c9af496f8b321a8c2e9896f0d9e18d4920920100a207aa1abcbc707a20d5c6b68f09187d45fe8be917f0f153c263158627187230ec339870f0d2649821abc7430b2e1e0429585c9030e2804b4d81bd246a0fc47848627121a15e41ab87589adb0f446b68c6317c21c44b848b909adb1da41e88d6d18b22f7c3889709171d35b61e88d6d24fa4c0c3998911235e189c2e1861314c630aa6b6ce1116860d2c60e88c114c6463a5e3c57b188235b41f683ef0b7e2d8456985c118b61c6460f862b0a4a2f1c6364d6d98ca31041e8857b18f24c0c48c88892cc2316c2de8d6d183e30c4b58930cacc30f449818911235e245c45187110a4a184c29e8c3108324a94b308c1ead7f469c46356bb8a3a4902b5cc6731a2d5ade3398aca90bf05cc42f4f138a4a3c4aab6c62b2ada4902665c94121a52dc62ee96b7118e1b5436891a695db5cdc8cb4993ad722dc4576899319955ae6292853d113e228c8d789170c26218464f56b7ad8a1772a59d4b318c94cf6aa2933d27cd5a8e2449666ad3b123c0695689a1ba170a17ac52b2d350ba617482f50cdd5a0e028814503c2395aa10d6670b85350e1a38ff486af05141ab42d59a860b5416c8ee0872f40d47aa8f25072e40f2334c4612841195e32b8669098d31fe630817518fd341e87f90dd0932034a599cbcf1666341aa77c40908be111a1abc35729dd3ed67808f591eca3d2c7a884651f6959d606f94a8ace74d6c73e495b91fe256c4044d6d9ada170a885d4390fb6442c3e587f110fe03046f78eeeace307dc9adc8171032200c582935b027152a60a6810b295159be58283fea8d7042ca35562789125c02b12c7330b3d44ae37f912a801f038c00741c5839e0712287c5db0a1d525e3bc962690db055443652f78d464bda9a2c0f927d14c863529320a473096c9a2512d813a44b220ac4152c4938160a58e04a3f71244a4b4d7382a635ca112c25b044924ae351892a86b709c41ad4f1b9e3648e27d4c5cf1f510ae606c82b8805b00b48fd49f5806e27d24cdc0df133506263368188ac6b1ccc93e51df89ee58d427d805523bd59163a39644995f07a42ac81ee975f31845d78caeacc740f47aa8377206958d627b89cf2c4b199432e84faac43174c27b561d91fe586e4019615902e5d9a5c2c08f170955de35896b92aed44b617c912c9cdf036406f8e6e9d1b0a6414e8e8cac2709bc9cc8238ac1f1c6c3cc560781ba03a4771400dac0e0032b06c0e101c64132b01c26304be3fb27d2d603204d39b6131825f1f49386e70d8e6cac13054c0a68f00ac0f3dbc816837920cd361e6c3866eac0b036406f8e74ac070de47b456018e3606ac3cc4fb39f8a3d1c1bc8fb2a99f47aca6755fd8422093a0bec1f702fa0ffaaf1c4892aed40566318c2718a2405461b55d98dd21bfc37e8f1c9c37039470d55d38d1e0b32ae0c14d02b23d62006d04d205a419c7b78ef301b6053c00655b587020de482f55ab9ec23d441ba8f58ab1b20440bc556f95920f645ab556984ca472aab3c45f2395558e5a48b51168a048c5ae44c1ab1a1302aaec5b50b8555560dc94e6a863123c0505399a7320da2964d43103264b229ccd39906c94bd697a8c3eaa1b1bfc37e950caa9b0a144905547a3ba0da2253c4a71875550e397872d189155066919478aa7b01c4036859ca8b70cc41b54a378912124c2e1458b8b16029a15dc2bb146d450613b8ed2882b) (ReplayFast.packedGroup 6 0x1cdcaa743078d560c1a5ffcc3317fe312aac1cb8f186a048c62b50f1918224a4ba74cc387ee2e22476c5e911d92eee6618bbb194d0936145824c99bf0eecac14cc1a1e2330466f52a1a542303a3a7c7070e9d560e5e38770aadb058c9df554f8e562ee2aa6c52326c5552e39a873918e5543e1fb8b8e89ab0b7c26a4cb3996608bc5d952f5a5ea31d29b1c77b06561c649b154e78f9e4c92a42c72b2cf14d2e9a58c9ea8d305cc05d813503e55176388871316a13c262f48f08a863331c5de8a511671508eafc90c11255476637a8770931f263c1fe970d12764762680c98f1a020ff48dc86db0932125c49d8032a793066c90bd423242d4ee60f3837ca6bf0cb478c421f851a087a99dc73d065a23e2991c6a5063656c227fc291066a085a0cbc65d032e13fa648cc870b123242184c0d706113c366b98d8f1e194c46b0280d71db946fe01a8265053a46fa97cc20d0c09498615d86c505d20c9291ec0110832539a90dd21b0b125ce290dd6ad1965322e6458585190d2826504858513d133266268bdd07aa2d4a64accc9187d083e64a820e9f3b3e747bf51c59d2e176c75f51bf81d246aa8decb3f1fcd05fe0828fef07621fdc407817e8c5b18bc3168086a33b0834bb64005800600140bc518f811a023c73a518988ee4e6a8bec7650eb61c0a887c157024d4436082954b2bfd442ea6382b50052560a862c1052a96345281bc781092655345a5501581ea3d0c9774ffd86ee4412739c08f011a39ca7f9c0e701ca41227f6d17906d1320e3398c829f4f09741308fec9bf30ad4b0946539bf23ff432990369e3b0d14b814ea981ce33aa74ec14d03ed391eab892f88ebf1fec094468b8d621a2a3abc75f0eae1c0a712c7d121c937e66fc8ea9053e3fca6fcc29d05323a72678c0d919e136d65db87a09b5b1c44387871316d936365db92e49adb11cc23684169a3b19ecb5b40978cde025cb3f424d849a0c12682c7072621338639593c90ea1335662e8c3708423052669c5e90ef60cacae690d2999f2b0c5658421157d2dd63bd8b74999b33346198589189532d62c48e2499532d548eb8b4c8e4b1c9465485850afa32d2666c5850afa30f2664cac307ae2f6a5e3c3a1178d328e1d0839f1933147428d80869877020c99d4c09850a00ca603c781237d2fee06c950e97db03dc9774bd5a2fa50425e0c57d1de90f76ad181df07b92dce319956c96e3318c5f083d516ad2786796905d068e400235cc6b913c12d2e342919c961f0ff49014aef8cb219843674aed81e212bcb8680d281ff147407f4abdae4a2f7c5c7822f18ad1d263a49718956b3b1c16b8f2094bb0d1c14d8ab494af1494a4249e18d8619ba4c9c6a309fd26466668bc1199d25e623c955e92d32e241c78b4e863b2f5467042f58d06463a039c0730be20c7417a85c1009e01440db879507da194400b85f7293a01bc11987430dfa5d14035805500a6165ca2e85450ba6577c3b78efd12d125be52b8a8b084228924b4c011007637f47238d1d1caa580c22f84cd22151d66332918921fd0d5e6d68d051a7a37e44bc8d8c863b06f40d582f50f2a06dc0dd80730cba19542cc87430b2e0c7431a8356863b1bf437f86f70dd232bcb418f1c85eb01cc33282f506390d5e8a092010d9d0c76039831d0cba596c00c85f30b2e51741e89351037a57e43ac431da77201cc00c859728ba19942f886550b320f440db85c30356508418e851d00de26f4b6a835713c25b445b943578cba199c71e8404863b165c039945d0cca19542cc85c32d76508217ac5c905e901ce03985bf00e658941ab83e3063a30dc18e80732c4a1d0c29583571e9e16f43158c63077b2b245ab8c15127e31721abc5970b320d5c18e8969077a30da4b4c3d106360c844b4862b152226f45498a5d15150ef618e80730e860fc41dd8cc5064e0ef45f08ac929661532039c07307ce0c7461b831d13ee0c7462885970b320d5c1908073063a0f7c92283d10a4a0ef43888db515922d5c5c893230c4e0ca47d343bd863a318a039c31d186e0ef403983ef0baa174c2e0862b0c4e0c746b68c07199232645778cd4877b16642cb835707a201cc18e85d307790c7e8f2954e80e706ac1ab81b70b32165c8a0831d0e9a4c1c0f5805100e60c7c5874939809e015427b43bd93ee0c8480a431d877a0f9c18e43bd863a0ef40c8852b0f06172488743c18a4a46f21dfc3370782488a1dec31d248a06dc18e818506ae16642cb83bd228232ba1dec3bd063a0efc3c183d126a2556c31387598eb24d7c610475987be0f446699260877b0c741df83bd0b2e16641ab83df07c606143c183d10af64d440de955b0c56189c8e2910d042e31045bf893908321d648a0943103d601442a9855d028a51a249cc99312de328a18ed3b9063a0fbc5b8431d96e216fc1ab8b71063a24e40db85990b2e45041f681ab0c4e18ac65783f313212a6e24190c493232b0c5a88c3b15da30e249cc357036e16642cb9141035632bc49c8051243601ca49cc35716e206dc2cc8597228206ac2e0862b0c4e0c740f585d31ad90c765b883ef18820d5c5b88abd0d020c342cc8597161e0c7418f808712a609fc04389530046009438d83d107da17044c895bd147224e454d4b0f86ae06dcb2b4abd861a16642cb89bd157a01cc18f8b0f04fa0fb455e8bfb07a22d2c2e0862b17da))) (q (ReplayFast.packedGroup 6 0x361467c8d9d1ba636e4233829b009623aa0d3c017034a1dac0d39457136a1bfc32a86e90f32005ca4586f10022106433284c70dfa17c42f985f70b8625bc9f5961f025e50dc72b81e3140926d60dd801686b736ac2ed8da6834f06e400bc76b002e1954b0085f1143a1b2c00b81a90cce19542fb81ab059a49fc70f81851b31005e00b8f63002e1e5473380170b8228743ca86cb08f652742fb835b07da06f4aaf89b5143a1bc43658ddf023e09e46a0847b1a761bdc28c84dd00823904aec8053002200ec4ef8d0f0fae489c0d3937f1abd26d66c38d4a802f287400b81bf097a170c50e80f70dfa2874b779414802f2874365876b002d047e0878d7f01c233b200bc1bd143a34ec23d8d411bbe09e4730811f0b7a14745318041002e33a48098e411c461bc413c865d0be617dc73385d90f66094c20089df136a0cec0d3929091e710042ec411f8de21ba450e847b1cc209e46ef8d41037a34ec33286fd0cce1bfc2e1961f2ef6557c7118e410142386c08f801100760144bbf88f31cae277c4da81010fae0ceca1d411f8dfe1bf408f962f2dde352aa40d55d035248f250eca1d0022106433286552902521ca2b81a9098e1f04aae4dcf8022106433286551b9d520650e8011083219942f886550352131c66a4a1d943a1daca2b48f387be23ca6acd4b719d92876bc9874d0cce1bfc2f885f7143a52041e68d59037e4cfc1b687c116e12876bc9874d0cce1bfc2f886550bee28741e6960f1ab22dc41b6933f037d52ae2f88cd50021520600884190cca17c432a966719a9513e0878d8901d235fa4dac6670caa513c4da4e419c820042a30c1a9098e51e2502cb2d140a370400b8e4d24494fae0b3944aa44b004401d87d727ee2c146c48d632a6233b26e0cdaf04b6372a6c2cd8502b638526ccc6ff06da199c32a82c91141365e4de897d07aa284a6acc0111c2a34b4a408d66916b34ec3a680110076451c9fb88b51b164f2c9124d459a8a365c1308d98965b35645964d479a8e37046c54d19809a011c68c4e618be217dca3283e924fd3936008846508ce393269dcd3b295528760de80111cc2119c3a680111cc239546a08a1d1a114f2e008841928c1373e3ca94209b2b1bfc2f885f7293a1e549e54d4782ba056c6c04d459b2e373a596cd8b02a23512502c04b0092351a4efc26104ba3652358c6b11659025e161809680f3281403c89dea7770ad49f452498d024faa6a5c65d0caa50543674adb8cba195456d4c8580e201bc93c4af395e636040a78d4495e705340ac8d4a95d350d41b54adbaf461b3a56cc6a524912b5e35093a095ab2b5c2c28ad515d2321456c4ad795e62b6c6428ad695df1234577538fa7764e3c27e47e5899a1f92b90d08b0bb6423a713ce2718595c5e35b9716ab5756ac1bb9720a8b71dfc35091c18d0647043374cb38ad650d25fcccb317f13246b3f945b0529322e6458c90a85b19fca1646f988fa1be27cecf9d1f41488e014801f004e0a24911575588da5492adad0212b6a3d825dcc57d17715d3e239851eae8b09b4afe53a1a7421b3a720c45f08ce39029a3c72b268e1d4a4e7c279139d2f2606d8bc8ae733fa4b925735806e00ec79857298e861c6cb0780730ee15c861c09016ad035aec82f53eda7da2d325d5c0e72a7d0f1e5d583c6a0330fec58a4f5bae4a595c4b496812d753d3663a8b5f071e2e62785cf4d1e163d6c1bc9018ae3b58149888e96ae2b5c5482642d585aa40f480782df1dc547168e28ec0ae33022ca6f5715a08e3b8c82194e51f1124be32d892ea7df4fbc87f90dd15df50545774d43872e350c792569d88c6119c84a4f4d9e160ddc1ba8f4cac570844b15507b8c3a095a7f4c72b2e69363e38085749ae70984132825d1fd134de69b907a858b35cc6c742b185620b143374307ab660a34180830704255a3e019852d2e2945762b8805522b93c366108c0f188230d48c18c3e9df72bdcb478b20939f050c1d1455b8ab6273a6c7cd8f1e1a054477d4fd1ad3a3f7c2338fd0ad3b11a42328fd28823185cb4e84c700fe1042b88c25704aa00a403e80d2ad3b5954b4e84c6ae1f034c14a84f0ae1b2f6461696bd17115c262cc8597010d5adeb5b8ad2ae03176c45756f7850a14b2b75c25d228d56665f3838f16f54fb660d838f170d25a64b48c2ca6eb10044704d8780fa4dd203bc68f00ed1a269ee82730d12361a9e4c16f0b394eae4a788bc854b088433b82a4a1e343c4309488da1ca22344845077880a42424c9c5cd09264fb435193c913261bf41e2866e9a03066c6804fc7a75644226a7c7391a9d322e2be8c8a9a6f41dc2ed8fc6920b455c69b89050c7e56629bcd3790c2508264608208863f0fe418f8b68adc747548848c2aadbf30c42208c728e3b1c7463c564b8802502437a964a9e2f14a478b53538e1a4d4ab6ece9b1631462e3bb869b04fa462a3f2c4610fc94a6e94d8924adb303448a556d78336466a6a1cd432069264e027805513255b462e695ccad9f14a42928c32ad772d4461e838f17155ab6b568b10ad6f2adc1fd8aaead5b307c1fd8b86ad0717ac34b92acacc300c422b56138e6a584ab2bcb55171e0e3c62b554f8e6a553a4a7c73d129d1c7659183fb1731083e38e820eac271a6c1fd832925a25b3a965c67b2595580e33c8abea6634cc4992931b15ad57360cd920aaa9f) (q (ReplayFast.packedGroup 6 0x17c42fb8007293a1704498805f000e0066a4e801a800f34ec087805f002e004420c86ff0d8e3934a279481059e0da4a328d231a8a00645b5800729220d6c0e28d6f053204145e589830fb90b3e2f880170be65eac9b9410f80be2ed400b85f115b6197432a86cf2ed609cc69186ff06d21ba43cc8011116a12f4a3c405f80be1e5433386ff0caa1b1c6e785b5037a06dc73082cb021e0dac00b86670dfe1eb4bc3410f9cc2005c36380110832199432a966707a21bc432e94710f5a1f0c19d93fd2d2252ac08786670caa0b2c00b8d8b2f1e2b520e2d4831a41017e32e86550d9e017c0de81b7023e005c69d865d0caa1b3cbb5827304b20634008803b1c82370c6ef97752355069e00b81672b91065e45083568037005c37f85f10bee49fc1b6947080331bfc1b5944d059d003e008841928c6004472a8d091b82003a00bc1c50ed2005c0cb81b10cba199c37f85f10caa1ba400c801b0f3206840da83cd137a069c1b48a8328ee1b2c6918e3d131625dc4c6893312aa0cb41fa870f082b0f5c69341c5882a1b1c0e244158cce005c0db86ff03420f340da81b1038a065c2f8841506d21b24541947706ae1f0445044158ed6071637886e90ee2069e00b86670caa06dc0d881b500321b2c16686ff032e01bc2fb85f1046601b488d40198cce005c0d086ff036e0f3432a86e90f3206d437e81970de2014c32e8665247a170ca5785bb0032074ca498bcf1c5d065e0cb8769034e005c0d8801b0dfe0da40da9477176a1954374879912f1069e00b81a701f6006c33386550dd205ac0cb84790eda021c5e388fd0f3209c45da8414832f005c0d3801b03ea1d34008865d176a06840d881b5032e07140c590132bd6390400c8e5b1c3238a469e8e431ae20ec40ab853b020a22c45fb8bef1f8e4eba20ac2c912f1069e00d86ff034e005c0d88369036a48f4008946511d50d5e37f836928ee48f400884191ba634b46ce8cf92f2229746f341a78ed61bc43748017003619543cc86fd0dfe06840d881b5247a170cb0f818b8de21bdc0c541978de2199433385f71a6a44e4a86901b1aaa07340cb418b83a20734aec401b836e005e00b876906ae1ecc2f885f7034e1bfc0c58367267e1ba4365923d06d2006c32a8799002e19940d2953d21fe170a0c5c01b002e0084ae187b31eba069c36580170036013c20a83571a4626044c4818b12fe004420c86650caa131c02289b883171ecc36585051ca9006e3d981a7002e11f41ab801b0dfe0da41b38169240d006e3d986e9034e1b2c1ab86550f32005c00884190cca062ca1384c700364f0c0b280af035254320c5c7b31eba1ba40d386cb06ae19543cc80170be617dc2fa87590b3205a42e196ff031621b23acc6e9002e11f41ab86550f3216743ac85c2930f5a24aef489b9c3e35041a48dae8f67005c3b48357034e199c32a87b3113612f416686ff0be217dc374879924fe0d9c4ef81a5130d277e37f83670caa199c1668d23139a2aca4dcc1a910a1261e1e689799142387a3d9c0170ed21eca4a4c0110be2333a498c369046e5502475c5f12a811ece3d983570caa1ba43cc80170ede004433386ff0be219542fb81a5079a06e4166927f06ce22846ce8dd319f20a6c66747b386ae005c00886ff0be21dbc1b494652a81179e906953a86af06ec00b8769002e24c403984790de219741ab92130f6606ac0de81e711d50d5e0d38017126201cc73081bd035600643bb84790bce23ac1ab897909c616f42ec4931834e005c3b48949035624c24a4c65d0caa44bc3674931834e005c3b4889b0be617d403996ff10db21b442848eb8de21bdc2ce953d02ca5762428c0111b2239546d78d411aee37f4131885129a1226e00b87690cba195436741a78ede005e00b81a5034d005e00b9783113522d6333865505923664bc28ab29137005c44d86ff06d2519469181a70022106433285f10caa518244dc1ab034f005cbc180170dd21bc43b886c9034d21b668c889b1b85069e72686670dfe21b400b8d470be219542fb944f116a5df40d382cd1ab249fc1b3858b1b123604bc48d7d2f3635fc49891be8b1735bc1ad808d053e162a0d3c1b9034d22d600b886d289e39340d38d470022106433386ff0be219542fb955503720b3493f83671a8a48944a48a23130e33d4bce83432f2121b60dd81a7802e1ba43788771034e1b1c47588b4821f043c43648eb8dd21bc400b86c90ee1001e72680110076043ca418d6f06b6041409387fd244e20a400382631a51001e00387d6916b393400b86ff06d25194691944f1a8a0b3c475898711690b3e6c58d211ac64f2c16748eba89e21b6a4197031add069e00b9783034d0b3e4c189f4834f1ba437880170ee21e540de8e610d92005c37f836b1a8e00443338655289e0b2c6a282cf1ab2069c6c493cb001d069e0088419034e520c6b7835b28da1294a688dd90ffa1fa493d42cfa89e004420c86650caa131c72685f1116a29544a48a8f1512288c49f8986834f3514726874d0022520c6b7835b001214ec6fa94d1276221b200bc017034a1dac00b81a70372522c0dd82cf0cce1bfc1e681670caa1ba43cc86cb2efe047c6ef89b51b96277c47589b9025e2282475c04b002200ec0288055165a39048e58d6319da3a344754a0597c22b241eb8c62937326e40788e56936b004401d8e151ace) (ReplayFast.packedGroup 6 0x1eec38d877f0b8233142ea85cf199e441c343863107da0fbc107928f138a10ba667ccc5186e17042e78c51182a5cec62e4cc5986e05d49834cab82ea31843dd890f8802243a26ac73909a932961f78f6299431d0c4284c8983760daa269c0d901ce134a63fc52b246a43fa456cc89183630445c385bf1826303c38587350eee31fc7678a5706e20dcc1a588ad232532265c38f6307da0f9c2df8b4d17ae303c60a93d9182523deac3933727c5223e39596c9263918f634d934689ab11042f5877b0a52121c47b919527c2223c26a863c8bc323043e888ad28be17842ee8ea9238d0cc62be940684530cc41144c85a6f63282640d1eb03ca4a32604c9bd14260f5c49b466bac86541c22b42358cda19ac3328215046a406cb4781652cd52a3e5478b14980f0a246044bf783d607b420180d297e71c1ca014bef97be0f5c5634bed8cf6580a5e8d72717d52f2e4978304801f022c0074bb5877656a25b5c4a718dd2d2e17486ce965b558c594c3d516f511368a7844d0065288e39b869b14452bce80c8b8a93db19fc4f64aedaa1e2f7a56dc523279d0d5e1ab884095ab560c5ef4a8f960e2bdc0918b20845308a41b34a8987be3d4a52ecc73264e2e6a52ac737170d1bf63a1852d0df9288e1fd91ac943b2f5c9508c1a93eb090c5c449ed84f6199a423c265108e0e6a003c0072445277e00397169373001c8e049b5800e516a344c0070d11156e003855a9327001cb8742b1800e0ac24c6c0072ad9260e00390149303001c81b4979800e49824bbc00722f90d66003835892ab001caf84757800e1d5a4a4c0071e8524ce0038bec8d73001c35c4931800e301a485c007169523f60038aec812f001c04b43bf800e0efa174c00705d10aee00382ba91d7001c9df42c3800e0b0a160c007058122d600394b085e3001c1784353800e0d4a458c00725dd226e00392b689d7001c275486d800e3fda1a6c007069921460038cc49097001c8dc47b3800e4482016c00700591eb600392fa8f33001c88f4759800e5672381c0071e6d1bfe003955a8dfb001c7a744e5800e139237bc00729a9046e003811a89e3001c2784361800e0d82378c007284915960038564822f001c08b46e9800e4e9a36bc007276d1aae00393868223001c088466f800e459a333c0070cdd199600387028cbb1d0c66f46558c2645c48c646539c4e2e22322c409088d17de58c83fb171d17d60158031092e24822f9d32526064c6c64045f198ea2e64b5e8be886c71a14141831b06c64bf22c5c16706be47422b7c6990d262ca228ac67d2d19144637691d8801f119400744c184e608c218fc69b063d12ce38b8cd2889312cc260440f8f06264a1ccc0a32621005e0a78016870b165cb34435b81ca27b21abc68522550936355824c86230a9c8ce42cf8076212a166c04729b90a6639883848227044c20741c582b6279a0c6c18d2cf9069e28a92b4832f1e0c5f9418d8c8a2f420c5c71124bd047e1328310821f118c22440198cf61b5a00bc25f0731004638a9210801f129407185112a15001e00380171909001e32a86e9001e001c0dd8197000e1b2c00781b9021d001e00781b10022003c00380170caa1ba402f81bb0f321b1ca438dd48023003c0d88011021e1b1c00c410f8dfe1ba437e80070de2003c0d2961f247a170a00cc0110cce195400781bb059a17dc2f8927f002e2ed40d2865d0dfe2b6c3678367031a088c08740118372003e32a86e90022003c00c81b7032d006608f800f0022001c37886fd0dfe1ba4365923d0342006208fc1b50023001c007811f002e004420c86f10cba199437e85f32f4a1b2cbd09487247a11c46308175195631fc2b784f51c7e32942208c88823f001c00781bd0be217dc99f86ff06da005cbd286c90d96521c44d8b6a8033587c2e1400f801e001c00886670dfe17c432a85f70d8e047c5da81a7059a48f493f836d00321bfc2fb85f10cce1954166927f06da062a0d3c11f000e1bc437e86670dfe17c42fb86e90352587c0d3927f293a46c42e141a7823e17c400886ff06da069c2e08019803255020d3c11f0dfe0db433386550592001c5da818b9142386208fc00f0d8e001c33286fd2d36373a007ce67000f001c365800f036a06c40d0818a801f001c08f800f0caa1ba40cbc6c90f31047e08f800f000e005c00884192f4a1b24a2b81970372555463f946f1ca9065e00b86ff225e0da46918b6a823f001c00781a70be217dc08f933f290206fa08fc01704ea1bfc374890a801f001c00781bb2ede06ac00b97a50d92515cbb08a5510a1003e0de800703765dfcbb780172f4a1b2469d800e803703f423c91ba800f001c0dd801b0caa1ba43cc81b10372047c2e081a5293a005c00885f10bee49fc36381971b2a51e488b8cd52f122bcc02f977d0b1635620cbc01702ce4f5200dc0070362001c00b801b00bf11f4a4a401b800e006c5da86670caa06e416681a5002e1bfc2f885f724fe017cbd1818d06ce043e45089b480bf197432a86cf00221064aaa86670caa06e416685f70be249fc0d28017002219943e185c312923354b4b8ccd0ca5006e0dd8007802e001c23e92c324f1001e00886670dfe17c432a85f700be043c5da8007036a0b3400d85c1003224c200dc6670caa0b3400d85f70cce195416685f10dfe0da411b86c7032d001e02f80110dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127412b42459aee3d5482981c703a640f40e88ee3001205b41cb830901f60912184d053038e07441cb8009061201544784309a0a6074482696071aee3d540e38f890216074c81e8ee3208e5c5445d84610612256c4048f251ffa10de4269034872f11e423a846f2e290c263f9888129fe54ec6f78eab209a089482142459ce2021c807830105be2e8209ed00f06020b7c4b24009848a04f40048f891b120e2412c905303b209cc6a1424580123e240d9c1df20a504f65b780099b12002409e8fbb1aee3d540d88244827b06cc24e8d8902b204f41848eaa827b00246c4813d1eaa06e4122c081010a3c942d293d10a8a01cc6be8d32827b002409e855d27a100260d9849d1b120964828815d048a3d546bb8fbb072e002475543979aee3eec184d57107fd002624e84bd098606e4826904328523c94073903f001109166c4905102ba06cc24e825900920c247dd8437160a0ffc7558397048a20221cbcd8902160e5a21bcd89021620141cbd10506f209b480743098216095c402899a84af2c1440881b51d56551477181cf0a05091625e84c3209a2eac82141b3a0a609141848eab03663eec09e82590b56078c8268f5504ae54e2122c1b31f760c2475580df006a36240ac82592872472c7718fbb00fa021489f8bfb10321324582851f048a0ffa184c1b31f7636241c4825920a606e43ff81bd1e4a40e41a29703072e03640f38ee2836736246bb84371eaa0c2477181cf207a3ff440292271022140c75581b3035a40e47f78f248a0740f46bb8f55011a208a184cd891aee3d540a784370712096403e8085036a3aac82981d3207a598c7fe8309100a20242648b0519e6147caa282458a06413209ec6011f76242c09e8f89011a00d46c490470c023eec6bb8f550216359c40488051022053c122862f01ae3b8c0e7903d10473354411462f809a09648a3846308be4144821862f2c91359e6bb8f5513373ff481e81d320a51806037807d010209646c49047048a1804755804d0c5a266c231845f20a25924821499b81be00d40ac91ca8c0318047aa8d89027a3e2412287ff82b206f40dc90391e4a0d14b8180d91ace3b8c14b81e10ffe40f2300d0471b1206f40dc90391e4a0d144cd8d32827b0b3c82381a9027a18047dd413d9d563d5406f905303be04f44cdc5450a924f44828413d9b123d541c4966302790b3e0ec9052848b411c0268d8904b209147558035059e3eec6bb8f55029e266c826960d08c2451c3e58601101248347c4953b02163b8c7fe81cf2079266e6c482cf1f7635dc7aa814f048a3aac01a849d208e12dc821845f081218047c4810b1336035c77181cf207a3ff44028875084635fc0d894289aff020404286350b49266e22f804d04b2451c40494d3027241442a293d08c03071c82942cf848a3aac01a849d208e01346c4825902b2037c167904d096e410c22f899b1f1206947828f24859f411c0268461133618047c4920d059e53fc285cd7f1dc50b3e6bf949e848b127425e84c3209a410c1678fbb048a09cc7fa42cfa08e36246bb8f55029e22ec167850b2c0d22eea4f850b83a2414a122d047007611940268d8904b2020403e808502b2039c3e5882d2736403c10382cf0992527ca4482d304890b3e0268465007609643e5887f1b8a020404295050a160b3cb9142459b12096445d82451eaa0dd40f0903c9b1309e481a4d8583463e22112cbc50d4608926c0cf891aff077482944379aee3d540858103086e3e226bec345207135de0e690528bef17dc62d4d718aa60d826b7c47b27350e5640d83952e55359e06f80d91d561d847714b6f834a3e22248c57b1e4a040c0739597102e48bca60920d0a8a1524a148491208d242e0da8eaa904706dc81c44bb810a096422984070ddd1246a5f92751dc6581c264934e886f067479242c389ba49d2158c16f0ede549a12bc46908c211948289047208613bc2aa9274844b378c07b84bb08e6359c1128491295a06f49c44225897611cc21b8de301ee12ec2398d6712160a141618ff5056240e43ac84c9052e17e4311862f04ae403c1128823105248343fe8d6f16de498c0288ee31eaa115479281ad03463eec7c480d9269d35be6f180f7097611cc6b381491bc60b0c7fa82b1207206e479283492bfe06a47c44d67916219fcac24d638eb21d826afc685000d35660819385068e42d26aac27922392e0695d8b8125763b5a585cc1918aa319c62485e91615352e7729065099a41824fdc9fb1d95351ea078f3c9a8b176c8344d2d87c634b40c293b49a83484c89a859b237934f606f80d71db534ee95d88b89a5b0f8c0c48287230e1e0c4ef4d2996c22d148cf89230f9a16f45a68d27a8ba483a691c4012ac53486afa92489a331a043de96b29a1f1cdc9724d098cf233e66d6878894fb29f453f8a5322b2465a67aca3914d22a1cb9d8a9c94cf27f44f789e52e76275a422c84514ce14ec77a4ced81ea4eea674c08f0206205c40c920d1006203c91394b911fe05dc00e937f0e7a553266ac3b12539334e0858381026d0b36045804701be00d416693f6999f0b64421489d87022274a6f450788fa021c13c8506998b3db48328379205532ae77083791d9918c63888630990b13749b049c584d2321221ec43d103d1c6e3ba92ca8d0f01446d84631890e0f02107cc37195630dc0ba8c610e7e) (ReplayFast.packedGroup 6 0x3b8c0d9800920a2059c7aa8549208e12f42d541fd81823b8c004905102ce3d5482981dd1f12030c7dd81b9092106ce004905101863eec0b38f55029a06cc401881703fa0304771824f0366202444080eb044a16ac82190471bde1324a0a424f801241440618fbb02ce3d541228f892e0212f482642458182142a0d9c1671eaa030c1228fba826f059c7aa80c31f76201409b81b3048b23fca358d851e4906ce4028245207a059c7aa81b30702403c09b8819001241440618fbb029a03047718de30a92414c82384ef29120be417f824f03fb413407381fc849f1aac2d541b381863eec0b38f5501823b8c09e8d80826f030c7dd8eab01be20640b38e9d1ea900260618fbb02ce3d540a68009103204dc89f8eaa826f030477180c31f76414c0f381671eaa07747c4810b029a002440281372cc640f4669900f01d644a2004c0090372002458280c11dc6030c7dd81b3209a414c0f3903d03ba3e2407381671eaa3a54a918436801320449138b0502ce3d540608ee301863eec0d9904d20a607747c4810b0af63c9404c8d150e320cec0048eab011a3014677923f02f100260618fbb01823b8c0d9904d20a607747c480e702ce3d540f3903d2a4640d40b780092f52498a0d9c0c31f76059c7aa80c11dc60024900816902de3c9481a8103048a40f401e88051006489c40b94a72ed206cc81c424581823b8c0f39052848303c42d584e10d0634420d9c1bd1d55059e0608ee303c6414a060c0c11f1206cc0608f8902ce0b3c7aa416781863eec0a680d903ee205c401813502ce03047c48009034a3c9408194fb294a0cec67e966282cf03047c480c31f760364828815b20a607647aa81670a8a069479282058b1e23fa0b3c0c11f12030c7dd81a91d56022c82981df207a07647aa85b520a2056c06c81a503563c9481c8103113a210c67894fb201e0b4c26483490bb23fd48f58266818309147aa80c31f76053406c8397018609147aa8fbb029a03640fb8167048a3d54085808f02ee0a045c282a10676030c7dd814d06120fcc12b80d9008e205c40c881b103a4834401882510b20304a35813d0d3a1cf4294832d040a1cf434e903505c60d7c12080391fe908160618fbb029a0b4c0048de11bba2834807915f049e4dec41e82051fea44dc47c82270e120e72150c0c31f7609147aa814d01b20e5c004825701863eec18482451eaa49ac81a816708e21a7408583f3011e03645c28177090e0a0416980c31f7600246f08ddd19d62834807915f2bfa4dec41d8ff521ae0e9c4df867105420f441a182c9156511c60618fbb048a3d540a68bfa872f2044a7c4245848a0c26061825702e602ec0f781e902ce40f416f900f05a60024a1a85d5049e1b6c599425781863eec06c8f25291a3c940618fbb02a62fec0618fbb1e4a0364bb381670d3a132479280c31f7602640b982571eaa041404780bb1bba205c40c880f160a05dc0bc85a70a4a0c241f981ef072e527c82694e3285208948e18eab117e0ffcaeb9498872f15a42ec927519024154a14430984ae3d54122903c84af3c9408280c31f76054c01b817302ce023c06c80470176377409a81e907e6095c40b8819103a4834401880f244e0304a35813d02ee1a7439e8ce9065a09041408fef05c5095e79280c31f76094606c976684831514264823f0482451c3e4845d0876101c2299046849705bcbd4859c82cf030c7dd8faf02ce3d540a6920d102e4f020b3c167048b079482941678496059c0618fbb1f5e483440b817301b202ec0f78245196604346f188b32b76158c4ec86648497030c7dd8faf241a205c06c8256835f0de409e416781863eec7d7920d102e09440618fbb01b23ebc0d7900f04963fd43f88309104e0e5c0b3833b268206e44e6416782ce00241d1439780125d62184d20d102e030c12b8fba8497030c7dd8faf241a205c06c824b04af5d9c792424b81863eec7d7920d102e0364125835f04a3565481a424b84963d541bc903502ce4b7a125c0c31f76057c96f8245a06a05640fb41afa01e030c7dd8faf241a205c06c81f701863eec7d787f1100e04f47aa88311f7e3fd40a981591e4a40d41af9116827b05349ab40c39aee3d5482981c703a2074c7c48ee3207a023c122900f0702030c3f887ef100e2044a528f2519aa06bc81c40c39aee3d5482981d1038e3e240e9903d027a0914807824b20a205b477182df06021514047800929724f9c06180d52c0e3aac916904d208e11e4a78844101e6189c4b5424b87023b8c16f854502a2152466990471016202441a87f329720184b03824b209a182cabf424580a60024478813d1aee3d5412290510a9211c48234245a0a6074c0e88009048a533c09e8545038e3e24771808f1aee3d54085847908de413482395772a7617643f785a72b190916029905303a23b8c0e38f8900120914828825704a2182c1cb847908ea11bc1844257a0a6071c0e986db20a6074c81e800904ae0952184d047209a410c2048668848b04f42a28d771eaa1524122904684af47ac599424588e241ec30e9660827b414c0e38f891aee3d54085824520a208ac402813d209a22bc0e88ee310121fcc04796070182141412b413da0a6074c81e81d11dc60c2428180530279140e23d8397801223c2184c47b20a6174c07d8d771eaa071c7c4810b048a414411588050a3e)) (q (ReplayFast.packedGroup 6 0x17346648c2f0b7a11c460e439d8732110cbcc81870b7a30744508a1308aa30bc61f8cb518ea1a641ce85011c222e6439b9163124e2224868849088ab1a143c0800713010e761cc839d0887173c89d92f4873b22841cc8781073a1a144988007050a284c21bc493030e1734490439d91420e641ce85bd185e110c22a83d10f0212a425689d1086d12b6336868526460c6c3e182c904e618ac9be8756886f0e641ce85bd086e30bc2218b23095a17242029088895b5e6461786991992149c4938893167613446358623154112a61cc85bd086e30bc0c3979921fe3324238d0df187d115622a852b073216f42cd8471185e30746648c3f114a12463158c6a88e314cc45085310a5654f423844558a6614ac298852107320e740c397991142115461785cd127211c6603893088ab332461f84550afa0ec47cd44558ef62d7c6648c3f06561cd4293857d0e32249472588f88887141421bc39918390e765f4839991421e046cb839d2f2e1a141cc85cb086d0e661cc83d517b60e641ea839d2f2e2dc45ec85bd2546110c5f3862b2c4a2f8c4528cc888870e641ea85bd25464af4ae58917118a4d4c5bd439d87320f541ce88a1052e1c4c5ec85bd25462dc416ec6790d321dd490789191222222444990bb21de36948c6879d02120b7436c960a873b365c2e68442873322845af8b49069a2d543c0839909261d6457a839d2cca0fe434d87a312461f342de8d272545110e45087810d0a10de003818713010e761cc834d16aa172c89d95628733558c1cc8b61069a5bd45aa4399969e0d345aa878116be22841e8879b0d322dc46948af50f661d6497e92a308fe028c33c85050952221c44490bb12321e74368920e869b0e645a78b4916be22841e8834d2cca460c34c8b4d2ca62bd41fc96a916a10d365af834d16a60e743d2439996be2d24a2e8b510732599491d8b4487330e641cec7bf2ac50e663568b5116be2dc48f98b530afa494c1cc81f50a02175c6a043998bba23249188b50869b121c5b888f51182246c94c8b59061218ac5ae4309890e23d445e82f9918a1c1c8ab42e385021352167cc6916b20e3c5c942a1ae423f32133c8bf124e438212bc73d1e31093e237952c844b0d2468a41b38c0e45341ac4167821a051cac08d70823b047477481b702ce39d408e8ee904ae3b9c0288ecd00da01bc76e8399029a07dc40c83a32eb2489c19d801d1d8d059e08e81bd1dd1047608e8edd036a047476e81b11cea095c77380531dc20144766806d1d8e099c76f816725be014476680531dc23b1c1338edf0046009403780711a3e0cec00e87fd0fd206cc1198431052e127405592bb01c212b400486bb069906ce76380511d9a014c77082670c0e3b7a0b3c0511d9a014c7708e7504ce3b7c08e8edd00aa3bc4011806f1dde117c20481b30676007411287fd052e0a7443c8233001217e40b384248367014476680531dc2099c76f81b31505089602a8ef11dde117c0288ecd029639d412b801d0fee1ff4400887f0fd221e445b8b81044a3bdc2a4853b271e164432285fd1269089602a8ef10812117c0288ecd0296040c12b8ee700da08949d7849d29d213241278442844b095c1128ee684cf0a7c22a41b39dde0144766814b0206047476e82571dce015477880710bf206cc29d8ef70ede0b420d9d4a30251047602a8ef100a63b84011806f04ce047476f823115060a5c2fc81b31cea194476386071dde1024150825d272e00240b3c4a502cd0a8602a8ef11dde117c0288ecd04ae3b9c11293a88367099c08e8edf00de008c11880531dc202dc15a800904ba039416780511d9a053402a8ef1287200dc0d995671ddd06ce0128071085d04760288ecd029a015477880531dc201b4037803904b60a8477782e303723b1c22a81b3052e1ff408e8cfb1de50b8e0298ee104ce01447668e75053e11543288ec68543014c770825b00720144766814d00aa3bc4a1c845f054239d4b02829f0fae11545828ec72932069476842a185420b3e0dc8ec68543014c770825b00720144766814d00aa3bc4036806b00de01c422a81b3052e1ff47488cfb097a3bca133c0531dc20144766806d00d601bc03882671d8e0a84b0280e51ef600241678edf08aa0a5c25e8e90859f007c25e94c685430cec0288ecd04ce3b1c00e87fd10f21fa49138037029a095c77380551de20094a1c82a11dbe0b3c3eb93811dde0b8c2fc822512690b8e0298ee104ba0024011806f04664cfc14b8e750d962e02167c0551de2009422f93811ddd0a8619d80511d9a099c763801d0ffa20a401b814d00aa3bc40298ee100da01bca1c825b040e23a41138cfb228e39d42fc8ef308be55ac777426786760144766814d04ae3b9c02a8ef100a63b84012807106be3b7c13381b91cea0a7c4748dbf104e117c3f38eef2a5602aa133c1b92c09095e029805119562662127c5450a923bdc3b794f0848b1b2c00442258a760ac477b41fd8d7625e20d9c3490039059e3658ef2826f18acb2840c3a77a4d3a060c61509da4e42004c0c11dc636040608ee303fa41340618fbb03663aac06f8137160a002482881671eaa053408583ff093a16ac823858f29a507f60d98137160a002482881671eaa030477180c31f7609147c48e952e0215142a49053297e411a0d9c00920a2030c7dd81b3209a176c0fe41b38182) (q (ReplayFast.packedGroup 6 0x1c0cc823502461c1c196878517da175c89d84d50de61d1c17283f5192a597a144c007033208d4383832d17da175c89d87752c9e58dc2018ae701a2110c37287450d9a567c8da950309ee13a423587872222376c48b8b0b25fe5b3cac142358332175c89d800718362b3c1eb9331122243dc4df8b212c9e58dc3798c4b2dde4c4c62b41998f0a135455d85d722762f9c5eb8199000e2f8495e8919107e08d45ee95072c6e0fcc583827d05120be45f2869725ad0be62eb913b16550a265eb852b17be4a945ed423585122f5a0ccc5d72276066426a82352a0e535c394809717da0be45f38be117ba16145f942f9812e175c11a94d70de6541c89d800705f2306c5678c4b07ae09fc989933118ae244424985bb21ee234a17cc097046a0c3438382f90887175c068968504da53b217cc007065a175c04b8bed046a535c37995070332135489d82e505f20fd4b2f42e597da36a455784a904fe124c42f85ba812f175c11a94d70e521bccb2195070332135489d800717d230746318c75189a31c41728b2301a2025cb778c5885cb1a5c12182e514a108d60cc84d50bae44ec11a92f4883f1d840e781db037d08d60cc85d709aa08d489d800705f22f5c5f38be1257a245c46287312366325217cc5d72276001c1eb8acf02462b0a11ac40307e6066426a85d72276001c11a8b2316422c1c5578bed0e0e36ca11ac5d7227608d420f82f91ba9107e0cc84d508850be60cc84d50bae44ec00382f9137e479448e8a1d257a1e4461e42f9846a066426a82f921b62f7217cc4d50bae2f5c89d8be705134af417c8916846b066426a85d72276001c11a828926624bd2144c4d5000e244487b89bf17d22f5c3118be325622f6a11acdff046a2fa45eb8be717ca2aec5ef8bed09064af42f5869704fa461211ac9bf10ca47948f0891d14a231c49928c6e83331ef42eb86ad0f6e10041f98d2107a22b9c8f9928d2276001c2df83ed041e166c5ff8ad50332120c50e4199874a23d445f88c323c247946668a8f2ac629442b0838f20d1025e2c291d7117a46bc45588c72c8e4da2003c0071732025c2eb87bd15cd02ce55584890d5a1dfc3db8a6323e609dc99c89492845025e2eb913b03321ca43a380970f7a348435687b707e610041e880b316f62a3c5c68b95171617ac291936307da2d120ccc5d7000e511c5cc413fabca4aa2059c5d7251a1ef404bcb99000f1e140038af70bae44ec5cb8b910f0a100c8db809709aa2e34068914b16f637c438380d1229602cc09ec917118a455a059c707246e430c55c40978f0a001cb1b8af6800f2e2c2eb913b2ec2066436380070332025ca8387470bae44ec26a86ad0efe47ec05995cb172d02ce49c8673278a24644a085ff122e228c1f985f90e4e1c4416980b3027a08d42448495051204fc33242898a4214f42108b8681670b4c05985f90ce60fcc3938711146e08d649c86e709f615442ad80cd027f142c1938b2d2cbe2dea059c9390ce64f1448b88a30bf21c440598a370dce13eca2180cd039e076c0f08f4521fe15cc248852105121bfc34195f906fe1504b3f94210372357499640b3946e562a04bc2d3000e06642eb913b0ce61c44356877f0b3602ccbb093c51232245c48d894111461f442ff80970fb21b1c09e85e5146e17e426486e709f6510c0e781db03c23f4c7e88f451efa1084085823501d2143444c8807027e529499742358d923eda09ec5f9099228dc37384fb046a510c0ed81e101ce3dc47cf909d027a107c2108b0d101108d62fc86e709f6510c0ed81e1212e3e6c7b5841f0842012409e814d100a202458283ff1d7a08d434183338d0a1d8211ac6670d925d147f990492dd640a204bc0070ce6175c89d9761278a245c45180970a2613b204bc2d3000e066433985d722765d849e28917114602cc11a84910bae44ec2cd84d5012e0cccb4c44918e22170cb7785210a7a10845cf96a117390cce3bf848928461bfc341837f0922599c05780b7037232444508d36812f175c89d859b09aa1ab43bf86f50de65bbc2e1848928461a0c24896670372025c69b836d165908d62eb81a1036a508c2e190ed0ada1bcc0e796988333440437991f30bae4a3489d86ad0331001e2eb913b0d5a001c946910123e61bcc0ccd7612dde170ca118513036a3502059d5cb17723182003c4d516f6001c2eb913b09aa1ab43bf8b91172e2b544cc8b93092619fc33380b307e61ea474d95630776188c5ca85eb0e5a17f45c6885121fe14ac1998199046917f64cc87110eea148c99583270cca14c42998c07156e0f5c3d5923681675bc4b2640078e22175c89d84d50d5a1dfc5c88b971726572c00383f32c9a1ca491888d0800f19fc4cc8b971d36558c2fe854d156e02cc00392a9085a5a1c8ee45fd93321c4419386dd01662adc1eb96d3246d1646b57878a8a4f1a5c39d8243232a4b4421c883d2c81140e24485028a170eec8ee86648a071a3c33342898d1e199c14496f689db2e1c5c6922917150e1e0b981ee85cb0cb41fa828111ba238c86b87d310ae236c1729469070d135626a94090dea1004b2186ad2cb6175c244851312561a0c86081852cce0f2226acfa90b8512b65a98b8d071e312a254cb21162e2c449048b188923430425b962688e332241b3445b80aa17d422d439d8e3257b21cccb710732110cbcc839d0b92) (ReplayFast.packedGroup 6 0x13c08e8053008a014405e82db001a36fc77690091a760ad475f430987e6087402a804f0c4e0c2427b90ab0b12249c49189410f9a18ac521837d2532292a1bec5c11436456c51d43098f360c242e084fb0f3615ca184c309009e0154b4f84930c56299a184c0550c4e1e6c1f980510b12248c8bd830909f63d8c74183ef0c5616fc2a885d90e8601cc2ba852106fa286c3098a2086fb474c53e43098f361e1429385c2843b124410e878506121f0c1be85270b8615ce29383f30c4e1a0c8e78573016e171431584c708fe17443399299122242ec2c48a87149a401453445d180da01ac0378071153a29ec98a8a5a8b8b01b40358b728ae728642b989230b1347548c68a448ae727943e6871124624b744a345278b7a0fcc313862b0a4e17342e485890ae629145388a5f145a229454a4589949a29dc5348a39114a2a722b9d1d519ae24a452d8a2914863894537452795262a3461b8c830e2246621bec491043a0c241be81f50f0a1f0c29385c90ab727dc50c89eb250e2792293c627140627bc50c963513c90df63c287c30c4e5b540c38a0302e627bcbae8a18861312442e787bf09225d341be85d506122a7c5408a73148e5ba445f91e112290c26248821d06fa17544fb89ef13d60c244ee44edaa8626944d089af1352269c2208585248d0df610e84910ba2473c4f58a0b0e0e27bc8fe89d6843b13b4509849106fa0872281ca8713960fe44b3421d843a1d343de806d00e216942818055009e149c599893b2d3e16fc2ec4527843a1d343de806d00e21694281805500a617042df85d90d46149c39486212a85149e29396bd13a6271c4e5968b1381149e4db89a3134e5a2c4ce421d8e9a1ef403680710b4a140c03785410756156c2b08b33043a149c1b481b1034a5b5210ec74d1baa0fb410e456180a6013c352830a8ab71d3403680710b4a1ef428187bd009e014c2ad86c90601156e3a685c10cc628540378071003e008c0128b33052a149caf086368a070f9c28196c70a83015402886f51b1d140e2df8055009e17648fb866d2d3d0df63de83f306fa140c293c74d1baa08764f28589043a1cac3d08925118a26649a9897c843b08744db450387ce0fcc3a68dd500da01bc19783ab176a0da40d2924f2b420a34311852714d2297c4d192d512c50df624887bd0f2a15042df837d0bb2101402a8053009e1b24358437d8b7e17043a68dd506fa06e41f984050d4a0d8c50a85030aa329a450f8a5f138e250c54d8a528a8312443ca806d0f7a0084099837c8a4f223c50c437d80d6014c00f804f080a1a940e981df037e170405c89f306f9140e44789d3024626da276c49109da2a9c3df84fb94ca2ab43138aa30e662a4427d8a750a06473c5258c7b0b7a2a12281c6271546475449388890d261ccc51a91730c562a1454c85c52d62292a27dd1d5124a22ac3498055009e15f46a78a4b2d3e11fc2499267150913b63e08a0a89534e0c4cc4495915a28d2248c04f00aa13dc4ee849100aa013c24a97531de91256248849500aa01442bd857113d512564fb8055009e1efcba98ef50afa16145304491892a12a427684fb09222f54549854500da015402780710b3a2f045344491892a13b427d84a900da01c42488a770d0e169453490990c562a72248c49509da13ec254852714da293c248862724fa1ccc53844fb895229945568c7b0e6e26ca276c49509da2a1425484fb14c913b6036807109da1504343850314a515062768c37095201b402a804f00a201c45298a4f0b3a16f477a89fb143e152485144ed895201b402a804f00e213b427d852714d616745e0452780da2cf434344fb80da009403885bd085e13ec34385039402169227dc07100da167402a804f00a221140d881a503d513b62549761152629e45008a6d2212248c3e692650b7a2892274c7411cb912a6027805509ee277224ac04f00aa13dc4ee87c11baa124602a805100da01c42d28571009e3bd42358a610b0a293a235d5cb0afa29ca22bc97729e5110e0d0971a85f3476c3c642e58e7e1eec98042898a561e043a18b82846b025c20196d8842b066405985d70d5a1ec437996ef0b8506662eb809707de3482059c5d703321ef405941998bae24ac8e7809703320854afc842d2885085605b80968333025c05b85d7125657e4205846b0cd60fcc3bf86ad012e0854244866f0f5a44ec003819928364bd454795631d360ca48f18be4842b1dfc35680970a0609ec244866f0f5a175c89d80071e9a1dd477d85bd016e558c56a96bb28ba0664194838f2b321494a0d8c6f07ea149a0ccc5d7125657e4a11840b0c46546a04bc0970f7a066204bc0970bae02ce94680b28333025c2eb8aab019a24ac3bf86ff0d0646dc89d86ad0e3e13544c98031042a066411a92972f56298c33591c906fd08d6b3f8367037632420ccc4d50332025c28985d7155644ec1d283f1114208d4a6b81cf1baa166c69b4235812e46dc2eb8aab019a1dfc356871f12561a0c4c980310dfe44b497980070e8a02cc22b87a90106051c7854199812e175c55580cd12561dfc37f8683236e44ec356871f000e47cca83965b28361ef41f9912d132659fc10a819907e222841d292f5151e558c74d959917ca090c808419992560eec2ad837f08e1025e04b80070bae066419682350e0e048c14494d707e6105456142898512)))) (q (q (ReplayFast.packedGroup 6 0x13c038811d2116421c23080211e5e04cc24e8091085e420a010c0210676003410e908b00aa421c230804f023a0374029902100a23d8400780bd00da01ac022806f00e200dc0a5801d21221fdc3fe920d1106451c9a7850d04ba096c7ca96fd093a19e400496e71a0a1adc2da837d0c5629ea010c00d043a422c02a908708c2013c08e80dd00a640840288f61001e02f4022802300de008431186511e5e00dc0a580a50a1a1f9444b825d04b62c1400490032a8a08c415a8eb6814b01548438461009e047406e9091004202943f8934f1f2a5bf42da8a7f28ce2612052c67900a23d840a5803700a6408402287fb0fb600749bf825f0e2602943159199153d04ce06e850d112a225c9068b05269e55147ca81a31d6d008601280711506400c010843321050086029902104b600e402a9087009e04740288f61008a102401086511e5d024625281b91d6d008623080dd029625d403387e50e2222148c88444801f02f4006821d00da0154029804500420094027805100e2047450986812d66003c16d8133150610cc78a813b1ec2422c81090871e5e400c84180dd08c2040c0a5820704b610243ee80670fae1f943e38885093e10842518091088a5a3454e413b80aa013c09d830392765a7c4ee413b9426003c50c895f07f62662007c8e1001d02f605e800d0276284c7b181b703565b5209dc0bd0276284a05ec00d043a0c0c02a804f023a0c2424d90ab099201b403783a92e9a23842e783ab017a0dd424843a9809e015485584c90bb20144027818703d207d42ad4303aab2126c027811d00aa0c2416f90ab0b92257c991893b0606212c50c89ef0f0a30248bf4309a1161334843415d80d601bc10f85610649003e34082db00de01c40ae400d861227740068309075212a410e800f02765d343d28a75087e26ca007c21d0936003418483a909525d340079323194a0d065518971048626ca007c21d001a0c241d484a90d4201ac037800f0d0610f4367400f843a0ea431583f3001e28d4514893d0d025acc741897f2d6a2702007c06d00d601c40378e91004a10c40118233043a126c0068309075212a4ba680550042003c85290092136132c7298a99152a1a04b5985bf0c1a296c099898b14f63ce41a09378899710844a1806b00de10f4baf400f809e047402a84cd0a0a526c0079094895308745568a4d0d0204ec16d8a690c4e17047b18e83153a2a9451c83ef13a62a4c33a869512a61dec13f850511d90ea61d4862706120874254840313ba126c50189990486257a254c00d1431126e027811d00aa014c81384cd20590ea60068a19061208741d489dd00aa013c2e790aa875308743d2830913ba0874184806f00e25d3456b89eb07521274027806d00d6015402890ab03a6100c2d18fdd07560c94ae08297016e391c970449189da26c221fc04f023a01b402a805300a201bc1d580bd1f4a110450143a980de01c4ba68ad70d421dfc3ba806b003e009424d83a914e628f46088a710e0e120433c920f123257cc13d86670d0a10f6201832487535d340278055074e28c450d8a21145a1cbc8558441214a074c5128fdd0bb6491a1d3c01f004a126cba68055074e28fc53f8441214a141453c43a78d425d343bf920923fa475c5238a9f0da61c3c45f86951dda27b454b4309801a087402a804f12725a7c2498309074e175c8e78aa914722a1c90485d314ed0e9e006804f00aa5a7c24991cf0c5633d410e91028613013c02a969f0926283c184862b239e440c67a4309a39e01bc0388a1305b633d40aed74d0c6d003610e804f07e60154184800d12725a7c23f849302ba0e9c553931d124645ec54288f50ba629d21d3c3f3239e013c02a969f09261a8c1be804f00aa5a7c24991cf07e64c744eb916513dd0df65408a3122ca47543d087291961057602780552d3e124c8e78a0f05b6299a006c309001a277409dc21d0d025acc16d8a8300e20094219802100da04cc027811d00aa014c0228051027603742668f351ed2409c84a90070296040c232825b0fba14ec2d290a88277057409d42dbad66008c01291070e420fbc2e095bc82bb013c08e806d00aa01bc038869f142a0ea42d080bd074e42ba09dc06f00e218da006c309043a013c08e83f300a601444ee918d124a248c462800d02ba04ec16d837d099a3dbc816837913650df602a805300a23e944d942db8e561a643bb821d009e047402a805300a201bc038837d0c6e1d3c34f8a15074e13342348e45204e3e9412f89ad125a19cc16d43a780aa014c02890a51ede40b42a48cb685b7013c08e805500a6011402880dd099a132c7b490271f4a0e9c0a782db14550df603780710c1618da0aec3f3231a2494462869914161cac0ae870719c1057692b8a98801b284c3118a0306120034505413b8612282a006c3f3231a248c3e68925118a249c8f08309043a013c08e806b00de1c1c006815d02760b4c192800905ae18420aec69919c104ee10e923307e610f439986230bf2013c08e805111be207c3a78611099a10fc0ae8f6f09520de41be90092a3e426c09d8873126a4994212413b900620b49c9813a86fb53149ac8fbe801b0fcc8c68925118a003449340bda0ce1334831400d843a4c8c21e87070e6617ac8f08699009e04740288751103e1d3c3088389246605742668f6f06f2255c2548297043a) (q (ReplayFast.packedGroup 6 0x22b460f43eb994a0fbcb1d85bf0f7a563c0cc83eb2b121e942e08ad51a4628745ff87792d9e5d9447a88bd08565cecb828c68885730e44a78b8a827f17543a392a92bc204fca89842b0af25b6cb1e45518a0a1a6400f4541830e13ea048c3bb065e0244307453f8f764b12297c8c526a514b619683b68a4f1c1c482450b8bd219ccb8f400d801a142a22ac00d08a910de00684368a0f00342834503801a34b227dc00d18fd13de0068c06889b003422644ed801a1bf21abc00d06ad13a600685f4899700347f6401b801a006a259c00d0cb912a60068cde89470034a2c449f801a5c2224dc00d2d1d125600696d689230034ae6446b801a5b4222bc00d0c5910fe0068b0e887b00346514433801a2f1a218c00d19310efe00683be885f00348ef4321801a0c82216c00d2a8d102600692c8878b00349bb4197801a065a1d4c00d1c050e9e006853e8747003452c4393801a4452079c00d01e50e3e0068dbc86fb00346b54341801a4902184c00d24690c1e00688f0824b00340924303801a0f12172c00d24150b86006920285b700348ff425b801a47d2121c00d22f10626006818884630034216421d801a4772103c00d23750576006919a80d30034034413b801a45da099c00d22e90476006901a817b00348b640a5801a14b2048c00d0a5d021e006915280e30034513406f801a4512036c00d124100ce006803280d700340434055a716412a029cd4520c9014684685db211101160228f72809f351c78740459e8e176c7b740238d42199a010c14d02b63dca007d6bf0bb90036006800f0f3617042df899900420ebc11783f7004629843138ca50aa1008e01083af001e00342e085bf13321cdc3cd8023175e29e46528f630c5614944a583ed12de2a2c25989888047003c00685c10b7e266401083f7045e1a043c2806d00de008c7b187c107a20fb41d19729092a2d0c4c286e314d5008e60d8b4315010086007800d133200844fb89e5137a008c1f383f307f657544af4023801e17042df89d7168627ba00fd0f50f390036509801f001e00344be93a3133100360118627003e27dc4be8a03137a003c39986930e2600840068501008a275c3ce892312521f343e885bd217a27bc49b94110bba49544f5857b0a8101164cc8021001e013c037919116c60fcc4af90cd02ba0c1a011c021001e1e6c3e1804f023a01bc036801f075a01540298051141625f4395870713324e8c1c78f8d1eb2405c831808f0702042c9b2817726a61f7c409401f808a007c011800f07e615845e7402380461a4400f8045001e003450989bd1332006439b893722c6248c3e686bb07d20242011c01f008a003c50989bd133208bc50580711406008c8cb83e912461f340358091a7a646c44fe85af13ad01ae0078999137a08bc50580710046280c3cd800d0d9a0c6c4cc8053080a4b044af401f93320114007879b003e0a0c2028bcf0cc6257c8cf806b124e01c48f08a51140501c602a805325b501ae036805300a201bc3e183ab2b69007e00f8999008a003c011cc09126e26f44348a02803f007c0118045052a003c2748999137a08bc50540458042003c1979255249e0a34509893712be279433d93c5122242ec8cf8998804300840b9800f030e06144de89ef00d62304494804480d723ec85c89eb0ba62772022d1e9133100960d58f6280430684adf83f3030e05cc007806d00aa014403881ab00423d8c2d28dd50ae227bc1c98b790a52293a010c00f13de0fcc0108a9107262992010c9f70faa0e32007c00f0d8e0032007c00d0a0201ac0388a190042147c2de85c1008a18ac3d286a124262384ba6953d11e62774007802514f22a2c84c8c36804b00940489099280e15f45374091949e297c52d89c7134614a439c935e808b01ac00680710042147c2de95252e9a14040368dd50b4a1e940128045149e28ec3b98a60808b01ac00680710a3e1274027811d0a0211aca0393091d81009602a8a5314fe29ac51f857d1ab50086ba6800d00da0154027806f00e247cc7b385130042170ca9e86812d6618dca2582e4804300342898055009e3d9c33f82db0b85003eba68aa300aa014c02887a5136629d422090271ed20d041c08403210d003610e8055009e003405e800f00420114012914901220c0c2eb89a112c20fd44e1409190b61bd403788e12e9a01c435093a1262e0572012c055009e2774351969f263224ec012806b00de45841924025809e01544ee969f1276124c281802513a6256434d96211c9e2722012c04f00aa2774b4f893b012200945549621241229da048c3f912bd011605e89dd239e275a010c21d001a02f400780212ab22384052809110b61bcc37a877f00da01540298045009e014408e8f612116408484380dd08c204cc2868f2f113200dc081814b0ff61f6c093825f0676115c82f40a580da015402780711ece28f452380a514810246470955900da01c40488a6b150229e4052c5a30b0a423a048c8e12e9a014c052856101221c1c54f896d258226c2052c49d11c2556402a804f0cda5a7c1d38a3c81235564ba6856100a640848fe89a512ca090c5384021801e1dd405e800d043a0154029804f004229348e7969f147211fc49d867912e600945548707241e0474716902105c22462012c04f00aa2934b4f8493239e18ac67a4021817a003410e8055004a) (ReplayFast.packedGroup 6 0x11bc7058445899a11121a9c0011a9a098c12f803d1b3636dca5e8e0080c300546c1886f100221ec41580011a9a018407280df01ce374467b8e0d003600746f2833b044e12f48858d9a849700046a688ff0a8a5294400804902ce019c1238dd106a638040ed8d651a2a0cec1c5824b1bc90d4e07780011a9a52940818ffd070237948948db6848f0994a8b8de4836700546c1886f100200046a681b31a56040c29d959084231524a7741c181be068e0d18cf6836700ec43980151b0606cc0d28d648367200c0008d4d0092059c2f785ed28d6042c2a285490f8a385c705808f1a26079c7008cd30ace36da08bc1b919ed0056439803b002a385a08ac86f00023534024816708de48b412c806701ba03a468991411ba1036e0008d4d0bd6119c232845f1c263834705816d01f635bc25194f51b6e379491c8d9a817f023408587c4802b00046a680490bde17b40e381d11aca344c08585a08003000469581b1017d000605f81c11aca05840008e07007617bc2f681050392344c023808f0f8a1f1c43987ef084e384c00a8609057e11bc706953b1c1500560008e070bda00ec05f81c11aca04140e48d13008e17bc04787c510e6109c7098015110a17ac2a2855d29de382a05fc0011c0e00ec2f785ed1b0602fc6958e1703c607646898d65008e036404781050f8a585205fcd830002381c67185eb021a50d42a28e170ab2078c0f281d91966158c2b48e131a2638046b28e0b08ce0364047864510e21fc4a5c929329be0b4c6e88db7222e0d844e24001817e045c70981151ba2000470680e902ce359470b81cd03c607946c18d131c02176c90e9292817f076470b40018002384c0b28b3d1c39000606d8d83022a37446718211000236dc05f8e0b036612e413282611bca366c105860525ce0d4a0d9cce30bd600dc01c89ff048e34ac6cd861b006206ccaba44b9809a03940b385ed0bd6451c3e5881d10fe111c2a294352ece34aa123c039006a366c7288cf6817f102c26f84b9017d000612e80008423118c705840b26e2385a05fd4410c3a084426b8666800303940b380010bfe344a000c04b0bde17ac16b8247105a20c43e587f1000202fa2d0c08f0f89036e23991e701f607046b2825902c204546e885ef0bd6072c0e48e011a26036c16c94b90fe220c412391891b6d045608a84778d9a3872166c2750bf9045623b8117022a15146c18e0d1c26176c23480e71c26360c0b389e6822b11dc6c18e0d022e384c2ed80e702ce17bc2f694351a5600dc2ff8d13008e0b3408081151aca023c2d042cd8bfe344c02394351a5600dc23b8d831c1a045c70985db08d2039c1668de502ce48140b38ce30fb6098c12f8d9b05e236da2d0c7c50fd5045e671816508ea18040a381170b4118062ac8e1688ef03e40b0847704ee01aa166c163059a0ea22ffc1e31c2d0b36706816701f203bc07a8d831a2633dc3008e1308d217fc166460182c6338c2f685eb1c2e07642ac8d65028e19a40178e0b2dfe1d74a2245ff80ca03d467b80ef1a26022c07c8d8301aa058c70685db0bfe34ac70b924b06760764a1e8d648bff338c2f685eb286a151488b83bb06aa159470584470fea536a2fec47301fa0102213c467084d089e2f785e9068e089a213c5ed0bd214ec21345f981ce03947068dd10a0f09a41c940f388ea0e3caba93f104e600c410680f32ba652b20b3c5071b0605346a681531a5605646f2815b1c26052467181668a0f141c6f2814f1a9a073470b4507836234ac0ab8e13029217e410185068bf306c4695815729c2384a2fac08d035b06b467b45e5811e17160ce8d648b6b007c36892728337066c09943e18a6600ca12bc2db0bf20f842da85c5188217042928b611736313c63c832904ad17468d18a628b8b1e0c37f82910526061428986a30ba60294495844d28860cdc0a28e372bf116d616d85c10b6a2d8463c8beb164a19cc59993c68b6b17e416d8c4107c217042898489283e510cafc80b716c2028cbcc85f916fe31e45698beb0ce61e2413f8919099e0a921f0c2db0b8231041f0929918f114560c2898e87c330c448891af0c250b6e620973b183d07ce0f981ed01da034a0cbc185186a17942da83bb07c23d8cae3832f2b464b3c1e683f3176209ec0cb82db0b82303c24185150b8a2b0a28acab10a2a2cc20cbcc371ec62ec40cb834b1182474c8eb85d08bcb16d41f083bb249231022e8cb2f21962b7a2dac3e723da16d22e2c5c12196303a2dace830b465aec6208b51187a2c54386869b19c1168e1f384012b1d1636244886c8b131c2c386870916d915d62be8bda81930d0428c80c92642159c5e545738952020c1a045718b3647c2056c5230bd61ce4454402b8056009c056813a87df06e41b643eb8e6e2e5208dc111023606fa1c1c5c1183501e603c8ca51ba9014e0298fc2853316fc62d423f8b82307a0cbc5c1181d01e61f58ca507de1a34b9297390ae24ccc8b085c10b7e061414395a5032e21041f983270f42249c492892312523d6c44988a310a623148bd87d100f215ccbb285a90daa14944f18b51181e2e2c58a8c3d184243ac14c935307061a6c269858d047e472a2b9cc3526ba315a2b8cca507d615c42df8abc8ae332941f585612e725c9463d86530ae22d0c2e08a1c8ae30fccb6c8bce8ac32e2c5ed96bd1879156e57d8bda8857))) (q (ReplayFast.packedGroup 6 0x43623d952480d3058c2ac907d0ad241d42318fc902b615140b781d903ca078c7c790711dd2463c0e28ccf00d100e608685630ad638847e4816f00720d840af40399c4200e47ff8359222d05be06c81e31dd1057e0af8167a0b6156483e856920ea118c0268fc902b615140e2956900d33b140349038823f50d4795411781ca55a2043c469010e4dc483c411588ce118c043907320ea41fc25b8d0d0c463212087c0eb0126043c06984e320fd043e19987610506388427280eb2829041e71080e701ca036483c90391dd2041c3b082ab057a139418d9488820f039c25e907881eb01bcb0b40958242416c0ac8e2106760dbc07a9071007a200c40b8e9d227e035407380e501b23acc83c90391dd20ad404a82f705d622d207ac2d302b203d480e837904be4e5440d8e9d01b2076c77440f585a650cc176829701e903e6105943326f6450c14b82d301eb047c00440eda0b6388412f8265203a40e4a9082f081b7073c0e190711f1e0e04669883312a102fe83c8eb302d603e443c8d5507520e3c83a907320fa129427e81b11e55026615b860324fd021e231846720ea102c8394067841a0ab493f4063809200d42f785ed017d018613986072ac24e0201dc26f010d0056a6186f0800301840008037006a045c69540019c2e00040ee80148003005470680011a9a344c0d28d2b020603d404581a919ed00566b280ed011a33dc06d92271022018c6c180011a9a383407380151c0e00ec70984750c961b4c36f84c30372544c6958e0b0132118429e8067113e46bc87b85a9279205ec6f295232c3103b60008d4d021601242f785ed0f8e036e40c80631b0600046a68e0d01ce3a72031c0151c0e00ec70984751c1a00046a6804902ce17bc2f6816d0342359408581b519ee00d4071808d0f8e1f143f180631a2603b403582590fae1184a848b091c15018e0008d4d021603d201dc03b1b06383406d8d2b00023534031810b0b89018e706803b1b06036c69581071a26018c087819d0bea3592031c0631c2d043e0008d4d009217bc2f6822b100a043c3e341079c1a00ec6c180db1a56041c07a810f806a06b207ac0dd002a381c0008d4d0092059c2f785ed0f8e03d440284c9099a04e4705854524e9041e06d85e51a55036e00a8e070002353402480370206385c06d85450a92018c7058d1324ea037426480f50116023c67b819f1ac903d62f785ed2429036e70b80011a9a040c01b80490bde17b447f88050f8e06d467b808b011a344c0ee8d648077383423480e70bb600ec6958e17002a381c0008d4d01ea33dc06d85491c16130ca8940db8002353447f80db101903d60008d4d020600dc02481670bde17b40fc881710061f1447f808b00c6344a06dc167116e041a031c0151c0e00046a685450a9252fc705403b9c1a176c0738469002a381c0008d4d02ce07e440b887f0076382ca89849d0f26132493a8545245e4d6c0d18d64807717b42f58549088d00562f685e9002a018c7098467084e1094695811500c6384c00a84271a5600046a685eb034a359408580db0076382a06dd4d3273a084201dc0db002a018c70984271a5617b42f48467084a12740d88d83000235340d28d65021600ec02481670bde16ac23697551a26147c67b8e6f011e03f43e387c51ba21fbc3eb87e319ca0c3c9f340db802a018c70984271a5600046a681a51aca042c2f584c9021e382c26e8e1680c700542f685e901ea383423c816f1b0605b407d8063084a12742d2859d1ec606844c3406381ea383423c816f1b0605b407d806b04b2018c695845f01b6382c41784a329ea20946f282271b3505be07a8e0d08f206cc6f2816f0b4a1db470e41b3838233dc0d9849d01ea383425780df00c634ac0008d4d0206059c67194fb1c8e0cec1a382971b361ad434441b381be03d470680011a9a018c6958103007606cc22f8e0b0b56344c20e8d3e838303d470684790076059c0d484bd2a4a359426481c10366117c70585ab17f6344a0e0c6a319c6039406c8dd11a261b1426d8982836700046a6804902ce55a423b8dd081eb03d43b48e1c81eb11940318d2b0b36019e0008d4d0bda17ac2a281fb1c16155470b406382d200ec23e806301ea38340348dd1036637940e08d8301f6019a0e0c2650002353407294ea836703d4706876f044503d62f485ed002a018c07a8424822b383407ac4a5022d019e1a085a480c7119470680618d8e387200ac87b10e621d441a920d103200546c1806108ba0194031846708ca117c7098e0d1c16019c6e897671a5603d407880f71a2633dc9f394ff05a60b5c2648db72af600c483d40f5800235342f785eb02d20df49cd8de5049236da033c06108ca1b2c7064061802a360c4398803000235340d98e1300c234ac0b4806701ca039c2fc81c11ba238346db8d65003606bc6f2406780c234ac01d886f0366384c0008d4d0092059c033825901ea374413282611bca366c3b7835f22a103d60008d4d0092059c437803b00ce09640d98e1300c234ac0b483931c1a03d4689847d1da503d60d98e1300c234ac0b488770fce21cc43f803b040e382c08a80f51b4633da103c5ed0bd61112030c03b10de00546c181b31c2621cc401887f0002353402481670bde17b42f581030f8a23fc2a2806100ce092c1238d131ba2022c67b80f506a6379400d82071c1a) (q (ReplayFast.packedGroup 6 0x160c93a84532afe139c83984070d3e12ec37784230cce01ac437816b1002416c095826506760dbc81c82a70d11032e04a80ca81b7025400d907d00723d7c2a4907f0197019405fc501003641f40178f2b2cda14ec2398bc5096e147c75880fb220e55740df4095810e3ba400d907d00723d7c0178f2b0992025405f90750a92256a05fc4dd20fd025601e801b20fa00bc7958039012a3d7a043c08720fd02562c1858726dd021e01e801b010e41d404a801b20fa00e47af854901e2138c00d802f1e5600e47af936f2cda12dcba74087807a006c0178f2b00723d7c277808703a23b14078846d0a3e12dcb36936e810f13bc00d907d00723d7c0178f2b0206052c2a2857d297e41cc09487fd10f2021c04ac1d11d89021e078846d2a6a147c203849d05f900f600d907d010e41d4231802f1e5600f403280391ebe040c29a4087803641f40178f2b007a0194b3680391ebe544c24e84b7098641e47598469010e02547c780bf0fce55140e18ee8817f006c83e80391ebe00bc795814b006e201c90f957d1c0a02fc2c940958206542490c822a810f00bc00d80652cda41f4a8984b720f2021c7e4406580723d7c017936f1e5500f600d907d00723d7c0178f2b0206052c024854520fe152483a803d02521ff403294d92976032c83c406580723d7c0178f2b0206052c01e8129100222dc00d907d00ca165404a8fc926ce02fe3a6825907224abc82d4095807a00e47af802f29ee3caa01ec01b20fa00e47af854920ea1514017966d0b024d0c630401b88fa006a01dc1b5017d006e00d907900723d7c0178f2b0206052c01e816d0c1216942a2813910121dbc699833b00723d7c0178f2b0296012482d836f0076002407482652a7e03cc839403d807a3e3c00d90791f92039c1588094807b3f240178f2b003641e407380391ebe040c0a5803d0a8a586c09c403d9f92006c83c80e700723d7c9e48ceb00723d7c7e4802f1e5641e4073905b2a4641c41bc901d2e060cec07c836e803700e47af802f1e56052c23c80ed1f1e006c0fa81bf2a4a12f4264810f17f63ba200dc47901da3e3c01c8f5f005e3cac081814b1f9205b40da8eb30b4a21742a28139100a202458287f3003641c40e78ee901ae5514a88934e80371d3423c80fb02da01ac01c8f5f005e3cac0a5803d0036449421992df001240747ff8bc901b63ba201ec25900723d7c0178f2b0296416c01e83772a0103b60d080ed0a8a00e47af802f1e56040c0a581391006205c7e481a92ed23aca076d07f038e3f2407684792792025682d80391ebe00bc795810329f63a741b78095102e200ca52837926f6407208ac567203900be0d8802e81db039c06c90791dd2138c07640cb858641ca017cfc9034a3e3c01c8f5f03723acc06f94a9025a3f2483f8127034a3e3c0dc8eb3019641f4762811500723d7c2a2854920ea13742368453005e1b2c75980df006a00e47af814d00920024ab4905b274a27341638ae0825b3f2483f8127034a3e3c0dc8eb3019641f4762811501be00d401c8f5f029a0124710812d0a8a152483a957f09ba11b43a08453005e104c1b0815f20b504b606f803929523d7a065c08d01be00d401c8f5f021641f40a68049186e3754a399593019653340fc85470afe04b440b93f720e6203c250841b02f205dc3e285a904fe0cb411e821b041104b683e80391ebe15142a4934320e9049e0b480391ebe3f240a68127034a06e47c78eb301be032c0fc854510322cdc15f8b0520e633bc83c412782d2049c7e480391ebe06947c7810b20fe05a412790750af605342a2946b100a20240dc8b0510222204759808d07fe526499a8177093a19f42d3827f0b86441cb2490731bde53bc67794972dc9041e0838fc8824f11f42ce410781be041c759411f880e579a076ce2101ca037c06c90391d663ba40879489096212fc37b408781ce11a40e24039a0fe073401c4069836a3aca01ccfc9007241f40ad80871d8a07647c781e503c641c4774808f199e01a201cc1e303b23e3c0b28fc91dd2023c01c9075033e3cac0a9810501da07948388ccf2072006c83c953b0fe21fec093833b249503b601c907503b23e3c774816502ce0794838403982ca00e4237859c810f00e47e4816f025a41d40ec8f8f010e078c77480ed02a6047a076c1f9102e48340d140879f9200e404381d91f1e0794838816f20fa056c0fc8817241a078c774808f132a4a4ca6f82d32072407413a93ff2b75021e0f1812d20ea06b483e80871f9200e40b79439286a03b20d6cfc920b60564096907502de07647c781f9102e48340f18ee903474d3c2649746825b068c82d812d03b23e3c0cf8f2b1f92054c01b8165009a05bca1e81f906de205c90694e320f211f413984612a7601acab48ee901de40e20d1c12d0072545a0cfc0392869059e0478fc920b605645fd8843199e133416f903920f2141c80e412d807250d483e84631f9201340b78f2b01da07647c7810503ca5304b368fc902de41f40ad81d91f1e07e440b920d20e2078c774953b252641e4166903881db3cac01b8fc920fa056c096966d27ee416c13180ec825b3f2401b815b27ee416c7e4815b03fe0e5409640ed81da3ffa0afd56900d31b2c81c403980d200e479580371f9205bc0a1816680d301a42ac907d0ad241d42318fc90a8a05bc2e981c51d8a) (ReplayFast.packedGroup 6 0x6643118c6e833317ac34992ac831b16fc5ef4095812a025a056c18d0f7a1e941538199015a243c5ee419983321ef44878bd8815b1d346ea8585057a0cec0c687bd074a1e94153870d0b4656645bd832917b6166c6fb80ac857b06343de890f0e9a0cec0c687bd074a1e94153959917ca01e43118abb0b362f8c9ee82211ff10a9e0c6833b0e1a1d341d7832b057a0a5c13f83d3012e0afc3de8dd504ea2ffc3978585059a129c4778623251a0fcc2e783b7054e218c29488c516ea0b3c3aa42cd8e9a3754195877b0e1a0b0c3a685bf2b050b0e294872f0bd649c42a142bfad86063215ec2bd00f22b0a15ec12300f22ada15bc77721764acc3f0418d856e573c2df874d157a06342b042b7ab9e16fc386833b07ce065c8f695cb031a1d3458c85f72cae18f215ac5bf18b60cec12b42ad8b7e2b1a0c6c72b0e1a3b3cae5802d067a063432383c0855710041f3818523ee0f2433186f523510a9e1538c5718a638e45c742a780f22b1a12bc25718d90a963528b4a853f1d8499195b10d46522214ec079159e09f413f8b2125d62f9a143cf39213614ec85742758ca63082139c1eb21ce1c0a07dc47b01f601aa137c74309f5098e2018a8e833b0f7c0ce8261865e16b200ac5130029097e1f48324849f054c667800b29f5092e0858ffc8493054c2c794a480ab01547dc4247825e06fa11ed5cb04571c2c395802d0a4a3b3c19391a707120da444f95f6831b1c3439587770a4a5bb494d86df0dc20632067c955019e01b2113d0d309420a9210dc22127bd084657785ba8417251416e4209964a465c58f931d0c4e2c82052c6b30d7a199a01ec32f01c200f44978185079900f6104803d014a0cbca0b80e10f0608441e693b50cb619b4149862b06220d9c10589768423069410440a58e860eec1978185017900f6104832f014a00f42c58bb4841701b4089403d807a08240d292ce84130cbc1b68185079a0a3467681be81c3183c36380e1065e196c3318287041211ec3c181852c4600f49a6837d037e12f44584209836216b2103c7bf25c5038607081ff874204c47a941fb83f630bc6118c31184a2f0c61441fb83f6310c6278c4d1a3a46020fdc16f03f62c9463c947d18b507eeb7189230f9a07fc0fd8b1d25322c8a0ffcb9325322e620fdc3fb224631c46338d1d0e1e343a0fccb9118ca2c6c62f8c2722463112070c6351ec60cbc1dd843101c232842e140e181c210c47b184910b85038619781f900d6145c07041f9865e1464070c0f50b6203841b383c707ba0a44315823282df2abc55b8ad31582448c56640f58bb223cc47040e1865e1e0c4bb40a584ea233201ec32f06ce183c420803d03f624bc1379338807b0614994860f05220a4c3368f5302620cbc20083fd10823d241b383bb0f060294bb68ced268a07e431586230c0e03d401e81eb0b8616c42e4874b0cc900f601981470aca00f2052cf490c1e0a4c1488033030a4ca43368f5302620cbc1dd878301c207940e58147285613b42b280bd014a157c20b8dd5237a12dc2e140e19ea606c40048185065e21041b3816f1ea60cec1d780e1003507ee7a98185065e0d9c1fe81f9001205bc19d83af0036073c0f080e181c206e40fd40e181c20a7455b83db1f6621acae094f883f73abc74b8e851d16354c75241f981fa4fa20edc3ad23a257ba0e2d7392e4a15840ed8abd24fa07142f841db83b61584b92973917ce2e5c19683f70b7e4bd438884ab279e14840c390ed0b7a194c16e8a1c83b716fc0ed85610246061cb9292f50f8607e43298e3b1601076e0c3972517ce16fc97a87c303b65c340fcc5cd21ba15c45ff41db97ce38ec8f741c58a4a07145f3870b2b964a020e2c1c5172e0fdc5a18382838b149494141c38e664a2a0e0d6e124c906ce39585252c66474a0d6c523121211042be88908347227c45190bb122e4a120cfce7d068e3a7a0b7d5c726f505b634184c682cf2fe418e40238efe008a028c0511f95057e646934b18f904e65999076825b245c462891b0e5e16149a985e082570fdc196873711ed049e39a8529234e24443c686390c7e499a08ac3f11142006a087d59b0c4101b62d8806c820f175c3da4103ad3a427c22f90a881f30fccb5a40f3882e00ca078cd1d2cee1e32076c531082d03a6026804b204d036e3bd933a80d333fc03440cb875e4462060c51311f902fe37d83be80570fa4015409981ca002204ad64b09a9021e2c48ae480d3522420840658eee584a016c77914ad009e013802c809318ac9cc403d814a105a01dd06d06ea40ca01cd5ab2b6900be7a5829f1d09006e00d810720fe00bc0e88ee8805f006c06b80688037006c83e80391ebe00bc7958103007a021c774809520f23b1401d857d034206d47c78eb3045620144048b050fe6301428294fe807700e47af802f1e56040c0a58129003641f401c8f5f00ca152483a8545012a41e483f8469005e3cac0a58037009238843fe91470076416c6ac825f04ca3ffc80e90390416187483d80c1013242dc1738666807700e47af8049005e3cac01b814b003641f404a907908d21ff48a380650a9241d42a2803d1d8a00ec004825d0229025683f809500723d7c0178f2b0206052c05f80cb29fa3f22065c03d012a02fc06d907508da006c83e80391ebe00bc79581030296012471080fb0a3e1a0c24e80cb0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xd660128c6a86a700945684351804a30721a7c02514210cf60128b98866f00945914333804a31c218ec02517510c3e0128be885fb009464b42f1804a30ba176c02518150bae0128c7885cf00941f842dd804a2d1a16bc02516bd0b3e01285c2859b009464e42bf804a32f215ec02517650ad60128c3e855b009465342a797ba15d45f042a3866e00ca0f8d15503e10a56190842f05290a760128c628533009462c413d804a31d2000cdd52ac60cac1ea87750a461c642a2857d2606166c48b839d027a0a64519873d0b22036c1f98f171cbe0004a65857d054e315c2a2859b05460a72153c6af0d4e2d02151c7a71cb10a762e787b885330f549818917122246bc3ba832b073a1c642a28bcd05321ca4aa78bd30efe1a9c151829d0c7e19e447a972d173d0a8e1ea930312361f4448890f7235e15f419583b7120215343278b03156e23d45df85bd173e439493b8ba71726124c345429d87e61ee42eb85cf174e50345df429987aa4c0c48b891b0fa20cac3ba85230e323c5c47c8bbf0c76190c2de8d49173e2f4c8728007174d04f6ab1871907aa04f4981423f890e42f448c89112e0e1c6a11ec0251c220c72115c0251929089e0128bd118f104560128114838b00942f841b3804a31320b7c16f1589009e34186a3004d065e6278b8d07ee2f72097d43503d1041e03d807f07e62ccc352842f2d99009e53181a70ba100960128107004e2d4468c8c40820f009c3cd8197004a26ac5a840278b82071408380270b7e2b52013c22b020e0714bb081b307da0eec2df877d065e310c6098c571a32316c65a8c2501c21a8c0c2924f276a19b414985d3047e1b9c0978026838b041c34087c12d6606ce2df802516a9041e0838d19038a08f4113810703665c920e2c9ab020d06ce3cd8b43135607141f99622820f00941138107047a06cc5ae973b2225041e11e8025020e5cec5ac862b2ac616fc9a89588844f089c4d58dd4847b08f401289ab169908f650e8025169a0a7460f829907ce08f460d429d87760f9c9244299845630440128b4d030a096a094c10509b204a2115c22b1baa08ac4d58226845717042df802504562d545a8857d169a32a492e88bd16b218acb558b5c845715141dd83ed0b820a6492492f10f8210ac8eb88bd032e08acb558c768457151466683bb24921cd41158b4322e60fcc34d8b212b5e07120cbc5bf032e158214cc5bf07da4bc43e08c570b7e0eec9248c5b0e6a30d4b5589250f4245a41f9869b163256bc576427f88024a7a11fc5d30899007e2be801e844f00945ab421b95c62b74575888d15e1083e1a88510833316dc184418dadbe313a083c02516c1033e24980ce81f3059447540ad95da316a03cc5050d3216d2016d6a5032216cc0994025833200943dd873f00f20a9c056818d054600b42df810701f22b1a016c02d054e063415185c100f216fc5638c13186a222c612418d815a0a9c0cc80250f76170403c818d159630e460b827f0cfa025c29f8c29163a184c45f88c32d06479463389d527ad0636056877b005a066401287bb0b821cfc03c85e9031a5d94107827f0cee0884b5a88e707e65004472420f957e2b0c4a68ac0831b02b40cc80250f76170439f8079020e0fccb5a829c815b0a9c2e08079031a02b414e8aca815b06642e080ad1d062f5a056c2a703323a0c5f1821b17b500b61078025804a0a640128079055a00b401285bf0b82304c33e832b033201e4313862b044e3154391899e804b08fc016832b0332189c2e080ad0e2e0af413f80250cee5d9415a8c0f1e26306215ac21b056a308215ec079053b2afcb9d8ac2815b06642e0862b0579009638b85e9005a09fc0cc8f6307a217040128feb047e0ebc056833b13e20a74b67842b123e086c5c5429d8f821a044e79728847f066419d862b04ad00b60cc829d033200b431582be805b06340cc802d00f20b32056c19900f202b411f82cd9d062aea11fc23f054e02b4166818d83323a0c0c642cd857e00b611087170b4e0b341948737005a065c5ed42cd8b4e2dec2e0819727be2e1a15fcbe30b7e0f9c0c296110b82314c5c98197163a288c60b40ad8b820a9c03c80ad15962afc2df8ac32e762b1a056c32b047e0a9c05682bd844e305a151c5bf18a5089e0cc86270b7e319c61c8c530bd61ccc86c88bd1c9102b611f8537047e066405681558c4e3062056c2210e2e0f4c13f832b015a089c34d96b507ee1e7c4278e77069e0554151883710fa4c3a151c2210cee37341519220844f19dc2f483d304fe1ddc15e93d710ca2504267822711a90af633b85e907a609fc1958777015a0fdc92190f711ca0ee42428483057a04140bc881310b2346c46b826502aa0e6a15ec2210cee1c5c1a7878f109e128466542b58cee17a413f87770d32120447292428557189c62f42a78c56066211fc199047e0a767418bea847f31042df8c5b056a0664195829d1862174c62786250e3231ccaa585eb0d5208fa14ecc410a4a1de438c81990c2622f43138a5c833302b42e085bf187a306c62b8e49117e0a9c63b829d03310a9e0568c3d0b82306c2df8c57054e39248d788c718c2175c2ea8c2d21ca312a153c0ad00f216fc62b829d159e30f42e08c1b0cfa392445f88c323ca066463b8097055630b45f3949727ae57ec6374199815a30f460d8079159e25046818c690cfa) (q (ReplayFast.packedGroup 6 0x254b1d963f248a00e46ea8ab3158a2b1c5608acf0e1a5ba49288dd680733bec1d6965712d212b43ba947d0a525ba455b88bd1182246c5598acf076638ca00fc0bf030a0ebc208801f07e600ec0db81d3039e06d40e581b104c20b941d280391f1a3b9c7578f59231e035c0858177102a1fa4a9982ce8077007c1f98411017e0f8c01c8411017e007c1f183a51f8a021cb9283a51f8a06147c683af018200ec83640c1874a3f140c28f8d075e05ec408881920da079474e8f58810f037c07380d91d5e419c77384bd29120d5c3b0403b83ce07947738f5901b2023c08581771026205440387f328d65be49a74039ae4a3bec34d96bb075a5c94b5496570b7a00e449187cd24ca4fb201cc7a32e49007e0c280390dea0f240db83cf052602fc208962322c2375400f82cf0076021c06080ef84fe03bc497408783de15ac0f4403b874a10342cd830b0a264fd201cc0bf0822588c8b08dd5030a1b6c01d81f5036e080410183cb08120f240c983e70cda0a4cba2827f0dda1c042808039081650b426080870bc623243e682211a3a1e1a01ccd6d074a105c25b966b0a3e04740a3803907b900eeb1183a5030a1b6c8b08411017e375400f82cf0076060417a92a708264fd415085d308350bd60c280bf22c21b6c208801f059e00ec0c0926d1baa588c1d285d10bb20bd465793f50542106e77d83ad2cae25a4a3e96b685eb078c01c81f2830337540f781ed237a4a9c2cd92c302ca51140c08553064a59aca3d82f4807702fc0c286db0822007c167926d093a588c1d29161097a144c20d81f30076424220dd623074a10440c285d90a8a106c20e83ad2cae5aec211cfe924f9107682f8f8d1f8a405c75780df011a0ffc3f387e3100e4834a3594df1eb2078c773441b88225c9200fcdd52c464584170859b08261404b92859b1baa0e9400f8af32d01007e1d2801f20d615f4ae58c4a803f553c77d84ad0d36007a209c3a527ea0a84b928efb075a5adcaa7869b07f60f742cf441180aa100442d440dae4a0eb4b2b96bb2e6612b2110c3a5075a3fec16b835304420d62185c5d920d902fe05f8515059d02fe8f693332bba14540c295b307fa1b6c05f8701064e0f447d490ed1a0210fc338830b19f224644888889081a30446198b53158a24fc623440d881a319460f8c4118da554c618440d9b5a1cd42068523056d103660796cb18410c2e0c283fd0db656cc38090ed23da4cccaee8515017e0a7417882b505ae0d4c1a8888b06b102fe37683fd0d4a0a34a1686230cfe50fc680884b017e103418544078fda14321f6d3b318690f6628b847d23790f4e0a181ec87270e4c18743ab82c609ac1d5435b87023752147c73d1041059e145828f02cd0c8e5668b5b07b20cca17fd0fd07d90bde461891d27650abe19191f8853f12f40df4249869a2d52112cfe502a6048485780e703ee205c906880f07a6089477b81a91f3a0414a9d808f215205dc12483b1054108961e9822503523e72112c3d31fca054c85780e703ee20649138e65237a5c0c7f78225067641ac8058271055e0a7c26286d709d652240f381e305ee0bfc150804506b6002214fd10b053d0f4e7f28153215e039c0fb8819160a205c4078ec1067e3bdc2038f9d020a5c0c7c883d32931101e0ee91bc867f039c0fb8819160a022c2038cf0849346f40f28f3d1fca3e742088ec5087242bc0738e5f1cc60114b0e82491eee5c0c39e85230e3243ec19f927086b70d6c81844119fca42bc07381ab037606f47ce8f3d1d82054c0be849d2a265282203c5052a89092602282491a8d0fc677b85db1de50fb69e88324878f04b499240db8bd21c3c06d43b38da64b1a1bac08300f6166425943718b965014b8542e3a2f61f349d942c387aa1c4c19582e2850b55bc14e427fa34624ba02ac73f1baa0154b1d86f51f5202540c2931f03e70f1c19e405585860a1413f87450e7e1d1c39486f51f52100404a81852c7e4c7c1e483cf074a0a4caf481f3286a1be41d994c30392034ca64956501aa0144029805506ea0dc44b482652cae37248178f1f1f0640940c58a09087638247d843b3830a0eca1f1c3df00790b0e3d387af050a09fc3a2873f0e8e1ca437a859b25d23ea404a81852c7e0f241e783a50a720f44af4878b0072245c4888135115646bc8c996bb186a41acb748c8a850b061416187af0dea0f2439f828502790b0e200827f0e7e1d1c37a8095030a58fc98f83cf074a0eb409e82930b0a07cc37c9068850b1d14199833d04fe0f7c16b870d06523ea404a829905e21de4161427f850a1d1c13f8ac50e7e312c3838b8d07c60f4491b89172a920f7c5a943e38e8e09fc14283e30dea1ea4b6343e3958a006c1ec963f16a509fe37a83e304fd0a163a381b2832b1d1c2e7877f012e357c49890dd2a0e0a140ca81d709350f9e1af801a87c34a8c1a843dd9eae0cf21edc3412a290f1e57b8b89171e51f455b43c187be0b920b3c78107c20032050c28f01410096012816683f700940fd43bf804a5e621ccc02507310d36012834c8773009466043ad804a3d321d4c02513210e760128a04873700947864395804a2eea1c9c02513a10e46012871c81970094065438f804a4bd21c1c02519910e06012921a86fb00944504113804a044a1bcc02526d50dde0128cd886df00946f9436d804a38421afc0250f85) (ReplayFast.packedGroup 6 0x12340f0809f0806025c0ff913b1baa06542d387470f5246f41088c3b0a3e051c0428101064a097c14b80011d863e2c69e922a813f061c04b913b0efe0e949a697ab07763c6c121811d06ba027cadd898d008204643d48eff0421027e89d86a1030e025c9a681ff013d04760c3913b074a090c78d8097023a063a04bc455012d063e350818703fe44ec9a6809f831e1bcc3d881eb0efe2fdc04f809d0149063eb85818f17ed0476a1a811c83ff061c0ff81b722760a3c38081b1068616b41cc434383621c0489d85ad22760d3a147c343030e13a489d877f0b7612640d8828f001a0e641a7c3a5069b000482c428f8dea1ea42d6828e8687061c89d8dd5032a1a849fe87b9242e1bd40d881b70b5a0e941cc8001199a415a19bc5051989065635083430f320cdc3df859b0b8e4ff43a392c3254e1004ba1819504da1504bd38d070732000482c95df036e07ac2ae8d4b04e90d0e19b87bf0b36171c295866d030e16ea19bc6a12cba5bd42cd433583660ccc178890906a10c2e6688cbb122a324a17ac8bd122e4c0c1f642ef84020b6e1018340856f5c3456a972522fe0712151c09f09b6559214dd03321220b7c77c428f8732006a134c28f01c2146436385130a2e0e9413482b1074e110c16742698a260a3c1ab818503d603341fe83a50c56506431392b909fe09a2147c6c7042a128c4f8851304db061c16740e187be0382134c437059d0986134804a84af2dec5f58bdf25a62f6a127c5132d45092615b8902833b06741f1417598b62f7c9d18b8e80731de46108c332d9e2d445c58c3927565ba2000d6bb075a05d401c81871f52558c1cc9303122243dcacc8001095a58dcb9e92bf1df500e61d685392cae05d401c82490f16244487b9563049e566425687472c6e175477d92bf2d3100e62008095017e1a848b096450071093eb5d83ad2ac60004acc417582ea0eb4b928b5d172e4e8c00f8be682eb093cb5d81752ec25c944b48cb50b7a4fb20bac24f06be5aec0ba84930b9a57442b884ac849f5c94b5d83ad2cae5ce493e4249875a0d341ea95988413007c9ba8b25066e0824ad29623155e0fcc57b867b0e6e4b943888b1484130cdc00f937515ea1c4c12483f30412248c3e692dd241e2abc2818b108493007c9ba8b25066e458455790bd122242ec120d1d528a108fead2860f07c6080c13f4221866a0a8a10ecb39164e5ba459a41ff836e0b92072c0e5049d07be1cc824880db16e403641d583220f020e7c3df03fd03b624b80ec83270ef414e4181865a0a3a0bdc3d5078d04be34c859e825b061c137411d82c64d341d297ab1c6201aa063c1a5025d03066668dd4811330045de8855198d021e65c82db197d0176a219133098d016e0b4922c80b34db409e405783525954167404d87e23b72025c08b27ce32b4053403f82a653f2002cf9f2e063cea001c00300960174169805700b2016c0fb881d10920c52001c0050d82078402582ef00ba07540018057009a411481d8f87007e5d1c827943524ea3c8c820853b1eed017636081c9009a3f6c00281e103aa01741e9856680bb1b040e4804d1fb6001402580c504da4472025c08700061b040f081d5000a5c443ec804b00ba0222025c00526f6021c00194890d8207840e481d500b201348428f931c563ad48009747009640ec14d947504820142044c04d1f324214060817a810f1b040018005039201347ed81e11f9601760f0895d0112265c3ec83fb142d012ea6194530d0a187a002c6c10392012c7d8804b00060014a448ea3009a4094360805700b207540f08f83203e05ec0fb83af10322c141ff849d023a1f642d58617205633bc8114005809601348128003010e49d481186c103c2407c0e48fb103aa3e0c6e480c7025a58e402b805900ba016c1a789db13d225ec0bd81f7142e1cd4002412d8096013481292752046407c7c18dc900ae016402e805b0dea1ca4ad9834f13b627a44dd897b03ee00161da83b10e26205c40d880f000a45bc0c59572818f1b040ea833b010e012c0e48fb11f06015cb8194351e3d021e02586c103c2407c0e48fb103aa3e0c01fd637132e285c1fb817a8007034402580030d8200fc0e48fb0807f012c0018087203e04b47c1818102f6047400383f512b9000e36081e101a24dec00196432c59000e001818101a2031c0c980cd0d820724264804d023a42147e584e12112073c01f850f2119073e2278451043a2ba20c9c6c1009a09ac95c8041023a112c8424003818e0344360800304d64ae49d686290081000e06881810006064c08e905d200206ec83783430491064e06886c103920604096811d00ae3e4c79689e12e063f2a0c0c0d10d8207841d7812d0d82012c0e481811f0605ec7d84181825a1b6c83d812d075e1b040268f9903923f6c0bdc05700b20e5c89e400380064374096c1d50d81000e04387810b4e1b040018059009650d40ea80d1078a43b41b886eb0de6263408e8f2d1f26407c9bd89e1221904764dd80c192ba0fe450b408783c21b0202ac0552e2500ee12b8c5a803f02fc00f835f1f520254b1d963f248a00e401d8dd503e6021c14c8c5716aa310c38390bd24b6375a043c08718462c5c5a9823f0365021e04382f1027a0b5cb7485850a5e22f2043c67b010e2d74616823f1641021e294870728161e1c0968b4e807702fc00f835f1f52))) (q (ReplayFast.packedGroup 6 0xe416b818b169d010e7358f9d27224fd46c3944b24d64a5c0a481bf052e0f440898ec10156391c3f18fd91db2179c7ef40178d061b3c764849d0e9a1d8ca70889b05fe3bf414b80b71cd606fc15482b30892005c0218e471d5d010e7e780431f823b5406e8f78802f3bf400b8fcf012e39b445c4097a96a3a3c6ab8e7e802f07dc72388171036200c42c80971f6a067c00b8ea4812f3a8474481af1d0101d631386352c5a127489d8005032a03d4315874d0d421dfc28084310d960524088857b29c205a414f820f097a0f44173806704f6386c14b8075012e3c1c7238e791d323a1c1a39702812f0994423831701fe177a03ac0751c8e025c75341118c6a10c40a486cb0f7e189c9c8962d1d92127489d8005032a03d431586a10efe083c25e84b71c360444935829f1cf60b9c033829702360024b4e8fa706261f5c45c8ab510ea3aec27e8eb88237386c00481031f4e22e47604113854e015401c857d171a31247f88b1682231efc103817125f206ec163811481ff232c46491e121ae14b47344089800a0b3a037d13b0f7e00141f99375042a100c0f381df00de189c5f08b1b184e1a74628829d188a2d5c1618c5e80df4dd45f087bf042a4dd40028237000e189cb16802307d20f443df80050c5608dc0038627077630dc0dd806f061a0bfc9718389174603fc10e8613011103fe45f88c123c2246c1858861053901be1e887bf0c4e18ac00289b5125e09ec033843d06d60c9c1db886510ce47948f088c1123a0c2ca18861310c20bf2011c19526ea1efc350877f004601bc058c1bf053e02d413f86d680df04c41dd873f0f7e00cc1ed857280671dfc39f81110d061efc002851d21fa044c1b092e280471a0c1dd873f0f7e1dfc05b80b12b4e06fc08d806f026200cc0118429052a167407f84a8846f1274167405585325b745aa402980aa2b0a013c029054602fc3b48027059d00a69ba802881a7428476184a5216100a60698769017e0a8c0148ac7156e5adc5608ac515a614a4b9740d3817e0a8c17f4029a1fa00a40b2834080530abc07a862b054602fc070818503d652240698029046e4032157c47d0c110a8e28182ce851f08245834253937e2e4211fc5bd000d08d60fa829f167d08be3df817b030218ac01d422da5324c320c0c211124645940c082e32462001cb2c822a84230e348ea862721c50606491916505c6001c1e8965306f905ee3df8175853202fc0bd817516a905ee14c8bdf03025964563817b12461f34b538c348303001c0c0862b18a506062d78911217605ee5ef8c5b23d22e3a0aad1d5066502560d991d70531001e003835080570fa4015400783022d34389815502f6303404a8007046a2f5c1f08591162105ee0aa8005182606040bd873f26ea18ac3df955717ae0f8460b8f09162105ee0aa8005182630543508181169a306c00f8bd707c20cac0bd82f718224794b2283f32c6e2da4588418182aa060460885d52c7e44ec50e418183021c3c108418182aa30540028c130302149c60d418182aa001460985292c7e2f5c3ba862b11c21efc60b8403042a2e1c2f4867316223034849818082ab055460f4211982e1c1c3158c1a833b06749274155845a08bc15189230f9a094c1f9815506a20844b52802d064e46846078c110e22148c39a93ce845b0a8c49187cd02aa0d44ad2822d181d08be1518923047e45ec1474211845e084211fc15506ae08fc15189230f9a0d443158d1d278a303a11fc2a312461f340aa80bf0f360d7c15780e181c208fa157c3510a720842151c15504a60fcc05f8209290a467c8cb8b9f0c4e2e72129c253054629540aa80bf2cf20822151c35102aa061497689230f9a08bc0aa90cd25da08461a88211246e2afa129c155017e094a147cc0f1826184c60642538f365ab2117c713169908b65f693c482ab2e1c5eb822f07ee0d4460d862b182e335c0aa402b85061a1418d82c9045a4a5401582af0e86127c3138253255637ac0f381e122b908465a68fad06a1083e34184af0ccd07fe052877083df4ee495541958d421efc39f94ae81bb0374203418f8d0a1bc41654147837206f4961849107ce0e64a8e84ca823b0c444ef4119aa9e5b02087c3bb041e1992080c22b003503263619578804f189c013409f819218cc21740979ae60c5a042c3d503dd00162e7800480ab15f456240539d8a0b9c15d95b0800b061c0ca86a100aa025c00293fd0fb2116c89d8dd50fb20212002c055030e44ec04f800500a6040478d9435099504061cc834c80a7001404f8187012e01540ff913b1baa06541e180530e8a0402029c1eb0786100c04b86a100aa13a489d877f0f62014c69b83990486043c1b340538546559404e86b8800b027c2018187012e07fc89d8dd5032a1a843bf800503d6014c15195650b76027437986b90f61014e201809707861a8402a84e9227646f402987a90002090c238810fa6f6043c080c45b010b333413a8bff214e2daa002c187012e1a8402a913b1baa06543bf81e1000a1bac379852b0f6223ac041916b2276333413a86c71de9001604f805503fe061c89d8dd5032a169c0dd81bd010a0354080833b1e3633340028fe2820303541738001052e3e2c756938d1e4d01d67498ed500ea0422042c1ff013e06540c385bb0d4244ec6ea80850f620c2400086c700a502160c381bd0b76) (q (ReplayFast.packedGroup 6 0x529c2fd80e500163e04004884305a633b2025c005005e07a41af83ab00963e1400482d504ba0c52037c005017600bc1af808f00de3f3406c81531e3a417c1d5804b05aa210a037c005020a023c05d802f06be0ec40bb881310221fec40c8fef00de09447e2406f800a0d7c1d5804b06020b54147404b82c65722017c00506be080c0e981d1038e07340db81b1036a0f9c0378f611d9a3c047a08e85011e0ec408280d71bf63e440048813102a1fec3f987e91fde029c0258f5904e200ba037c005036e0f9c0da81b1038e07440e9820306be01bc7638f2f1e0639f41d8810b01ae37ec7c880091026205440387f30fd2092cb8c804b1e5209ac790406f800a06dc1f381b5039a071c0e881d306be005c0a580ab00de3b4404b918f076202442be8128815700140a581b707ce06d40e381d103a608041af80170156169c2e4859b199a423c7d08ec11ce605fc6fd910d20d6002419d91d0815700140db83e7036a08041af85d90a8a34cc47f833b068a0d244028b05059e1274aa280a99d3e54a475740979da23b3477b918f19aa0ac44098ee7100e092a048ccd502a2204c403809a80eb06c40db82430b59019666690b28057001461840198f0219fc0928666802f375400280191592005c03280bf17c23144632829d17224e8c5ab862b005631745e18c448033001400b80bf17c201d4632829d00321a4c1554075800a01d4a594089a82a4c8a03ac0bf002d0196002806516ae319414e8017017e2f849d18b9080cb001400b96292966005cb148be117220cb461b800518ca061c6ea826f188a1cd414e871115b5005e00b81871baa01d404880650b7a172487f819b005a30dc144819280cb00145c8829d01222d5c389808918be2c6c6328017188a07e403285212ddd024600280750112005c0ea96950b9a07e203ac005053a319458d8be100ea001458d8be1050231940448c5f0bd61a6c14e801700e2309c0488b57145e2194776823e8123001400b8071011237540c3826f03f102263138dd480eb51245644071830e173422a406f800a0d7c77540179baa001400b83af15fe0014632806f1246465c155406f853a1f34315929918b9018e6c98340802f005c14780050e860a746328be10d360a8c0488ac9050a2d5c5c8867b0e261cdc6014017802e018c5f082a31591005e00b8005075e2bfc14e8c4518a22c6c39a85290d36458c492892322f6435c8eb8a2f000e2d5c037839d0462317406d8b9080df435c1294063802e0a5c147869b17c2061403183d1050a4b3c5c883f32e7e189c49388cf18bd018e6288c45053a049c00b405ba182599a00bc00518c9004eb7d92bc800b005c002801f071d001600280171ba90016009800501660b3a009c013002f1efc3d2801680730f8c0d0825a8027007c13a800515aa004cb1b85d500b6121c01c8b0728fa01bc0318bdb21322f8a037c005074a558c00082cf093a01bc05b8ead00e22ca46738bda80e34c9482c8911036e06ec0d591af1f863c9c7c590bf1c6901be1be82e720b1018e0378aba8073121c00986a12c8a0fcc02d870700720cb40918263082a2b0c34e82811d36558c0318c3900df08c409f40638eea142a01cc0130d4259141f99637000a098c5c581f31d364264952956300722e4a02dc0130d422f9cb22800518ae0fcc13182811d3651f461e90e916ba2b3c9528c69007308c4003401380722f9c01c8c4b187a016c38896e9117a228c294857d0a7a18c4460891b117e224c24391fd281a4c0c94c90f3066218e41ea84d32ece1424a7d8819002649ba02dc00518ad00e602d8707000a3334939800700725b3c0314039986a310c57c8c5304625aac01c82f480c71c1ca0586730cf6149c62382311589016e383800500b6018c3978585010a0bd446280010ea5018e02d8063010a4c9448891af2d9e470a031c0051885016e0028bdf0a4e2f7202bc6791b5a4b92027c6a30b36005c9e8804f09261734b7781872e961c0422a859d0c1218ac0b293f9019a034421b89f1092a183c11c82170c4e0952027c59b00870b3c315848919ba144c34193d10d46010c4958aab2e96469405b805c80874f4487e8043091233742898683004e545c027952f09de510c02d922d02da5a8c02b8df9016e0d940f495db06fa4d541748d2f1aa2367c6f492891b75013e9e8848919ba144c01380170d46545c31387f92d3e507c0e881dd05fe2ccc14b80b702da2cdc0df82bb056637b46d08d691a6213cc03840438912144ca09892b03c65a7a019c29d035a06ca011cf971e624e3475c401d8b9a4e7a00bc8e107e644ec03780170806079c0ef801d000a08dc3df82150c4e58b487e93d10af64dd435080050efe001c341802307a20fa412f86cf041e140413d85dd01fe07ca00ed13b03be07940ca87bf042a005c1dd833b00de1cfc00285730c4e03549c882cf093a147405a8f9d008a00cc027801d1a661ff43f4950925c100e65f78298802f005c3df8214802f0fcc037913b000a100c0f281e703be022403a87bf032a03d439f862b0d421dfc02186830d9e189c9c886352c5a12743a689f9002e00e2021c1bd016e06e40584039808a3e744fc93911cd6010c0a7803903ee205c40c8803160a026c1ff92e08073053c1c48e6b02163b247eb809717e202a43f387e3100e1f6c4078063220a05e41c5837b06e6) (ReplayFast.packedGroup 6 0x9ca006c00d0a8a0014005835f002b005c2cd8064801b0014006800b06be00540da8fe6802b00141af8e97040206dc0d081b107ce3a2c73e80151d0a34cc19d8345069202a200ac1050402072c0e48eb71cea463c1d8817710261feca538eaf05620eac7608ea5221e0b7c19d81db051d0036002800b06be00540068ec3000a002c1af8f75004200dc002835f035207d400b91bd028e0b3a010c005037a06a41af8017046a0594a934001800241b200ac00506be002c00a81a91d850056002813503ea002c1af81ed03d600541f381bd1d85005600281f500160d7c1e88015001a00760df841f01d60224a444015800a0f440fa800b06be005c3418015037e0a7c25a94890cbe0a9200ac00506be00360dc8ec2801700141af8017005e002c00681a50372017c00e8e971a163b048e28e8b008e12bc2de85d90a8a51ac40188171d3a581400a8098803b001400681bb07ce0d7c02f81a5001600bc00b801d0a8a17642d385bd008e3f947d080df007e02348e6908e803b06e40d2801d029a037cb3a8fa1008e1274b38401d9fca3dfc0a88047011a026c24e8091100a3f3458281e72e3a5422006c005001a002c017835f002e00c400e85450b920b3c24e804507ce06ac0de804b1cfa0084781404ba6de23fc402804d096e012c29d8fa101163b02026d1c501163e72025cf9701163ae2022c49d0a8a04d416280450bb6012c25e84c31a8e0a1c9b7404b87a206fc0ee971d011d01162a28f3d1a660cec1a283a520d500760028031001a002c09a802f06be005c2ec85a70f02061c2de85b3008a0f4402381bf1f4200fc0f88d63003900fe002835f03ce3bdc00f803e808b00142ec85bd030e00c4006835f002e0f9c0de804b1f423cf40228ec0809700141c08725191617cc3e7811880630014006800b005e0d7c00b8fe5199a3c4400b85450b924dbc47f82cf249a201424e84b709862c148e28fe12a8a301476e81dd1efd0036002800b005e0d7c02585d90a8a00347888d33067658c40008fc4801b001402585d90a9e155c1f2800b06be0b3c158804d00de003405781bd0986122c2168000801b1514006809300c24e04a8f932300621d22049c839093a04d4b0496711cfa067c699400d8d06122c2638657091e0034000406f800a0d7c02585d905620134167849d001612f4037408f840a59cc74e406f800204d4b048545067634cc73e80df2ce10136002804b059e1274005813506be58242ec85451e5223fc4028b052a4e020c02690672a4a3abc04595451f1a0774773404d81ce081201fc005170a101440a82d30fe63eba010cb7d07fd002e002835f001600840ec81a51e010086002800b06be00fc78081b9000a002c1af803f1e023d040178f47002e3a1402f8f7300420134023c047059d013606f849d02f900fe002804d007e0d7c01781e303ca029c03781bb1d8e3cbc7818f3d011e056c04b406f800a0d7c0f1802f03ca029c1f381bf018e00140f1971d03ca172400f806f1f2a3adc84781c502b600140fb8abd2e4a2064b7e966e80df0014056823d16665ce4b92914b24fa08aa026c00506be00bc0f181e5014e3dfc7e68fe51e2206ec1f383b10182172400f8257047900fe002835f005e00fc0dc8f10807f00141af802f03c607940538017037206f46a3829f006f03dca0a400b800a00bc1af8017001600dc01f81e303ca029c026810d000a0d7c0f1802f1dba3b4473a8045811634fa01fc00506be002c01b8121005e3d1c7668f41020a00fc2e480451d0a06fc02580df07a201bc7b940459ac2024c07594890b7a02e42d98758807f00141af800b1d9a079c7b080371e8204140178f47008a52240de80bf07ce0ec45f58bdf17ce2f6413390f10d32121c44984d3007d0116002835f001604840178f472c1200dc7a080451d09022e0468105160a489c40894991a2a05dc14b833b075e0452022c0df227e20645829537059d00de0ec81dd1d99002e0028121005e0d7c00b800b03be07647a38f612c1203640d48e850116333c004913f067e210c40b88191ede0b7c9068b0501fa09847a8400b800a002c1f38037037a0112053c005014d011600280bb005e0114053ccaf00961762022c005005e0d7c05d971d008a3dfc7e68e971fca04140ab806f0b92007c599823d015a0b4c9f3933d0fe24a943af4045800a0d7c0a980451f2a3a2c0458097803e2ccc1698842808b00140a9835f017600bcb8e8017011e011475b91c5199e0912023c5c9199901160028105011e054c1af80450b4e17242de922b221a05e40378007052e0cec40a8811211e04543f98819199e02fcb8c82b9001240c49f290ae808b001400f82b6806f001400583e7005e0d7c00b81e51e8e3d0406c8105037a3a1401b8f73008a011c03785c9059d01be00280170bb2169c91583810e4a322caa7812e808f127425b8e350a763d9201bc00501b2079402585d907ca15147b480471ede11e401b4047899a1184a72930901863d9424e811e806f0484b048047006e358416792c324b24a9c25784b703fa3d647b2800908be045a025c5c90b35002e0028121005e0d7c1e881bf001607947a38f4101b23c747ac800506be3d1c00b9703067651fcb1895250089002e0028121005e0f440df80bb06be07a40378d751efe3e546bc80d902a65d9c40c881d244e21240258f8d068a)))) (q (q (ReplayFast.packedGroup 6 0x2c6496a8b8e80a301443b586350c560cbc54483df06ce0694ad040518c4e18ac02e8051054601a41bb835905ae0ccc0aa830f0e2e1ccc491832b2b720ad2034c2a3002e08bc03491d512461f341719299010a2f8a034cc6716b62f94b5c8b1e80a3014468e8dad0f0e244485d91d518ce2d6cbc68acc80bb05ec14c8c5316aa2c643398d1717be0a8cbc68ac680a30d641a982d72e6e055201ec03d21b600f40418237000e01440b0805d0c56510c8938a0680bb06d4afc4051807a005c11b80070ba6144c34187430d4624ac555865f028213c404e844d05220a2c02c806f00a100f601e82cf0102020c3c08493060e5bbc2e681870dd61c0437986271e661b9c36395511a4a09a40f6405b874204c41f48364807b16f431580690126189c531876b007a016c040862b0912144c3418083002e05c401d81cf00b201bc02881e32d3e430402e824f016e4e62049c03d00b6020431584890a261a0c03d80830d460c9405b805d125613e40ee8069037e097c01d4069826200ea02dc08101060c1a01ec08101060c1c02d85bd00b6122428986830b1a00f404180170d46507c315944300ba093c05b81b9035202bc69b84ef00d205c40f286270d925712034c16306fe01a202dc62b00b5021e952803080b7001c00b80498062011433c93c5122e228c0249229006d00f63158017010608ec313805b007a5544b7782ce80b71a0c3d6858d0a26298c24480af0dee578c02d805d036a3b1201ec62b0476020c00b83a102d600f434187ad0b1a144c17380af1d8900f6022803d0eb61d94313823b000e19e405f809306721e247de891101624f3404340bd833a0a34070402d854600b4ae840ab8c660072025c04b000500f638787130079026e5b38b2f1a2e2fd2048c88b172501f62d383790a4a0ab202dc48900b6578a03bc2cf00ee06d4101820105de0004495807d2bf101de0da820304020744167807700961a8c28984892bf213e403ec457288501de10182010ba60d0400040478f464c142b7401586da01dc023400d95fa02c2005c2b505e20ccc04880328007000400b800b001a46f400a87430006050c23d809b003a10bc28f807d018a189c56c81d7059e24349fd409b802e002c00691bd00020054001814308f600bc0c280e12896241c31a8627086224341674015802a02fc00080ab0546189c315809a8157005405f80e1030a005c005800d237a00040998491108206f431593dd0c4e1b2c80680aa802b00bc0068017001646f43658014800b001411640bb800a05d205cc0050725021e00280868077001401d40b3800a0f9a058c00518b502be0028226815b001410d40ab800a05ba054c005032d029e002823c814700140834025800a009204dc00503f50266002815e812f00142b04093800a0efa048c0050771023e00283a8811700141cd4089800a0e4203bc005019501d60028cda80df00145994069800a5072032c0052b9d0186002861880bf00141af4059800a1012026c00518ed012e00285d8809300146274047800a0bb2022c00505d501060028b64807f001464f403d800a2dda01bc00518d900c60028c408043001464640158d4a0b4c00b800b001a46f4000823b0c5618cc31a86272a4a3b0c00a849d0b7a12bc107933d0eb20a2c1198ef905f600848068028802b005c005800d237a000435f86270d4a18ac61d9415018a0c6400a876724fe0a2c6f54015847604541dd82cf04da4fe412188eb0eb611c2006c00d00020054013800b04760b3c87e93d12a2e00bc3528031007a11f44dc859d05f60a0c01b403daa2e009c179831b068200de0b2816903d606ac0248114806300540068001004e189c2bd8021800a424405681972a9600841b68bd51986095a010c005186206349234015801a00042cb8599059e005400ec6830d4a10bc1a0851d0d9d0056002800b000201cc00a803d027100560068001059e1a0c0398743001600540c280bf276a189c0c4801d0dd61c0405e401d803a0514ba39117037e02bc26180f2803b07ac0348578802b00042cb80730b320034167862b003a0df400a401d816e0c8431a8076802b0004039801a801b00040c3800d00e609bc172839920fd003600085bd030e13a4af38007001643f4b79834102ca05a49fc81ed003a06f4069400b85de0002001c3850c4e34e2000c0050006002c1af82cf000200842cd4001800a00341af800b000609b47d1808d059e028c002835f21663e8c2d38001003e0cec03a81391fce431479f81bb06c60f9c08095cb00b1000e002800d00160d7c0018015000a0d7c85880e3093a15140189527029208040a181691fce3dd41028f3e806300141af90b1002e42cc8de8203036e06c40d083e71e7e3e8c0ab8c05020a1f9c3fd8807294e57fc04d906d06763dd4a3f82790081000e002849d001a002c1af851d0a3612dc01b90b3018215140018201036200fc7ba81cb039200c2001c00506be42cc7f3815b01be12dc85084670a36147424e80350a8a01147ba8143003e10c412c80470062000c8e54047800a07842028ef905a64cf2022c00506be00fc0d296751f4500fe79f926926dd00de002835f0b36088c16885a50a8a3cfc7f381490286037c1028f748063424477c933d05b20a6c7d58008805f001409c4001874a0002010c18721fe198432c8781254e4fbca9382010286) (q (ReplayFast.packedGroup 6 0x3f548e28159006a045a017c013000218d431580050f02505436580f70d7e1ba4106806704663d2409d4027800a08fc00980010c56004c00180050b92009c9e895170af6000400e8627001e005c01183d1005e08a4024809324da2f3c03c9021162627d461540238cf2127417c931b0a0a244401190bb009200ce6619750805f0f4411580af27321c445db80790242068c9978c22804f004c00180050002189c2e4800f002e0fcc01085bd000e18ac011931b24ca08aa011c007122242ec6da80488043004c0008003000a024c02c401d803a0fcc0098003000a1724000800f002e16f400380210cf218aca2e8d8d009100860098627000100760098003000a17240c3800f002e00741e883992baa5174ba085bd04120f74003802716c6012200ec013000600142e48001001e005c00e9741017e08242de80072636244401386272176008c01080ac804f004c3158000804309f433c877500ea582c01f8041127e0082011d1d52dc6312200ec01b0026000c00285c900021e040078017022a0a5c2d985bd036e06ec0de8759000e19e431586350c4e18cc9c88dad27b65cd400e8501282a1ad436586e92de6557c48982f901aa0b040049131020650e416a815b1f4e0c4a00ec013000a000431593db000e061c2d380171faa20e40119349003a3e749c691c4803b004c000862b001e001c33c80170af60be493984a501322f3c75b4013800a124cb7781870b9a5744299801d01a24c2c1f98012803b0014027806f002700140278071022a01742e69090800b004c007800518ae01342118c3c800b003c0028007003a007e04380b0803b0014003801d001e007c04592a50175001600e804b0476001400f80bf01560dd408a8759095e4c8a00fc01d003e2c6458a8209162601bc32a401f803a003c025801f0c4e18ac037804712461f3494c808118a5007e151803903e618aca2e873707f634749724005801e02c4018802b0c26230448d8004803b1a8c11d800f002e007c00e945d004e0b3c3418a630a26122437f82770c56189c03b803b034e087c0298085070650445ef4027803e174c03082ce803b009c00f8077001e005c01786f5003a18ac1a0875b007a04c4524806918a500761f18627002e01fc03d851901460a84167801d00b100be1f186270d4615cc03d85190146027c0414027803e005c3a185730ba6080c036401f801e007c1d782a3004e02fc14780730c4e00e4315803b0036517468e83230aee0f7200fc00f008601cc3138033003602bc1158bef0e22149493e81c307d5004e032874d003e003c395801324fa025a009c06b02e61d340318013003e000456a85cd073200646e3802e80d71d34009801f001e0004035872b0e9a01f49668ad480d716f4035407d87e62f3c96c872b0e0e1d348678ad480d71d34000826d059e17347d140138026001c2de80768027003c3838017241e244485d8679034207d4395874d0002004c682879d0a021a6c0358fa30b9a01da035c0630e9a00041d880772b3e0a3a031c72b001e018c31c94e70f39018e3a680b3036e003c00b87070f12245c46290ad0e9a1cac00091b3162a1c1c3c48917118a455c48890bb263a0fcc395874d003e034496c8aed0152433c2e9838680c3005c00185130c6618d418391bc80671664031400f804a003c019805b808a005c14c82d7067a1e5c15a4025802a02fc044400f80c20f8c00a80170066018402d8001004a0f8c047804500d6553c3d0892322f62494455859b072a0d6c03e91d70a96423c00780070872079c02c85012bc501ae02d800100c20f8c01980170ba6029c012c3e3008a023c1a5802f118259ec0038e490049016e035805a81070164150406d87b212cc28c91bc80d701841f1801480b7005c022803305320d2c460805b05e2184c15a405b802e0114019829900c20f8c187805b0c4e0dd419980630c560cf42f58733232e0d4c1ac832d10d2248ca47822a80b71a8c14c80450696230411d80950c4e001c199868314c6144c24486ff0c66069c13b862b062201ac6bd805b01a203ba030c03300ed01760278019adde14c437987010b9a061c24995d100e21a8c3c0806100b215b40b397490de200641268305086e435402e80a0809f5bbc2e68187092601c405f8491081e0f140ea8303037a19fc00f8d3527ba189c036962d09fd00ce04182d7013a00cc249812d009e5bbc2e686f325ee15ca019c2b50b7a001c04e808305ae0114178862706661ccc0968032813b020c16b80bd071d020e02280170676027414b80b5000204f408a96930366161415a852301060cf205ac09d052e0cec08a85bd016a18ac1ac40b5813a005c00380b511b2229c15a9229111606ccb4982f0816b027468182b4813b027419d804506a601c400182f10b921a640d99169124e224c05b80b50a060ad41cc830f01721b8a05ac0b5002d02de00b87b3016b189c19a409d800201c41a9409380e21a14352932306361ecc0f7847b28aa189cb15943e81071cac386832904924d4a02ec1bd07dd014602880b1008a18ac01b9299122246bc0c184190ed21b1c35e80310c264ac40158007007a122426380b506810146313862b00ba01440418359061e0ad438a923b0679020e00b86270c56020494c891121760842034c6270c5601a4040cc672c6a30e2034d6e7043211c202ec17b18aa) (ReplayFast.packedGroup 5 0x84004400b8002189c02f40098016004c004800100be000c008862700362edc00e40218a621a8c24985cd0c4e1b1ca8c84f48017000402f801f00261c040c892550b7a001c1d183f3000602fc10480210cda124c1e6800b07a2189c5db80f08043064400f85b102ba007c2d8800100be1dac29880130e02064492a85bd000e0e8c1f986f30dd61e041e686b903fe0f4431380bf0412000c5db96ff01e21b9c005401f802600243c080030002017c31a86270c661d5c5db8213003e0fcc010839900de0054b7792ab0e223474707800e80431e040c885bd02664f6c2d980a50526088407696ef08b1007eb7780030002017c3138bb7001216f4003801b003b015c178401b802e437c8c68927124622243e696b124ca0afa008c003002e005438892650cf2246448d88890fa2003c872955304162ff2007ccc317b1002e00180170366437c17840098002017c3c0800900160cbc3ab400b80125bbc000805f0c4e004c2de8007001e16f400384210306002a004c00100221b1c00440118de60662004c5b10011003e00b8003002215f415f8bfd191e1c441054009802616f421a80070002017c0ea80090032003c21092b1002a420200cc5310c4e5462007c0170006000402f86270dce00442be800e8023000c5c987371852154400b400983aa14c437987010a42005c00985bd000e0eec000805f0ed61e0400183f300b200640b3875903fe11c4313857b01f2086486a801117260cdc16680091935004e000862b00bd003e0d981c11891002638891908007000402f8003000e00162de80508007011400f80450002017c00b803124ca2464444800500565ac40014005830e000402f801721ba18ac02440038c5600da000c01d000202fc07040018026000c0028001003a189c2e481870f02003c00b80270b7a16c42d98009004255fc01180ed003618cca2a401b8c5614041cf83a1000e00a407d801a805318ac003867907a2043c1f482f90e524c6c48890bb009200a409780331b69006e33c801b037e091c09093a506c20124394802f045613dc0c7402f8e224b940d1932f0151008e0108013000200142de81368043004c000801d004e00241d080050006005c2d8800f030e17242de80070c4e1e042d3802105b60cec7ce91c5011a00bc1e8835d0c564fcc0118157221900be0df835512ed00860138013000600142e48187001e005c0da81b9037a3e749f9801b044a0a9c1eb83b1005200841504009800a004c00185b30002172400e85bd000e189c1dd8781002e1dc428884710c5618d4319939127b64b9c18380ed020603a401793f5007200d408e8008807306e40de8368806b))) (q (ReplayFast.packedGroup 4 0xb3a005c00b004a0034005805a801b002c004852b073216f4ae896ef002a001c23f830f06de0b5c001864d002e003449389231112224c86b93d7076e190432482f11b4a43bcad68108801b000c8c682f08017000402f80090e86000c00b800b010a003429585bd0b925bbc003812b2636246448888932176004466191970c4e2e92006c00b010a000402f800f00260cac00c800d00a90066001800100be0b8c18f89230481004e0018b5515ea0b8c491973080231a6403c84d10af610e49fd400b801600240018b490e2600445ef852b0b7a5bbc5bd800717b21cdc33c8e0e8023000c000805f05c6248c8ea96c48017000c1cc8bdf00162f94399927d17b500360bd800c801f000c000805f002e06040bd400980120004028805e801308fc00980110cf2127400487810002061c00c83992636244485d801b001e1a94068959f00e25bbc2e680c91266033a00cc01300220024000805f0ed61e0400e89112176003c351849300e25bbc2e68701003243e423895b70dce59fc35c401da53218ac61c400f80060074007910918650076a17918d190d006e001809b0ab650ba009c0110cf2002400180bf04122bcc00989230f9a1e343c383b307a21b44235945d18425694240918b1585004ea17919f1759004615a80098002017c00f85bd000e) (q (ReplayFast.packedGroup 2 0x17c00b80bf04121724ae8813308fe0a24005800d0e6e0d4c33e90c70bd20d62006c2dd063a0af40488ab68017000402f8009000a06442e4813319421c1417283d10512574423f8003017e082434d85bd000e5a5401687770cf234240788b6312321b648648ab6800b000402f80050002017c004800b025a) (ReplayFast.packedGroup 1 0x805f00a20014004800307e60b82001c009000a16f400381912d265a5401680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38173 : (runProg 6 (evenMask 217) (s38173,get4 s38173 0) p38173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h79 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z7536 u47 47),(R u1 Z4 1)⟩,⟨(R u79 (R u78 Z785 78) 79),(R (R Z4450 u32 32) u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u79 Z1595 79),(R Z5559 u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u116 Z2598 116),Z6533,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u68 Z171 68),Z3645,(R Z7773 u47 47),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),Z4640,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z5669 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6758,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨Z1176,(R Z5217 u91 91),Z1176,Z1176⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7052 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4272,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1358,(R Z5426 u91 91),Z1358,Z1358⟩,⟨Z2245,Z6306,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7319 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3485,(R Z7604 u64 64),(R u65 Z25 65)⟩,⟨Z882,Z4484,Z882,Z882⟩,⟨Z1729,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2665,(R Z6568 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z225,Z3708,(R (R Z7816 u47 47) u64 64),Z225⟩,⟨Z1094,Z4702,Z1094,Z1094⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6812,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨(R u120 Z1221 120),(R (R Z5244 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R Z7106 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4328 u91 91),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1436,(R Z5453 u91 91),Z1436,Z1436⟩,⟨(R Z2292 u106 106),Z6368,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7391 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3543,(R Z7664 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z928,(R Z4528 u112 112),Z928,Z928⟩,⟨Z1782,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3739,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1120,(R (R Z5116 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u110 Z1967 110),Z5809,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z6877 u64 64),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨Z523,(R Z4150 u106 106),Z523,Z523⟩,⟨Z1296,Z5304,Z1296,Z1296⟩,⟨(R Z2159 u46 46),(R Z6166 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3027 121),(R Z7187 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4376,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1478,(R Z5486 u91 91),Z1478,Z1478⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6418,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u120 Z3301 120),Z7438,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,(R Z7715 u47 47),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4580 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z6686 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1148,(R Z5154 u106 106),Z1148,Z1148⟩,⟨Z2010,Z5872,Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z6970 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4212,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1330,(R (R Z5351 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2226,(R Z6232 u64 64),Z2226,Z2226⟩,⟨Z3091,(R Z7264 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1533,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1533,Z1533⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6491 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R Z7478 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R Z7556 u64 64),(R u1 Z11 1)⟩,⟨Z833,(R (R Z4459 u32 32) u96 96),Z833,Z833⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6538,Z2611,Z2611⟩⟩,⟨⟨Z175,Z3675,(R Z7784 u47 47),Z175⟩,⟨(R u117 Z1059 117),(R Z4651 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R (R Z5710 u106 106) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6773,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1180,Z5227,Z1180,Z1180⟩,⟨Z2035,(R Z6026 u64 64),Z2035,Z2035⟩,⟨(R u57 Z2948 57),Z7071,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4288 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1394,Z1394⟩,⟨Z2254,Z6326,Z2254,Z2254⟩,⟨(R Z3180 u64 64),(R Z7342 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7618,(R u65 Z29 65)⟩,⟨Z895,Z4492,Z895,Z895⟩,⟨Z1739,(R (R Z5602 u32 32) u96 96),Z1739,Z1739⟩,⟨(R u116 Z2700 116),(R Z6590 u47 47),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3718,(R Z7826 u64 64),(R Z250 u14 14)⟩,⟨Z1104,Z4728,Z1104,Z1104⟩,⟨(R Z1948 u46 46),(R Z5760 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2844 117),Z6824,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3885,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1239 57),Z5263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7127 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4344 u91 91) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1444 u91 91),(R Z5462 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6380,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3244,Z7400,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3548,Z7673,(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,Z4546,Z941,Z941⟩,⟨Z1790,(R (R Z5620 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u53 Z2729 53),(R Z6652 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨Z1124,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1124,Z1124⟩,⟨Z1977,(R Z5822 u112 112),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2903 116) 120),Z6904,(R u120 (R u116 Z2903 116) 120),(R u120 (R u116 Z2903 116) 120)⟩⟩,⟨⟨Z546,(R Z4163 u112 112),Z546,Z546⟩,⟨Z1305,(R (R Z5327 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R Z7212 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4388,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1496,(R Z5496 u91 91),Z1496,Z1496⟩,⟨(R u79 Z2440 79),(R Z6437 u47 47),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3323,(R Z7452 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3596,(R Z7724 u47 47),(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R Z4588 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R (R Z5640 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3805,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,Z5163,Z1157,Z1157⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R Z7000 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4228 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1337,(R Z5374 u106 106),Z1337,Z1337⟩,⟨Z2233,Z6260,Z2233,Z2233⟩,⟨(R u116 Z3095 116),(R Z7277 u64 64),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4435 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u78 Z1543 78),(R (R Z5519 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6496,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,Z7578,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4463 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5589 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6548,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z187 1),Z3683,(R (R Z7795 u47 47) u64 64),(R u1 Z187 1)⟩,⟨(R u117 Z1067 117),(R Z4668 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z5722,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R (R Z5235 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2056 u56 56),Z6054,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2952 57),(R Z7081 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4312,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1403,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1403,Z1403⟩,⟨Z2266,(R Z6346 u64 64),Z2266,Z2266⟩,⟨(R (R Z3184 u46 46) u64 64),Z7364,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R Z7626 u64 64),(R u65 Z33 65)⟩,⟨Z911,Z4504,Z911,Z911⟩,⟨Z1761,(R (R Z5607 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u116 Z2706 116),(R Z6600 u64 64),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z264,Z3726,(R (R Z7841 u47 47) u64 64),Z264⟩,⟨Z1110,(R Z5063 u106 106),Z1110,Z1110⟩,⟨Z1954,(R Z5776 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2848 117),Z6843,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4127,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),(R Z5272 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),(R Z7151 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4360 u91 91),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1450,(R (R Z5470 u91 91) u106 106),Z1450,Z1450⟩,⟨(R u110 Z2322 110),(R Z6400 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3258,(R Z7420 u47 47),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3572,(R Z7681 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,(R Z4558 u106 106),Z966,Z966⟩,⟨Z1808,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z6664 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3775,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1128,(R (R Z5125 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1998 u47 47),(R Z5838 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6931 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4186,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1315,Z1315⟩,⟨Z2217,Z6196,Z2217,Z2217⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7226 u64 64),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4416,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1500,(R Z5506 u91 91),Z1500,Z1500⟩,⟨Z2444,Z6453,Z2444,Z2444⟩,⟨Z3337,Z7462,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R Z7740 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),Z4604,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5645 u32 32) u96 96),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2753,Z6725,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3823,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1162,Z5186,Z1162,Z1162⟩,⟨Z2022,Z5978,Z2022,Z2022⟩,⟨(R u121 Z2936 121),(R Z7021 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,Z4248,Z595,Z595⟩,⟨Z1342,Z5396,Z1342,Z1342⟩,⟨Z2237,(R Z6282 u47 47),Z2237,Z2237⟩,⟨Z3101,(R Z7284 u47 47),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z756 79),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1548 u96 96),(R Z5535 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,Z7502,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7588,(R u65 Z21 65)⟩,⟨Z864,(R (R Z4468 u32 32) u96 96),Z864,Z864⟩,⟨Z1712,(R (R Z5593 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u116 Z2647 116),(R Z6558 u47 47),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3691,(R Z7805 u47 47),(R u65 Z208 65)⟩,⟨Z1087,Z4688,Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R Z5737 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),Z6794,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1211,(R (R Z5239 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u120 Z2066 120),Z6074,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2956 57),(R Z7094 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1418,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1418,Z1418⟩,⟨Z2278,Z6358,Z2278,Z2278⟩,⟨Z3206,(R Z7380 u47 47),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,(R Z7651 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z916,Z4512,Z916,Z916⟩,⟨Z1765,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z6618 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨Z1116,(R Z5090 u91 91),Z1116,Z1116⟩,⟨Z1962,Z5795,Z1962,Z1962⟩,⟨(R u120 Z2893 120),(R Z6862 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z515 u15 15),Z4142,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1282 u91 91),(R Z5285 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨(R u57 Z3013 57),(R Z7162 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4370 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1472,(R Z5478 u91 91),Z1472,Z1472⟩,⟨(R u110 Z2328 110),Z6410,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3263,(R Z7431 u47 47),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3583,(R Z7694 u47 47),(R u4 Z145 4)⟩,⟨Z970,(R Z4566 u106 106),Z970,Z970⟩,⟨Z1816,(R (R Z5630 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R Z6677 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3782,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,Z5139,Z1137,Z1137⟩,⟨Z2005,Z5855,Z2005,Z2005⟩,⟨(R u57 Z2920 57),Z6941,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4200,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1322,(R (R Z5346 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R u116 Z3086 116),(R Z7247 u64 64),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4426 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1518,(R (R Z5510 u32 32) u96 96),Z1518,Z1518⟩,⟨(R Z2448 u112 112),Z6470,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3352,Z7469,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,(R Z7758 u64 64),(R u68 Z167 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4624 u112 112),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1862 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1167,(R Z5211 u91 91),Z1167,Z1167⟩,⟨Z2026,Z5990,Z2026,Z2026⟩,⟨(R u121 Z2940 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4262 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1349,Z5409,Z1349,Z1349⟩,⟨Z2241,(R Z6291 u64 64),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7296,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4445 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1568,(R Z5549 u106 106),Z1568,Z1568⟩,⟨Z2560,(R Z6522 u47 47),Z2560,Z2560⟩,⟨Z3413,Z7517,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z7538 u64 64),(R u1 Z8 1)⟩,⟨(R u79 (R u78 Z786 78) 79),(R (R Z4452 u32 32) u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u79 Z1599 79),Z5563,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u116 Z2599 116),Z6534,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u68 Z172 68),Z3647,(R Z7775 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z4642,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z5687 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6761 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R Z5219 u91 91),Z1177,Z1177⟩,⟨Z2031,Z6010,Z2031,Z2031⟩,⟨(R u121 Z2945 121),(R Z7067 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4275 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1363,(R Z5428 u91 91),Z1363,Z1363⟩,⟨Z2247,Z6309,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7329 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7609 u47 47),(R u65 Z26 65)⟩,⟨Z885,(R Z4487 u112 112),Z885,Z885⟩,⟨Z1734,(R (R Z5599 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6570,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z228,Z3710,(R Z7820 u47 47),Z228⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨Z1936,Z5752,Z1936,Z1936⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6815 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z450,Z3882,Z450,Z450⟩,⟨(R u120 Z1224 120),(R (R Z5245 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),(R Z7115 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4332 u91 91) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5457 u91 91) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2293 u112 112),Z6370,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7396 u47 47) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3545,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,Z4532,Z935,Z935⟩,⟨Z1787,(R (R Z5617 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z6642 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3741,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1121,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨(R u110 Z1968 110),Z5814,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u120 Z2899 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4152 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1299,Z5305,Z1299,Z1299⟩,⟨(R Z2162 u46 46),(R Z6168 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3028 121),Z7191,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4380,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1484,(R (R Z5488 u91 91) u112 112),Z1484,Z1484⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6422,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7441 u47 47),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,(R Z7717 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z4582 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z6687 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3792,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1151,(R Z5156 u106 106),Z1151,Z1151⟩,⟨Z2012,Z5914,Z2012,Z2012⟩,⟨(R u57 Z2929 57),(R Z6981 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4216 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,(R Z5353 u106 106),Z1331,Z1331⟩,⟨Z2228,Z6234,Z2228,Z2228⟩,⟨(R u116 Z3092 116),(R Z7269 u47 47),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1534 78),(R (R Z5515 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6492 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3372,(R Z7480 u47 47),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R Z7560 u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4460 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6541,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3677,(R Z7786 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R Z4652 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5714 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),(R Z6778 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,(R Z5228 u112 112),Z1181,Z1181⟩,⟨Z2052,(R Z6028 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2949 57),Z7072,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4292,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1396,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1396,Z1396⟩,⟨Z2256,Z6330,Z2256,Z2256⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7350 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7620 u47 47),(R u65 Z30 65)⟩,⟨Z899,Z4494,Z899,Z899⟩,⟨Z1741,(R (R Z5603 u32 32) u96 96),Z1741,Z1741⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6592 u47 47),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z254 u14 14),Z3719,(R (R Z7831 u47 47) u64 64),(R Z254 u14 14)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨(R Z1949 u46 46),(R (R Z5769 u106 106) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6828 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,Z3886,Z464,Z464⟩,⟨(R u57 Z1242 57),Z5265,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6129,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),(R Z7136 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4346 u91 91),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5463 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6382,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3246,Z7401,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R Z7675 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z942,Z4548,Z942,Z942⟩,⟨Z1797,(R (R Z5622 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u53 Z2731 53),Z6653,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3761,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1125,(R (R Z5121 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1981,Z5827,Z1981,Z1981⟩,⟨(R u120 (R u116 Z2904 116) 120),(R Z6914 u47 47),(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4164 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,Z5339,Z1310,Z1310⟩,⟨(R Z2210 u47 47),Z6190,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3050 u91 91),(R Z7214 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z737 79),Z4392,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1497,(R Z5498 u91 91),Z1497,Z1497⟩,⟨Z2441,(R Z6446 u64 64),Z2441,Z2441⟩,⟨Z3327,(R Z7458 u47 47),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3599,(R Z7726 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),Z4592,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z6716,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3806,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,Z5164,Z1158,Z1158⟩,⟨Z2018,Z5962,Z2018,Z2018⟩,⟨(R u121 Z2933 121),(R Z7008 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4236,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1338,(R (R Z5375 u106 106) u112 112),Z1338,Z1338⟩,⟨Z2234,Z6262,Z2234,Z2234⟩,⟨(R u116 Z3096 116),Z7278,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4436 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1544,(R (R Z5520 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6497,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7492,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,Z7579,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4464 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5590 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6549,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3684,(R Z7800 u47 47),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z4672 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),(R Z5732 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2817 53),Z6782,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R (R Z5236 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z6061,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4314 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1404,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1404,Z1404⟩,⟨Z2267,(R Z6348 u64 64),Z2267,Z2267⟩,⟨(R u110 Z3196 110),(R Z7367 u47 47),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R (R Z7631 u47 47) u64 64),(R u65 Z34 65)⟩,⟨Z913,Z4506,Z913,Z913⟩,⟨(R Z1762 u106 106),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6602,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u78 Z268 78),Z3727,(R (R Z7847 u47 47) u64 64),(R u78 Z268 78)⟩,⟨Z1113,(R (R Z5075 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u110 Z1955 110),(R Z5786 u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u120 (R u116 Z2890 116) 120),(R Z6847 u64 64),(R u120 (R u116 Z2890 116) 120),(R u120 (R u116 Z2890 116) 120)⟩⟩,⟨⟨(R Z490 u106 106),Z4128,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R Z5276 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7155 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4364 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1455,(R (R Z5471 u91 91) u106 106),Z1455,Z1455⟩,⟨(R u110 Z2323 110),Z6402,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3259,(R Z7422 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,(R (R Z7686 u47 47) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z967 u91 91),(R Z4560 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,(R (R Z5626 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z6669 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3776,Z330,Z330⟩,⟨Z1129,(R (R Z5126 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R Z5842 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4188,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,(R (R Z5343 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨(R Z3075 u64 64),(R Z7235 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z4420,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1505,(R Z5507 u91 91),Z1505,Z1505⟩,⟨(R u79 Z2445 79),Z6454,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3339,Z7463,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R Z7747 u64 64),(R u68 Z164 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4612,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1857 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6726,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3830,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,Z5190,Z1163,Z1163⟩,⟨Z2023,Z5982,Z2023,Z2023⟩,⟨(R u121 Z2937 121),(R Z7026 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1344,(R Z5402 u112 112),Z1344,Z1344⟩,⟨Z2238,(R Z6284 u47 47),Z2238,Z2238⟩,⟨Z3105,(R Z7286 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1553,Z5539,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6512,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,Z7507,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z7592,(R u65 Z22 65)⟩,⟨Z865,Z4472,Z865,Z865⟩,⟨Z1717,(R (R Z5595 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u116 Z2648 116),(R Z6560 u47 47),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3692,(R Z7807 u64 64),(R u65 Z212 65)⟩,⟨Z1088,Z4690,Z1088,Z1088⟩,⟨Z1919,Z5738,Z1919,Z1919⟩,⟨(R u53 Z2821 53),Z6795,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2068 120),Z6078,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2973 121),Z7096,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4322 u91 91),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1419 u32 32),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6361,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3538,(R Z7657 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R Z4516 u106 106),Z917,Z917⟩,⟨Z1770,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R Z6626 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3735,Z281,Z281⟩,⟨Z1117,(R (R Z5102 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1963,(R Z5796 u112 112),Z1963,Z1963⟩,⟨(R u120 Z2895 120),(R Z6868 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,⟨Z1288,Z5289,Z1288,Z1288⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨(R u57 Z3014 57),(R Z7164 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4371 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1473,(R Z5479 u91 91),Z1473,Z1473⟩,⟨Z2347,Z6412,Z2347,Z2347⟩,⟨Z3291,(R Z7433 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3585,(R Z7696 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R Z4568 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R (R Z5631 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u117 Z2741 117),(R Z6678 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3784,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1141,Z5145,Z1141,Z1141⟩,⟨Z2007,Z5856,Z2007,Z2007⟩,⟨(R u57 Z2921 57),(R Z6943 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4202 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,(R (R Z5347 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2223,(R Z6222 u47 47),Z2223,Z2223⟩,⟨(R u116 Z3087 116),Z7248,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4427 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,Z6474,Z2472,Z2472⟩,⟨Z3353,(R Z7471 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3639,(R Z7760 u47 47),(R u68 Z168 68)⟩,⟨Z1023,Z4626,Z1023,Z1023⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5660,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2762 53),Z6740,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3839,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1169,(R (R Z5212 u91 91) u106 106),Z1169,Z1169⟩,⟨Z2027,Z5998,Z2027,Z2027⟩,⟨(R u121 Z2941 121),Z7038,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4263 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1351,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1351,Z1351⟩,⟨Z2242,(R Z6292 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7298,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4446 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1571,(R Z5550 u106 106),Z1571,Z1571⟩,⟨(R Z2581 u52 52),(R Z6524 u47 47),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3415,(R Z7521 u64 64),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z7545 u64 64),(R u1 Z9 1)⟩,⟨Z811,(R (R Z4457 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1601 u91 91) u96 96),Z5564,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u116 Z2601 116),Z6536,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7779 u47 47),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),Z4644,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1881 53),(R Z5692 u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6763 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1178,(R Z5220 u91 91),Z1178,Z1178⟩,⟨Z2032,(R Z6018 u47 47),Z2032,Z2032⟩,⟨Z2946,Z7068,Z2946,Z2946⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4284,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1364,(R Z5429 u91 91),Z1364,Z1364⟩,⟨Z2248,Z6310,Z2248,Z2248⟩,⟨Z3158,(R Z7331 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7615 u47 47),(R u65 Z27 65)⟩,⟨Z887,(R Z4488 u112 112),Z887,Z887⟩,⟨Z1735,(R (R Z5600 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u116 Z2694 116),Z6578,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z244,Z3712,(R Z7822 u64 64),Z244⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨Z1937,(R (R Z5754 u106 106) u112 112),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6817 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z456,Z3883,Z456,Z456⟩,⟨(R Z1229 u96 96),(R (R Z5246 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2981 121),(R Z7117 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4336 u91 91),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5459 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6372,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3237 u47 47),Z7398,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R Z7670 u47 47),Z88⟩,⟨Z938,Z4536,Z938,Z938⟩,⟨Z1788,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1788,Z1788⟩,⟨(R u53 Z2727 53),(R Z6649 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3756,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1122,(R (R Z5118 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u110 Z1970 110),Z5815,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u120 Z2901 120),(R Z6898 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u79 Z532 79),Z4158,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1300,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1300,Z1300⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z7197,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4382 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1487,(R (R Z5492 u91 91) u112 112),Z1487,Z1487⟩,⟨Z2438,Z6426,Z2438,Z2438⟩,⟨Z3317,(R Z7443 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3594,(R Z7720 u47 47),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R Z4584 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6688 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3801,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,Z5159,Z1155,Z1155⟩,⟨Z2013,Z5923,Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z6989 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4220,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,Z5372,Z1335,Z1335⟩,⟨Z2230,Z6253,Z2230,Z2230⟩,⟨(R u116 Z3093 116),(R Z7271 u64 64),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1535,(R (R Z5516 u32 32) u96 96),Z1535,Z1535⟩,⟨(R (R Z2480 u46 46) u64 64),Z6493,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3373,(R Z7482 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R (R Z7565 u47 47) u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4461 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5587 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z6545,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z180 1),Z3680,(R Z7788 u47 47),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z4656 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5716 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),Z6779,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5232,Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6042,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2950 57),Z7077,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4308,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1397,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1397,Z1397⟩,⟨Z2259,(R Z6338 u47 47),Z2259,Z2259⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7352 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨Z901,Z4496,Z901,Z901⟩,⟨Z1744,(R (R Z5605 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6597 u64 64),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u78 Z262 78),Z3722,(R Z7834 u47 47),(R u78 Z262 78)⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨Z1951,(R (R Z5772 u106 106) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2846 117),(R Z6836 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z3914 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6130,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z7142 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4348 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1446 u96 96),(R (R Z5464 u91 91) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6390 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3247,Z7411,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,(R Z7677 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z956,Z4552,Z956,Z956⟩,⟨Z1802,(R (R Z5623 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2732 53),Z6654,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3762,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1126,(R (R Z5122 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1984,Z5835,Z1984,Z1984⟩,⟨(R u120 Z2905 120),(R Z6916 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4166,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1311,(R (R Z5340 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2212 u47 47),Z6193,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3052,Z7217,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z738 79),Z4398,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1498,(R Z5500 u91 91),Z1498,Z1498⟩,⟨(R u79 Z2442 79),(R Z6448 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3331,(R Z7460 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3603,(R (R Z7731 u47 47) u64 64),(R u68 Z161 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4596 u112 112),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u68 Z1851 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z6719,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3808,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,Z5171,Z1160,Z1160⟩,⟨Z2020,Z5970,Z2020,Z2020⟩,⟨(R u121 Z2934 121),(R Z7013 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4244,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1339,(R Z5376 u106 106),Z1339,Z1339⟩,⟨Z2235,Z6270,Z2235,Z2235⟩,⟨Z3097,(R Z7280 u47 47),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4438 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u78 Z1545 78),Z5531,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6500,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,(R Z7500 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z7580,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4466 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z6550,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3689,(R Z7802 u64 64),(R u65 Z206 65)⟩,⟨Z1070,Z4676,Z1070,Z1070⟩,⟨(R u117 Z1913 117),(R Z5733 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z6787,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2060,Z6062,Z2060,Z2060⟩,⟨(R u57 Z2954 57),Z7087,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1409,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1409,Z1409⟩,⟨Z2268,Z6350,Z2268,Z2268⟩,⟨(R u110 Z3200 110),(R Z7369 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,(R Z7642 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,Z4508,Z914,Z914⟩,⟨(R Z1763 u106 106),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 (R u116 Z2710 116) 120),Z6606,(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩⟩,⟨⟨(R u78 Z269 78),Z3729,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨(R u110 Z1959 110),(R Z5787 u106 106),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u120 (R u116 Z2891 116) 120),(R Z6853 u47 47),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z493,(R (R Z4138 u32 32) u96 96),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5278 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z6140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),(R Z7157 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4366 u91 91),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1459,(R (R Z5472 u91 91) u106 106),Z1459,Z1459⟩,⟨(R u110 Z2325 110),Z6406,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3260,Z7423,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3577,Z7688,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4563 u106 106) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,(R (R Z5627 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R Z6670 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨Z1134,Z5129,Z1134,Z1134⟩,⟨(R Z2003 u47 47),(R Z5846 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2917 57),Z6935,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4192,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1317,(R (R Z5344 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨(R Z3076 u52 52),(R Z7237 u64 64),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4422 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1507,(R Z5508 u91 91),Z1507,Z1507⟩,⟨(R u79 Z2446 79),Z6462,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3341,(R Z7467 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,(R Z7753 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z6730 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,(R (R Z5195 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2024,Z5986,Z2024,Z2024⟩,⟨(R u121 Z2938 121),(R Z7028 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z619,(R Z4254 u91 91),Z619,Z619⟩,⟨Z1346,Z5405,Z1346,Z1346⟩,⟨Z2239,(R Z6289 u64 64),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7291 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,(R (R (R Z4443 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨Z1564,(R Z5542 u106 106),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R Z7511 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R Z7596 u64 64),(R u65 Z23 65)⟩,⟨Z869,(R Z4474 u106 106),Z869,Z869⟩,⟨Z1723,(R (R Z5596 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u116 Z2649 116),(R Z6565 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3696,(R Z7809 u47 47),(R u65 Z213 65)⟩,⟨Z1090,Z4692,Z1090,Z1090⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z6801,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1215 120),(R (R Z5241 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2072 120),(R Z6098 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2974 121),Z7098,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4324 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),(R Z5449 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6362,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7387 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3539,(R Z7659 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z919,Z4520,Z919,Z919⟩,⟨Z1771,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1771,Z1771⟩,⟨(R u53 Z2723 53),(R Z6628 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z291,Z3737,Z291,Z291⟩,⟨Z1118,Z5114,Z1118,Z1118⟩,⟨(R u110 Z1965 110),Z5805,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6869,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R Z518 u15 15),Z4144,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1291,(R Z5296 u112 112),Z1291,Z1291⟩,⟨(R Z2157 u46 46),(R Z6158 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3015 57),(R Z7166 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4372 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1474,(R (R Z5481 u91 91) u112 112),Z1474,Z1474⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6414,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R u120 Z3292 120),Z7434,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3586,(R Z7702 u47 47),(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R Z4570 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R Z6680 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3786,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1143,Z5147,Z1143,Z1143⟩,⟨Z2008,Z5862,Z2008,Z2008⟩,⟨(R u57 Z2922 57),(R Z6945 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4203 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1326,(R (R Z5349 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2224,(R Z6224 u47 47),Z2224,Z2224⟩,⟨Z3088,Z7252,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4428 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1531,(R (R Z5512 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6489 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R Z7473 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,(R Z7762 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),Z4628,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5662,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2763 53),(R Z6747 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3840,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1172,(R Z5214 u91 91),Z1172,Z1172⟩,⟨Z2028,Z6000,Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z7042,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4264 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1353,(R Z5423 u91 91),Z1353,Z1353⟩,⟨Z2243,Z6294,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7302,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4448 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1593 79),Z5553,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2582 u52 52),(R Z6530 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3417,Z7526,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R Z7551 u64 64),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R (R Z4458 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5571 u112 112),Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z6537,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u68 Z174 68),Z3671,(R Z7781 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),Z4648,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),(R Z5708 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),Z6767,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1179,(R (R Z5222 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2034,(R Z6020 u47 47),Z2034,Z2034⟩,⟨(R u57 Z2947 57),Z7070,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4287 u112 112),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1367,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1367,Z1367⟩,⟨Z2253,Z6318,Z2253,Z2253⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7340 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7617 u64 64),(R u65 Z28 65)⟩,⟨Z888,Z4490,Z888,Z888⟩,⟨Z1736,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1736,Z1736⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6581,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3713,(R Z7824 u47 47),(R Z249 u14 14)⟩,⟨Z1103,Z4724,Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z5759 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),Z6818,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3884,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R Z5261 u112 112),Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z6122,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2998 u106 106),(R Z7125 u47 47),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4340 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5461 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3243,Z7399,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3547,(R Z7672 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,Z4544,Z940,Z940⟩,⟨Z1789,(R (R Z5619 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R Z6650 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3758,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1123,(R (R Z5119 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1973,(R Z5818 u112 112),Z1973,Z1973⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6900 u64 64),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R Z543 u91 91),Z4160,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1302,(R Z5325 u91 91),Z1302,Z1302⟩,⟨Z2193,Z6182,Z2193,Z2193⟩,⟨(R u121 Z3037 121),(R Z7201 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4384 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1495,(R (R Z5493 u91 91) u112 112),Z1495,Z1495⟩,⟨Z2439,Z6428,Z2439,Z2439⟩,⟨Z3319,(R Z7450 u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3595,(R Z7722 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R Z4586 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R (R Z5638 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3803,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1156,Z5162,Z1156,Z1156⟩,⟨Z2014,Z5954,Z2014,Z2014⟩,⟨(R u121 Z2931 121),(R Z6991 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4224,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1336,(R Z5373 u106 106),Z1336,Z1336⟩,⟨Z2232,Z6254,Z2232,Z2232⟩,⟨Z3094,(R Z7275 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4434 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u78 Z1536 78),(R (R Z5518 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2507,Z6494,Z2507,Z2507⟩,⟨Z3375,(R (R Z7487 u47 47) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,(R Z7577 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4462 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6546,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3682,(R Z7790 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R Z4667 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),Z5719,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z6780,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1183,Z5234,Z1183,Z1183⟩,⟨(R Z2055 u56 56),Z6050,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2951 57),(R Z7079 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4310,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1398,Z1398⟩,⟨Z2264,(R Z6340 u47 47),Z2264,Z2264⟩,⟨(R Z3183 u46 46),(R Z7361 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z7624 u47 47),(R u65 Z32 65)⟩,⟨Z908,Z4502,Z908,Z908⟩,⟨(R Z1760 u106 106),(R (R Z5606 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 (R u116 Z2705 116) 120),(R Z6598 u64 64),(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩⟩,⟨⟨(R u78 Z263 78),Z3725,(R Z7836 u64 64),(R u78 Z263 78)⟩,⟨Z1108,(R (R Z5060 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u110 Z1952 110),(R (R Z5773 u106 106) u112 112),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2847 117),(R Z6838 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4126,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z5268 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6132,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z7144 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4352 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1447,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1447,Z1447⟩,⟨(R Z2320 u46 46),(R Z6398 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3256,Z7412,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,(R Z7679 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z964 u91 91),(R Z4556 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1803,(R (R Z5624 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R Z6662 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,Z3763,Z323,Z323⟩,⟨Z1127,(R (R Z5124 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨(R u120 Z2909 120),Z6917,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4182,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z5341 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2216,Z6194,Z2216,Z2216⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7224 u47 47),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4414,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1499,(R Z5501 u91 91),Z1499,Z1499⟩,⟨(R u79 Z2443 79),Z6450,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3335,Z7461,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R Z7738 u47 47),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),Z4600,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z6721,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3809,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,(R Z5177 u112 112),Z1161,Z1161⟩,⟨Z2021,Z5974,Z2021,Z2021⟩,⟨(R u121 Z2935 121),(R Z7015 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4246,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1340,(R Z5379 u106 106),Z1340,Z1340⟩,⟨Z2236,Z6274,Z2236,Z2236⟩,⟨(R u116 Z3098 116),(R Z7282 u64 64),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4440 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u78 Z1546 78),(R Z5532 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6502,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R Z7587 u64 64),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4467 u32 32) u96 96),Z859,Z859⟩,⟨Z1706,(R (R Z5592 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u116 Z2646 116),(R Z6557 u47 47),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3690,Z7803,(R u65 Z207 65)⟩,⟨Z1076,Z4684,Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z5736 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z6792 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5238 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 Z2062 120),Z6070,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2955 57),Z7090,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2276,Z6354,Z2276,Z2276⟩,⟨(R u110 Z3203 110),(R Z7376 u64 64),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3530,Z7647,(R u4 (R u1 Z37 1) 4)⟩,⟨Z915,Z4510,Z915,Z915⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2716 116),Z6610,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u78 Z274 78),Z3732,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1115,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1115,Z1115⟩,⟨(R u110 Z1961 110),(R Z5788 u106 106),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u120 (R u116 Z2892 116) 120),(R Z6855 u64 64),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4140 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1280 121),Z5282,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨(R u57 Z3012 57),(R Z7160 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4368 u91 91),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1469,(R Z5476 u91 91),Z1469,Z1469⟩,⟨(R u110 Z2326 110),Z6409,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3261,Z7429,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3579,Z7692,(R u4 Z144 4)⟩,⟨(R Z969 u91 91),(R (R Z4564 u106 106) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,(R (R Z5629 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z6672 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3780,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,Z5135,Z1135,Z1135⟩,⟨Z2004,(R Z5851 u112 112),Z2004,Z2004⟩,⟨(R u57 Z2918 57),Z6940,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4196 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1319,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1319,Z1319⟩,⟨Z2221,Z6212,Z2221,Z2221⟩,⟨(R u116 Z3083 116),Z7238,(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4424 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1509,(R (R Z5509 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u79 Z2447 79),Z6466,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,(R Z7756 u47 47),(R u68 Z166 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4620,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5651 u32 32) u96 96),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1165,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1165,Z1165⟩,⟨Z2025,Z5989,Z2025,Z2025⟩,⟨(R u121 Z2939 121),(R Z7030 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4256 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1347,Z5407,Z1347,Z1347⟩,⟨Z2240,(R Z6290 u64 64),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7295,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4444 u32 32) u96 96) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1566,(R (R Z5544 u106 106) u112 112),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6515,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z7514,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,(R Z7602 u47 47),(R u65 Z24 65)⟩,⟨Z875,(R Z4476 u106 106),Z875,Z875⟩,⟨Z1726,(R (R Z5597 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2658,(R Z6566 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3707,(R Z7811 u64 64),(R u65 Z214 65)⟩,⟨Z1093,Z4700,Z1093,Z1093⟩,⟨Z1925,Z5742,Z1925,Z1925⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6805 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R u120 Z1218 120),(R (R Z5242 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2078 u112 112),(R Z6100 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2976 121),(R Z7104 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4326 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1435,(R Z5451 u91 91),Z1435,Z1435⟩,⟨(R (R Z2291 u106 106) u112 112),Z6364,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7389 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,Z7662,(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,Z4524,Z922,Z922⟩,⟨Z1777,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1777,Z1777⟩,⟨(R u53 Z2724 53),Z6630,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3738,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1119,(R (R Z5115 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1966,Z5806,Z1966,Z1966⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z6873 u64 64),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R Z519 u15 15),Z4146,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1294,(R Z5297 u112 112),Z1294,Z1294⟩,⟨(R Z2158 u46 46),(R Z6160 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3026 121),(R (R Z7171 u47 47) u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4374,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1475,(R Z5485 u91 91),Z1475,Z1475⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6416,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u120 Z3295 120),Z7437,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3589,(R Z7704 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4572 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z6685 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,(R Z5148 u106 106),Z1146,Z1146⟩,⟨Z2009,Z5868,Z2009,Z2009⟩,⟨(R u57 Z2926 57),(R Z6958 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4204 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,(R (R Z5350 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2225,(R Z6230 u64 64),Z2225,Z2225⟩,⟨(R u116 Z3089 116),(R Z7256 u64 64),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u78 Z1532 78),(R (R Z5513 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z6490 u64 64),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3642,(R (R Z7767 u47 47) u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z4632,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R (R Z5665 u106 106) u112 112),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6749,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z384,Z3841,Z384,Z384⟩,⟨Z1174,(R (R Z5215 u91 91) u112 112),Z1174,Z1174⟩,⟨Z2029,Z6002,Z2029,Z2029⟩,⟨(R u121 Z2943 121),Z7048,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4268,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1355,(R (R Z5424 u91 91) u112 112),Z1355,Z1355⟩,⟨Z2244,Z6302,Z2244,Z2244⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4449 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,Z5557,Z1594,Z1594⟩,⟨Z2585,(R Z6532 u64 64),Z2585,Z2585⟩,⟨Z3418,(R Z7530 u64 64),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38173 ok38173)
