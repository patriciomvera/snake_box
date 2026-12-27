import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s37163 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473723) (lf 846773497975144484) (lf 155653)) (node (lf 7046766629) (lf 136347495645189) (lf 7046766629) (lf 7046766629)) (node (lf 56630687883331) (lf 9371873833230728282170) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 720660612304289806) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 3457387) (lf 8191291225207982391364) (lf 1646745)) (node (lf 26941189349391) (lf 1144013269854748700) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 1035945568885227606) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 7969687075554907602964) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 136348502523932) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8855274919476792344620) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 138003206111320) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 999887088273571862) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069837) (lf 1135006071204577332) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 9371909855430677545006) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 8191048000041778364428) (lf 68725718605901) (lf 68725718605901)) (node (lf 139654890193136) (lf 8191291202118238208026) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1204359) (lf 3162439) (lf 882808892869345328) (lf 1204359)) (node (lf 3959791659) (lf 1117024657037197317) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 9150666026733141884986) (lf 7047028807) (lf 7047028807)) (node (lf 16175145129) (lf 972865489972428814) (lf 16175145129) (lf 16175145129))) (node (node (lf 1155085) (lf 3424633) (lf 8191345279398627213400) (lf 1155085)) (node (lf 131403519221903) (lf 1135019264605519900) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 1135033558256894042) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 8117306064141126238228) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 94564040146949) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777897163571364) (lf 9150548925446248644652) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960776175764) (lf 1130525565012131902) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466033208) (lf 972880883672088598) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858191) (lf 1144016568389681159) (lf 6375858191) (lf 6375858191)) (node (lf 138551150198956) (lf 7600896326860307644468) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604059) (lf 7674593209172499939340) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 103365905481776) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3293521) (lf 990895284463304760) (lf 1613957)) (node (lf 1417261) (lf 783720896249823260) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 9298122895628379537484) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 8117360104038119899150) (lf 1958125) (lf 1958125))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 3288719377) (lf 131948912263196) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 9372081032898448162936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177905) (lf 7674701299961603538964) (lf 16175177905) (lf 16175177905))) (node (node (lf 1677910037) (lf 918829990555516974) (lf 1677910037) (lf 1677910037)) (node (lf 12819161239) (lf 6862999539014284247086) (lf 12819161239) (lf 12819161239)) (node (lf 135804653068487) (lf 6051198665889813790732) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 792721505682587674) (lf 2072701) (lf 2072701))) (node (node (lf 10773132748219717271556) (lf 1144026464464650316) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 8855401024664405458996) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 990895281510514700) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 114361827065936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335897) (lf 3490139) (lf 990906279848018000) (lf 335897)) (node (lf 130304007577765) (lf 963865983540641820) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 9298122896727891165262) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 8191246159524894654478) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 112155286536197) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026328720) (lf 7527055302971760164908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 1130507970141470742) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056439) (lf 7010456384819777716246) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 837768490630152197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511308765289616048152) (lf 7896125293534955274286) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777879) (lf 846759202713157644) (lf 1777879) (lf 1777879)) (node (lf 17114783967) (lf 8191147086930162090010) (lf 17114783967) (lf 17114783967))) (node (node (lf 10847144907794660253702) (lf 1080981567239487574) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1613893) (lf 9298276004821570879540) (lf 1613893) (lf 1613893)) (node (lf 15906414757) (lf 6493920524759159963662) (lf 15906414757) (lf 15906414757)) (node (lf 3457325) (lf 972886381901316166) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3375425) (lf 8191210142822503530532) (lf 286727)) (node (lf 11342766245) (lf 138547525812314) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 9150548933142830039098) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108013067185733798) (lf 7010456380421731205134) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1006739467) (lf 3441009) (lf 8191345268403510935620) (lf 1006739467)) (node (lf 34637770711055) (lf 102260621656092) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1144031961552732246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 792721505279934484) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 139646432673797) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 7896125292435443646508) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564352197) (lf 1130524463755657252) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 7305658333195195957270) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279072873654468620) (lf 963872580610506759) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105015911211163) (lf 1135002771931217966) (lf 105015911211163) (lf 105015911211163)) (node (lf 1567303803656044572) (lf 828750301762093068) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3547567) (lf 8560280126788628873242) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3375437) (lf 990895283926433840) (lf 1597579)) (node (lf 3959775267) (lf 1135039056553410672) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 9372062984415078187066) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 846766899428884494) (lf 909421) (lf 909421))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 1035941170838618140) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609573945543) (lf 1144046255204073562) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 7969786154746709934100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 1035922479140667399) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163456660) (lf 1080958476085837868) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232775720983) (lf 5682236762817187397644) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712016089) (lf 8117423158830949711894) (lf 16712016089) (lf 16712016089))) (node (node (lf 1288081174635397134) (lf 112159112249420) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 516155) (lf 9150422829054728552500) (lf 516155) (lf 516155)) (node (lf 8523604047) (lf 7969786150348663422988) (lf 8523604047) (lf 8523604047)) (node (lf 3227925) (lf 999895885037682736) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3424599) (lf 8191246182614638837816) (lf 319495)) (node (lf 11068532859376786292772) (lf 927836086473162780) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107553867) (lf 1135019264605634636) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 8117396132835138928654) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 126452763508743) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 1080990361923141660) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 137999447851020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8892402629997261095088) (lf 8117450179329202356244) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 95663551791109) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 9150395804158429397038) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571270) (lf 7010429357724455305228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065690716) (lf 882793498230161434) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12148056227) (lf 1035941170838618117) (lf 12148056227) (lf 12148056227)) (node (lf 21475344440) (lf 1035926877187555380) (lf 21475344440) (lf 21475344440)) (node (lf 14832836769) (lf 8117423153333391573004) (lf 14832836769) (lf 14832836769)) (node (lf 3522847) (lf 127555966599272) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187975) (lf 3342685) (lf 999920076172542044) (lf 1187975)) (node (lf 103915460010125) (lf 1116988373152940060) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1135020364117262414) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 8191345238716696985614) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956877) (lf 117656804573212) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 9150368781461153497132) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 138001327013914) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056371) (lf 8191048005539336503318) (lf 2056371) (lf 2056371))) (node (node (lf 6107144219) (lf 963869285229969460) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 9371864819434403758126) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 7674521151578461880332) (lf 14564384921) (lf 14564384921)) (node (lf 17114587327) (lf 855787293628678170) (lf 17114587327) (lf 17114587327))) (node (node (lf 15503532199) (lf 1117010364392734806) (lf 15503532199) (lf 15503532199)) (node (lf 13490495683) (lf 7896125300132025040954) (lf 13490495683) (lf 13490495683)) (node (lf 15839297700) (lf 7674512145478718750734) (lf 15839297700) (lf 15839297700)) (node (lf 3457327) (lf 972891879459455056) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 8560081975002093977638) (lf 286739)) (node (lf 11879653541) (lf 139647037456474) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 1080966172667232314) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 747685508603494414) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3539313) (lf 8117540278809540624454) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1135009369000722460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 891800697082265620) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 783720902088310828) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 9371864818334892130348) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161584277) (lf 855780692867924016) (lf 14161584277) (lf 14161584277)) (node (lf 2023655) (lf 8191147084731138834454) (lf 2023655) (lf 2023655))) (node (node (lf 4228079639) (lf 102260621656071) (lf 4228079639) (lf 4228079639)) (node (lf 9224218816401005428890) (lf 9298194936729743179822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 891800696545394700) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 990882088713158692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 8191210149419573297200) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1135043454465704056) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 8486430127586663841868) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 8191093037137563779086) (lf 892971) (lf 892971))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 1144027563506122780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439695047) (lf 9150666050922397696102) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510795824) (lf 7010591491709087449108) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 1135001673023848492) (lf 1237015) (lf 1237015)) (node (lf 12819308695) (lf 8855473077860397006892) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215151126) (lf 846754804666581004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531562716496056) (lf 8191246163922941165590) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2886000675) (lf 1080976068271767557) (lf 2886000675) (lf 2886000675)) (node (lf 1040447) (lf 918833286070501428) (lf 1040447) (lf 1040447)) (node (lf 140202699579599) (lf 846777894411108364) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 882806692772347960) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3211609) (lf 999903583498125374) (lf 1368199)) (node (lf 97318390292645) (lf 1080958476085461020) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 9372026965513663807564) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 999902480899489806) (lf 2056363) (lf 2056363))) (node (node (lf 783705509597364358) (lf 95666437472284) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526761) (lf 1117024657037197340) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418185) (lf 936826794463068174) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 8191291198819703324692) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 1035923578652311557) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 7600896323561772761134) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061472918) (lf 8117234002149041668108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 990879889287249946) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6641602578041397330052) (lf 1135020364721520718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 1144013269855060020) (lf 4765294659) (lf 4765294659)) (node (lf 1777873) (lf 8117459182130410602508) (lf 1777873) (lf 1777873)) (node (lf 3162407) (lf 990896382364319806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3408231) (lf 8191246185913173721150) (lf 1187973)) (node (lf 6936768500368374268044) (lf 918833285130780700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 9298194954321929224270) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 846759203250028564) (lf 1941677) (lf 1941677))) (node (node (lf 10805715085) (lf 9060433948) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 8855247897879028072492) (lf 12550840499) (lf 12550840499)) (node (lf 16174948553) (lf 999883786316136474) (lf 16174948553) (lf 16174948553)) (node (lf 8121131061) (lf 828750302433181718) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 98962086723591) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 9150512897748741242926) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 8559964867118130970636) (lf 16711884953) (lf 16711884953)) (node (lf 2089213) (lf 999902481704796186) (lf 2089213) (lf 2089213))) (node (node (lf 8486285992611741450374) (lf 1144031961552699397) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 9298077849736501100602) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 720658413281001486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 990910676015480920) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 846777896827027504) (lf 1204357)) (node (lf 15637815465) (lf 1135033558256893957) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 8855473085556978401338) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 855771899660582926) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 3539315) (lf 8191327260602071187536) (lf 13624270987)) (node (lf 97318524477583) (lf 112156226453532) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 9372062999808240975958) (lf 52232104534087) (lf 52232104534087)) (node (lf 16040911055) (lf 999887088139354132) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 963864884028997637) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 9371873825534146887724) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960776290500) (lf 936849884207251512) (lf 120960776290500) (lf 120960776290500)) (node (lf 66528305946681) (lf 8191183113528157863958) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375858203) (lf 1116994970222804999) (lf 6375858203) (lf 6375858203)) (node (lf 139100906021037) (lf 9298276001523035996206) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 999887087602483212) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 103365234393126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3178833) (lf 8191246178216592326704) (lf 565253)) (node (lf 12550791339) (lf 1144052852273938437) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 963882476483821644) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 846773496498749454) (lf 811083) (lf 811083))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1117010363385823260) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 9372081023002843512934) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194321) (lf 936852086518841364) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 810743593928343557) (lf 14429659287) (lf 14429659287)) (node (lf 16577405079) (lf 9298239971626505338924) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 8190993956846249820172) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 8191345243114743496726) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 1117004866700378188) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 8855364995867386429492) (lf 8523341871) (lf 8523341871)) (node (lf 14967087265) (lf 8191183108030599725068) (lf 14967087265) (lf 14967087265)) (node (lf 3375389) (lf 990893083829436472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335879) (lf 3359067) (lf 990899682778251332) (lf 335879)) (node (lf 95119232770189) (lf 810743593928343580) (lf 95119232770189) (lf 95119232770189)) (node (lf 927853687049044106) (lf 963883575995449422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389533805) (lf 8191210130727875624974) (lf 8389533805) (lf 8389533805))) (node (node (lf 927837190347636870) (lf 98965106622492) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030833297) (lf 1144050653250650140) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540220432) (lf 936830092997951508) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 811091) (lf 720660612841160726) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 1135002772535476270) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 8855274920576303972398) (lf 3825639449) (lf 3825639449)) (node (lf 1549287205854838808) (lf 6051207673089068548108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14093884496544902398014) (lf 8191093043734633545754) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 56628003266595) (lf 117656670388310) (lf 56628003266595) (lf 56628003266595)) (node (lf 13624729795) (lf 9371981916323250487348) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 8191327223218675843084) (lf 843875) (lf 843875)) (node (lf 3326247) (lf 972885282389688388) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253521) (lf 3309929) (lf 8191327250706466537534) (lf 1253521)) (node (lf 8707709974640019669132) (lf 1035926877187244060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 9372026966613175435342) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 720660612706942996) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 131950321729564) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 7600896322462261133356) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 16845865120) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 891800697216483350) (lf 8121147495) (lf 8121147495))) (node (node (lf 102264984453258) (lf 1080962875541815348) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104749883086422042) (lf 8486466139891008454702) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357895706) (lf 846761401736445964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980582641) (lf 7674737332057157451802) (lf 16980582641) (lf 16980582641))) (node (node (lf 3825541159) (lf 126452763508826) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 8486430117691059191866) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 7305586271203111387150) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 1044956070567280732) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7674638258362913259556) (lf 286725)) (node (lf 3825606697) (lf 136348368306266) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 963872580879171642) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365787996358) (lf 6493947546356924235790) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1646761) (lf 3285391) (lf 8560226106682844512324) (lf 1646761)) (node (lf 34637904994343) (lf 918836583665713180) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1080981565830021206) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 8117261028144852451348) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422724115) (lf 138546786828293) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 9150422824656682041388) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 138003474546780) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 1044923084547358742) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 1144013270325116980) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648923) (lf 1035923578652672046) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 738678309214519308) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 8117540254620284813338) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3227975) (lf 891816092124102704) (lf 1335431)) (node (lf 3154468899) (lf 1135039055815114757) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 9298239979323086733370) (lf 5436416069) (lf 5436416069)) (node (lf 16712016073) (lf 990879888481943566) (lf 16712016073) (lf 16712016073))) (node (node (lf 24740957921293) (lf 3449251) (lf 8560289168072744091736) (lf 24740957921293)) (node (lf 96218744414351) (lf 1144026463994478620) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1144040757645852762) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372026984762097385646) (lf 6494001592850987663380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182836929063844724740) (lf 94566926204972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571348) (lf 9298122878036193493036) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 1130525567025397852) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 999902481436360726) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288063580033433614) (lf 927853682350473292) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 138551150149804) (lf 837768492777685044) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364418639) (lf 6789194529629104635916) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 855780696961564720) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3342673) (lf 999902483718062136) (lf 1105927)) (node (lf 26941055131661) (lf 810742494416699420) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 8191147080333092323342) (lf 2056429) (lf 2056429))) (node (node (lf 5301739535) (lf 3473791) (lf 5301739535) (lf 5301739535)) (node (lf 7583703087) (lf 136347495645212) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 675616916563476492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175145169) (lf 7969849205141493235732) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825410071) (lf 927837189676056622) (lf 3825410071) (lf 3825410071)) (node (lf 16577454247) (lf 7600869301964008489006) (lf 16577454247) (lf 16577454247)) (node (lf 122609976533143) (lf 6493920523659648335884) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 828750302701617178) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773132750418941878276) (lf 113255738097669) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 139650796044462) (lf 9150548929844295155764) (lf 139650796044462) (lf 139650796044462)) (node (lf 1826977) (lf 999902480765272076) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 118759873577048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598041) (lf 3539291) (lf 999913479102775376) (lf 598041)) (node (lf 103915728511117) (lf 95663551791132) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625501773) (lf 9371909873022863589454) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315497005) (lf 8117504219226196017166) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 112159112134684) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 7895990184446622285868) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448521) (lf 1130525562327777302) (lf 14027448521) (lf 14027448521)) (node (lf 2023635) (lf 7674539171474529533974) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 837768490630152199) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 918829987535618094) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 7010438364923710062604) (lf 16711885015) (lf 16711885015)) (node (lf 17114783935) (lf 846777895350632474) (lf 17114783935) (lf 17114783935))) (node (node (lf 10847144907794593103878) (lf 1080981567373705302) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953832472922519257092) (lf 9372062981116543303732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15839592644) (lf 6789068429939049660430) (lf 15839592644) (lf 15839592644)) (node (lf 3506477) (lf 990900780410830918) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 6789194543922755797030) (lf 548871)) (node (lf 11879653543) (lf 139646433181701) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 9298122885732774887482) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 7674539167076483022862) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812045835) (lf 3457393) (lf 7969930297422576746566) (lf 1812045835)) (node (lf 91276186993368266130636814) (lf 1035930175722176540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 8855473100950141190230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 828750302298963988) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 139646903238684) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 918828888023990316) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564352149) (lf 936839988602601510) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 8191102048734865047574) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164980977407000588) (lf 963872583899070522) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029098) (lf 1144009971320176686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846287601692) (lf 103364831576076) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3383707) (lf 8560289133987883630618) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3457357) (lf 999902483181191216) (lf 1335443)) (node (lf 3959775243) (lf 1144046255673950320) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 9372080998813587701818) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 7010501416418004992014) (lf 893027) (lf 893027))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458745999) (lf 1080977167783411740) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 1135043453861691482) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 8117360107336654782484) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 1080958477495304236) (lf 12147925139) (lf 12147925139)) (node (lf 12819308723) (lf 1116987273641672748) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 720654015100207116) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016057) (lf 8191210135125922136086) (lf 16712016057) (lf 16712016057))) (node (node (lf 10551960982613441822734) (lf 112156226453511) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 8117360102938608271372) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 1044931881311469616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3473751) (lf 8191291218610912624696) (lf 581639)) (node (lf 11068532859376786292748) (lf 963864884028997660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107521091) (lf 1144026463994593356) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 8191183109130111352846) (lf 1958091) (lf 1958091))) (node (node (lf 113809185431691) (lf 139646903238663) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703081) (lf 1117019159478976540) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 1130488178395004942) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8117459186528457113620) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 95666437832750) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270054) (lf 9297969756748374245422) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8191327264458147414166) (lf 7231790286609372577804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347548) (lf 891800697484918810) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413531813) (lf 1035941172919189582) (lf 99517413531813) (lf 99517413531813)) (node (lf 21475344432) (lf 1080962874132348980) (lf 21475344432) (lf 21475344432)) (node (lf 1810641) (lf 8191210129628363997196) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 891817190561988670) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3318163) (lf 1044956072446328924) (lf 1253511)) (node (lf 130304812884133) (lf 1135002771930857500) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1144027563506221134) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 8560289127390813863950) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715087) (lf 6040027141) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 9297942734051098345516) (lf 3959840803) (lf 3959840803)) (node (lf 14027432137) (lf 1130507970409906202) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 738678309885607958) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 963869285364187188) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280873) (lf 7896134300734210031662) (lf 136901614280873) (lf 136901614280873)) (node (lf 1777865) (lf 7969669056758351577100) (lf 1777865) (lf 1777865)) (node (lf 9408965512754617893054) (lf 882808891392950298) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745419427) (lf 1135024762163740677) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 918836584605384762) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 8117234003248553295886) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 990906277968969808) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 8560118003799113007142) (lf 548883)) (node (lf 12416524453) (lf 1080990361923141637) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 1116994970223067194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 792721504877281294) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624254603) (lf 3359091) (lf 8191327255104513048646) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1144016568389681180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784583) (lf 9298239994716249522262) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194319) (lf 936836693356052500) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 837764097616855084) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 927836087278747692) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836757) (lf 936845486160740400) (lf 14832836757) (lf 14832836757)) (node (lf 2023639) (lf 846777895082197014) (lf 2023639) (lf 2023639))) (node (node (lf 6375563287) (lf 1080966174076698682) (lf 6375563287) (lf 6375563287)) (node (lf 9224227823600260169882) (lf 9150666020136072118318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 936836692819181580) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 999889287967916068) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3440975) (lf 8560145030894435418160) (lf 106501)) (node (lf 12550774955) (lf 1135043454599921784) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 8855365009061525962828) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 846767998940528654) (lf 909411) (lf 909411))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 117653784674332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 9298240003512342544486) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 7674674278363839266836) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5838675991) (lf 1135001673158066220) (lf 5838675991) (lf 5838675991)) (node (lf 16577454265) (lf 9150620983040286703660) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038389123694614) (lf 7010402336126691033100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 8191291199919214952470) (lf 1024123) (lf 1024123))) (node (node (lf 3422871587) (lf 1080976069681348684) (lf 3422871587) (lf 3422871587)) (node (lf 4228341807) (lf 9150503893848021368884) (lf 4228341807) (lf 4228341807)) (node (lf 139652943757518) (lf 7010591487311040937996) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277079) (lf 891813892027105336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3227993) (lf 891820490975920196) (lf 1630343)) (node (lf 103915728511147) (lf 1116987273641295900) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 9298276018015710412876) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 7305766415188206534670) (lf 1663147) (lf 1663147))) (node (node (lf 927820697673220230) (lf 95666571690012) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 1135039055815114780) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843418129) (lf 1130524462279262222) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 8117540251321749930004) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 1035923580733145134) (lf 14563877015) (lf 14563877015)) (node (lf 1107989973884518550) (lf 7896044228741662457902) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777753) (lf 8191020978444014092300) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 999887088542007322) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1135020364855738446) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 8855473082258443518004) (lf 13356277955) (lf 13356277955)) (node (lf 1777825) (lf 8117504218126684389388) (lf 1777825) (lf 1777825)) (node (lf 3227943) (lf 999903581619077182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3424615) (lf 8117504245614475083838) (lf 1253509)) (node (lf 8707709976289488486564) (lf 927840484519739420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 9371981930616901648462) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 7010438369321756573716) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 126450682527749) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 1130525562596212762) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 103364831658006) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403070090) (lf 98965106933812) (lf 10403070090) (lf 10403070090)) (node (lf 11585104751532957909034) (lf 9298086850338686091310) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52233044189211) (lf 720660612170072076) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114800369) (lf 8117423161029972967450) (lf 17114800369) (lf 17114800369))) (node (node (lf 1384489) (lf 1144031962022789206) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 9371864826031473524794) (lf 1646789) (lf 1646789)) (node (lf 108203214755541699262988326) (lf 6051207674188580175886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424565) (lf 999917875270238296) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 7231952435987167510576) (lf 1335429)) (node (lf 15637881001) (lf 1135033558861054054) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 9150620990736868098106) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 882793497424855054) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3252619) (lf 8560262142076933308496) (lf 11476885643)) (node (lf 131403519221927) (lf 1035940071326973980) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104501263) (lf 9372081014206750490710) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 1044923084413141012) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 963864887183458348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 963864884297777196) (lf 103916265447573) (lf 103916265447573)) (node (lf 120960776290452) (lf 138003474776156) (lf 120960776290452) (lf 120960776290452)) (node (lf 66527500640313) (lf 855787293360242710) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228046863) (lf 1135009369000722437) (lf 4228046863) (lf 4228046863)) (node (lf 139100905971885) (lf 9372062977818008420398) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376087639) (lf 1044923083876270092) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 990883188224786470) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3211601) (lf 8191291214212866113584) (lf 1155205)) (node (lf 11745452171) (lf 1144052852743716988) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 8486466156383682871372) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 7010555459613533536270) (lf 811051) (lf 811051))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 1135024762163740700) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 9298276037806919712880) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194289) (lf 972880883537870868) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429642899) (lf 810743599364210734) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 9372026947921477763116) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 5534689831825006821388) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 8560289131788860375062) (lf 2072827) (lf 2072827))) (node (node (lf 801734203301724323) (lf 1135019264605519877) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819325103) (lf 9298086853637220974644) (lf 12819325103) (lf 12819325103)) (node (lf 14967054545) (lf 855787292689154060) (lf 14967054545) (lf 14967054545)) (node (lf 3391773) (lf 999900283084193848) (lf 3391773) (lf 3391773)))) (node (node (node (lf 335877) (lf 3391835) (lf 999906882033008708) (lf 335877)) (node (lf 103915460059277) (lf 837765192095219740) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 8486466157483194499150) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 8560145012202737745934) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 102258473926661) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 1144052852273938460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540187664) (lf 1130488178931875862) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 6493947550754970746902) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 1135002772669693998) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 9150422825756193669166) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495359512) (lf 6124994649384040972300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544365527102) (lf 8191102050933888303130) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10846892702916925472774) (lf 117656804606038) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161600707) (lf 9150666023434607001652) (lf 14161600707) (lf 14161600707)) (node (lf 15906709701) (lf 8191345237617185357836) (lf 15906709701) (lf 15906709701)) (node (lf 3162411) (lf 990899680899203140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384593) (lf 3359083) (lf 8191345265104976052286) (lf 1384593)) (node (lf 8707709976289488437388) (lf 1080962874132037660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 9298276019115222040654) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 6789095454835348815892) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252850316) (lf 131948911755271) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466515) (lf 7896044227642150830124) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 138001461280830) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 936836693490270230) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 1116991671687872517) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 8855401021365870575662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584816600607743361050) (lf 7674539165976971395084) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072825) (lf 8117459189826991996954) (lf 2072825) (lf 2072825))) (node (node (lf 7046766631) (lf 131948912263173) (lf 7046766631) (lf 7046766631)) (node (lf 56630151028807) (lf 8855364999165921312826) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 8117243010447808053262) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359035) (lf 1044957170078908510) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 990895283121127460) (lf 548869)) (node (lf 7046832169) (lf 138546787336197) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 8486466146488078221370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787996326) (lf 6789095451536813932558) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7379454317793767374980) (lf 3375473) (lf 8191327254005001420868) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 927843783054671900) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1117010363385856086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 8191048004439824875540) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 138547391594524) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 9297996777246626889772) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134467) (lf 138003608764510) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 7010501420816051503126) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 1144013269854748679) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 1080959575597465646) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 747685508469276684) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 8191327230915257237530) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3260743) (lf 936852088397889584) (lf 1204363)) (node (lf 3959808043) (lf 1135039056419192944) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 9372026955618059157562) (lf 5973286981) (lf 5973286981)) (node (lf 16712016041) (lf 999887087736700942) (lf 16712016041) (lf 16712016041))) (node (node (lf 42334217707533) (lf 3473785) (lf 8560289170271767347292) (lf 42334217707533)) (node (lf 105015105904783) (lf 963883575726948380) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300615) (lf 1117024657037197402) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 846773496901402644) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931263069331460) (lf 1035922479140667397) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 828761849185206420) (lf 9371909854331165917228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106587207) (lf 5460875833932270125068) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130777) (lf 7674701301061115166742) (lf 16712130777) (lf 16712130777))) (node (node (lf 1288081174635429910) (lf 963882479369502796) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 1564735) (lf 8486340042399976734772) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 846773496364531724) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 936845490254381104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3359063) (lf 8117423177522647384120) (lf 122887)) (node (lf 26941055082509) (lf 837764092583575580) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1080976068271882316) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 8560081961807954444302) (lf 1941707) (lf 1941707))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 3288703017) (lf 138546787336220) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 675616918174089228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145137) (lf 8117423157731438084116) (lf 16175145137) (lf 16175145137))) (node (node (lf 5972893719) (lf 963865986695086126) (lf 5972893719) (lf 5972893719)) (node (lf 16577454231) (lf 810743596478529582) (lf 16577454231) (lf 16577454231)) (node (lf 135804653068439) (lf 6789068428839538032652) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756268) (lf 103364831690778) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517413499043) (lf 113258623877198) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228325425) (lf 9298122882434240004148) (lf 4228325425) (lf 4228325425)) (node (lf 14832836817) (lf 7674701295563557027852) (lf 14832836817) (lf 14832836817)) (node (lf 3408159) (lf 120958896832604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598057) (lf 3244381) (lf 990910677894529112) (lf 598057)) (node (lf 130304812916909) (lf 1035923578652311580) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140365) (lf 1080977167783510094) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974509) (lf 8191291195521168441358) (lf 1974509) (lf 1974509))) (node (node (lf 5435957261) (lf 112159246352412) (lf 5435957261) (lf 5435957261)) (node (lf 1080961228892078224) (lf 783720899202629676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948559) (lf 137999447965722) (lf 16174948559) (lf 16174948559)) (node (lf 2023603) (lf 7969687076654419230742) (lf 2023603) (lf 2023603))) (node (node (lf 1946378259) (lf 918833288956182580) (lf 1946378259) (lf 1946378259)) (node (lf 12416622745) (lf 8855355985369596788782) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 7231799293808627335180) (lf 14564384921) (lf 14564384921)) (node (lf 17114718431) (lf 8117396139432208695322) (lf 17114718431) (lf 17114718431))) (node (node (lf 11745435815) (lf 1117010363385823237) (lf 11745435815) (lf 11745435815)) (node (lf 1459205866317692932) (lf 9372080995515052818484) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15839592612) (lf 846758103335731214) (lf 15839592612) (lf 15839592612)) (node (lf 3522861) (lf 999907979665588294) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 846773498109362214) (lf 155659)) (node (lf 12416524455) (lf 139646903238746) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 9371909862027747311674) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 8117261024846317568014) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3482023) (lf 8117504250012521594950) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1080966172666970140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 9298194958719975735382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 103364831641620) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 139646432673799) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 8855355984270085161004) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832787653) (lf 1130524463889874982) (lf 14832787653) (lf 14832787653)) (node (lf 2089207) (lf 846773497035620374) (lf 2089207) (lf 2089207))) (node (node (lf 1279072873654419468) (lf 102260621656069) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9224227824150620029082) (lf 8855473078959908634670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810637) (lf 855771899526365196) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 103365100175396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1044938479454978096) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1144046255808168048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047159881) (lf 7896134317226884448332) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 7674584203072756809742) (lf 1007725) (lf 1007725))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 1117005965339246620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 1144050653250650202) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992432) (lf 8191147083631627206676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147957909) (lf 1080958476085460999) (lf 12147957909) (lf 12147957909)) (node (lf 12416606359) (lf 1135001672419590188) (lf 12416606359) (lf 12416606359)) (node (lf 52232641372183) (lf 6493893502061884063756) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 8191237156723686408214) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805772432) (lf 1035940071326973957) (lf 10805772432) (lf 10805772432)) (node (lf 516143) (lf 9371783757939645825076) (lf 516143) (lf 516143)) (node (lf 17114587351) (lf 8191147079233580695564) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 103366442352696) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3490135) (lf 8191327247407931654200) (lf 1171591)) (node (lf 11068532857727317475340) (lf 94564040146972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107521035) (lf 9150666036628746534988) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 855787292823371790) (lf 1958059) (lf 1958059))) (node (node (lf 113811198713999) (lf 94560953008133) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703057) (lf 1135033558256893980) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 137999447867406) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 8191246162823429537812) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 95663551791111) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270038) (lf 9371756733043346669614) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571222) (lf 7674512144379207122956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484285) (lf 936836693758705690) (lf 16980484285) (lf 16980484285))) (node (node (lf 11611218085) (lf 1080977169192976462) (lf 11611218085) (lf 11611218085)) (node (lf 175926021652528) (lf 1116991671688183860) (lf 175926021652528) (lf 175926021652528)) (node (lf 14832771233) (lf 8117450174931155845132) (lf 14832771233) (lf 14832771233)) (node (lf 3260709) (lf 936853186835775550) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3514795) (lf 8191237178713918963774) (lf 1384583)) (node (lf 130303739076749) (lf 1144009971319816220) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 8855473096552094679118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2072813) (lf 720658413683654676) (lf 2072813) (lf 2072813))) (node (node (lf 11879456911) (lf 8926216220) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 9371729710346070769708) (lf 3959840787) (lf 3959840787)) (node (lf 16174948557) (lf 1130517866014703642) (lf 16174948557) (lf 16174948557)) (node (lf 137455463973042) (lf 747685509140365334) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 6107127819) (lf 98962086723589) (lf 6107127819) (lf 6107127819)) (node (lf 136901614280857) (lf 927837186790375470) (lf 136901614280857) (lf 136901614280857)) (node (lf 2040025) (lf 8117243009348296425484) (lf 2040025) (lf 2040025)) (node (lf 17114833145) (lf 972880883940524058) (lf 17114833145) (lf 17114833145))) (node (node (lf 15503515811) (lf 1135024762768031830) (lf 15503515811) (lf 15503515811)) (node (lf 13758931139) (lf 8855355991966666555450) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 8191020979543525720078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 999913477223727184) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8191210143922015158310) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 1135009369000984634) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145191) (lf 828750301896310798) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403045515) (lf 3391859) (lf 8560262136579375169606) (lf 10403045515)) (node (lf 105015240155307) (lf 927853678659469340) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 9372026971011221946454) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 972865490375082004) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 918828887084204039) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 8855364991469339918380) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564237461) (lf 936845487771353136) (lf 14564237461) (lf 14564237461)) (node (lf 2039929) (lf 7010591492808599076886) (lf 2039929) (lf 2039929))) (node (node (lf 4228079631) (lf 1116994970222804997) (lf 4228079631) (lf 4228079631)) (node (lf 103916399665325) (lf 9298239972726016966702) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826911) (lf 972865489838211084) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 792724804620124198) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3457359) (lf 7674728336952530599984) (lf 172037)) (node (lf 11611234443) (lf 1144050653250650117) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 9298086866831360507980) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 7305658328797149446158) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 3473789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 1035945568885194780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 9372026979807314968678) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312604388730732592) (lf 8117396136133673811988) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838659603) (lf 1144008872278605868) (lf 5838659603) (lf 5838659603)) (node (lf 12416508055) (lf 9371981911925203976236) (lf 12416508055) (lf 12416508055)) (node (lf 135804653084887) (lf 7674485122781442850828) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 8117540252421261557782) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 1080976068271767559) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 9371864822732938641460) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967087321) (lf 7674674273965792755724) (lf 14967087321) (lf 14967087321)) (node (lf 3293463) (lf 936849888300892216) (lf 3293463) (lf 3293463)))) (node (node (node (lf 139271) (lf 3277145) (lf 936856487249707076) (lf 139271)) (node (lf 97318390292621) (lf 1135001672419213340) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 9372062994310682837068) (lf 13893198019) (lf 13893198019)) (node (lf 1126030764565676202) (lf 7674701296663068655630) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 7600842263877932630150) (lf 98959536390149) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 1144046255204073500) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 1130525561790906382) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974931) (lf 8191327227616722354196) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 1080959577006932014) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 837765194242801710) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 5682272791614206427148) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529118) (lf 1044923084815794202) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 25841275035683) (lf 1144027563506122757) (lf 25841275035683) (lf 25841275035683)) (node (lf 13624713411) (lf 9150620987438333214772) (lf 13624713411) (lf 13624713411)) (node (lf 1712289) (lf 8191291194421656813580) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 1044939577892864062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3457383) (lf 8191291221909447508030) (lf 1384581)) (node (lf 8707655931444491223180) (lf 963869282075574300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 9150666037728258162766) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 8117243013746342936596) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 126452897726492) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 137999850668070) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 855771900197453846) (lf 2023543) (lf 2023543))) (node (node (lf 12483518610) (lf 1035926877187244037) (lf 12483518610) (lf 12483518610)) (node (lf 11585104751532957909018) (lf 9371873826633658515502) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961290) (lf 6493947545257412608012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089209) (lf 8191210137324945391642) (lf 2089209) (lf 2089209))) (node (node (lf 2751782949) (lf 1144031962157006934) (lf 2751782949) (lf 2751782949)) (node (lf 1679557) (lf 7896134307331279798330) (lf 1679557) (lf 1679557)) (node (lf 108203214782563297027211302) (lf 846759202847375374) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 1044953871544025176) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8560118009296671146032) (lf 1597573)) (node (lf 1400875) (lf 1135033558995271782) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9298194943326812946490) (lf 5436416071) (lf 5436416071)) (node (lf 16712081641) (lf 891800696679612430) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624369291) (lf 3375481) (lf 8191345275000580702288) (lf 13624369291)) (node (lf 105015240155279) (lf 1080976068271767580) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 1080990361923141722) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 963864884028997639) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8486466138791496826924) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761350267028) (lf 138003608993886) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496543863466164312) (lf 882808891124514838) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375530511) (lf 1135009369605242938) (lf 6375530511) (lf 6375530511)) (node (lf 103916332548268) (lf 9372080992216517935150) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451407) (lf 6493992581253686394892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 999890387479543846) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3244369) (lf 8191327243009885143088) (lf 1220741)) (node (lf 12550758563) (lf 1144052852273938439) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 8855401037858544992332) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 7305703364793423233038) (lf 614443) (lf 614443))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688749) (lf 1144031961552699420) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491791) (lf 9372063014101892137072) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177961) (lf 990895282047385620) (lf 16175177961) (lf 16175177961))) (node (node (lf 963853893275631750) (lf 837765197128482862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819259543) (lf 9372062976718496792620) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 5682263784414951669772) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 738678310154043418) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1135019265209892940) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9371873829932193398836) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 936852085981970444) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 104466222415934) (lf 3473693) (lf 3473693)))) (node (node (node (lf 598021) (lf 3440987) (lf 972886383780364358) (lf 598021)) (node (lf 103915728511141) (lf 918829986595848220) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140427) (lf 8855401038958056620110) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194605) (lf 7674728318260832927758) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 102258473926663) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328744) (lf 6641611587432091074604) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226405969936) (lf 137999447932950) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 6789095455934860443670) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 1144009971319816197) (lf 14563942553) (lf 14563942553)) (node (lf 8120639529) (lf 9297996778346138517550) (lf 8120639529) (lf 8120639529)) (node (lf 12691900403601495359512) (lf 6493929530858903093260) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 115457101795695841518534718) (lf 846773497304055834) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 1035945568885194757) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 9298239976024551850036) (lf 14161633475) (lf 14161633475)) (node (lf 15906709669) (lf 5682263785514463297550) (lf 15906709669) (lf 15906709669)) (node (lf 3375405) (lf 999906880153960516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3391851) (lf 8560289153779092930622) (lf 1646737)) (node (lf 1433647) (lf 1116991671687872540) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9372062995410194464846) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 846761402273316884) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 131950455947292) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 837764094731173932) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 138001998151750) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 972865490509299734) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 1116991672560844852) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559987) (lf 9150548926545760272430) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 7969687071156861091852) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072817) (lf 8191246166121964421146) (lf 2072817) (lf 2072817))) (node (node (lf 3288670245) (lf 131950321729626) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 9150512904345811009594) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 8191029986742780477454) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 6789149506826970382372) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 999902482375884836) (lf 90119)) (node (lf 7046897705) (lf 138547391594586) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 8855401027962940342330) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071984270166769830) (lf 846761401870663694) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1138699) (lf 3408241) (lf 8560262135479863541828) (lf 1138699)) (node (lf 34637904994319) (lf 963872580610506780) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1135024762163773526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 747685509006147604) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 138547525812252) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 9371783753541599313964) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134419) (lf 936838889090973732) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 8191093041535610290198) (lf 2040055) (lf 2040055))) (node (node (lf 1279072873654468628) (lf 963872583764852794) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105015911276699) (lf 1116988373153300526) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718491165) (lf 792721504743063564) (lf 68725718491165) (lf 68725718491165)) (node (lf 3514795) (lf 8191345245313766752282) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3342663) (lf 972880885416919088) (lf 1335435)) (node (lf 3154468875) (lf 1135039055815114759) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 9298276008120105762874) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 1044923084010487822) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 113255738097692) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1135039055815114842) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 7674638249566820237332) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 1035922481221517356) (lf 99516071190675) (lf 99516071190675)) (node (lf 846776247694688404) (lf 1035922479141044268) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232775721031) (lf 5534662810227242549260) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130745) (lf 7969849206241004863510) (lf 16712130745) (lf 16712130745))) (node (node (lf 1288081174635429902) (lf 112156226453509) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 4228341807) (lf 8855274923874838855732) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 7674638245168773726220) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 990888685782925360) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3408215) (lf 8191210153817619808312) (lf 188423)) (node (lf 11068262641749675245580) (lf 918828887084204060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107537483) (lf 1117004865827717196) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 846777894545326094) (lf 1941675) (lf 1941675))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 3288702993) (lf 139646433181724) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 1130485979237498892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16174948529) (lf 8191210134026410508308) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825410069) (lf 963865983540641799) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 8855247898978539700270) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 846758103201513484) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756252) (lf 855771900465889306) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 11611185315) (lf 113258758094926) (lf 11611185315) (lf 11611185315)) (node (lf 175926021652528) (lf 9371909858729212428340) (lf 175926021652528) (lf 175926021652528)) (node (lf 1810649) (lf 7969849200743446724620) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 122058408460382) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3277149) (lf 999917877149286488) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 1080959575597105180) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 1117005965339344974) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 8191327224318187470862) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436219409) (lf 113258623778844) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8855220876281263800364) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1130494776270176282) (lf 14027448465) (lf 14027448465)) (node (lf 2056403) (lf 8117261029244364079126) (lf 2056403) (lf 2056403))) (node (node (lf 3959660571) (lf 927840488210939956) (lf 3959660571) (lf 3959660571)) (node (lf 16711622837) (lf 9298077843139431333934) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 7305586270103599759372) (lf 16711885015) (lf 16711885015)) (node (lf 17114718399) (lf 8191183115727181119514) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005338443943) (lf 1117010364258517078) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459208065542299652) (lf 7600977394952135344186) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15570862244) (lf 7010429358823966933006) (lf 15570862244) (lf 15570862244)) (node (lf 3408175) (lf 1044943975939375174) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 8191147093527231856678) (lf 548875)) (node (lf 15637749927) (lf 139646433181703) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 1035930175722438714) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 8191048001141289992206) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3506545) (lf 8560226107782356140102) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1116994970222805020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 9371981935014948159574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 855771900063236116) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 139647037456412) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 9150503889449974857772) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832787605) (lf 138001327194160) (lf 14832787605) (lf 14832787605)) (node (lf 16577781975) (lf 7010555464011580047382) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127759) (lf 102263507599418) (lf 1812127759) (lf 1812127759)) (node (lf 9224227824150619963546) (lf 9150620984139798331438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2072797) (lf 882793497290637324) (lf 2072797) (lf 2072797)) (node (lf 3211529) (lf 891802896910827556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3359055) (lf 8117423173124600873008) (lf 1597603)) (node (lf 11745468587) (lf 1135043453861691397) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 927853679464792140) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 7969732108252646506510) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 3391869) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 1135020364117164060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 1144052852273938522) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225344864161882050265136) (lf 846777894947979284) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 1116987273641295877) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308711) (lf 1144008871808548908) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038939215151174) (lf 6789041407241773760524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 8117459187627968741398) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 1035940073407561804) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 17114587343) (lf 8560081960708442816524) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 855785095008075832) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3178841) (lf 8191345261806441168952) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1035922479140667420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893214411) (lf 9298239989218691383372) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 990895281644732430) (lf 2056395) (lf 2056395))) (node (node (lf 113811198697611) (lf 94567060045852) (lf 113811198697611) (lf 113811198697611)) (node (lf 91882494582086001678942224) (lf 1144040757645852700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434513) (lf 1130507969604599822) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 8117504222524730900500) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 95666572050478) (lf 10805780631) (lf 10805780631)) (node (lf 1107986675349635222) (lf 7527109347266800336942) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 7969660049559096819724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980353213) (lf 972865490777735194) (lf 16980353213) (lf 16980353213))) (node (node (lf 12148121765) (lf 1135020364117164037) (lf 12148121765) (lf 12148121765)) (node (lf 21475295280) (lf 1135006070466101300) (lf 21475295280) (lf 21475295280)) (node (lf 1810593) (lf 8191237151226128269324) (lf 1810593) (lf 1810593)) (node (lf 3309861) (lf 972881983854805054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3359079) (lf 7674737351848366751806) (lf 1646727)) (node (lf 130304812884109) (lf 837768490630152220) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939107644646129676) (lf 9150621001731984375886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 6789077440436839301140) (lf 1941709) (lf 1941709))) (node (node (lf 14026940559) (lf 6040027143) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 810742496966901804) (lf 1482931) (lf 1482931)) (node (lf 14027432081) (lf 1130524463084568602) (lf 14027432081) (lf 14027432081)) (node (lf 8389599349) (lf 792721505414152214) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389979) (lf 98964972716084) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424494424216) (lf 8855364992568851546158) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777817) (lf 8191029985643268849676) (lf 1777817) (lf 1777817)) (node (lf 17114833137) (lf 990895282450038810) (lf 17114833137) (lf 17114833137))) (node (node (lf 15503581351) (lf 1135024762902249558) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 9150503897146556252218) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798918) (lf 5682272792713718054926) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 1044949473497514064) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8191246172719034187814) (lf 1138821)) (node (lf 12416589993) (lf 1117019159478976517) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 1144016568389943354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 103364831592462) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476787339) (lf 3424627) (lf 8191345269503022563398) (lf 11476787339)) (node (lf 97318524510351) (lf 963882476215304220) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 9298276023513268551766) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 990879888884596756) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 918828891043889196) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 9150512896649229615148) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832672917) (lf 972874283179769904) (lf 14832672917) (lf 14832672917)) (node (lf 66528306077785) (lf 8117396137233185439766) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6375563279) (lf 1116994971095728186) (lf 6375563279) (lf 6375563279)) (node (lf 139100906021045) (lf 9372026949020989390894) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 990879888347725836) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 828753601639153702) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3490127) (lf 7674737344151785357360) (lf 303109)) (node (lf 11745452195) (lf 1144050653720461432) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 9371873843126332932172) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 7674593210272011567118) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 1080981565829988380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491847) (lf 9298276032309361573990) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194345) (lf 8191183112428646236180) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777027746147745798) (lf 1144008871808172039) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405095) (lf 9150666019036560490540) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 8117206980551277395980) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 8191327228716233981974) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 1117004865827602437) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 927840485325258804) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 8117396131735627300876) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 972878685319921720) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204807) (lf 3342681) (lf 972885284268736580) (lf 204807)) (node (lf 103915460059301) (lf 1144008871808172060) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 9372081008709192351820) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 8117423154432903200782) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786694) (lf 98964972404764) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030833321) (lf 1135043453861691420) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396576851988690042896) (lf 137999447916564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 8191345242015231868948) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 1116988374025961518) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 8486340039101441851438) (lf 3825639465) (lf 3825639465)) (node (lf 66526426882073) (lf 720658413146783756) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 8117306067439661121562) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 56628003282983) (lf 117653784674309) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161584323) (lf 9298194940028278063156) (lf 14161584323) (lf 14161584323)) (node (lf 999920078052524192) (lf 8117540246923703418892) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3309863) (lf 936856485370658884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3506535) (lf 8117540274411494113342) (lf 1646725)) (node (lf 8707709976289488486540) (lf 98962086723612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 9298239990318203011150) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 8191029990041315360788) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 131948911755269) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 7527109346167288709164) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 138001058627640) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 882793497961725974) (lf 8523817079) (lf 8523817079))) (node (node (lf 12483518602) (lf 1035926879268028468) (lf 12483518602) (lf 12483518602)) (node (lf 11585104751532957843482) (lf 963865983809404974) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961242) (lf 6789095450437302304780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089201) (lf 8117450182627737239578) (lf 2089201) (lf 2089201))) (node (node (lf 3288670247) (lf 126450683035653) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 927843783860142138) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 7010438366023221690382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 999920074293493852) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 855787295105073200) (lf 1138823)) (node (lf 3154485291) (lf 1144040757645852677) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 9371981919621785370682) (lf 5973286983) (lf 5973286983)) (node (lf 16175145161) (lf 936836692953399310) (lf 16175145161) (lf 16175145161))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 8560289163674697580624) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 1117004865827602460) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364581849158054887438) (lf 1117019159478976602) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 846766899831537684) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 963864887317676076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 8855401020266358947884) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960373522580) (lf 936853182742134846) (lf 120960373522580) (lf 120960373522580)) (node (lf 13872496543863466164280) (lf 891816090379272214) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375858199) (lf 1135009369739460666) (lf 6375858199) (lf 6375858199)) (node (lf 138551150198964) (lf 7527109350565335220276) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376087631) (lf 7674584201973245181964) (lf 6376087631) (lf 6376087631)) (node (lf 3326221) (lf 1044926383753330726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3260753) (lf 8191345257408394657840) (lf 1351813)) (node (lf 12550758539) (lf 1144052852877934716) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 9150548943038434689100) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 7674638246268285353998) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 126450683035676) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 9372081028500401651824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177937) (lf 999902481302142996) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 918829990421299246) (lf 1253401) (lf 1253401)) (node (lf 12013854871) (lf 9372080991117006307372) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 720657313635139596) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 747685509408800794) (lf 2056379) (lf 2056379))) (node (node (lf 88253503491431971867082756) (lf 1144026463994478597) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 963869282344288308) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967054497) (lf 972880883000999948) (lf 14967054497) (lf 14967054497)) (node (lf 3490077) (lf 108864268927046) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598033) (lf 3473755) (lf 999907981544636486) (lf 598033)) (node (lf 97318390243469) (lf 927837185984806940) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140421) (lf 9150548944137946316878) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 8117459183229922230286) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 102263641554972) (lf 3288473615) (lf 3288473615)) (node (lf 8855234388183685070992) (lf 6862972516317008347180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 138001326981142) (lf 14027448525) (lf 14027448525)) (node (lf 111830139851395718072385586) (lf 846761402407534614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 14564139161) (lf 14564139161)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 1549304248486395928) (lf 6789077436038792790028) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783983) (lf 8117360110635189665818) (lf 17114783983) (lf 17114783983))) (node (node (lf 10847144904496058220550) (lf 1035945570965700694) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 945866985711370435) (lf 9372026952319524274228) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15637979301) (lf 720657313769357326) (lf 15637979301) (lf 15637979301)) (node (lf 3391789) (lf 936857584882286662) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384601) (lf 3441003) (lf 7969930296323065118788) (lf 1384601)) (node (lf 26941189349415) (lf 1135006070465789980) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 9372081009808703979598) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 7674539170375017906196) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 136347495137285) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8486340038001930223660) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 138002669240400) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 990879889018814486) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069845) (lf 1135006071070359604) (lf 51129237069845) (lf 51129237069845)) (node (lf 105016045559979) (lf 9298122879135705120814) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 8117261023746805940236) (lf 1810525) (lf 1810525)) (node (lf 2040049) (lf 8117504225823265783834) (lf 2040049) (lf 2040049))) (node (node (lf 3825541157) (lf 131950455947354) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990211) (lf 9298086856935755857978) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143297191) (lf 8559964868217642598414) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 7010510435711887654948) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p37163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c3c88066a3fb136c8fe8066a42b054404252139a0a3394666854319bb063c66e484f909e1ebe45487aea413056c90448959162225436f521190a21e9e45587a6a41f1e643c7520d809e01441a948979146225c36f47f191621fc2429c89b10a51e8645487a0a3f348348fc8c86a41b16642d18c68a41720ec3ccc8ab0f31482607b8084a40f03e404247f590ea1fd2902c6e70a3544f6033913d10a9480e18d839ea403163424551fda3fa1e428ffc85323fb226c41e479380ce1e4c44188550abd47ee85983c682ef158c2a6417582ee00940ba51f98b3a31828fbc2d523eb1a5415951eb86ee47ac2be51f386a60d2c0888151027947c61ed83d30a3147be3308748a3db0bfc17e8450a3d7201440a88629093228c424487d8cfe133431f887d093920de4368836a3d320544024875911a21d28f3c6450c8212fc2e8854a9177103430147fb91761fec3abc7350eae1b5c1b951e5a1e622b28f1c6ad05720aba8f0c8ad10b322f43fd885921ef1ce41d4816f23be0dd431e90f6a3bf0ea485b482f917a20ba8aac5d922a9477637e86830ea9476e0f782b0a3b303b406951d7880617ba8c0d0fb2301475685391d3842e0dba8e8c4e10985473e15d83caa39b113c24251cb887602128e4d13d00cd471e10a862690fb21f445888308a6313e429851b98ac246e287fc67d21fd47163c58754a38719f43aa4881910218fa457c7330dfe1d623c2c785115d453626686b08f17161439b88bb117e1e2c3c288ad10b645343178748a2d31cdc223865f22d1470611c8654a37f0fd424250ff8e6e43ec87f9180a36b1dc48da51bd85ba3d828ddc2dd205546e627f854ca36f1bac28d51b5a31e2f8287fc8590eaa1e2c36590fea36722f442c51818e6e15e42bb863523011d6e39a875aa363103485551af8d121d6a8d6c7330cc20aec3a491ab879646a645788b1101543ee39988bb117e1e2c3c288ad10b643ea864c73f2191469e05f81a6a34b04440b950bf8e7e42fa170c5010a0600c216ec2e100f60b728d1c73f077a42a28d0c73f077a1daa2a8c5610a971544371854aa33f1a4c32a519d88ae115401847438e6a1d0c8cdd15b23331cd437e86830ead17d62ec85f4a32f1a64206870f0c154656227916c90f7083c10485e490c31e2c43d863e8f0f1e1c43051938ade02128c8c65f0b0246328c7c58514f946362ce873523161d0c456878b10b222ec874518b8b3a112434487350d961b3c3aa90f10ae94626458885a88a3114c2288030a1e343c442d5187805a05ca1eec09d07ba0464018518585921ab28c1d1591181460636a8754a2ff0ec4409517d8e7e0bdc1c9517b8dfe168c3aa5179916a20ae446882aa2ef132c26251758d5a45ce45788b1110d45c68588884a2df13fc2a7516d8cee44828b5c4470e6a45a645f878510b622ec3c588ad0b021d0c3678574a2cf19f48b2c7350ead458e16486b0a2c319b42f2515f84720aca8aec6712241456e8a188baa2b3228c4395157843e0af414650bda17a18fa8aac4030be9454e07982e2a2a31d748a0828ca29f18fc42f888d1101453639b85850aea1b3c3a347558e6a1d528a4d14910b1452e45d9149917a20a28a3c15f06dd451642c9143917a22b23f4c88d0fd145063f4888d118544fe06c80d7004a01e409e513d91061e4a89dc2fb0dda04541a6513987a610422fcc0510bf20a6c0f840b58076098c05a5137821e0434376513585e20e2a899c713027944c6177834ca25f00f417782fb025d42ae38890aaa25b44b47f0841d1fd144b620f84291fbd44ae01e8157010944a62ff8654a24f014c1ec844f081d4496028822f046207c2891c4b107b2103a20bc4172246105420984a907a61212891c42f0862121220bc4b1082d448639f82330ca9445611791149f3f07dc1028f9ea23f01441068084a23b042c097511b8216055c09751198a8214ec376511782b606b288ac69b0561444e02984350109444608c8172a21f1cf438486eca21b09a4882510ba20a02dc33b8272a2130e040b8510781e206b2882c03b016920864548820a20713ac04247fd8ffa22c43e251018e6643f42bc837510b21b443c590ff915a1d2a87ec7330ff6200c3c58787115a218487dc5770af21b3c317874aa1f30ecc06381a6a1ef1b742bd4893915a1e2c3fd889306e618ec36f462b8c5618c436f8373112e228c3ff50f58e6a0edc87390d30eb94336866863d08dd43ce45e87faa1e31e1445f50cd8cc64332877c2f1064d43b638986eca1d706f415c8248a1d31cd434484490eaa1b542ba50e78e6a0edc0b390e584420dda409c8c707961e263c48812a1c705bc1bd50e185ee1bb286fc7490c620dca86ec1cf21b70fd42f450d98de619843a250d78e7e0bdc1c550d58e6a4352867c735219e1e2c45690c50ffa1e1445f90d58eb21d6c36586290e8943161ba86d12189434e45f90d191621ff2867c7350ff622ec1ba86d70eb14336053824ca1970ba41b950c985ee08e41c550c786b60f22862c3770c621d12861c43b0c4d430639a885910b61e2c3c288ad117e1d0c3148754a17f0bdc1c650bd916221f285dc6ef0cbe1d1285cc6f106b61c8285bc73702de0dda85ac2bb0d160ebc1e3875721672024858c8bd117542be0538d8aa15b029c0c450ab8d3607bc305441787b2105a854c70d0ed5429e03c807f05c9) (ReplayFast.packedGroup 6 0xdd296bc6970e1210cc2208602a5ab13fc28c52d3822244ca968d1890ae94b3e0538d98a59b0f8c40f8066a597163424252c9909a22f2963d0e509854b16422889ca587025406852c18f0a227a95fc4cb09394af610d862690ef215c42e484d889213e44388877231220dc426857d0946063c29952bb8b1e146a95cc69f055e0ad411d80d2a56f055c09752b584720e2a959d27f0af14ac61748374a55f3b64956cf4b0a563d3a955c09501b14aa689b812ea54f04dc952c7af0f194a8e2c692a187ea13fc2b08518a53f137c227866f0b1a46fa94ec66f237d4a6e04a80d2a533137c22784bea52f197c3a552958cde0fd42f1528fa28a1d1a946c6ef2517197c2c0921724ff45143a55263a3ca0dda915c0ef01ad485e27c8581241b111c2ba5209889215d28f9c22506f547be10c8626a3d7212429751e781da035a260c64b0981475e1e98412a2d742f44385157826604d48a8c0150f19450e025928ea27f012c946510b8e7247aa43ec44510f943a639a9150a1bf1ccc86f50e5809a4a2a871c2fb24c5432e90691f28c5b00ec885462b8c5a18aa862c733218942d639a90b4917b1c048eb48b18b56479a455c65922d5105e02984169153167487448a38e72438a450c5d924fd226e39f922a91331ce4865488d8bb2485a445c2172411220e39a914291031ce4872487f8e6647ba43cc68122ad21be027913e90db023c88845f38bb217ca1bbc73906ed17be2ec85ee838300dc0e041bf806e06fa1f1c03907c50f9601c83e4815b00cc05640a9806602a2055c033015502be01980ae826f011c09b4123806a048a064c0450191077602481dc83bf01240ef41db8092076a0f1c04903c5049601a812487cf00e41f341c3806e070a0f0c04903c1048601a8120880b012c20247598e6a1d622f8c5d90be11f7e45887de8f7722c43dd4845917a21ba41fc8bd10891f0e45e87c2903b220c40e47d591061f523e6c8830f991e76441879c904b220c41f48239106209240dc89b10351f4e44d87d28f53226c3d448159136208a3fbc8150fed1f9640a87e48f9320543e447c1902a1f02426c86d109920b6436882c8f8f21b43e347bf90da1efa435c88d110121a6446888a90af228c45047f391461fca403c80710d1207e403881e9087201c42b4827900e210a40cc807104d1fb643588788fb721ac3f647d790d61f5a3e7c86b0f9d1f464558818845b22a41164015915200523cbc8a90fa11b7e44c86de8c7f21fc31f422d8fb608b2033c79700cd1e563ca80668f1f1e3c033478d8f1a019a949c8c70eb94a462d083b702de0dd436e873506ee18f436b86370eba216e45f88b110b615f28d7c735235d0dce39c837286f71ce41bd43758e720dd21bcc73906f11d2e399874a8e931ccc3a450bb8e6642ea3aec7350eb915e639b85788afb1cdc2be45758e6e15d22bbc7370aed15ee39b857aa4f7013493d51d9809a4762933c4e124cd493e334924ea3ef08bc8fb5133809e44ca2fcc20b0bf102d607980b4a273014c89c517b8d1245ea89ac73f2269448e0299122a23700f488d511d807a447293ec08f221907c602881f08827014c209441180a61042207c053081d105602984148ed71cf43b550a98e7a42a21c9c73f072502ee01d80ba816f00ec05b412f807a04ba06ac04d01a9036602680d8827b013c09e40d7809a035a068c04d01a1034e02680d2817300ec05c40bd807602f20e8c03f03a10e2e39f838a871b1cfc1c6438f8e7e0e3a1c8c73f0721436639990d88ea31cec3a85273809a49f2938c73324e548de3999270a43f199490f47838cd648da00ac78300294a3e073928d883a47f2945c0d1012e4a2604c8654823f019c08f87a70f1d2bae94482c305922baa944cb9505762ce2943c41307b61bb2942cd571cda05f476c52838a0a141c0185281805a009422c527f8d0617c293ec0ef094e49ee04c80d2a4f308e41dd82b2a4ef013402882b0a4eb07bc92352738e6e1ce460a52718e6e1cd4657526f8e0a1a4c30d88baa4db014c2a5526b8dfa1bfc646526989fe1472933c69324cb113c2625263a41a00ac08881f106a54986383920d06a60d2c8f9813906d202127c9cf931d320c0c7dd525f9d26377c24a8e90a4bb363474781831fa13b367688ded092a3b327e5ce5920ea12548384ef79f96386424a8fcc9c37386c77b818f1e91496e7a88eff031e388a92cc01f004205ca91ccec91eee05f46e64805900a205491c52578afe49423fdc7330ff5494601e804124a11d163998744a4ab08cc13a5253a45e260a3f0c88d0fc149462b68520a49f00ec02084ed091d49367a08e8902fa361a925c69309ca131a924d0b307911d1e3998746a19708948654e879e7e36140be8e86a48f186c3819224a48b094c32a524383a60ae4146514389f216642bb47fb8e8a450c3fd4835911a20d28cdc3b1233549062cc8754a47f362c0be8f44a47b22e43c483c6a3371ccc8cd8744a4770ba41835239918e466291bc03b007e0b5491ac22f04e948ce917897ea4631ce41128373051e1fa4400522f807a00fc916c2ef06ce0c92907d20f00cd48ae14b829d072548a634a823907760ada913c07100ea0b6a912c68f0c09488e879880890e721cc4518832a4430bdc1a5521f8c3a178a90ec5630a91486e2b6851ca4331cf439f829d0785485e34185ee8f23)) (q (ReplayFast.packedGroup 6 0xc7c28f5451863e1482a27c3b1102645924a7c659289615fc2c285870e8a1bbc3798b4516c60fd433785e9007e07244a78b870ada14642908503289b04b42289442a89719643a45449839e19c4139484190822302a23c3f514b951168589164915722ac3aa47e58fca2242a21c66f090a12342f180f50c4a188c04254418dc61cc2a1fc70706ce44c2a1ed0b10ea94e961fa851ea67319c499c51278826103c89393a48227045408986eca87702340749105016e4f8c0689439889e1a84a0c5437829a44cc89786eca86b1a6c1575433804e03ac0f580d0891f03ac0d6448781fe048a241c48f0c8a121a23ac48308ea1952a18c2fd047a0e42a0bc41b07a20484a0b83e2a85f19c42f24819800e02aa3ecc8190fb150b601980e50f1950ae2fd8537082550a632386530915509e395836e898f0f441f144c18982131aa12c04b008e3cc2a11c6970ed550863ca87db059d507e1f1881f0f3d4e4e03f9392a4cb1a74932541d8dc6146aa0dc6410c96122aa0cc677269d505e40f87aca82b43cca09c809079150463cb81da8e5f1cbc31351758cb245d2a07c659281b1bcc3a2540b85de4ed2a04c7110d3607bc302540790d2203aa02c6450ca609caa01c6750ea111f6238847d0ca90d460ff8037008e050c8e4434986a21b941a45401829203fc2958136a7ff142437653fd895603529fdd3ed1de94fe608b86eca7ef03fc09053f585de1bb29f9c4e7081d0c5e18b812e865b0ce419686eca7e34e5c09053ef820205f409053e9811e02da23bc3d3081e13fc28d847727d14fb60ce8e18a7d7026c0b953e98822185427a47cb8f2e1f2a0efc7a50f2e077a9f3c7af026d4f9617d80308f6b022406441e18f6a1f5c0f053e3811a03a40694757a16243cc3ab53e19016202486890b10ead4f7e39c86d310d6200446187568da71b4c36d93dda2ca4f6e8698372a2eb45d43a553d5a33a4e929dac7070695472e02091caa597472403387b3103204dc0098404a4030234882484190ae1c7a26cc69309c2113c26c84c50cd212fc42086c904364ed490080e92226056c9ea92caa7b3166498053d785c214729eac47f0bad4f4e3149164a7a31b5c1b948418d26138422784d9098a19a49e344d98cd2138434984d90d924f1c2708693089e130c33484d927760ccc197922489b3113c33484e10d26210426193bb09c2113c349884109861b1420485fb0bfa13629e7c0df1f494f360ab831b06dd4f2e0708e1289b3138422786930986014c3b48669276a13641e1873f0656195411f823d05c21bb226cc4e1089e1a4c26180530cd24ed4158823b046e194401882fb09ab140c376405f89aa017c26c53c98e22182a420c04d04360cc43b484e10cd2113c9da869327911fb63f68840a7934f2439f86510dce1ba41e185b7065e03340678485087644ac2ef83ed037600c40ba811aa793195404b82a501a203a42db848aa78f03b414e921921c91f3e3e78794a78b4a0c2a653c38dfa46648c1888ca7831bac2a653bf885e475a9dec85711814eee2db85ab082d4ee60d781bea76f0a7407682daa76b010401d84888ffb0ecc11290f90ffa0dda9d9c3f70a654ec639f82f721d94ebe8ad8748a7230bdc9c853ada2b61d1a9d5c0f101794ea607580d6a74f1a640f6860aa74b1a6432a53a3811e05ca9d0c09502e54e7e0c78e18a73b0bdc1a6539b840247229ccc6ef0e8d4e5e3ce87aaa72b11847a4539380f20b8a9c8c3bb271f08e41c9538d888e11ba9c5c84f026d4e0e8e493828ab7213c2ad5389a3661ee29c3c6f70eb14e160b18390a70721542ad53818dfe1d629bfc1ef06a54cb60b7932ca6fb0ec49b7537b81ca137490580aca67f4cfc1d89169232222bc55585ab156d4de632f8748a6ef044409e50e3a1c607c40138172a35b0eb48d65375875a087c999537382ea3d1a9b8c36726b94dbe46288b70eb61d6431486cb0e954db60b7936b875243129b4c22523bd4cb61d4932ca6cf1bdc9a1536390c61e1c8f488c526c543a634590e891771a6438788baa6cb0ee43ac5363876e1d6c3ac86370dae0dea9b0c3b926bf1a2c3ad535d85de0c8a9adc6f9112d4d6617c81f0a6af0ecc11288a2a6ab0bbc1b38320a6a708bc13b5351845e0aca9a7c22f0ca94d3634f83bf0ed54d2e1fb854ea693112434684a2a68f0e0c3765345a33a19529a1c74b22b61d62977c69925dd4d063458b8ca67f163454e533d8de61d2a93fc65f24fd4cee37990c123014ce60e785e4a1f743ec3ac53378c1a181299ac6f30e8d4cce063868d051d4cc63298276a65f1124063868d09414cb687e8374a657069c3e48862a65318342f253278c7a15f2992c4ff0a914c8e27f851aa64314ac84b531f87d6146298ec16706e94c6e1788322a6333f1c7e98f53262f0e040ba531584d61952989c1cf262319c42f4530f872e1d42986c6a10ca94c2e119838aa6130bc4376530787524b62982c3b10eb14c0e3c388c50eb14c0637b86ef25d14bfe3c2874aa5fb025c06c52fb846644d297cc23d25ef08fc17052f581224412979c5830af14bc623088b70f7e0622977c40d097d4bb630b9294a5d719843a252e9a18215d431786350e96456c3aa52e7a1a61d62972d0b10aea18d43aa52e38c1a0fdc30152e18aa61c7296fd15b0e894b7634d8602836f06dc0e852db87a6103a96cc74523ca) (q (ReplayFast.packedGroup 6 0x514a6754e1829e06b2a6fc1550359213e4278558a98f0534a6354dda1e61fbaa6dc025016d235e40e87b291a7235c46c808491a323444698084a9b3059c60954d7917e43441ba54d5842609d2a69c08d016d488e91183caa9a319f437b91648ab7156c09b54cfa27a1562a66c6410c8e0acaa65c82310a9532633885e2a98f042409754b5903a2152a54c53f0a8f151c37654a1836a0742a4dc0f32209520617b8711069950f617e823d07154e162f482150bc54b260ac911ca4df370c8038245205546fe39386ec948303ac9614691a8f6526c53683b10d22298437f85a70eb222fc3c292c914ce22ac9758a4114c613e494592e9237e29742bf84ed296946fe455869114c2526c53685a72592299c9458a5d09da13e437f92e90afe0ec43ac88bf0f0a4bac520866b0466462446888d30e8a46fc31791ed270a15f252fc4f90af91a463488a5d24de298a348d2c914ce520452f869328da29ac22786910cc245745204691a8da29ac45594912902297ca5492c914ce1a4c272844f097e0fdc3488a6d287a299493386690efe29a437b873f111a1834364949581da4392937c69114da4b24533948114be51b453594a91156197c2c0874b1166215c9378a6529270ec43a1526f89fe49baa40c69114da51b4535949314ca1bf427f94952942230442b92c914ce22ac3bf8a6929021c7c306929514ba45a453154978436509e0ad9426a92713fc9648a670e1e1a44536946d14d652a42b0854d294222fc3c294930afe1cfc376851b05e20bfca4b549391561d2c32f8615292549be455926f11765294534860d0aa61bdc38e543d889e138497751a1a87a2272348d4a92592299c348870b234153161d89386a95352a4a438a60a987147423f851aa98313fc37654bf8e0e0d32a5cc57d0f0e23148bd54b5a592299c33483f521b609a424154a9a8da29ac29185952592299c4558a6309f24a2c52e8669293629b42d986ff25d215fc1fa9454a9374b243bb8a66a9274a5452e48bd8bb222f2964d2c914c5511e0a7813ca593511ca5492c9293629b434e8a5f0b2e524aa57d1450af5511ea548595288d52a696486e3293629b4a5c94bf115a46cc96486eb09ee526c53688d111a611242be816325f252d2a49c4ff14c1511e96486e32936468453652c9a8da29ac9d88a6114c622ac2cd928b14ba511ca2c92c8a88f526c536867f14be16bc1de94aea5934b2453288ab27622984531946d14d64a2c52e949314be52a42c686590b7a52fc45a8869288e1462a5fd46d14d619644558744a953526c53694898e125222a49d49b14da4b24532869728da29ac455844f22da2904a31d2eb22e64612964d46d14d6518c53493b114c21bec531949b14da19ec30792c9297e52a4307867b0bb2524c45e54bfa9361c3453652c98bb216542d78a5f08064b22a5ec74b29774b0438e54b994be52de34e85af2341518ea4d9462a96b0ef41c954b38e1a4382a58c3f7099612faa57c6790cf61dac3848a64a95b211445654ab916a21a435554a994be1a748d0549b94c651b453586591156526c3a254a787ea19bca2a549b915a42c4a53867d28da29ac45690b124822984a5486e311a62344283949b116a16ac4348659081a22ec30686ab09964bbc9d3919ca953526c33e88ad2162490453085ab0ac25294a53d4a314c95296206870f0a91528e2d091dca4831bfc920549ba8da29ac32c88ab14be526c27f8a6125be45eaa50d17b27622982a4fc70721c152763388276a93751b4535865914be525433e88ab0e7e526c53286fd23ba230c46088bf106a21a442b87850e9615fca4f851b0a32511ca4e860d0c1e29a439886ed226e0bc495b549f9156154c2b68a690c1e1c72a4ed4470c1e29a438283f514c2297420184cd088a1272a23d4470d55526e38890e0a88f1334a235499899618343555497829a04baa4ac59d14c5524e32c88ab29235234438548fa5be1d52a46c7850e89522e33985930ea152261de9422a90f13fc9d850e18e7e4382a42c8c110ae1c72a41d1e9118e4592a40d4810cb2197c3308a6714ba29043bf8a6906b6437452c54819156466aa3fc21105b551f69758a40a8f751b453554798e260d323f5c2cf0f321faaa3bd1650c6e0dcaa36d46d14c551d638f947390ae2222a38c2c9049148ee1ad923aa8db1dc453683b10efa299ca388a4105921dec534877114da51b452d866d0cfa1bdc8b288c70f12163c3a88397078e0d6c52c5471a8da296ca37c66d073251ba8c2c65d230951be2c78750a8db1dc4536877b14d21bdc3be8a670cfa51ae1d59165117e4344948546990c21f72a26d3bd22c922561ad82e9112a227c38f48ab91a2234c4558a5d0cde51a453586ef0de629a452c856d0b1a0fd428c85e90a42140c0e4944ca8d351aca348a66a8d751ac3be8a6aa8d722ac52e86ef28b629a2455c8ab14d651ac3be8a66a8d722ac53594698cda1b4436587710ef629b4534867d0de229642c78751072e0e6c52d8a41075608849ee48ab9156298aa33c6170e615196201917b0b46230c41a849c91571bbc53488ab0efe299a455c6ef14d222aca31c77514d922ae365867d0b4222aaa30d223078d517e39e870d27e9517630682b90d59516e1fa921ea8b3183494a54578e221bb297bc6eb28624bdc1c8545589be473286ec67721b9514e1fa866f0bd2) (ReplayFast.packedGroup 6 0x106e051902d03864094215815d04f63a9403080fd00420064025841b204210e423d808501b653d220dc04b02223d74215803500c2106c6d2817d011603949079550883704447ae80252aba54442e4902884f754ec75241c3887a449a051cea50042106c05181491f42070c81340a3aade106c0518ea501fa04843d5881d04f6116c9dc9021084a0f9a13dcea5014609ec20d94db00c203f406d80f52a4a40929dcc0fd02421eb4421827b00c2008423c90252a4a10a407080db1c7215648e58fa10a46053c78685290a5640aca7e902288373a94a9d8da501463a9407e80210032048420d80db01ca03747d090251c7210fc8938085204e053c9fe93b920454ff678687a50f5e50029dcc0250c5b12ac069441b814603f4752827b00c200940108019005600b468794f5083255bca92841f204a408c17094b51a1e1b942fd8413082252a488c84ab1e1a40ac19cc19d1c7109ee02393fd1e19070e220956c81473e84752833908f63c3420d90010c5a36940c19029014654d40e185c9204d070e07c902501b60504023803500c203f421491c90f56048c1808303284e4062051cea508360ce423d8f0d0c5a36940c190290282011c800803500c203f40ae815b204e406418181230f561f340e180610146472421485cd204909c6138864704f518b60a0900100c203f401280212a3e03c4882815d02b618b4120902720320c0c09187a50f561ebc3e693b9201a44942fe9401204511ee01081111eba05f47d08da5029e547a19cc07d083210d421f84410876408c81290272042052419c847b1e190ce622090270876408421a902307a210fc812841900fa009429583391042553c263c491092a555a23dc03500c2009468781111eba05f46d2943b016e38e422d956688373a9401a8061004a008468784c71e1a04447ae841b1f42053ca9d941702fa05fc6d290292a3e03c4a1d80b708f6558c21a8e3908b6409481090232acf0384a9754179d4a131c786953b27fa3e840a7841b00c203f401280210032177ca7a902101b60214889843f20464094a0b80e508b6554aa9dc1492add4ff6016804b0092408c806813b27e710d42fe8412903f38e4ab3902a8837131c786802d0832106c81185df204210942119027204a054c29c93f32a69131e2639023086a177c810881f084a108c81390251f42449e0ae80f92a69207e26390230bbe408421a8ea5005654ec0e8881f0bba10d40a08047006a018407e8025005a343cab883e7102e1f443d7878f27fa096405b91270a4604da9fecda504ee039406e822f204a4ff471c5571804a116c05b8da508ce118481485cb2049207e0a08047006a018401080db00ce207c1f38fa100f2547c07c8da508c24092a9dcea5098e408c0a08047006a018400c830105ea121c19187ab2392036c889815b1f414f5e0128021003200ac9eb44c7aa76106e20d84c6aa773a94a9d956faa8e409aa9dc8d7098f177c81043398282011c0308025087e10ec8129021285a131c6d2406180c240640fc900d06723c34687953b021644dc7ae83430322407a46bc3d12802235c1f2556d82ba547aa9dc021003200ac01282e100c24064103902d03fe40042ef95470a39543601581f128af0beca2b54b585f61bb226ad50d090d0806a5a855880cb057ca9d40619a1e135480081f5201a0cdc17d802500560064010802d040240b403085fd2ad24a0c3764061aa8e408c19c8f0d00ca018407e90270a56213e4278136aad705f4a9c44d586723c3403080fd005a135438883370e2640340fd902d2a8e409cab490230a5604dc3d887d100ca177c81083d107c955a621a841289ab0bec68784d4aacf12e40695565a9920742ab1c17d1b4a03c423fc47f016d5586aae8da48673343cab090190672044aab0cd0f03f240341a38112aabf008400c8437240d557622d955b81e202daaacc0f12209555e0698e38aaab116c2309553816e3692aa8c0e508c202aaa9cc08b015516c638585b12a39205641e883b102a1e64a9c954f883a1012aa6c1130279552e19e83450dd95526a1d8e38aa8f174c7d05545811a03a405b5543821204f2aa0c33306561bb2a9fc10b274554f610a9112aa77086c1b75539801e02aaa9bc08f0c5954d600c80210109507e00b801f0109004e20e849309ad0036009800d08ce507c055553388ce02aaa98c7050e06104aa97c04b07a24b32a96c6990c0954ae18d92b6aa5304640bc511b8636446aa93c09101261952a50c209294153d601a94f4aa4b00d40a4842929e9548e0a99376aa4303a4882551f807603c404244a7894e12bc32a551d8d3a1daaa8dc3a7113154663778744aa2f16c49a65515875608843ab55138736500a150c4b30976195214bc29705421952a88c10102fe505a263c41900fa205c263845b016d11c607a8471012602e2127c07f010217f43134247848e18c4127550f824254369088558aa1714f408a813caa1312d493d55078972103aa82c1f1004e0342a81c1f5035e0702a80c21b04261792a7fc4ff0ac61472411c8232392001420254fd885e12e496d54fb807210948e454f984e609e407980b6a9ef03b4171829d05324ed2a7ad1c90f560482a79c0e9011a0342a78c03f007609e2a77c0ed053a0b8aa76c32f26a153ae00f8069016d53a69f182b0a9cf01ec03c836ea9cb0204041836ea9c7)))) (q (q (ReplayFast.packedGroup 6 0x536e32284c4a96b159c2a554a98d42130aa16c101029205fc090542b892e135a40dc66b0d911ede0a587b687c700e440d879100160f8aa13c0f30ab9505e07692c2a7fb0a9432a53f9813a026c32a53f7813a11629f3c2f300614ee6349844f0cd21952235c65f088e16042355207829e481a100c42308be08041f153098e7e4c22899c2f305ea4672893c44508d5436e16492eb205b45cc358502785861ab2810c43108210ad615a8c630b3e322215ac5a50b3631aa156c2b50c9a0ab2147c681051d40662ec867b10c1403630b9408a00319b43a84f5d8c8e1d42786c0c71c75343e389854e91af071c0dd481f903e069a410c0eb2535207e3e388c4902b03c42aec08f220911fe6e581831d8d0ce6377948e84f7399c84c84952125077e0a093f68387446496d40a3a266542c37640138026124c40a4061aade0ce403090230a4e40ac2e18fa080c30ce401680610146020c291841303d2028c041802d0672148c20987110879018601681c31e1a028c04183390a46104c2f5827b02123a9403080fd041e085410d900d200240640d7830303be048a19cc55d204211fcaa39027067209ec0e18f0d02123a9407e950e903b19942f2447f83863c340848ea502223d74051807b004a05fc0be902908fe36922aed54703863c3408483e1022a147219cc339205a10b4ab7433983863c3413d81091d4a028c07e820f042a086c806900120320c0c09187ab0f9a540a13dc1c31e1a042413d41c38672070a254c2fb0235070e0e1956e887b103ca96841287a304649fc41c38386148c02380a301060184016852b0a52408c815840f087a541c24884a91c72409421483d11eba042c75280350f221e6c41e810b1d4a028c2ae8fa08f6311940c180ab811202aa1e8c1c30a5240ac2959023005a028c04185232a0e0f420e1c1c30baa3e822dfc66f21b502ae06e80aa838740940e18339828a55ba0e1c7b11d4a042c7ae81c3014601ec012818f2aad070e2df802d0f623a94086810f03860ce240bc2590ca90ce6248810b1eba011c051807b00c203f401283392046208c3e847b1806a011c051806101fa20742df881723921ec421587a7205a085410d901920020c0c091481d8f66205e07e81368abb16e4814855d1b4a11940c180890155157603d855d27d11f463d981368ab706bc0ed44c7804a034a23dc47d016d0f9e248840e8147028c7d043e5886602120e1c4190856107481690231a1e10a41f390268147028c0aa81c307ca54d21f3d42b0dd90f960858f5d02123c3407583d1831e38e20e1c1c30ba6409a0e1c07d01460424786810b1eba00940e190230673064c0c7881e8387028c0e1902507a240840848f0d0a56051420c807d008e01840128339285a36941f880b687a30424786852b083201f401283d107ca2084263840487cb00e40848f0d028a011c0308d0f224d070e051815502123c340108019038603e4aaf9027010a40840a284190862408c29583d10672205c1f243398146042478680fd27cd028e03080fd004a008400c8ea5006a028c816827b0672409c216855b02223d743e88fa1029e0f9c81280f92abe021481084312046012ca9794f508b605f4aa943e79f421f442ad81111eba028c8168339204e10b413d8ea5006a01840128d0f103a11ec0be817f00fa3694814955b287611fc22d8e39204201141f3481d8ab63e840a787d1014640b419c9027085a09ec752806101fa0094010801929ea04840258045000e002c3d590231c721e7440e80eb010a10bc81095512ac20f8a3e8c0db0ab6008400c87d1010a053c7d047d18102036c0d68fa08f6f1c6c2af45c9886212ac207455b814640b419c9027085a09ec752806101fa00b478680470ab653d42e485230a5214ac8159023087b10f4218902501ca03846d28e3909724f8a2e4c12127ce1e922aec45b09ad156e7868047014640b419c9027085a09ec752803500c203f42ad90230a563e842e490210aba036c95345c98672409c051902d085a235c752455d9d4a00942ae90250b9236940c185cd2051172623c80b68abb028c8168339204e09ec752842d00c215722adcf0d004a156c03e8431085e409481095550b7e0ce48138ea5008e028c816842d04f600d403083e78f1e1f441f3455d808e00d4687855d299d16fe687855d81ca17222adc339004a008400c802b0aba3e842ad87132789156e2ae85231e1a156c2dc90288ab7028c8168339204e10b413d8ea501fa00840c18da52a3e056c80c871b0ab515767868047014640b419c9027085a09ec752803500c20094016840f092215743db8791107a16fc81584a9204a3e842dc902903063694aae84d68b7f0ce4813827b01fa16fa3dbc55d0672409c13d80fd005a10f481585bf8a5204da2aec02d008e028c8168339204e10b413d8ea5006a018401080190f661edc8e4884301b6021421e902b0a523e842ae815b0e36406221ec40f0952541c81280e11c710ce619c8fa088371c940894339867216fc8154339887a408c20d8f0d008e028c81681c3204a10ac0ae827b1d4a00d40308d0f0a5a124c19c843920420f442028821224f1e34a1685c981c255246d243398042006404280eb067110f620d8f0d02ba008400c8433010a03ac71c85bf033a40aa20dc15d004200640888f5d0836408c219808501d638e42df81972055) (ReplayFast.packedGroup 6 0x5aa60be8d96ad4f10ac26b56a58e06180ab51d63f17095a86222886aad3f063c734569d8d520f2ab4dc2c907955a661e286acad2f0144029860aad2b194c13a47d583b61f543d9569385860f2aa08c1b328225522b01c67b2c055a4604181f0ad1f1c2c2d6934cad1b2d1c15d8af0ad172ca415d8b84ad13058c9c85687a416135ab42c169030d29a6b1f8a68ad0706d40f856818cf6183c37c85f0acff0b0cb13567d877a4bea0d5c163035559ee1e28fd0acf3183c37c871eacef2d445a988bb16ad59d60b195faace70eb491e55fb85ee57eab38c60f204d56de1de95b6aadb08ccab6566f83de57a2b36c67f0d59564617c9590acd708ec11b8030a24f13348935669874e08941bb56678e224892b32c8751179598e2288484acc31764342886aac7308941d39638acbf00bc1f695a88c131c44304565d8af6596e31e8376aca319fcb2856598df61c7a0bcc08f02f1595e38881ef069d595608e8186aca71a8425f424b8fc2092ab28c4cd0d55593e44082c9244518e631c8896ac9b1fa4434828d0d5a4cde0e99336a8c30894161946106e55636179958cac971a74b00437b8e722174431889723d218ec1bd564982de442a426c403109a22f2b23c7092c8b16bca8e56439ff6389c0ce8f02ab1b08c4ac642798c8a194c13c5601889e58029fec44f27fa5802b20c03f007609c2b1fc69f078242a2b1cc1672c72589ab1ec16702de2b12b1dc4c5088621aab1cc80b21a20ddab19c0292c6558de26f9635889e122ab19c02d02f558c61e8817aac5f0ea41d68b5cac5b0e54864562b8f760622b14d4e7222d589e1d683caac4b029c331824aac4701fc03c82daac43031c2cf81a6ac3f1114237561d9f523d040c98eeeac37198c43556199dfa067471056179c2e3bcc0ce8fc6ac2b119426e445983063f121eac3d508b1584e65d82c3173158467118eff033a3fdab07cfbb1de2067470a560d9e863eec0c98ef0ac1739b474c819d1bbd58266cc8d2b033a355ab03c23305e20e541c852fb872a4beab02c4490af9453633f914cac07183c356560189be1312affc3bf04720e3aafec69d234557ee1de83932bf319348d14eab9d563d7c0be8daa890311cc2408654a71f0efc9c755f7a726574aafac4470af557cea9380b6abe308ccabc54f9a9f2023c13c55ef81e602f2af6c67328a93d767ae8390ab97572c7d355eb8d021ab2af4c6172bcf1c0c30250c9877643228c3c029230d579621495e380ce209c26b55e180fa02040d655cb9d1205fc7a04eb597a20d6c6564b97972e572c59d4db79d6a3d940be8db6abbf08340f855dd8d3e468aaedc0f50ab957664228884a58f193432992c6abaf054c09e55d5a14e574e07b81aca86b07bca1a4b9785920aec5cb537f8e224dfaae8c09d011e122aae7c2772a8a4d42ae6ccad18fa165c64c55cb85862bb2ae4cc791952165c64a55c7855e476415b55c58052034aae1c2fd2aee0e4aae0c1eb056156fe31385e4ab7b4e1431385e2ab7356a4041843b2b7156ee43d81f0ab7307442f255b7a1ae56d632690a8ab67197412555b18906122c0208450ab5f1a14201884d0be956b643d90c38bca430c2f455ab81da0b92ad4c5e9270a0742ad3c8750be922be1d885a7115d56961d885a10eb1568e227866924ce548424555a1876216843ad52d1a48213e42cc92d1117d567e04780baa48746144308884a44b1a3c36492432449567617781c52b21566e0f7957d06a60d2c016959982a204f2acbc60d06aa1c7aacac60d0d59564e11c9134ab2308dc0f581baa7a71bdc377880b10121e1485893d30e89409e3409026ab1f07b40dd558d838a06ea881c4ef2205562e2d0816f0b0243ea8c0c5a10b0a05a48c055898cd608cc1395587aaee50c2ac2c84129a1478e34d940903de18348f15561915a18dcab055838466435aac0c22f0cd61952abfc5a102de1d6c3ac86370c6a1b54885557da1565024abdc435081d207e34585a9018e207c3ae557985ee0e42abbc027005605caabac68b0586204c3ad52b3888e16049595475a8ea1ab2ab9c027046253e296fd2df22c955c6a0691e511315196174931c88ef10c423b5157808e455a000c41f0001004e0728012838710bc0e1484d8b3e2132943c053250d21f632d887ca85710a4a1550db8cb2436a813c659204d0ce637b8338a86f0424a1b46d38d125192319c6330da54b2e0a292ca8f6f10b43db5207809e481a397c21b0e5d554e0799552aa8712b491553d782564f5a0a6c14d2a85545e3859516a8170d9ca0548bd8d0a22f29d3c711274d1ed606e87b4a79f03849e753cb81ce4f2a450c6fd1141223637e888c94b71a4452d482381d2208aa90c08d2a41508e3849422a5b710bc96d5139885e44e2ab7c2c32acd48f6161923d281d55b61de90d6a7cf0bd49f3523b8de248eaab3c3a728c2546a9a9c2d526a54cbe2cf932eaac747a445c8746aac343cc1b9555f8e1a0f42aaec59d0af1520e1d5816b29060ddaaabd0f10eb95556314863127b9554e108825f05c9553e10881d0aa9310a4073878ca99703d405e45118a221bb2965c52b020e04da411c08d27c61a8406847d18a4e1f44a6585588fa3149c24984048003012c29592cb104600043e85547810601f4171553b808e05143c8552f8d260b8aa88c23b05524a22a87c0ef095a4a6aa7ec6930d92)) (q (ReplayFast.packedGroup 6 0x5ac6b588532af83230c9b050e98dfe43a23fcc59d235d1f363e687f89097212c29957bf82ce4b7c36b92d8af7b05a456857bb8cfa1d6a880c3a922012136380884c95ff2bfc94b57b98b36485ab32d66510bd5ede8aa8c90af6b59a48f29518af6719a48e057b1a3520f22a5ec6f90cb2183ca5e57af8cb25a04a56874aaf5b03ac06857ab8d1216743aa55578b32555c441579588925e52b10c3ad2c415ea6161963890831bdc4209722af4f22d44349026af471a7425f579f8cfa169c37f8754a72f10cc2094c1f8586453260ed3af115d306e382873098330d6c607c3b124924e1a5d2d39703bd2bfe8b996d495175e7c60c8a8b183a163c3b8877b183e306c1d886f729a2231c3c48c0515fe544c8638ba4980b19f4164944e95172a2c6074bf987622d5e2d491ae95175e7c60c97a30b42166c2cf8c1f180a2fe42d88a8b074a19642c2874911721e241e582c307822d5abd1d7a30b9e16dc54581752f4b05a47a957a3951605d40b485851ea25e862e18f86af3f1df43bb877f183a307c60d86f7181e569445f918923022a2abcec65f0b0e1d22bcdc3f509064e14881579989da120abcbc35b0de21c7abcac68925a15e4e37f91c2aaeb0ebcaba57918e0e1cc2bc7c59925155e3637b875482ef13fc0bb578ba77a4902bc4c3b115255e1e1319426aa5f0974a50549581da5254a9780d6af0b12448fe57838732500abc0c15522395dfe05d80bd2b3e57bc9d5802500f204bcae5577d8cd213b4364577b9b12060c7455779889e13842425777804a5dd603c812eaee71aeca9347d1883e1f42b31c59b25154c3611c930ca41313e42cb9208a71b160c9c654518b7e0fd4a285453823a147a361c6670b26522c94a85bf07ea514c36181c90a06598ab94c695045e0b54b9482b0aee3165c945576f81fe53d2bb6c44710d55dae8b094a10c095da63188744aaff0edcabf51c18e7e4702b2fc66f2cbd570e11e95c2a8570384a1557678b565cfab75c6652dd556fe37e95beadc719a4b71534f8e764d3aac7c2f92b1d1cbe220872e87f3185494a40c59fee3a640c18d9881871114266867f0942127406180c507f15b7638496dcaecb19b4b695763844a0dca8a6c65b22995d8611782d505615d7e16a881aaebb1a4c261575b89964a72bacc67d0d555bae34796eaa8bb4a541fa860d25c214629a2c6932689464e28f851b07e6464aa24d33928ba5122ba8c5190a360fc4ba8575782d60dd2b50c65f2d411ffe325848c860f0c1c3ff57558e72088432e886aaea7215c31d572f8e765cbaba8c12d01095d3e3509350aaff4a44869957ea2a3169c64343f987f24542ba6c22f0d2a0b54157574ba3d2231c401878709f216643ae97498c6a15f2ba3c54d0e1e44e2ba2d1390a395d0e32982b0ae83183c45e573f89fe5cf62b094a4ae7705acafac5832be95ce6344859d0eb9098611782b084a3094413086548c0f1a3c30343ed8cde11441f68030a93b08cca4e57378c1e2232b9ac0c70b5239621f6c3ed09095cce11982daae63555496f572f8d424d3a301c68f0e1e185430143078fe60c1ab96c6590e955cae242843f2b79569e020803b09194b8e22286ab25c61272425d5a710955ca6aa28274ae4f08bca2447ef8fde0c22b0dc4452c355c9630785eeae471bdc8e15721a1e24902b8fc67d24815aee38896baaab7023caad54dd8d12059c1db85a929ae1d729eed4dd06154d5e1da868b044a4f72973c3b721ce169c9734639817e0ada1bdc16f0e724d5c1bd87ff0c7215f2b8ec68d088a21828f5d1eb11815c6e3268276ae331a2c19c57178cca178ab8ac66b04e95c4e0f5834aa8ef42c48799476ae231a242d48754ae1f19ac13b55bf8d0617d2931d2630e8d56e60e895b92b7d5c3607580d2a7cb0be49f2570b8756433ab84c1672cd142d61ad86f721695c1e18986ecae0b5ae485e57038dee5bfab80c03f007a0c9ab7fc3af2df14dd615d9374adfb185445d55cf845e19ac16a95ce8e6b1a4c27086c88c671cd431951638cba458ab7dc5992606220ab7cc68b22c95b2e27096cb2dc95bde1ad96f5a7a60f2236fc67d0cb24b7a31dc7ff0c7518ce31986df112e47a431dc8c128ed18ce31d8632ade7059c7a35563aac62262b78c6f7275b1a2c1d793ad22c9470634a91c08113022406e80acab031a54ac0566b84160b6a282c54d0a961b9c283850500a659aab77c73d0d3e4702b76c7892c4d48f61ad923cad7f5afc1c955a389c2568ab75c6150d915ba61d48372adcf0ea41bb566bacd61952b72c66909c258d2b71c4e1089e1222b70c44902de0ea42cf910aadbf059c7a25631a7f258c2985c2f7077a0e6498543bf877e4ad2b6ec6970c054d3e33a934eadb70b0caf556d9874e2244b6bc7892d255b5616196d4aadf0d6cab756d58d021ac2b69c041007e17a2b68c70b0a915b3e07590e4ad9b06d413a424b8cc24bac15d821f049622d29adc5d926b543ae33286c921d617923fbc7f711715b2ea9084c2ad9305448e956c7843e0aecb1256c5aa4e02ea802cdc1048a4012b61c16703115b062169382ad7f08cc1d156bd971607bc65156bb8d32180ab5cc63b0db60dcab5bc60d2d5d5ad60b78167158d5aceb5985b70b863f12b59cfc70b9e41a2b58c13103a60d4ab57c70706ce1cc21c7c393071e0bc41d156ad875a2e2ab55c42b0f21) (q (ReplayFast.packedGroup 6 0x1faa464c0490096232cadf88c8926f10c42178f3308c23cb2494c0491e1607bcb1f82a3009619dc49b95bf12510a8e0228dfd054603ac78042a3808a37f40248f0b284a338c151912909764392a88d7f70d523c42894c0d50052009c04b809922525a4420842a3808a37f40248f0b284a338c15195110542034abfbc6a500923c2c0228dfd0532082cbfb583d886212ac27a583b87620ea45af58398e761cfc1cf58378a161bb212ac25525e9607e076981eb06b0404a7a5833883e533ac18c21b239547fe21484d723fe1562c17c465015560b61d58a8aa257086c895582b82aa60a607c81acaedf0504bb758278b022a9ac12c1450a56533a61ac683291d30bec128c350b0a30bac12c5830b0e31a2883c15d220d608e0a79376b043013c029854eb03f0a7496140af88ca02ba3e6c0f1222d1e3e075911686c303943c741bf86c21f340df411f81fe047ac0ec2692a41606e0fc81dab033204c8cc58178d5a45ce8b997f29137226c1d0581580fe06b2a6fc0eb29bd604ea0f9104b0230d6cab3580d97ca2a042c28bd0b013083c0f8580785620f0abfcc4492ff117c638085f098e719ec33f8c72af9f531c2a657bd8cf6518abdbc0f129bd5e3627f856125755d5e5678ad90c1e2b52ba5c69524f15caec0688beab7f47748c195bead7f1bbc9d656a58cc254621c6d6bf0719536e13a864129b5569e33886170bc9524615d82c912a943b69f290eca7b313e49ec4b058cbe1bbc30794ab252d2be658295a715f12c1657e85950b42166c5838afb0eee1dc43ba8b01160a2c0c32c86ef2ece13fc2b08a8b2da2183c33d86f907ee52442f755a78b3e2bf2ab9d09d1cd2125484b54bd8dde52f28e8c69300a6013422791d08da71114369553d8d125e32a22c6970e125a5a9b5c6590dde5f3ca8c534d8d3607bcbf5934ea66f0b0c99b96d48c37186cb525349807e54f26d0cda11b8a0cbc6da532f875e5112979c671038e55ca65dc67728a932c638982f90dd9329614b90e498eb112c2be481f8772207a610c0b7017a19aca9343e580a60f925c9c6530c8e569a23cc44f08f20f4c2614b37847e45f2568c2e92ead18e60e986388cf305449bb41ab95a219e465d81ab194a46043c392f28cf306ac65286792afe308233cc58f2f7a32940d585a12f062cdc1d88679118e601a33cc7890f920bdc65281ab0b420ec4c0381a5034e0f2c1e488c3026202fc15c82bb06aa21d45c99657077649e46588349069a19e435086fd03a61c4cbdb8c74a5e732940d585a1118a0ec4c034cbd8daa15f2148c44725e5088e22784df098506ae65e822318420ef40d5428b852218dc1454223997a06ac1e0822317254a8611296e0a19f08841da87fb8d161fea648c6ff2e9531362c0929697b70edc0b390ce94431e1499a42238ee232ec652822526d247a445c8bdb0afe160462694a7254231d464884f92dc106ae3868753144259149a6972b18ea217c4318c910fd220d443a87c926d6308417b981103a6455465881ef28462e4c2ca868d194a031c1d6932f05224d2414982c1057e10741ff821d044e088c8ab81ab07254dae3a9934d0f0e22dc43191e90ee232ecc04936ab0235cac386873d05ee603e1a5835330170544aa6572b8e1a59143a985ad2c7e5cac610980b2bf52f6e3a48bdb0e8d60368c4955c97b71bcc5ed86610cbe2cdc86e8c4cb00f1d6c3ac9199235e1a2c37f8cb118ea2e4c8d88c90a69b4d346109807301305bc652572b8e7232f4b228c7528461dac3b88cb10c82192c33c869f197617645c98225074e5cacc0488b4ae57089465885d90e725cac626865f2d421d1440086d12ec5601e9a68c210e7232f4b228c75300e508c3b587711962190432586790d3e32ec2ec8b93044a59a44009809ad423134b95c58d07ea5cac94a534d997a59149a6980902c6601cc05cb9318ea0eb406392ab1cb2167c6525809abf6601cbded7bd19494d369a69689300f16542d696451922329463a960589f25812c02d19923062282c01c6cb22c9600637f85a70eb95ffe3688744a2ab1c048aa57fd8dfa1d72bfdc1ed2791596e1d585990dfe13e40b5857d2e96596abfcc59f0af15fde07682e2a487197492150f782de43f487b53db87561fee3fd97f70da24f6abfbd1650d961feabfac3a928c95fce32c8744afe31b441bc57ef8f0e231443191e92fdb0eac9e857eb8c1618141ec957a860f0ba444c86f3060d511634591cf2fb620243659444a713111c9c457e987de147a9c4c5830af24e248565749a16246cc27c85992e9249028aac68522a94ca63a693290d595576224955cafcf0b0cb76d6ed11715f968589166a89321a4a245303a60615e2bf1c3b70b521d72b98c6dd0daa1b3cab0c3ab2aab5554b9895610e895f8601f803d06494cdea0383ca90f31a0432c874b116a1fa415e8879266e45d2befce2103363bf2beec4f902de15f28f9c5ad2c7d43e62d7963e8f8b05bc22490f90f8a4624868857d0dba47cabedd2eb2352473a408c7c710215f6634385eea6a719ac9a957d79fe64ea473357d5a8122a2abe9c3ab25bd5f465bb85a316d95f3e33e86f7116a22cc456886910ae42c4356871f078a5342be6c693097d5f2e2e885d31fd94b968d992e4880f101c25f57c98d121a2c5a857c78dfe2ae2be2d15b0eb55f0e1db8376a7a31d6c3ac863727a1) (ReplayFast.packedGroup 6 0xba4a8d935710021bd437e87e9244a286a471c0b90efa24c4471877f1461238e33587fb017200ec01f86f711c62674119839504ea25fc1d796ff05720d6c8fd48e38dee1fec05c83b5044a5be445f90d106ee059c48247fb803a02e4bb28958891319dc32c803b007e0104138827905721234244857f099640b4b964783803a01c401d803f00ea19dc11982e304e905ee1da87fa817300f401d8041017214844f98041017205ec92889af0cfa00fc4dc86ef249e4e7a05cd42502f626bc33e858d11c626a44d280b90dfe47120bdc17b135e196433e8945146e1e0cb96858711d91e0e377878314052516a1289d90b021d220bdc17b115a42c44d7867d003a50944a58a37128a5c0c4f3494b915a42c400e894b2e06280a0bdc8ad2162007401e804129fe486c92884f70afe05ec4a589d913971bfcb7f417b915a46cc223817b0ae926be00e92b312aa1a2c4d7942513c228dc4fe461b8d1e186a3fdc2250ff526be959803f134716fc4d94899876a22624bbd1fb0eb5246e33e86ac854708e41dd9434815719f48c24055807e0104988401da5d200740558041054600f4a7f89ed0dfe01544618869007e281c2f385e90cfa183432b86710d5a0b24498405580ea01cc038807700aa0a8c05591dd0eaa286c33e92751449007602082a3007a53fc4bb89a30cb200743c1d2570e91007603a807300e201dc02a80ab116a22b443490b123ba1e0c00e867d2f265eec48d83a5124f08bc8f1401d803a55f4151927500ea01cc038807700aa02ac4f086ff0eb20e941d5892d13251e0e055892713be1e0cbc98a1492ef0a8c020803d29fe48bc03a807300e201dc02a80ab0076544490f91dd13be25dc37f917b2f261bcc3aa89cb142a5b8c4d7928b13f1487e02082a32a2248bc055803f118622fc434878521b225dc34185e7243e18348c28978aa23403415149f9854602ac33e868313fa49d44fc52e98546163c928524783a6491a503c041243e28924d1c2a3007e010490f85e90ce224aa4c3c0472edd05ee3a9817b0b4e2762491c67d0cb2523a151c0ab05461bdc4d1942525c2281c37789230b0231349ec88b310ae261c38f835506b60bdcbf08968930f02ac37786f700e601c403a807700aa261a491c2a3140e1bbc491951125d5261e2c0928b25d25cc44c34a07a84a5d944d180ab140e27b42cc84f92a6a2674bf7973b120954d6bb28a07284a268c22382a313da13e405585990dee4e440b1857d0f0e2314ad2551181560a8c039807100ea01dc45690b100aa5c8c95989fca84b00f4020855092475d9415189a301561d4c49194250f061e02a12c6f71262507e3778c4d115a42c4ad24923807e01042f4867112450a8e4d180ab007a0104151858f140628c4a0f855113cd507e51b867d256606aa151c9a301560a8c4f39765256628c40d5867d140628de223858125a1268e01e803b0082268c51b89b8934702ac01f804100ea01dc99e97650bce4acc4de860d0c4e48044d986ef0cfa4e7c2bf89a927b246344d2976713454e7e37b803d008214841518553134a1c74bc589a8a54f011c953492da7220bdc8d881ef0e22432a055c92d015627064e0933d807a00ec0208a378b1a14844f9c5d1090502aebb2892d13e628dc51d86ef25c228342238581189a22cc4568857236602aa970c03f0082493a055c92d13e628dc377807300e200f4020807500ee01542ba84f70daa02aa959c03f008219942f452538f0e22dc9bc49f3925a010401e94ff13e649442bf858d0b1e28344e08a3b0cbe5ee43c388b7267a494a927c60d0bcd480632b96d2a2533a546ca817d1e9d3cb60b786ef1e17197c95949c7832e063c78049c59c4a064c6f8492d925a26d62db963e925b24b4b1f498f807a0104bf089378dd6147a496c03d008216f429049298dc6147a48ac2e925b123ee7a3939f1de9232e74b96a91ea1232633b82748fd70e8405640b9934a16644d440aba5c2147202ac055010a00f402085952c7e507ca9a80ab017205ec2a8c56124d10a8e01e80410ac214820bdc5a10b3627ca05cc5952c7e283405c8371076e05ec47681ad2de502e64c78173272102ae02a808500821654b1f83a5015628342d385a913b227148d889f90dfa1a0c05c8a0722ca22fc3c282a3140648bc90f896f281e27f2151c6ef21761d1cbf989a90afe493c4fe40b9807a5e32056c2ef2e0102ae0558055010a168401e80410b2a58fc2cd89f30ac21472055c055010a1654b1f80ab0b42169c27f89d8815728342cd84ff13e501562ca963f009e014c02a8a110b3615444fa40598b4216a44e3405580a6013c2ca85510b4e16844ed404381561254b434007854619bc1518665008a37f4a1280071e6603bcc1e4007800e3ceca888058800f01540218d6f000e0a8c0228dfd00923c2c10785db0bba3cb47838461122a091478880ed05bd016602a80431ade24b44da80a711f5015633882a280870a8c33880452a4237f2003c0451bfa001c6b780e90085001e00382411e4601146fe80491e160a9c79582991e22091478394a106320f1478c4043800e090402292011bf9001e79182a3008a37f40038d6f01d2023413789290171001e0248f0b03ca07bcb1f80451bfa0a9c79582991e2209f4a12800700aa016402183c51e023c64075815b119202148898431126e3cec79980ad2a22))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc439849c893f0d249ac834c891350a4a0d848304ea177c40d44698dee1bf464f4305806a00cc69f42898cfe21a441a84cd25c502e6222867f093902b632e821f057a092204fc2212dd101de01b939a80eb1c1c9e640738476033c04f4071900647a43c388b90af618bc3a4405587761a54020c239055d00fe7da8e15092a3eca01ec40f087a104c2fb84c48077005c0279214803b2a7c2c28c46803716bc2074017803a015400d922f12ae00ec0388017003a015449e801b007e01042f493130cae199405c85e7007a5462038c017003a01541d4893c80ab4acc01d801b240248bc02a807103565ed447c816b13f901c603880558036015400b80412626244a038c2c3074e00ec112801b240200f43a487450afe1b44bb190f310120f1c1aa898e80ab090400b801b2eca1faa01ec01b115a22e4879878906e60f1c17383552fc1005e05680171382006c01e803f21de02b400b890b007628342c28395126a00744af96c70fc222d49bc4019916a1d2200bc075003601c4039803d007e43bc0d68289003a0e549138019002e015203ac70d077a591400b801d00e20344144801b007a00fc8778395244e01cc03a807711a2239c1d68f0c8513006c01e803f21de0e543bb80b9803a52444a2892a80ab05cc3fd403baeca4cf44de801b00aa00f401f90ef072a24c448280a7003a256415d828900e601c401d81ad1b0d0156bb2899d2eca00744ac83a700360bbcbf083552eca00744ac805512620aec1828a250d0202e4a0383c6860b5d94056877714750a2600d804126260074913401ba5c24acc00d803f13460a2400d893b2eca00fc16f85bf13790b7ebd3940e85130074959801b12a624ecbb2895912aa250c49f86f30cfe518c4888783073e122206ace4520660a24808401b92a6007400d894325662734340976513a2197c49d803f0082503c16188b510d2493c356401b8036007495989550cfe24ecbb289590de6133402a90db1221006e06a801a8503126c81b40d58cc6087c140844512de24ec9599765003a03542668a250e66436445a88b92cc21e2450a9423074a1dd40d5835b29220f1a06ac0712566007403a805505be01dc4a9845b09ea005c06a893b00760c1424f824512fa34d2182c663043e01c4959801d00ea015416f868d088a01dc4a9845b09ea24ecbb2803d007e345475390031a260c1485e961b110e22d4358874514490a0603892b3003a01d402a82df0d1a111403b895308b613d449d80410b2a1abc140897d0036087c15d8d15206a344cb0d88b508d1006e02a92b32eca24ac00d89308d5f25bc49d92b32eca133451286f312f111a601f807100ee4acc4a9845b09ea400c49d803d1d4e0c146898d152eca01042348467217a221c3a58a25249e1aba4bec03d007600fc6a68d9f1b4e0c0c14382851b410a0603892b3003a01d402a82df0d1a111403b895308b613d400b80d512765d9401e803b007e010472e8d351c5a37a41408e3f094211a4122830510624bfc49849798b5a2784bb889fc893f4acc038807712a6116c27a8017003a035401f80c71c59006e32d893b0e661bcc00d8744850300ec0208e5d08ce34d200dc4cd0cb61a34222807100ee4acc4a9845b09ea25bc00b801d01aa24ec00d8075116a22b441a88690d621aac3068281093e33441fb971d2dba09fc0f88e368503133432d803d007e0a1c14082852e3a342c68f8cd91a0e0cbc1818d1892df02b4959896e92a702b4959895312df28acbb28a3b003a257c49d82c32dda503a4b4c3bd073d254e4a9896912de1dd400e82c312ad25be49d896912a60ae49599765003a0b0c4a2835b12b2503c45c878912de24f41d483c892df19c44d4496992a60ae449d92b32eca00745128775035625a4a48835b125625bc4c9878313665ec485d496f92764accbb28a250de600744aa803b007e55c4ab186570cbe15fc13a8b93136525a6959801d075a25524b3c19b1ddd254e959976512a6289400e895900e201d4171869d127601cc01d8017008203441d685af0eea58041b78a31137a0d6c32d901b1b46118499b49538eea24ec00e92b30d3a254c0d5895506b6559c4c985af2345254e49d86f3003a503c45988b910ae1e244b3895706b659e41e38953074a591a4b3c93b281e22b4879951b2ce624ec1ad899712cb1c34a5b493ba56625e400e893b058601c403a82e3015a260c00b80d1137225944b380c70ed2390c2cf896e92cb005c00e807101a202b44c1869d0b5e58044b2942512d25d944bf80ad13061dd44be896f0b364a324dcc01d12760eb400b807101a24acc4bc82c300ea0b8c056898300e6006471d80c712ce16c409e8f0f033a16bc81849af89f215ea4d4c03b007e49524d2c70d077a48824a5c6f106b659624a2c01d29220b0c48848ed85ee0d4a3fdc03d007649322f3c01d044a088448840adaeca02b205cc03f00825b4c2f386572b2902b605c80ad144a1fec16183af0ea61e0401e80410796202485891670dfe53fc4f648e385d24d5a3bcc6f70d8f5bfc46387890576589a056c7fb075e02b436386f72dfe231c3c491ce8d8f1a9405c9765140e28c2056c8e301721fec363877d126228c4b20866b057253c4056823312fe60444ce46c791c602e43bc89312c8219aca7886c50d8e23b4119899c91db1de405c92330ff608941da868b0172) (ReplayFast.packedGroup 6 0xd433d8659281e22d445988ad10d21fcc858830d06aa510430687750d5a282c1e29198905b0eac8b288bf21a21e143a386d121bd20a62668a1a900b0e9ca30401988da280447f8019136e16143dec58d007219bc1fa87bd20b100662c3865f006600e4500801927191f8e32f85810032062a236c18508da1dec500877d0356163c01980370072201449782c90cba23fc41482470fc620b49c689b70cda1ef480048298efa06ac402892f059219ec01980370b06091c4db87dd0ee242c451a924125462792402c58f2f06544c3b888ff132a25ec51a83ab100a2b42236ca2f08da06143ba8a390efe288c5028683006600e494f89bb0cb6240c9c6882908df42c4ad0446d939e24144f5846f0eea1dfc51c8a2322f6230c415846d252a26ea482c905030a273c3ba8a390dfa2494461882b08da4a8c4dd446d806600e4222865b099a11b2492d7ab140924163bf8a2288df18344e7846f030923ce45e918322f511be3ba8a3907624f0c20189eb140a521cabf899a86f35d0ca54418b806600e4223858108dd06164fb818b030a28641bc948b135a160c4794379830a28640c5857f06f225d41cb9513151623cc492816b0ee21df450f8a130756593a1bcc18514322414479818b030a28642c189ad252a1dc43bd877d25464a7c3068a1f142e284c4ee89c906b6165c420418b831623ca126c58f2a25062e0198035049a18c43178951151605ac0c587b9236643cc2bd86dd06f12546126818514322544492865d0efa284a4a8c24d0c5e18a44a88a1f25a2521c4ee4951830a4c2c50c49058de21dec50b47bd806600e401a83f50b7e37347648269063e56a4013802b2eea4432126c185143200cc01c803502d2062c3de882b271a26b4a45859307ea16fc6e68ec91eee0c7c88e807924f906160198035030a249433088f3049a1d1445b87bf13ee16140b4818a849b061449288f30cc200cc01b89511516088412687dd0fc243cc45a890502d627da4a8c6f312ea1bbc50b8185124a23cc330903713921cfc178897d13ba27dc2c28749228a48220c2c18515161a344ba8951135a23cc4fb90371392161499a88ad2366482495189dc92a30614545868d12ea1bcc81b89c90cbe1d1445a882b21b243b2346c67104660e54b0381cf21ba53e20c2d037139206144a8868d044a0e9c85e897521de1b343688373100243744e089aca1df06144a890bd12ea4ce430683a7044a40dc4e4868d21de22d445688690eae409c50f8777142543be98987450cbe0fd44d650bd806e00d4379951b05d24f720c2c185151640dc4e489f7089223cc019803502d616140c587b90f8246cc45c857b0f771b3c3a34185a06e27240198035217a25d41ca82f12c0e0efc0b18a1f17f222fc3dd818511e542f60198035217a22dc3df939102c623cc0c5858513ed42f637990bd0e8d43b601980392c3d43662c388f2a06f00cc01c929f135a197c81b89f6803320ac00c50bd93ee161447950378b02111c3a4917908dd0f960a281491ce9005e00b83e4a06b005c8765033802e5e6a812c0172ea1408e00b9192a037005c9a246c3802e1b0a1f6c01707d9400e00b93e48a0b005c2824fdb802e440a798c017240d3c3e00b91329e1b005c9f34e5d802e4be2722c01725ed38ee00b94429c73005c9ea4e37802e4f12716c01725050f7600b83dc9117005c4454de9802e49826d0c01723d9367e00b919c88a3005c22842e1802e0b8269ac017223d347e00b91128063005c0184085802e021268cc73f02e934563458a0c9a17342c2c3858305762e22689ca49149e21345264d0b8b0e160c5964d0796c20aec5844cd9a04a408c24a8e3899a30e041cf4c75802e1ba417f82fd04664d125c9d28f0aed2bfe1d290fa94771a7c34b81f094630514295849523fd28aec118a2589fe50da50dc65f15fd24163308904942b1c449a647c587661f12506c6ff2aad281e335972893bf1a4c4ef49d98ca227623f5c04b0fd502e626680b894071cfc98649fd8c965faa4fcc6892fc52136342884c925b1bbcbd7462d81de18b2039c45700e5156e1dd892c83eb07d42ad49f389f631d24f6c5912bd924ae27f892a800f011c00340c38b4a030a4f3c3b32d250dee1d9837a93c31a849fe49df889e5b2a4ecc647258d27461db958a939b1c44acd49c18e665a824dec3b92e6926e637f92e693671974a3849a982d258824d1d67b1f4d267637b95848003051400049978cb6449a4c9c31f2a5d263e12f942693071e1486882e9281a18c41b9497f87821a7c9a8497d8e0a53024bcc67107ea16fc0de81c70616514c4b7c01707ea140c1708451016212324afc6ff2ac1256617b873f301d255e1a9834b022a56624aac3972191254e8979836928b13fc2b1851a9287190432284c2927f125477c493d83363bea49dcd971fd611847ed49358b0e4a5a498c397200124ae029804f0ac61c142a749139e621254799491189be4a6426088232835242ebdb8520920b0884bf8874491f312f425a865491cf09ac12b82a0807b005c029840f233a00f2447c3a107460e0c192415182a2542c1964837906e223a468c2ef0ff521ce2b9818108ca2a623fdc71329811fae2108076803b007456b8cab0b06314a00ec01d0b0e1604561478d806603743c6478389fe1c1490e46af80fa01ec31346578df619fc201860f0bcf)) (q (ReplayFast.packedGroup 6 0x1cf409e91ed0e1a44ea6fcd3cf279638fa6f9c211042e0c9249fc0c91dee066c49f893c8fd737cc6ff87eb1bf1493e09287eb0f551ad67098eef033a3ea2359c6b50c521aca91fc6590dde605a91ec2c905862b92919c43b07a6185c208522f8c86193c245522785862ba2910c9c9221e189a570c2c315c1487ea2281c905c14876372969707de3c3211dc23b25120ac290ac0df1c3d481e31394450109425620e9094a403014c2178084a3db1cf409e87630225467627c90eca32701146fc51838842261a8bcd2db081e44ce1ed851ea24f011cc12511f83fa533a889c14902823bf220dc41b027926b623289aca21b3a6c4c38f02a20719a4bbc4e3b88a238ea80ed1030f35404e37486e10699404637386e1029e05742a6500ba022402c10281f72025402e808900b03f64072808c1f9040e080c8085103840e5aaa351c4c10d4543be387854ea1db111cb2450df9c2e3d1486cc18f1de52e9691f8e8c938f23ec0ca81911be127165d289c713892e967008ed9033a3d4a054cba50151433e30696dc93cb08944f250cd87d600c21b9c2210cc25ffc1b950b782de46cc8799327216d42f638893f4a0b313e42cd8576a0a708bc81bc6710ca9401e34d934e9eef19848674ec98dd614626e6c14902963a2a150c6490c9e130a129c25304ca0a82689c02501a1026e04a809b05653236075950709725712512ca25029931ee089944692bf0ba4379895e92a34b94456895098e35fbcb2d4c5b9a26292a619d46521a6600260ec13124b52f5e7eb84671b252f167b38e8506063d625ddc17d1d1d2e4e214855e972303b40424b8f971e35340718ea6971f03940738d42971b01243c94b79a09e11948254b7196e2376c6a9817f1b012dc65b88f8703063a125b8c17d03023b5a5b2c04f00a20d2257dc051041e0212532c4e709c60212517c5a10b522a9a50fc5990b3a2a920bbc70502ed286e57e81691489016602c82b49433051c0a58ed4942f15d4223857702d22a0a509c2a524e61952502c65f183927ee1ad924929a127de17883971eb927c611283b506ed17be17483728a4b1bec8ac885726b617bc292871c93d7042c0b949e79d7e0c0c80349e58d0221824eec8ad0e91275634d8239077607bc9c8855b2b8e025415b49cf84424f6a4e4c21504360c92169c0cd05a609824e1c6152e2d27061d5916521a64ac24dfc6830cfa4d024ddc31903a1235e11888d688f71c4c38893be84b303d412c952708f526de01980e3239126c602392cb083e4a924d6c0e52ad521f62ec840310f9266e110975510020dda4bdc2c905762d924bac6cb0daa16145c949518e921d1c31486cb238924be08e851a920b0bbc19043758dba0dd2481c6832ff91eee2cf890512061eec2ca859b12ea24bc8d1869d0ee231c2497ca8b0eee58fc49789510ee22e44ab78cb292eb1dc464649518ee22f5a497c73d11a124163ba89030f761dc465b49038f761654b1f859f12061ddc3ba8b8f18de06ac34e91a305862a2cb1c8aca92071ddc2cf859b0f761654b1f890518b62de44818c8a920b58fca438a8b0dde0ea44828b8d044a21e4564490582de1bbc32c97f32f6a22b442c858514c9240e34e890323462a2a481c6592f6a15cc46647bb8b2a240c482859b0f75249693394f32dc921e60b5858524c51eeea22942310f21eea48ac12d02c121e68cb840d2e7a141c0f683410a96367c2e892ee8f771ddc3ba9423074a1a5c8d1963f0e1a1eec48a8b5305861a5c8d1877518121bbcb1f8b530d021964a1183a5288a1c3439e929f17d231342c088b510f245d4b268afb0c1a087430281ed067619c437685031c71245632c88ff16fa546445688590b0a29823ddcc0716f605bc3dd8585156d241648185950b361dc43bb89052e7e324a482c7750ee21a5c8d1963f120a5cfc6058c9716fe55bc5e249058ee21a5c8d1963f0e7a241416189152c725d9c55d491591a2302a482c8d116fd240e2ca86971206468cb1f859b0b3e1cf43b887750eee31845b98c7717fe31ecab788d11775240e2ca9423074a1a5c8d1963f0e7a166c2cf890317ea2d443ba877717fa2fec468923d1741240e386873d02de240c5b587750eee2dc45b786ef11a2196448a8b42920705bc34b88ff0f7616043bb8c5d254630ca47fc2250d020b0c32c964d100222d4bb188e18da25fca46ac2092d051eeeb3491e900e222e43dd48cd8cb21d24422c8b90f12279a3f1c6630fc220ac05390cc857b0af4af547bd8e6e5db2236c12f005607420c6c2e107bd006622392d0800b11b400c8005031910162c093788317197c0c54005800a1f8c2028585108a18743de89b0908b1f8c94a877f1361101647b945b11c100163f18659000a1f74456940f00b623fc20247d9838e25bc28c4405919a235486e88e080b716143a44005830a42c43f180050eea4a54a5189be800b21143f1860d000a1dd402d40058cf6001202dc9bf25464a7c4f888bd13a9001642290b1000a000c02e805b0dfa5eac92096ff1142223420287d903b523fe01980370592091a0c6c01908da23ac47f857f0b1a269c32f8033006a063247fc8eb006600d447f89a70cbe161c0c6c749116e1efc0c648ff91fe516c4fd48ff8ada061401c83f5252a16fc951929f0a32148431189d71386105447f840312da0c7c82944f5886e13d247fc6f3006e) (q (ReplayFast.packedGroup 6 0x1dc42b6856b0ade026434e873d0d4a25a41f18619296e0e7c81b9313046a48749ff46198c8a115c30c8b91266e4b9a1f1d1ef07c525a604c8771296e4ce41cf4279813216f42b6856b0ba21a743529183098a1c24a2294230c8a115c4b48279266e54b40da832f1b3e0b841a092e902ea12a24b4c5bd0ba215ac04c91830ee225a26cdc5e90a123fbc6cd49698d3a131422b8653288a25a4787910f05c2487cac7496992d2508a8aecd9303063faa108d7a3098209e41088b90a03b3bfc7e881911ea102662b680989d133e9c8c98e88930f0c7c13a40998b7a02620e5d01d1f821aa490a40998132072c4c3873d22ba4f8c138870d062f056489b8317306d02664c381590a160264897910e813315ac2e8898702b202648aec5d3130e072c0a689c52ada05d24c3c1cb0e7a1a942b7856b22ba19c48bc898723a6511434b94232dba18648f6920725e609dc1388235266d4bce338952701664bcc1709344a3a7261c2b5867103961a94ade83f523a6551413b822f25f94d1625492f6a3a715bc8ae910d1bff1cf409e870d0225261e2b5917922ba174c2e8856f03961a946ff89872dba18645c889c4930f19c435291ef267217948e9955304222e444c34dffa442508c8f7933923a637fa263c4c702791dae494876aa2bb15ac2b781cb0e7a45740479179268a1c24a2296dd0c320f4404292f701664bca9a2c671011e15ac39e86a52b7a0fd4a7592f32abe4bda99ecfa10d523f028aec1cb267a4cc49a0915d02e94cc63229330a6831904b8d533d8ade072c39e933d0e12511434b867107a24fe497b903325e54bde17092f6a67b072c2b5873d0d4a47bc99c86712b7a4a542f292f304224cf412893f907a9261e22c89871f814cf62b791d30ece28eca91834888b3362c22c8e8c839716f40e553378bbe147a98ac235200510ce219841484af095c98a531182fa364a910c15323d940767aa8e27032e3fea668c1592551072e3b881ca861f09a498841cb83960c3c28a9312861f142c2b7812f223a0e7c0868fef0719072e2b586a5039609bc1348cd1266e0c3c80e93110a12488299bc5d10e7a0e7ca73870d234657ec17b864b27d2498e9ff848499a3072c1348e9b039609a4137873d073e3344384942306fa4ffc9884cd18d4a56b44d241cb8e7a1a940e58cd100ca1cbc187870927fe4c4a668c1cb0ade334499c9262a64f1424a2f52ff8cee122a931c39f06de08cc8d1821325fd33460e585d30ad615bc8e98217072a517c5c8850302ea0cee09e89c4839715ac39e86a503961d9c3b1932706760f8c66881cf0ce24c4c1928275046a4872886c5d313890f8e39486270ce24c44973806d04ea0fbc9ff9121046a3c341cf433b8ad615bc39e83e304ba498c988833b27fd3a6e17783248f6b3e948868e9b0f6a1aa4ae55327a6723342986d10d25661aa43da52ff8c8209d20e5c1cb0a12517c668ccd124eb57ec1cf41cb99a224dc494876b0c9a0e4c1cf8325038a072c51d834a99a319c42b586a5261a24dc4948cd1284649d4394932699a31cf4668876707020c94b8393f92a5149d698689290ba2174c2b5856f28461dac32692752a46026497f5275925224dc13a8175072a49d41a55327a84647bcada8274a61b142439e8d9b07061c349ff52ffa2765824b0596110306261a8c9c1831b0d366ea2f839e8f6b1ed48c98ff90306366a97ccfa9078a3f4a913c2c9244d31ce33e8c72a5ef5fa401844c39b3e130a835c6a920d54ba61de939c902f0b241618adc84db09b440b52e78c8a5a520c6c18d00611ca639491c69f1b3e3474652e5828e53d2971d0030dd94b863548fa0a59b1964a55940e9c6b012c02480451c69004e2328012a38f11048e34d4b806a00e40198d4a8a3f56f40e3851f288a0b828c9cfa51d350b460259192813303b45c882d101a2035c014809908265e8a77bcd9f097d261e4c38ef6802714b4009400f88ce003a963c049008e3bb27d2cfa501ce038c6c94d41806a00dc0198d40a5673e8c7d4819f1ddd4a960c98efaa533025426252899c4e3c0c0cd8fd4a27744ec70f5283ac7e53ca93ec1911e8949d6a6494a0a4c71abc384869722f2182a90acf411c26065c7d451838d3a3c2626284c108aa104a4e3c0471e1123ee47d89c71c02066c76c47b58f6a3a4a6fcc8191bf13a6e74d8f94a21b3becbe581931e994076134826f0bc93fbe39e87631fbf0df43764e9b9d363f7c77d8e9323063fba74dc6a91d352066073921487c70864903400f87c6206401c87910f36119ca99800f259920663cd88189d37443420e8fe68f6b3a243548e9a8f1b1e343d087b49e13012c0248f089f57011c7d54f8d9f5a0c0c7c64ef7a03a3a5c1828ddf1cda34fc7458ef71d3540760708dde930f132c92a901d03be1eac3ce9263130e3ee46c4982f1c29498e7fc8e27305e366a80ec4cb24aa40746f85257808a37ea907d2571cf13eae0228df09f2b3a247ca8fab03f6483a930c7ab0f3a55aa5c8c04d1721495e736818f1bbd06be0d7981a930f10ac10389869f4b361c0728fa4a4ab495c92a493d927a387a92bc0e501c234aa92acd9301ba387a2c4c5730b1149466ef8e99032e39e2907cfa51f563bbc2158986a2773bec0ce8feca03b011401a8d571e063bfc77887b1028e407249ec93d1f993bdec17842b008e050c103920e9bff) (ReplayFast.packedGroup 6 0x4ae6712819b1e01491635c9244a33f19ac8cf52a5aa4202eca65809309893dce062855d1d9d144e94185131ddd0c5e05883169b933b147b9817d1b914a661d792492dfd4a0e74c8d9902fa3d4a4d1c9a31f7149ee24586b90ca9499637b83ab05d25d4c85c526385ee0d340af94e729ca34d447652619e725a7c7c352458d7e1952910d6eb2271487e7d380e31b2d48760f28348a42b013402984c085b307b401842d785ae0b6404247358cd21cd2903c3a72ec50dae1b58084a317462c3a388ad236642c44544297a4f60a5a8f7c3cb21665eea7efd8391fbe0e7a87fc65921fd0a5614a829f0ca947b60cb8e18a3a7367cb2951939c3a460e77c818f1e9545e6227927aa2eb34146728197199945c66828ce5033233ea8aec11127453bee801834c994b3bec65286a92549451e377917492af1bac4ab4043883a010a057c0e5015d0af632e82bca21b1c04ad747c58b3e1f12243c141090d43362d7964aa13b1c3497449bb842626ea0e6c62503994236340964ca113011ca71502d876e5efa244c6710911179e34285e68087039402141bf83fe06fa582c67b1609384e7948f73032641ea4b3cfa312ce384a7fdcfa902e93dee1d6983a9d970ea4bc44dd19d963dec0be8dd09fdf06dc24b8d369f7f1bbcbf94fa98e7e4d1a7cfcd57030639b27cacd2b0306377a6edc0e524c1119e233909d1bb611848444f8da5f23eea7aacf55143f287c55385a315653d5655e8ac70b2e2ac2787d3e329e65514a90844f2e5d3c36ae68f0d0b3a166462f4f0d98ce168c6424bd7a2ce45c448d493b97ae24ea6e7ceef1a0a50ea65dd54519765482233c4671b9e117c6ea446788ca119c8404ca59ff63ea43548fec97af32945eb4efb9e823d543548f4c9ddf3fdc7a981811b313a3616182c915c527f674689fd1f893b3e7fb8f5302fe3a6269fd42708b1232e4658d3f1ae6060c73c4d3f830205fc69f4e93a2ba3a4a0e6c1cd285d37ae897834c9a6f37ac69b817d1c1925a60bf89689cc73d4477f81931fed38fe6b98d57032636626cdcd9b2119389e1d0839f04d20c922f4c1c70bd137fe32c865b1541374e32c902d2fe5366e24d8e629b1f3d349888e929af34c240ba4ca588ca117c6c74b91a85e071c97b49fd82fe3d124b4c1831af11ffe32087fe92b3389c7aa818f1e0524de55084cd155d0dee27c837a90e70a748f342d185a23faa3dac4b519490b461688e928ebf098caf743e39e82384c0c78eee86273bec70f818f1e9906de7678dd302fa3dfa04cc313036d004e04c83e300261a748d18174864755dc92c80cb82e6367c94c40998ee2004c2e885c70652174c04c801307c61744191875f0742171c065476b8bfa0d3a3afc01307c657f2397ceff0336388a30ccfcd1df606447a643e38b5e004a194c44f25390c9e455947d14d50c8ea90869d098a499422b80ba8027004c191953f064616f40a6809900265484886432386520c9c2e385bd0ba202641f1870928460c8c032c5bf00ca4a721f1c3290d4a4a5439485be8653174c2de809900265484acf80bb004a575c4e243278b8e1dc42de80130ba2026439e83a107460bc4193832906220e141f184810ed50f8e39e86410c961d7c93143298ee202641d085bd2bf50c9e3b88099074216f4009959f2bf5032e4398fc08027004c285861880270ca406580130b7a508c2e383238d2e1c2496b91792dba182c197832281971a942e885d30026026421985bd01960ca49ae83e30d4a1cbc2e384590b7a3e94b1f95b706c60bbc1938175039207c47ca8f9f0f690ca6194801301321dc41d085bd0c321b8c1de836323462564ae18a3a8c33517c009432981321dc41d085c701960ca449492e886534c9c009432386520c8c2ef893680271cf40098159025e0434386983680cb52844fe401380ca48842e385d301321dc41d184590b7a15ac2e8917900263f02032c5c70ba602643b883a30b7a15ac2b786a50ada1744a1184330c320194a73914723aa34d4adb81f302ea032c9864619813216f435283e30c31004e7e38fc51b163efc0098ef290e73d147e38fc510e6362a30cc5d30ada174404c8771074616f42b5856f28461a9428f87290d5e2bec95c861885030a0471f461986523e3440b8fa08a3f4cf47e443e3ac7e0b7218bc451219a0632188c38107410b460bf8f4c84f33c3419142719e063fec0c98f548433011c16842118096011c77c415384ca491204cc5c70131032e0a98dfe81331cf404c869d0ba215ac2de80cb0a1614541088cbb29d655148c184c50e12443c7878cd08423032c285873d04320844384910f062e334418889048423086404c80cb0ade16f4285856b0ba2460c10897a3082600b4a2f812e8433032c28585150ada15ac352821904e1072e0e5983684e319c4ade42198e7a1c2488781cb862a3342065c0990b7a032c0e592832c95072e06580990b7a15b42b585d10ba61a7435294eb2a8a460c26287090c8a115c05b80f30432501499b952d036a367c39e83d10395086606580990ba21a742de9545098a19142b5918328461dc41348d9a819716f42b585d10ade026413c83e304225e8c0658709277e24a2065c6a50ade15ac2b682112f46186410c82710bbe4d2433880cb0a3d086610c8b908c330844026869d0e7a53241f79037262a4ffa108c4b304224cc21f1c70d04f2)))) (q (q (ReplayFast.packedGroup 6 0x5da841c6690e7e114c11f927aa0ff1c4c8dc449f8e26127a7fec1fd040607dc7fe4f9784063e5a7b7c5df04e93af612d826f0ca939ee91381aa8ed71dacbc84e378a96014c71b4db79b823af47b74d779b6e35dc0c0817f1a8935de6bb81831cf5362e6c58fc49cbf3d1c0bf8e8e9b3719d4339959e8fdb366c24984971cbd184e3f686129fd3444c9ff81451cd93f6638d96c0884f421c841909b084e41fa357c6a909b9093e12785fd0d5d3e5e0fb8f969faf3f647f484251fad3f6621484231fb1421e21490869b9b3734b464e9f806a00dc74f50558852415214fc0f3053e57cab48c4290f255a3674a8fb69c7b125c2498e3c9d2b051c74a5087884610ac8435083884a10b48415055884a4152b43c6170bc5415e214842320ad38ce02480451c6539c67388edf02fa358288fc429223d59ee1ad81aaacd313fcba296d0a0cf10a4a674817902e5a3223ad0670a563c8a12ac0f304aa11d275ec17d1d7937261e28dc8acbb0554954448189021482b2cd2db0a41573e34a95ceaca705f4769547786b61bdc94c54138dee0d6c17483ab28ee504ab27c399291559369c88b76aa671a5c3849532ac974a5462556498e9e3e1aa5dc6ef29754cee4ba933aa9334a54a4c8328abdb57b45974f218a4e14b4790530d89f24c3223fc47f20f5591e75b8db90306413aa12d4251d595906b20859d0b323172b20cc650b46320a4d1c2b91346582c1e296339e8e06046c6485b89f2216ab10c5032a193d0601394ea9b0f3d047d381811b0d582e7dc960b1e85587e7a18fb902fe3a2ab0dd77b1f71582e0c08d8896d75f442cc859d16d534d61a9834d29ca34d2b02c97b161951a615d8b1ea54b232c1c0925ca46f163ca014687a46e2cfc6578cb918ae2e7422386630bb2087c3439468a4cf1a4ca909267254957b60538c4aaa5b176434387bca95f1614a5795e6805f00bc2094ef78dde4e643a285850cc22ca2204ca651ded0b6638896bb2a5a102416c537f85ee4dfaaf5cb8118865b1c5924639880620d443a84a30c724552a94c403116a54a445951cf875e473aaf3c87f27324de458747d98ada16342df83f50fb157369cc9335179957165df8c39190a2ddc37985872de15706bce8c44aaa7554c46555bd8dde2f8c3798cc0ab6b0394af153bda77a42e2638c59918e156661129598ab5f11242238be6ab4f5164bcb559b8cba0b2405596030c1a5f52a34d4692d8d2b9e110822515cd4f7eba092c5a58a59e21dac225076a4f7aa02c69318425514a0255998586196c84655958dde1c724a8c6ff0b0a166427c8950a817074ca05537fa1564ecc9bf558b8b863ef2038d731075601c486291452a5d56162df945d038e25baab8d15b273155b637b96f8a0bf5d04a5697f2a0bb1e1c45b93989e3f417c82e85291e3d55ae2c2918aaac754646095561839e569aaafc17f1d7d535e2cb94d6aaaf22fc3c2894e92df19dc4b755538b96363a47fc3a711fd54d6aec9602aa5321d44249528912b1bc444a45938b26544aa99c28910bd3cbe29485271e5d54be1ba965ca9d719bca755529ad624552a8dc4f7125f24bc18455118256046aa85c6992bcd0bf61da82fca9eb0bdc1c654f18de63c2a98fc501263d53ae1fa95a8a76704c49d954e3abbe0d4a144c65b0511179e20185e6a9af05acb0254b989f25cea973d54525cd52de161923f8c1e48faa55d7e51159519e3819466a94702f4882847d08ea120433480930909526e11c9732a9230384af1547d91961d3c5d254718b060062a30c3ab29ae1d6aa29c787116e512a9f4c3af1a29434ebc380f329164fa24f3c9e720852eee7a38bbb1b190bce1cf83a105e6071419249f19d1636240be8f4285fb5be486989f0837708f417e81ba8f1b01143c6544385ee52faa1bc2e1293d50d69e5839ea84b36b40c1903ea81b1924a02c64f098944ce9cb93bf22654e767a281931de53c067808fd29df74e747a3819f1db12d965b28efa8ccf4f1c333867505b94ffe8898e94a5cb080c06f92e4a7fb527c57dc2f727f9093e21a824f15f54ff672e8392a7cf3ee474b83031f21084e1098348a7cb00d40198d4684f34c6cb198278a7bb4f7472c81911bf918867bd8e588c3f188430f8084a7374e6c70a53dd832a39629edc1951ea14f5604694f303d600c2730c04b008a398272cce591eea063c7954e139f0e3ce40c88e12a79b41e479b81911f094f2e38393f4a78b10ec57d4e6f828a05240a58e6ea7470a541e145c98c5a00a42e45341a682206a9cfc6470c9a1b229cec19303323bd29cdcf43032a3eba393c72730154e3625e80ed0d821ed29b3d74911391cbe3978fd09b17362c0c08f448bd319c42f447f786161fdc3a2535b828a4d6a23ec0f508fa532a9adc14b1de111f697a847c9e033d4c0c88f00a6b313e422494b8a6af5bac9df53518dc21cc29a7c6e30a314d3632c865d14a94d263509052a68f1c8c37653458c1e2a2a99ec1ef0691422e30693c2884310848454efd82863bf299bd0c90d2110debb9949a87bf10dc21883dea64f1bc48d053158dde4d9a988c6470561468637b91a10e3d4c3633e97210af94bde77f8fe30a563fc211bc2372b81273e32c867d139d0dce33089ce86db43443c2837286d70db41b54231846200c2196c32d2f214bce224885b2e714ba63c3857ca5af3b1c82383032011) (q (ReplayFast.packedGroup 6 0x4aa201ed2690afe00f43ba8297042e0ec4133429784e22af42cd8ac684e316842d38ab284cf085c33e875b117e1e14a258019958a2a8400c8aba842f2b6c5518abd158e4a2c90b86f30f0e2a0445b931310fe295a03bd1e701da0a5a01ed21b00ee1dd42db9269007a315c6578c9b02d2166c7ee8fed1ea611844368d98807b486c03b85b70eea1b9c934857f007a510439382672aee44441ee80952c8644ec35486b5042e05d40b186e30dce13dc1b3944b2c2e22b41c083a32366255c0a9829b21c61a6415a85772d5a3f4a133c271138a50ec6c78efb0d52329410b924c807b19643ba921b0a06140437186eb0dce49a4306872b04ce05d4888809505e604f401e93b5289622d4434842713aa55a426082b518e63eecb4c8fd2884f55dc9c98db309820ad47c6403d827a0204abb931706823f1c01e84c105690bce3958e87297e130498b82b51f8d099e39587752436140c37586e724d2109c17982671c624a1a179c72b138a50ec9418ba51df60ad417983c31d0e470a213c60d2436140c28086e30dd61b9c9348afb289622d445688692366109c09e83412722020403c9393128e352c7d289f0928f1964aa280bd016e581c013930d007a59442608c6b2f72318a213c9c52876352c9c88946861f1a84aa2875f09824fcc1584077a4361b9c934857f0ea616dc03b8727084e0da4187817504ce4a14941430f86d2140c09e830f10da3abc719c3b11fa50c3e03c8e4525060c3c05e4427a4361b9c934872728821834281813d0ea6109c0ba8267053e50ec1d88bba84cf486c9348503027a04fc03c86e70e2a0d041e18e31174a3f04aa28267017a415c7198fc31bf244547d0855f000a3e5c89e4e31873e4c4c1d044278cb219f43758e5d1c6221b475793b503a6512c45a88ad10ea21a48d990b111424604bcf8c8123c6109a757c3bb262e4e4c7e3949d1f42168491e4e31a722512c45a88ad10d246cc85891812f3e109e8138b7686d316848a840779d5e3f54a2096af06d201dc0ba839f194a49f203bd44106d25abc2138fe90dc61bac37392690e2a3974b949577222221b4ab283dd012a44ec92a964327ba1aa42af86b510aa3f241c589570746054c14d94e30bfe1a6410c91f900ee3f4c783819b1c613f2628086e3065e3f241dd954708793f5637186eb0dce49a43958e87297e0d3c7e497252c313f268889317012a3f1c26091f89d5f1d4c37392692d3a5104b5783691faa05d41cf8eaf174a3f047e486410c961aa47d093a322a60a6c4ab4fd586d215fcb949111012a585c1c0944b11721e247ea5729994a2beab4ec7530dc61bac39594bf069e5a740ba83c32e4b0a9c4e2569d8dd652fc37186e724d20eecb0c9111262e0254b0b5619938a50ec6a58946a9ef19ecb9253ddac323fca757cfc91f822e9475786a927ba3e82652c271138a53bc652961ca5c30d0413083c29d5f2e947e08fc91d5e4b827eac3b11f9a5a747ea4efb9df63c02943cba5250b551414f51ed8dee5f1a712c6ff16f9318662084cd18c10a7e14f8e25033206847004e25853e3d4c0ca8e24853f3f4c8f68f4684cf57bc133829e9d0f1c8c395928693e3363c89484290e5627c46e687230e2a4e444a383411d0e01240fc8792928f27c489492831b9a1c541a789c5041e53dc4a3852925094a1e21a876b250d251e6c784291f4a493410193830586251aaa8c67d0d122aaa9eec2672bdd296652d8a5914c2257c53553d5919a2a12986cb69176a314416f8c56a417108c90546af88561aba93fc59926191f6633b87d8876b1a2c1da5215809a4f528e9c16327b9470e90a91d2a06716348194c758cd631d24abc6e312ad0f5604983d49d2b052c74a493f8b0245a48e186cb088e1b5493f8574865302fc49f406586520192844c529211126c60a289b090971c044254a3181c228c2893c41f224d40ce33790329a7f34fc4fe4c33876e30ca905c46101ca554490584dcae43117c26e4c358e0230d2190c21506415c760a689c4937709a44dd571ba7220e7a1bcc6a106f15c1e6cd8750a8ff097ca3f425581e60954610570382ea4fac89a56b18066360ab41c2ef22625a0c1a4416182c2187a9cfd75d2d6255a49cf57018a8a14f498456f98742223ca4088d506915a0e38896830649594e170851a9baf375cb298f82ade70f0c1a18260ade31adc35e9526addb148c83356bf8dee5afab74cef103223d0ab71cf431c2a063c77854e3a9c60d32a4dc73f29361b0432a56d3813a05cab66c349290207c224fd481093d5b2e03c937721395b067ca925d03363e7c3974287850e3e567ca8e22a4fb3ef493e8ef2a6b7009c00f8025046a406a835c0d92eee035a73ecd951fe1351e835902892d325a46a381811cf93a467f18e910306364284ac42b0852425277ed35b1dfa3edab58d39f0bf65d72b55c713069d5aa6040846ca44f0b849134d959e9e06046ca506ba0d64182a26c2a511f11c8637b944d0e410a0e14382831c2153fea7f92330f055a862c886732c6d5a7e1c0839cad2b125c07084612bc55a3611c91f4abe7418424b8e4ea7ff08cc97a511383f2444a913c3f50a39444e0a192a6a08330442ce8bfa9d6305fc70043d984de549c75e83d900613abe07982552be506e60dc96cc9b6717f4c0444739d62060c6d943d588e60f526d8ceaf1b62060c8205087a98e) (ReplayFast.packedGroup 6 0x24de45691b3230223be2d38c588a4b199429286b70bc5032eabb80ca91d7220c64d8caf0b3613ea441d5e7115a22dc8d987bf10bb0624af69059164a42b46214525aaee1994ad493f90a491f06177834e8dab05a42bc8787118a1b541dc8d1526ca1bdc64b46d5a98a2e6227dc4fb18ad15e62bc8883088e31022bdc77f007914969eb817289f732bc59f8169271108b654188cd14b9062e55193d9152d05b654393d9152500f601e816d0356062c6538ad3189e111c1168cbf0e7a16dc3e08e31192508b60b4857f0b4215e43c388c52989062e01e816d035615fc377818b15822a74116873d09f6313445691b32f7238c455b44fb8b2a16b49468ab6845b06ac56a85a127b246449809169156e2aac27b91dd0b565294564418b807a05b40d586ef031631141168ca90b6e24d445a88ad11721f8487987892d460eb4b8496c7218e3044594967d179508b632f81ab0dde15fc37b8935115a42c4b888c650b6e08b42d38c8309fe529464e8683205a521c608422d8dee5bfc5c2931523ba0edc64e89d51821062e01e816d03161cf40d5857f045a38c437784fb0b36167c62e87470d3a22b442c91a3180d13ee0b486ef09f63c2c61e44fb82d21bbc9479058845b1bbc2bf85950b5e16b49478e86831700f43c0416d807a15fc36a8dff02da2b1456b8aa10f021cf40c5822d1c622aea116c4470b3613e42ba885f10ba20d443a886910ae08b455780b92e8259441fb90cf159908b643488750d3a08b4566870928460e94b1f91a314d65664548422d8df619ec30785f11d5e5e5c8c281d307ee29fc52a958d2f464f5c6cf418b9542111c2ca85af0b5a2abc49b8abb0cae4824a998acc82db15fc0b68ac315322f9c563873d03162acc2d68e3083171bbcb9688b510d223ac477818b157e1a5c116963f2346298c4668a88845b1a5c38485950b5e0a24553416d8f0205b4630418bace214920b6c57f0dde5cb445691b30e7a05b40c5822d1c622a5a116c59b09f2416487b9675142d062e2d785ad129105b62bf873d0b6e38c4377972d115a46ccbdc88b51056062c2238f0709f615ec0b6816f045a1eea783c57921ee058cafd8a8698c31cf42bf8a9f0b6e30c47188ab89863166c90b928b0f0e1bcc45b8a7d10fe4c4c5294be795861bbcb9688ad21625c8ca688271076e521c5444949952a482454b46d5807a1b544a487810e7a16dc7188c870e1a58fc5c483ad058658e460a83bd2a3a3f4c2d28c6892931b540b487810e7a16dc4a48e311882166c7a981752c7e0ef45b383ad1fa5252636a87810b6e1cf43e08e3112912e0e37c860f2a6a5f6257fd2c51d5d2526386963f16fe0eb4161963918160ef4a8e8c611f991f060b4857f0b3641647ee8fed10c611843e081888dab1b543c0857f15fe1bbcb9688b90f1216dcb3f89492c7e2d8a4a4c73d1c621bbcb9688b90f1259fc45b87bf2c7e2ddc4a4894d0a4a2e0c34b91a302ea2d540b396c3272a3d32292c6ef2e5a22cc42b88b510d21964399867b0c1e52f44968b052c0659e4292855703f2504257fc57f289622e43c485b72cfe58fc5c347d18cfa5f14a2546d58afe2bfc2db86d50f0108b6377972d1166215c45a8869115a1964399867b0c1e52f44968b052ce2580cb3c901928c6052c02481f9036208b4aa446d58dde5cb445691b3116a21d40b497f90fa213fcb6883f70daa3abc42c8f07186252245f34f078b6252941de8a8a9d5f1be4a7b46d5ada20fdc377972d115a46cc0b488b510ea111cafa85790daa53dc3dd47d18dde5cb445691b302d25fe482c87d1185a1a7442c91a317d11f46377972d115a46cc0b484472bea15e427dc6d509f61eec377972d1166215c45a8875297a2c14a7b967902961f42743c16920b25fe42bc844718592bfe2bf85b70f021cf457f8e318e1646e45129268996f0e7c7a24aff82d219647188aff196e166c60489dd90b22772718c169187e016c8a29058996f05a457f859b0b3e57f462f4aff8cb2111c57f857898a7330462985a1088e15e43c39363118a309c8ee9361196e27545cc4551821615426c7cf491e9a11846b94d798b4243fa639cc4b099a31aa4f8c10b274100f601e89f124d231cc5608a9d15a62adc2cd92170f0e2314457877515a931ce4f892690afe31cc5028ca71926313c1b481690dfe111c1d89302940b33dc6228a05190533de2d09181194b1e1c9be4c7393e249a43ba8ca9197e314464a865f0b36485c57fd14500b527c6287877513e22b0454e8ad315aa168457f919122d22aac8ee88af1592529455b4aff9582168499f49f18a1e1dd44f887050b6e421c0bb93091af2289457f8c731822059c6724c738b42341257fcca902d233924f8c50f0eea15fc0a685b7293e05d421389f1194e324c6388c2293e327c46418c110b4e2f6a4f8c5a1131b05a4780897515fd109e6548cbf18a2325461281690cbe111c2cd9100807b1dd401e42f3a31a24fc54a403d807a143c38a857f0b6e0bcc3c190870e0a46e41fb93091af228941b396af0c1a109c682864f22e20e944a385a90b424f0c55392ef157d251e56d8ac715264784a254427944a45c41a08ce502ce05a467b8cf51fae340467f8beb132226340a581f909a61e4a179c50f293e05d40a685b70afe27143838efb07860a9c179939d2d650bce901839f062a0d3a133c73f2612))) (q (ReplayFast.packedGroup 6 0xf410b854715b61dfc56b86f715422b14223857f0b420ec4981963d290e2a422a3c217007a16dc3bf81c50a8e521c27f80718afe3b2c2a8857515322a0c0b780708aeb15fc32f93150aea28ba4a5c5a1153115d632f86ef09fe15fca5285a129262afa2a8ca9f1586261c32f83b10b4252948b485508a8f00f43bf81c50afe2b645518ac70dde4a5c456854710b22a4a2a3d487042f00f43bf81c50afe085c56d8aa1158a2aec8f6801909f2111c2cc97950d161a0c2ba8aaf14d62b343c388c50eb20eac2ad8a90842f00f43bf81c50afe151c10b416d8316197c98a816d11070eac544416da6025cc40b64217842e09c444145478efe085c50386ef03164a5c45691b3216209c4a9e894b0dde197c94b9315115a0ebc85886910ab647742a34217852e085a571d63d2e5627e254dc9871d964c549c3865f117e2a6454190d10f0a4db250bcad915462b1c7968a929107220c7658a07262a197c0c54a07953e2b0c6188ab88317062c54c4987953e2b0c8c88aac92972a9c552928d152924de2ad869091072b645518ac7251a2af22bdca9f1586485c55c455192064c545654547956a2afcbdc8a9a861f4e649bc8c54838b0c3c01e857b038a16dc2bf84ff0a8e0ec42a8875f1892220c0b38c150e7e24dc1e48c0f101216a48588c6923325294650493786b623445e748838ebe220c63485a92631220e27f8693294a261c6508f4d1e924664230962b117d1d7e2d0816926311546655816918a5151e7eb85472bce4e649bc933526262eca2a3c3b109fe22b445b88b9236642c43e187bf0f1246045fc919907920f2c15c82030a8e55b4863835f0e2646e4098855102ce1d7ca528b6d05462fda3afcbc926122a2a2a8c1890f1a068a2a3cc67294a327a27dc5a10ebd0c3e01e857b038a16dc2bf84ff09f6151c6578cad273222dc45c87bf0f121c4c2a881632d6a305c11982f726120e4c1878bd08aa3220c0c345478af607142db857f02d2151c49b8c5718fe167c7a98fdd1fda15440b98461011e366249bc169126e30dc62a905d2ff124de49b93788a8f05a42bf803d0af607142db84ff0d26261c4a58c5719ca3d147a68f4908c206246b987b92a8a2164260829f138a30ac1be8546929712440b485230d4a3f5c7a78f4d1e92252c62a805f273220f445b88530f7e15640a4968492974bc49bc44fb9296315c65784fb167e029c0b4859f18fe1a4c9338d73130f1544065494b8496579c49bc8b70f7e24da125d5e7116e1efc65695ed165e1bbcb61824b182e2e2cb448188926f5a14441c11d24d11d7e37b86ef21824602292c6f70a4a2dfc3638b228a4b1bdcaf386ef275a22dc5718b610f7e42b2187c3a5218d0b160fb81fd1ffd09560fe8f3c838b15ec2bf8255038a0ad478691f90b521bbc49b8746838b00f42bd85b7058a0954187857f03891476335822f05aa261c9a941c589221a943af81c5073e14941d295cf1ef5071633593d71106147437386eb0a024d6c018958d038a0c9419a832f1df5220e0a6939d138a0c7c77d83c3054e281a3afc4910d4a581c63a838d074a149629283690b42169c64296f7177d149616395bd0a4a1d1c01a811d115a22dc45c87c30f7e1e241e483cb04060ae43af8fd71d2a220c0509545031237e40cb91fd1c3d220eaa98fa523f91d7e0238045141e05a40d14525ab7a1d1c45b88b90f7e1e24b428eb507910c3e2bf91871a320c3c287c2b51e1a4fdc8fc86f70dde56049d68b6a861f05d41198d192aee19ac9ad901b2222149212ac2c5007a16dc2bd857f04aa0c3c36a850f2a8a0a7c4e283c306821a54bb0450f8cd64a0c287814d0d2a1d7a36ad607046616dc2bf88832a8a0a7c4e282f727220e940a68331072209a44a5898d18b21b547c98bce9297285cade8747115a46cc7438f9317a1220eb0385b7250605344e2939120d50c3e3358175230e4fdc89086b72991095601e82c50b6e15ec441830f04a91d7e1e18f0084ab1a4c33585b70afe3414287954504aa1304262829f29fa271422a83c32ad20d0488a450fa5065acc0a6839f138a3c0418f93c707860a9413a430f8d26124433586a50afe1cfc63a82332242581c1c9839108aa0e94596850f250655143af94fd0c1a0c3c4c688c1117e316442b918917ce321c655894b179d26363ac9361270e3892287c57f0a1e053437686f51319316645f87850f1657324c6c3a50eb222fc3c291891182215c33589c5278e206c306898d17ce32acbcb8bce97cf05a42bc498d931a5732596ca172b7a1d1c45c878907923f5c7f98fdd1fda3d4c1e5814b007205a40738203141e47f250bd7a5195d220e34980cb0a061496085851c858b00f42db857b0afe0b141d096b30a4a0ad48fc85a92bce22b48d990f323022fdc8738b128a4b0e840ba9267174a05349ce42c5807a16dc2bd857f0a4a220c162894990ba0ad2162c6a50922499c162885d86d2579c45a87e10b42169c61c8b1b2d8e5932162c2c5058f326c2cd8cae858b579c45c8789116e1efc45691b310ba3f5c0cc816907920f2c6568b2f141e57b4505835f058e0b148fe8d92910700f42bd85250b6e220c19dd545017602f401280790675220e2db857f2506143cb5983a326121bd444197a518924b3c5964883a5060534af388ad2162220c3ac83a51df5220e44181692bda3662292c73f0a49) (q (ReplayFast.packedGroup 6 0x252e5928c43014e160c6cb494982aa4c8a4a3d2eb059246aa065c585019523be37f8599291d23ae2d0970a846308d411848638b3e168463e485dad6a2a4c0b48c168dab16d428e46b58d261312348c9870d0f16842d38c828c0f15b428e46018d263c22199c3bb28850ad615a83330b420ad22f3c66b2241101e6cf8407006116c6ac0927323ed15ee34c92ef294a1034bfd85071b3d15e691e968a8aeb25ec57096048a4b166c95681a48a3b163c00c450fa98a294a286d1fb29a112ce1ad82c912ed11d678f8f2108e911565c482c3194d10be63b82c316e5109e1cf851d07410da627f96d0866f1c042f343338b5223ba155d22b0556284a00cc5cb00310c3e32c9758860b02fc25040198b1a0062141d7e72895092e9cc944b035508b609d8e36838b22b485888b510ea5adc8cc88a1074a502a0c5d571298905b61d893d3079505864ba90fa819705a46bc403d8cfa1a0c659401980321cf401e85170a1a032c2d6870b0496552c8dc40cb807a143400c80cb0afe05840b685b70eee062c5508ac515762a44b1e8447135e0ea443191e92562517c53f418b83162acc55c8a8723c24e620c5c18b15822a24466963f14c5062e2cd818b153a58fc116418ba5164a34368932d151d05b63ba801882c300f428694b3003101c632c865f15390066065803d0afe143400c816102da062c0e2807115422b1456b8a91088e1bdc1d585a12c7a4c0a0e2c57f15b62a8c5638ad91526197c37791e10e95062e2bf85950b56062c54d8ac515ae2a4455786f715c5062e2ca8a1715b505b60b08019019615fc141816d15422b1455d8ad71522166427c83ab241a43c49c3416da3da0a5c0b68ac3153e27445474161803200f428680cb02c216dc0bb877f03160c1454883ab158a16840e243058afe3b2c0e28a2f1296529432f82c5275e46620e2cfd31a0a552a0c5c57f0315058600c80cb0afe07140b08aa1158a2aec2cc84f9241a1e1c462877f2e3e2b4a0b0c03d019600640e2850d0afe16dc3bf827107c205847658fd307861c1c3508305085e0f4cb378412860b1a8426084bf019e193c22a92e285e755fc54141c58afe1dfc0c5c94715a9006601e850d019615fc0e2836927620a0c0c580190d16085a0c5c28323da09c40c588bf0eb20ebc10b4283852e0a0a10bd3910d21058610b8a9915822acc55381612f25085eaa882170c5e19649688ab6842f46341798aaa838b058c01e850d019615fc0e293b1042d0b162d08abe842f0a5c14182c5117e47748708711042d0b161419189031615e4562418b8f0a46242bd818b0dde4a5a159c4290abe48440ef4283957a2b6c5518ac7251a2b62125d4230b6259a2065c03d0a1a145c06585b7049605d4a2f839f174a5514943873d0e1a1bb419e89c484f337ccad5424b807a1434a5980ca82c3452c4cb41178d2a5d7a065c3050b6e00f428b850d019605d408b816105aa1a5440d824b2a8a271414f834104c1092e0b082d5045e19ac7b7416187863dec535411787422e9419d92672bde1c4c9108548819700f428685170b6e0c142bf873f0196045c335823302c2092c34a82d52b02206c1ea8f6e849714349d896070efe15fc36a8f0d056a0b1c27d85a72b890586b0382330e7e31d48cf86ed071a1154335935b068a0d0c08d88d70061045e3bf9391022e4ec419d89492505045e933928327620b1c42e830f049622d42cd8426819700f428685170b6e0c142bf81170cd608cc065869505aa206c2ef827504e6551498b82b281970c142bf803d0b6e145c28681170cd6461c3bf80cb27ee4aac89086b70d7648846fc93b10cd6461c9fb91210d1e4aac39f850d0d4a15fc2878e6102c219e4aa58f8c82c3143487092ab0a2e3fa49ee96430d6a10b41028161285e09a47e34161a5561ad4119824104ea058446a8fd31d320a0c01a9420819708cc39f8693233e032c1e8869308f6492ca0b881b0bbe4b9a08bd3b1230e1dfc08b93f704f219948e04279a55643840b0816311d638cc78685a70a49058698b83452c2d045e39f869301960f440888117047209e432282c5277e492c1dd90c9019a0ccc3648055066e0582199c3a30d8a0a641a4831910390b16b7586c5058a0ccc25982990c0d0cce349924b0c020ada162d317303e585a13cc693097e19543609356822f1a4c06581111fd2045c07e80252b3e55dc3bf83330c8a110c329871108f6492ca0b92c30d923e9413c85df30120e8ca738e9f1f323f047e18ef31f8e3eb40fc84290a524a9a13cc7111fd2567cabb816304f20e2cb7c83192bbe271c2ba83b11a823e947e68fd31f9e3e8c2d382c520cd15d6343824b061e52bc45a84f9084f1f84af543338d2612fc262941726ad09e698b833304f10da60e2803c860b00f41828a070f0214340ba855119ca4f2c65b42c786d20b1a182ca07007a15d42db87810afe14340ba8305084e05dc591954b06620cf49a88cf93072177c1924427940a109a182d44b23521c5418283a5164745c4a1a9286860b0f241e58e95059a0b2c1828a6b853e55145dd430587860c14aa5834119ae33fc6808cf5006a10a45c64305938a551415391292aa60c149639690940f00f40e28780930f32a42cd8c948aeb145c01e41c58a1a527a01ec03d0eee07122a8c1692c7a30522a3d66524110ceeacf833a842f531456541c5838a) (ReplayFast.packedGroup 6 0x163c2ca867f0fde1b6452b47efaa262a0417486f106b60dd43f746d98442111c0b783a921da1b644cd4a6b95b2299e547957f1585298ea9380729153217c46188a894c3087c31d441b8ae2106a333c29d0ccd25ee6e7897a94bb27145129250839b1bdc0e64a5b87565a6a52cc44724fd1e56214814b0f29287e54c816f1505285e5178ac70b3e2ac2503c3150dd900be21a8db30bfa00ba502cbbf0b4e2f424cbc1490ab11ec60c193f10f61261e335935a8acb04e438985650a99244e4898dfc92971d4c3c0493ba4b60e047e240178b36005a475c5a10349238e0358069035903ce079947e91c3158c60d48abad6a305a422c6a10d3644e21bdc59b06f5006e2d6801a8c232114bf945b586be0f221fdc3ab0dee25b44b88aef14ee059c17e8b4528722edc34497110b525374a2788c3118a303c17382ed040621d43e3835506be06940d3813101be595c5e483fb28425d0495343fb87f618449e140198b7216d400c48a7a9765a9244cc04f24d9222e27f856111160cb451294fe911713fc3c18561009e222c32485192272519c19a95e89117173c28e486189ee517a41fc3a724611dce25088352f810dd6879816f07520dd485b4721a1e642c42ce97ec8c77197416487e110d2261a319c69b03de18149e4933d043610d4445815b1a3e03ac15644e98e7e234216cd6bb00a60b620e6d2650aa60ba431d87f30de20d6ca8d863282db05b4621801718821dec61f86f70efa30f460283b1161253444638789039a431ca898bae877f0d6c2d48c0e839b005c2c78c4082db005c3b88c40802f073461f84e90e420efc5f4816d18861d0400b83a92a3222b4a2f963f09ee165485b8c3889d305b4621865909d107360b681cc8e431c8461e83bf17d22ebca0788ad21e65fd454b472182da1ddc62143bf82da310c1df84e98eee30f21dfc16d18861c841df8baf281e22cc42b877306b659e461d89d52ce62d821dfc16d18860efc4b28c2c877f19fc17886590ee605b462197f3116a22e443487892cfe2d841df83950eea2c2461f82c928c6580c30684e88ee705b462186ef0e431dd461f416d82da2a5a146c6ef0dee1b7a0b6c28d17d21c841d8877f187e1bbc0b693d3218e2ebc3468b091a0e19844ea919b18751c8661e828d17d21c8436586fd2fe630ec45c89d50f1259fc5b04721987219f42d091c48c3b14742eb44e9a81230ea183c3ad2fb50a36abf8c38839b1dd4621401798822fa400b8c3f0dde2d841d38225152e21e461c401796c20e9c11287070c3a0a341618d07187a19ac0e694c9285e4ce43b981bd175e310c471830713061a2c37e83550fce30ecbc8861b244a15c496d84e9002d0a3630e83a7051a0d541b39567175d1876306861d187a409c44390d10f0a2384903428d844a5e443908c431eee05ec5848659267230f41468899175d0a36345880123d21fa44639199051a491c61d47218ee6004c61e43278e422984a3d8a5b11560ea41938a672fe622b4531874f89f2166c85b4327864e1ddc5364327a8f61c84530946d115622bc52c88bf0f0a0c9c3a2865f21ba2972390d47b14b6298c0b7872111d629b2390ca6328f61cf43bb870b14ce196439082e729811c8652d88ab02de4c1a298c74f0b8e0062287c6ff2482166427c91ea8a1319fc43044b392762b0219dc5610ee20cec2c7872102c60a5c2b689d10efa154c284978313ee12cc55e8ad915aa2b1c52b8a81059242e41ad889d114e20fc3c4853103220f1a259c50f12962b042598ac29297058c4a581ab15725c7c9c888c728da1e248e7494ba98a230446388570f1242e453d887785920ec41e5450f94a6290c9de850e8a13058c4e8855310ee24ec4a58ecb22ce230442b816f151e42e453795130a12286a4a5d6b515251c8619d87710ba616f42b082970e4205d47a9493b95aa55fc546487795822b1c561899715111c862a985610ada163c3be85d10ee20cecbc1893b0ce64a7c987887715aa06ac53d955107621bc41ad872090ef0a5c4e8894b10ee2b1a4a5c67d140a1d544608857140e42e4561894b1571281e53b8a751297112493f493baf0624c414b893b15822b1c5618a4d096729dc1d8867d096524ee4e8894b15aa2adc0d5893b14f527468f68abd0df62b624a5c8770cfa1d54460885713a2111c93f8ab9217229d243bcabd15b22a0427c894b217221dc2be4a05aaa22aac5568a4914e6287c1d884b293a329c485c8a9e932f19f493283ab14ee5344a899001118629343f088690cba0b241108987936625d60de93288a130b2432e873b13ee2a1cb8f88c310d219b405596030c1a2a2c2f185092179252e2218447253a2a8a49dd36721710cee4a587710ba616f42e8877d0b1e15b42b0898712ea154c6258ca9191232b437d899717a2544c597833b215e24ec1cb851502ea51f24cbc35b2172227c45390d10f125fd41e78c1705925e0c597497592961dc42e985bd0efa163c2b7856d0ac2154c4ba85a70d2232141d886f729a230144608b1b10ae544c85c8bbe930f1dc42e985bd0b1e15bc2b68561253e0ad44ba494b8ee2174c2de858f0ade15b42b0816912ea0ad42d0859b253e310c2c18f5102ea5e0c19d894a92eb1cec4ba943b12f605d4869953f1b365c1c1c097831ee64c3ca738f8c92f75c7476749759dde25d40ba83971f8d25d6777911d0189)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe82037c77701aa01ac034804d009e01b403789c511f616dc1e18d8b11b2604a171c77d01aa008400f804d009e23f44cf88e3120205c45a488fb2dbe0e8446c83c311ca16b42d782e29203238c47e8021003e01340278171138923f60358069035a4964026804f138a23ec2ca83a50efa0144026877f0eee28cc51f94c5118e1e2486389812c0e24cc8e7922912b523d621491fc91e33cdc0c78e6685c70b8c4f748df9c22063c79f48d9845e0b5434a927685c70b8c4e948d38dfe5bea467c6ef0586374a2cbc59709f214ba3e5c21f2a5907d6a8187cb03e91db6a8a888501550b8e2018a1c85b72cb481c40d580d601a40d682e30eda237c1dd80d524b20b6a06ac76d11be0bdc06a823324b20e423b6c0d505c60134027876d121e1da4b0b476daafe23c206ac2e30042007c88480d5120e234c48088cf0eda237c1718053121e0f0c85588f50dfa1a0ca3588f0919f0b8c06a890707320eec16dc8cf00d20134027806d064e0b6c15d83e28f830144027870706ce1f02469c04f009a271417188d30ed2243a469c0d5120e234c1cb88df009e01344e2859505c60e949c388bf21a24a4447848d38e2a01ac034804d009e01b403788d306de0d6cb7142e3809a013c471925911f5035617188fd16c2035448783b12f7622fc3c290d111b2237c9b688f091b3496417188fd16c2035448783b12f7622fc3c2940f11b201a403581ad009a013c0369607119e0b9416483e296c3035448785a111e10b8e02682e3009e238c474d25913890b8e471925905c6239447a42e3809a013c47d83a50b2a0354487806b0042240c45f90d10f0a0b8c474877f120223c42de85b726464db4b52812f11be581c4674b4980a60134027919291cb014c028868f27910b8e291859501aa243c02988f10b664744472865f2f7216043c39315118a2404481861b11e9035606a877711f903563ba89010dde511447a86f90c1e01b4352806f0c4e19ec32c806900a201340278b49064e0b8c16182df28ea03543b188d906aa1f025a4c77512021bbca2288f50c1e5ef4467867b00a2013434f8261057248fa59fc68906e51fb63f695728ad316a42cf8cae88131bdca4294d0841f22ec8cb820f0e1e1a64b4b93a72e7a141c2b4840894cb22ec8cb820f113204e4532857a965b390c24a903a8943031c2504b0985762942579d46916f529f61618326907f04744a24837a77e4c4a147c2c3051d1b362278836851f196439c8681044a0e9c14787450d9a1b4441f9207017e2004434886b2daa110c8bb428f844a1a0439c88b5115a1fa443490f3051e5b54b5c80bf099658ea41bc6770ca91dce17794c089931324026818c8edf196cbcb94732ca1128660f88370cfe111426684a087ff16a434480c70ee5030e11782d526a64f8c8fa40b9899a5d648a680b9040a0ffc06146d5af72160492945b98b721b52125cbcd167e2ea43b78af3049629f42d08169161222fc8c4918105222f84b278bb284972f8c1258b3f17521dbc9858af284972f845f18b3f17522f343bb81ab14fa16141258169050622b45a491b32d1e41645e1476f96c206ac5d78b6103562e343b78bb3167e2ea45e685a122d22c223b7cb6103562f343b78be314fa2cb42d0878b171b1df45f0476f971a2d840d582410ede0e8a5c6cb6103562e345d7c77717c52e36a458bcd17c229f45b5c58519ed2d865b58b61171a1dc45f0887f115a46cc5d791ad16912ebe59f8ba9179a5a3caff8bc302c641625c6cb6b167e2ea48648be3167e2ea45e685a11612231c3c4967f16912dae1208bcd07461dc45f18b2d059245fa5b0cbcd059246d45e68be322fe2cb259fcb3f17c21dc45f1957f17992cfe5e6957f17c61ddc0d58659231e2772591c44916452cb62d0957f16122ea2591c16f06ea0ea445690c52fe6200c36792e896134d848ee8b4913aa2f52230c4612b692bbe2a584ff2e8e4b52571cf6303263c4a570cf291ac6060c7394a9ba3620b1229bc53703952a5e2298025046202c493d499b8e260f64bc6873b144a46e236cca2519a21532339ccad18ce0ec45fc88bf118e43443c483cb05922cac1cc951318265fd45e643d987b2522c2e0858f06764c7c33984ff0e76521c468899b01620e72339d31f0ce613fc39d86d89347080c10386ac8db3122c229899a8bef03840728e0127c635ca1ecc73b0b2a163c3be85ad0ef61b641ec81ab0bee170c0b48f510b063144abf948717d917de6548c0f06b623445e543d98b1e40042e185c106764b541f7866d0e765e343bd86d9144a16b43be85ab0b2a13fc2918a970e1e43bc376913730420c5495b812f027e521c6589035073a08d41ec960b1346177c12785f704ea0d2415c93c7074a2a6c18991ef18e52a6e92a816924b60c4c6ca84291db23cf42ac835110a9268e800839d22c2502412e83c31346361a1ecc73b07b209a42fb9160952f163c39d978d144a0cec96a85ab09fe44e468746d9a90e163c19d92d507ea1b62535cac32afe2b624cdc713304240d236cc5ad0ef61b643f7c77d09651b66bc6811d0b5a16ac2ca8a6b0db21fbc27f978d14d65c8c45f90d1118620d419d873b144a4a4454c8aa70e264d2c05c47ef8b5616b4bc6811d0db21fbcad78a888fdf1654b9188c3106a19f439d8a25150a2a0c26684a10b82170c05f83128db32a4c5638ab11546) (ReplayFast.packedGroup 6 0x27a415a8399015e09343bd840b13a23b2c8b380fd1fa504861cc8174815f522c1cc824d015e05d42c8877b08b6102c4f48241024205e44d186f70cfa55fc4b08ba112c616840b4944f181e112416582cd06be49fc2ea85d31f02419c7c241798e76268c1fd8ba28243092c33983b102d2218c2ea85d31f023e1421497bb117e231c868878915a226644ca8bfd07920f2c22484cf04060d6493f9382815f0e64126877b08b6102c4f480af074a03f4bdd94d11586167455640fd874a22fc46390d10f120f2407e929114de0d6c54740fd94ee0d6c56140af88b627a450b85d30baa0e642c8824d1d96116c12087410e7641d483d9079015e3b1cb2e83f5269d02be0a4858b10ca219c3d4879d285a04840578f7501fa05e46e5440b93d2102cb278a110ef609344068811182e2f444cf8cac902305d42c9877b1156204450e8bd9177a2f8c307884d25462f1a50ec1750b2622ac1d497f5133e200c63e88630f0e1f1ca6b81a5193204c483f4811951630046148bad0c1e167c1ad8f8b292e3d9a406c9e908162844b27859102ea1cec19d931f0b26175c81087c5056a1c4c99247c59b9e3b3c08e8a5c8b270f642d9440b93d2102c50885930ef6593c6148c01175a305c45586f106b611242cf87c5045e07bca0490070d36183422995c7074a431c406880b10ae462465e871e8f8b2d7c7bd89a910225a4a205c9e9143a0dc45088593177a2f443e2859f02ea0ea41ba8a15215607bc80388090816114c170859107920f2c1aa82b92cae44542a1970d1b9d1f165de8b4d0f8a2f4250ec9e906025ad41b881750b221c44514833b143a4c8c27f83d92f9d287615a85b3143928a64f487110e76285485590070816114c17094c0943b0dc41e18f7b1ee928463bd8ab115b2522c1cd8399150227ec378835b2546285455e93df159d28261e1937293d34a7c4f449ff9cbe3f424fdca6d15262b64ab78a80915705a445542d38d420b4a4fac15b222e574c07594ed04c127be19d92ba93d327a44f7824d0b6e5e0c5cf957f176127bea3789e9134627bc3bd8bee93df55fc3bd8c4693d32a8c3bd8c55049a2ed491b8399133e2fca22bc23508ae19522a4c5ab0a910f7e04283de8427082410949e38e264fd24edc3ad2119274e0b396e70752488a4d1c3b113f51db633e876c933f0d6c1d494152fe9262e0de923a860b0c144bf49818dde417a4bcc7852fe525ce2e1963e92df1bcc32f92de92d718344add409064d083e206820e92a310a4216908e9283193432380ef21c9106e2b1841a926708cc1cc9578925b014c376492ba6e22894a1f491f926216de2db85cb8b96173c2e3861c8b7315bc028401f803e16e248bc01f152d243e00f95848c67007c319461d803e187200cc01f003114c600f85308463007c1184407803e101a2bdc01f0af5147600f851c8c0f007c30344c3803e130a483c01f244d240600f96528fb3007c3ec48fd803e50da474c01f15f5238e00f93fc8c3f007c30f4317803e0c5a1b5c01f06d50b5e00f82d691b3007cad84899803e2e420c6c01f031921ae00f8e3a8f83007cc18474b803e25ba361c01f12f1149600f912a8a2f007c81944c9803e4092228c01f20450fb600f901a87bb007c3614379803e0fb2170c01f2005076e00f8fda8363007ca8f4171803e39720b5c01f1c89035600f91ca816f007c71c4085803e38b2036c01f07b901ae00f8da080d3007c6cf4059803e1142029c01f05c100c600f803080a3007c042404f803e3974984404d8dde19643a588b310ae22d443488750bb219ec307892d297a1be4b019679009a268c355814b08865524435879704fe06c40ed404d8cf6183ca7b94b10d55008e0b586590b0a016c45691b321e654ba010c681296d007e05b802300d601a402980510042007c026804f00da238c28b80590a4613242db85c10b7a14940b888fb24b60f0c06a920f025e544c17283790b65035606a8053009e05fc9574525816e16dc26488e301aa01ac0348021003e496446c44c9816e16f405b85b700b2145c47180d500a6013c2648a3f25ee161450844c98992145c0118781016e0164471859501aa014c010801f009a013c33e86ff0eaa22fc46291890f0a1f1c0b988fb074a1f0450481690a491f0606a9181281e1f044b944c980b2145c01180d5145a28a44a889fe80b3238c05b804d009e132492c80588993226428b84c91132145c011892b0f012396465845907025b0244cc57f11c6035403580690042007c92c889911b35e0c4fb9105025e232a44cc57f24b21dec471804f009a23ec1d28517016e0f6405b8595004603544fa89e313d2262c33e86f72e4643d445f891f21a2544ca32896a8a2f238c00f802102e6013402780b70ed223ea264c0b70b2a008c06a89e313b627d44f781690b0a43fa171cd6f031e34e205bc8e3009a013c474406f83363ba2011c8e324b2008a02cc5b724b5008e3bb82e301aa013402789c50b6e496c2c28a1105c60354026804f00de008c02c82f707260e944e285b724b6161c028922900d601a4010801f099202dc4a092a5025e4cbc1ca891689931ddc8e894870b650166011806f009a013c1bf88fa804701bc17b877701aa01a40298021003e008c1c8864d0ca64ffc5d28d8b0b8e145c2db8899099201647e3406f80de1ddc1718741009a013c47d83c311b2)) (q (ReplayFast.packedGroup 6 0xcec54989fb0e720ba40e0839b159e1764b3c86f9112a227c27b87f1125d0e6e549839d067610d414b839a886b1c4499184ff2ece03f47fd85928737502485584350d361c44803833b0e76285489196b52c62129430e96291ecd070630694092ead02963b8833b0e9a16dc3be877b0e760e6c987945114ae2a4c551865d0e72088446889d1014a1834bab85e5281206f456383271366111c34083a714c21f744f288012d71029639d8a9311a20c04052809f9112027c44340a59526088432e82c92c062b3c85e8ac709ee3b2c876409f90ae2af4110865d0592243448490d10fbe0924ad980a5013e1b44175871f0e3a0d740a585550f9e07020efc18303bd12664b18abd09321ddc55b4499931a258c55e8a87132a2ae443087670932292a430c98d132a2ae44b18a8715761964a8c88ff11661fcc42b8860932b258c3ba8abc931b258c3b88abc91ff1964456940f0e9229d447f898d149523fe45686590e921f741648221049206f447f498d839e23fe2df816d0b022aca3b3cabb157a3efc45988ad0fe6215c47f8a870ece218655e898d132a218453a47679f7e1e1444383272ce21d9c55a4995ac7e165455983a9216d263655e870d15761bbc009956f06b60ba4193967906120f0455a811d215626d4b22965891ff2aec7df8785110e22cc42b86ef0cb208ccb3e83bd12ca29d4552835b0cfe59e455a91e32ce60c9a3b3c6970e1223fc19344998e1a0c9c11283a70e721a9412082dd09321d9c55a88ff91fe1dc455d47678cba0b0cb6c96028933197416186810d3a1a5c3b38765154a2ad468890310c1e2e0c24c924292ef1a344b1ca872afe2aca4b0c77f15aa1dec56d8b23290e2a4a4a7caef298e4c8a455d797258242ea2e6c5cd0a3921ee335856f0ad6174416b86c88e6f0b5411797148a131a6c11c83bb03de571a225c7370892142200ac44b089a0052433c59b2fb920462d5973c8d0f3d9c0c08db888df27dc39d86872cba1b942378f5c8d0f27bc0b5846f93ee1dec3b993910efa5e0c2378579172e168440b8c191cf511be3be948727222044237868707621dec1e590b3131911be1d8867d289e0f2c3bd86f70dfe20242378c84902327dc3be948727221dcc40888672f060b742e1894f115621ec3488ca902d23d82455cb2f11562c924a7cb8b170222ae0b4859b1ec121eeb3f868114c2203a433d78310cd20463b9877d2f064e4416e948713ee20444318867864e0a5c1d6886714ae2a0456a868114c2203c1e3835b0ef62b62433c68b075a4d844bb88c30ef62194530967b14f52196521835b14a5218eae58d87298e54841f14811a7225e0c2bc8773172e16844fb881718321dec73d480da53e0ad23b9c3bd0ee50bfe28182ff0dd91dce47494b28edf588cae9434b85ee4e441dd89d52aee56e403f887b2a020d24969834a8e2f113c501470f8b422812339c169052118e68c482908b2329bc3b98a868b1747cc3ba85910b16302436a8c128b2347cc3ba8771184e302c3b8858b15221ddc611859117fe1334b1f89730b8205d42a88f4c8b231dc454885af02ea30542a885cb0b06166c7c3458bac7e1bbc3bb869f0b2a1d842d785ad0c72301c2c88bf50b1622d231cc5af0ec216543b887770d3e4a345fb8c110c72162c45a93988c7330542c38a888b2324d4543458b8cb621a414493452ca1133e3429661043a18e2205d5572f3d0cb68ad94c48157162c5ac84cf065a162c5ac877d16ba102c0558b530b4e531445f8785064e0cb437792eb15be24d486e8b4e8b17102c19680ab16a61bec193858b16be169ca628c05117e2b7c3c2824d129e2d722c5c58b0ee22d722c5c32701562d4c19686ef2fe622b48d98b550a9305a42c2905888172d042058b5f16aa15245ac877116ba0cb40558b530df6503c36a88b3169e215cad345498816133e3bb8b5e88172d542678b5d0efa102a267c0ab16a616641968b4106b61bc49458b4f253e5f24a2c91a0881702ac5a98599065a2d041ad86f116b219f4420860d252a2d3ca3883268157102c5ae80ab0ee22d7a055c0ab08161df45ae40ab8b16133c2058b5d0156230c2a440ab865a2d64545860f10d20cb437b875301562b7c1268b410ede04845a7458b8e1e133c1968b590dee102c5ae873b0a92230c46088690fe6215c2c784ff2f1a047437682e7254640045a783150cb659445a090b906b61c5c184454997f2133e5a885ab099e5cfc54544cf96a22d642058b5d09fe0cec5aa867d065a1bdc2d08755118621d4b9b83f70e261522205c32d099e2d64205936b0c1e148c30696772546162c5a7440b899e2d6419686ef16be13fc20585ad0ac25b441fb8aff1516508c38591b90e7a552a267d2a3169e1ddc5af84cf16a2162e8c88b54899f2d543bb8b5f2dfa2a2c9518b4f0cbe0cb437785811ef61d0a205c32d06b6517c5a0432d96b61dec3ba8b5f065a3dec5ae877f16a216a48d788bf0f0a2d644a78326865b1dd45af832d16a6169c5aa929f169e1dec5ae9169115d0cb62d5832c87f705d41ec432d8eea0f0c5af8f7b065a34842d08b54865b1dd45af8f7b09fe158c3c181772e7a0fdc196908b15150d7e27f954b02ed0d6695281799f2a068406241218b225e0c22d89e9015e05d42c940afa916093405787132f1a03f6a6391b8815f02bc2c8845b13d2048415a897b08b6) (q (ReplayFast.packedGroup 6 0x21a48d9849d0d560fdc306860f2dba2ad4bdc8abe894b27542c544a186d2165425080a486d30ed40528249094a171456b86f90b1e0fdc2018abb0ac20da22e2c249014a0ed4252873d0b8a173455c870b0ac213fc2a68a250b964c8a2e6c5a5094229a22e2c7530cfe196c30786f90dde163cb2883f70806222442b95950aa6436c1b487671495163e32d860f29ee5764b2844a5894a52245658acd0dde1d6c4148581157d1296252875b0cfe163c56588cf1599163e384869728460e9416182250e72111433f865b229a423444388012e0912965488a8f0b161bbc19388290b022a221dac58f0ef6029412483b5013e1d0433f865b0382083c52988c32f0621a45478c1f0d5618344ad8acb0dfa51ac25243b5814a111433f82490cb6171404f820f076a230c19388690d56183430785cd049a504c2f2d40914f1173610788c310d2070431d8a4e8b8b0294124809f0cfe196c0e0820f118621a460f914d0d560c9c15c860d0c1e171452282a3149d1716bc197d4881b4b5489c916e873717142e64373949a070456340a5881a2abc1cd85e5156202942f2840d155e2ac4126837314e517962068aaf0ea6027a206c65b081a2ab42f286db15621d54340875bac7e0c9a3aac75504921034556865b0d56221c3c290ba8eab09242068aad0dde436c524865b0c1a183c99c8aa914e6503c45a86f590d218ea36dc6ef0cfa1bdc0e0820f0bde5f4c52488c314e62a141ca8233289110363ba840d15611b6630693388bcb16541248aa7127e2ac42f285ad154917962c092172516217c3c386f3105622dc539846b07c24c4c43f8a4884931b6c26685e5156209243ba86d88db7133455384cd0db62a9445691b32f72092236dc4cd0bca2ac4124870b0b5a158455385810b9647cc27f894f064e4c249ea46d9955a1bbc6268aa68bdf02bca0745e5899a0924206c65b041e22fc3c298270e9109262668aaf04920e6e3bd8aac84931334557824914e6027c1b9c6f70382083c52488c10fe6215cbcb860d285e06f491d946f150909262668aaf013e1334557824d014b029452440af915a1e1485880ae841f02bc8c4820f064e0dcc1d8867d2332459437f839b04910dce1d89199041e19f43ad83270ea62a6c50b420f86e6083c517936086e75bfc37f83af29a202bc3c281c11572292c4bb877b14ea503c55d420f8cfa56841d7919929a24d842ca820f058902be20683730db216542f28887038219f43a983b12b4246642f783272daa196c32c80ae8bdf169c24894870491103636c85e5110e19f4206863b076217ba36cc3b12f75103632c865b03821d4c2ca86d90b3a02ba1b9c67d06e610341d5875b0b2a179444381c10ea617bc31d865b0cb21b643fc80af949a2a640578ac48db3292454a80af155d18ee35596d512d510365fc8a8486e70dcc33e95a10cfa18243ad85952332534455f820f9586083c2068a6529690dce33e84990dfe0dca304c7531d9517be8cc8aa90ff22afa2f2c67d07622fe4ad0980115662a9c33e83b10eb616548cc84cb058a15ee107857a8bc715b4b5744a595861dec5624373ae3e220c8b241c1838219f43a983b110ee20242f290b122ca60044e8877b157507061d881c1059260620e0c3b106e6070430682c90bc612941e585e58cfa202c40487852162600c97545e38382183405283730ef62ab445d8aca894b2abc45d8acc86e70dcc193844b97f245049ba437386e6070430682c907622fe4463878911c20d541e34373814a19f42258ad706e6521c547444b8cda029412086a517f2231c3c48a5b151e25541a541c18cba0b2448d888521622fe40e0439ba2f6124433e875312c64e440b18f5515661d542248cbc83830ec40e0865d0592246c44290b10eda2f5cbdd91990dfe092454d8a8513aa2aa2124c963154a156c55a41c18cba0b2448d88910f12473c19340a5814a070437b867d04920c9cb7f821f089618ec46142498382183c30686f70cba0b2433e9161037a12941cd916511861f8443482490442566a252c1c10c1a183c164891f281229e41ad83b10a19112e0e084358b6e40021cdd4093059070635287530e2a1e02052c6f70cba0b241d88bd6813f10d43bd877115b20d6c540809f123e2a4a04fc5b720021d343b8877b0efa16dc1cd8a5704421ce456c835b1502129456a865d05920ceca2880a51546165404f860d03821c6c2f2832705ba345c0de8ac71366111c4f287dc813f0d6c54082ef0e7623441aa8ad50cba0b2419d809f057a580c3598327159e132cb2b871118f6187204fc73b06b62a04468809e886b1dc43bd877d15aa16dc1cd8a5705921974252844b0869129619d873b0dea274499184ff21c24fd41fd86d888971dec3b88ad90efa2b542db873b0de22a0480080a511a20a5a1cdcad915aa48dc12683990cea0e6a21ac44b123e10d2225cad50e762a4c2528a812a26234452b8ac70442178c1938681074e20141e386db101e202422587bd15624a7c55145e3958e2b640e0871f113a0a5c1ba44a595b22a4c56a830113f60704bcb9475113e18dc8688ecb0bdd10d656c8a8106b62b54bc18a57059219b456a8a570cba2b6454086f10e760bdca4389d1086a1c443768501094a51d430685e30bca0fcca50843d0c11129633f8681126e2ac221acad915aa5d5c567867b28e90e6e540835b0de2) (ReplayFast.packedGroup 6 0x53cc41193e3055e12b425785c328aa24440f793be895f000c681943a895b000c9f185ab000650eca90882329e61b84aa280e922f219dc25685050ba6340a256c00328761b4c68141e180060784369831599f250ea0f0c1af00065484a1d94f3104633e44fa9012835f000ca1d94f31e1e1cfc13e82a71a1a346cc0e839f1a120c040fa40998ac22bba001c09929be000c7a840d98532479a001c0990eda1d9c6c58d0300060c6c95b810f2a81000e3b3960b1a06362c3b68099095e289425688731b0e000c7f5876301b2072c09b85351cc504de15a85b31ddd0366681820310e6487c5128eff008e3fc42eb84290e9a04dc0f08f91006e1e543eb81af20d6035c06c831500fa00a429592cb1fc514ae88c950683c31914320831f04ae0e8a09bc2030286011c3d989b71b2d000e3b3876d10e6361c101921f0132340c5128eff0286041c077922b01a609f415380291f3614ac7f880031fc6172481085230bd6078409b400393624b2c00187d48a571d9c04c8d03144a16ec73144ad8ece026468184af144a19143208d8b095a1f742d585d70a6e12fa256c0990ece340c51284ad0972398a256c767095e582c04c8d03144a3bfc2568feb0fca12443228641097e3f8c2ca87830a5616f47f84783883a1d9c04c8d03144a3bfc0a181071b161db40b48d971912275c07291131f360a9c3c18b772aea44fa256c0990ece340c51284ad1cc51f963b385af1cc51f7625588b0835f09f415381af1f3512be25787671a06362c3b6809905561f743b1c7690bae1d8c0e547dd8eda1d9c68184af055602646c587dd1dde175c0e5871305691f763b384af0eda02646818a251b161f743f2834f054e41ac9fa84ff0b651f9637583150b263f7a3eec7130b6512be3b38d031b161db425784a70bae1da4a2688f906fe0f0a257c7671a06362c3b6809903960d142de87671cc5129e2578a131282129a3e7c16902ce304203ac1570636083403a92a88f0707fc1018f911326361a3b6c09929be02646818a2520391d9ea6f809888ef059c50d43e5a25e51e207fce7502fa35b204cc8cb0da603fc07584771aa239d401981071b6e174c6eb83e5035a445c37a8d770b8617545b881b70a52039421492a703fe080c75080991d5511de07f817d11961b4c6b685c303262dc207fc8cb01d606b44658d7f0eda056c6bb8db708ee1d9c07f476d919605746eb814f1dce020429185290a563e1c6468dd08ecf01fc10181ff1ebe02647ab447781ca17547bf40ff827e232c0a78ee71d0635fc07f81370f66011c0ae8dd702b635dc01980eb254e3f64a7d8429083e3e2491c8f7f1ba212ac23b409984ba0264ad596230efa226a3aacee7014204740be8d37033a3e1c385c5c311951bd603d98148dcb0c6c36dd6290e0e597236cc11d26451b4e0a7848e8953140c2544361829200d421483608d63376c9f7457180f204b47a09104887f19bc1fa9385252a113c24691cd220603d4882843f3026009c31385712b5204b4290469f8e1646e227ac6a509e9195e2ef89048c773b1c74281911ced17368288f1b033a39322e2cfd31dea36340ce943b1c31163e37283152551158e72c84a18942065c0c98df6894338240ce8ee0893b0a3c3ad43b58e0a13fc4a29309298d0cb62b183f525a90c16a5692ea857b0cb4b524289ab76588405b40ad815a1f9415e42498cfe1bbc32c8249060a5fcc45a883510d21aac306860f0512436c5274305a1b6295a124c67f0dde196412486d90769092633f86ef0cb2092418283b5a2e61aaa182c60f0c1a112433f86ef076a0c9c2f2940f116a374c41a82b90f760c121dac67f119d0a2622496dd07ee167c24e42498e2a19643528a81281e22d496688690c765d5a052c65b0492029433f83b506d20a24250858f15b22b1c3778581189a2c1445a86f5159d163e33f865b23222b0c37786f70bde0dccbe98a770d1a2a22250c67f0cb62b6c56b8ac50dee5eac46188690d56183c31d8acc851316dc25083b506d20a2456d82490b1e1714382888b237117161f08abd158e11ac8a497b88b1f15b41da836905122b6c96a8abd094b1b5456344a185120da405285b30b2a258456342898ada029412484a10e0a163c2db8945094a17042e1820f11860a242068cff1449163e2d480a4894b12843c18249014a111432d83b506d212948c8856d25aa253c919933906e51296252859d15891296382856d0cfe083c461883510d21274bac83f70c1a1e0c8b78c1b0b82170c67f815085131c142b684450cfe196c41a886905121274bac864907ee18343c1916f02a2306a250c3b5014a09242c784a5157645ec36988c3159a21a438182890d3612822c7c3691ea9129605282490e0e4644559919122f61b4c4618abf10d20c3c306867f088a20d424e83f725ba128660f832686d31dd41b443378b4a0cda1b4c4a1076a2b5c1b48595014a09242c783270b5a2ae42e28831231212922e2c595088a19fc24e83f7080642ac565458f8b1e16b455c458f8e661654222867f0cb6163c565887d08061274419882f22b222148aa827f0d61163e2ca87090d2e0a2442f84a5a42e2b0a250c369076a029412484a1064e163c2ca8445094a2b3432b85ad1575129634f8595088a1c24144885f0b5a2b1455d88670949163e12480a50b2a111433f865b0b5a42ec45a88ad106a)))) (q (q (ReplayFast.packedGroup 6 0xa5c2c396bf126a1d0c96f8b77115a32042ad863721e6300c0b397c2889f3c740c98f6a887f10fc2d085a7163510fe597859b164910369d08095076b55dc0858900871f0a9ca8242499da23ab475b8d531daa2e3c21482030066578a0f4c1e914ae09243bb8a508493092494f8a48849307a452b877114aa124495192950c1a316c0f48a57002616341fa85190a064d3c98f85bf092202bc34b92ed0c16294c0da824900b25d6a0f4c0af0b4207a4528858d071e29549a692950c1a0ed4529929f25da292452788f32546292a1dad2950c1a16fc1fa867d0dee5c8c37788c3118221a442b86ab0e3a517426585530a064a74241852100b215c40e4812e871f522c2c6838f149e4bb452983b50de201ac1eec33b28a10ed60f48a51071e293c9768a532e46230442b86f7252a1834a45858d10821c742a9945110c90e3e94a860d0b7e0fd40f4858d0bd610fc3948a4925aa23cc52541e9815e16340f4945b252a0fe4529860d149e1a0c1c78a5507ba01ac4329326871f16341fa91031492516c52986f707f2293c94a860d015e07a4377953d11e62304525885709fe51720f4c5950b3a568c52440af83d22b1c057877115890cb6a50860a815f02bc560832d158629341c786ef28b2518a1c7c0af158207a456386810cfe0c9c87c8aa686731c141da840c865b02bc560877506e5097e1fa85bf039214849eb812d10d507a60578ac103822932057c58d015e113c270929c815f02bc3be8ac4815f29343308aa70eee2b1c344877f1586285c19c406b815e01ac3be8a7b014a07a4538406b843a29bc0578a7314ee01ac5408a7f167e1c845219191113a16dc53892a30fb2274412586ef121d07a603581e915010876196824b043a1dec53f421d85ee29dc1c78a7b00d62a040578a730e820cb4125821d04be0c9c11c873f089225f453a927f02c60e443ec83a2871f0e3c196c32d14ee01ac54086f7015e29ccbd588bf2312097c193859d08925a2452f421d80d62a0453b80af14e629c40528a7b2322087212fca77015e29cc0358a8104be112434492d1065b521c53a425f84be29fc53b858114e201ac54080af14e60ebc3fc88c310d20cb453d9459204d0cb60578a7314ee01ac54083af04be29fc3fc88bf0f0a230442b858114e215fc3bf824b0dee1bbcb52890f1485097e0358a81015e29cc12f857f2f06112c521425f80d62a041d780af14e629dc45487f90fd222fc8c4955d02c624cc9ba8a42843b1df453f40af8b6e01ac540821d14f6097c53780af14fe0704bc18a42815f087453d806b150219f453b86590c0a02bc4778a74815f29dc30280af0b0229c43a0821d00d60cb43c0460584be29bc10e8a7b00d62a0433e8a770dde092c94f8a71127e28dc2ca8a750bcb0ed40bb40af843a29ec0358a81015e5cb212fca7700d655fc5404231a75e083a10ec21d0e7629fc11885e514e108c6118821d22065b9432886433072181412f86c5285d181627086931036177c139421d84621a4c0358a810efa29fc2f28a712772113c3bf9195283208741258a6f064e1bdc37783ab0d161d5c44e890e8bcb0e3c53b806b15021bdca0f423184620e3e3bf824a84631df453f86ef00d62a0452184e50efa29fc1188a790d0617643308a770bca29c42c08c4d2f1e1d0c45a8a75074a1ef42d58561043a0884991861d14de5e041c745e58cd2568c9dd89de84631dfc1258231117e1e14b52423194ee01ac540976714ea166492093870d160c9c53b806b15021dfc125928d14e2113cbd9860883d307040908a4280d701ac3ba824a80d701ac3bb8a7a80d708c453a806b0b3629da035c77114fe08c453a806b14ee4a3494f8a7080d71dc453f86ef0b6e1d4c38a81e9046229d439e8a73014a19fc4c08a7128c629e452187090d2e17943b48a770b3e29bc8b695c300d61d2c37645e58ee229fc539823114ea260453c869714ee167c8d18a6e846308c42d685b708af15844a742318eee1dc453b929f14e229fc2c08a7b0cb61d4c4ee8a6f2a2e0c9c34082c30eea092c8a381e98496183430781e90bca0c9a0f4c60d1502092c3078a790e121a5c302873d04fa21dc33881e903da4a54a6483ef14e2029414484570462014ca2b48778496183c53c860d15021c2434b82c314865dac10f865d14fe54644ed88b490c32a840528ad290674cac52f460b8c1655ec302483180f2145a14ac29505b920be11089d290530c9c53e8b08900b55049ae48018d820a52170c0d70d26439211ad125046a0b841a74287897a0a1c744470f8ea61c3a284c55b0a11167e2cf8b228fcb3a3457947dd88465c8225ed2a508b110de360843688fb12f423e47d7800634da3ead3f914c51ed61d4931c8c671c4431947b382ba252227dc58509f51abe07386ae8f0705644a9441f883e25423b6c65112810bfe39f82fe8acb13fc2b242fb85f600ac08894e28ed71c04a9447678ca64e7a381c7030ed51d8e1dd937e8d3f000c7f74481a40a1202322c04525c911f607687b484b3096423e44858cd212122e5d2f5294516ee37386eb0dc613fc63d834c8a6f13fc4ab453592d236da295cdcb1a6606746b1450582d25362257c58d07ea4a74337938503b512b633b873d219a50ec2d785cb2c6d07862d6869e835f000c6778d030b86334c0cb8d228007000caa295210cee06bc0f0825b04c6) (q (ReplayFast.packedGroup 6 0x4c5c0d08472822b00e40bf8035021e574c13595e10dea06c40d680db01d606dc02285cf0ba6051c1038d751afa080c21494cf2112148c6aa9447022a146a103d5d32bc21bd40d885cf0ba60924103820303fe36bc6ce85df0a4109262e191871a32051c01c8035021e574c13595e10dea06c40d680db01d603e40db80450ba609249bb836f0852533c84487930a4e359c38d840f082635c434c85fb07a20c8a1b7c5cf0ba636fc98b85bb0a350926022852320ce36fc6d49317078a371a0dbc1b71a5e3494696817f1a5234c498b83c51a6506de0c081831bca37746f18de1262e0f146f3410f8072170c2e785d3035a03e407580db2bc21bd40d8826b2ba6043c12481b71a72060c6f642499da2060c6ea41b7808a591ca12820314322dc40db8d531bb200d4214843d299e4c5c291847f26ee066c6b741b7808a591ca12820316e2461c50c80330306119476a824909223b34b76840e821f00e42e185d3035a03e407580db2bc21bd40d8826b2ba65e04a63812f03c206dc0878686836f34e40c08e0e821f00b40878dad040608b40db410f800e00cc0c08f611f0a080c0a58429299e148c08741e19f0206046ea41b7821e35bc0c78d80821f001c019818108ca3e147748a31029610a41f340398b86173c0d680eb2bc21bd40d8826b2ba600e4827810f2f02531c930410f8b86173c81f8b7120d24c5c1e2847e8073170c2e785d3007206b407c80eb01b6578437a81b104d6574c0db810f2f020784291836f1d8a41dc8228e5720e640bc01a8147008a080c833436faba609ac0d680eb0b9e0dbc0d083c51c810dbe0d08e4885131c4c9e0834c83c34ddc0f081a1033e37ea0f0cf29033a395a087c1af05120ad426081e1025e043c016945708250a260f094c707c907866bb8dc91d5506de2e185cf0ba600e41b781ad01f203acaf086f5036209acae981e105121d0c6bb8eab0bfe080c0db9323056906de2e781b70ba6375c2e184c12646118435593be88c310a43eb80451a9648e423081971afd1d0e2e185cf0ba600e41b781ad01f203acaf095d3298e04bc016844f09821aac11684128d57170c2e78699098a194c34f846f2dd61e0234fd1db0785113e57782b48513124434f94c701320ad20f0c5cf0ba603e40759781262e57cc6d880db0bfe078435293e50d46418472790650406011447a41e1a0021e0201cc5c300721bd413581752aee01868d18a3b134900e63b885c30b9e174c0d680f901d6036caf086f5036209acae98289298e04bc0f0802d0072018422786ab030257ec1cf81971a611aaea6386ab1a5206746aa46aba98e036c01986ab1db637bc7728ee30406011424b814b08ca5792355c7430d5606747054743a4ea3db2355c4650a5220c40b6444f800e113c7c28d811f023d84774814b006611942148203224e0f9eaf183e71ef9113e0c092751b85018634380eb00c238140ce8edc80c306040cb8d2e8073531c01c904f1eca064c78b4039a98e1aac086873d2bf61c341cf851120d2018422790651b8241847279055040600e40a596948e5b38340ce8ee6851357ec144436f8eea0dba36dcdbd03063ae2351c7f9205110f68348ebf0306370a1b7c77b0e0e06b407c80eb04d60dbca63812f021e4aa46f5856d1fbe192432785c30a9a10f21b7c26b035a0dbc07c80eb0ba6173c2e1877f2f22346438383d128ce461caf0817502e64fac870809d0a42176c4a285bb0caa104c1dd86a28bff052c0a38ed28a6f55dc46c436f835a03e407595e10dea06c413595d30b9e0a242e18b710ba6148428d894502e205acbc882b50746177ca6d426b8b9e09aa1afc641262109ae2e1826b035a03e407595e10dea06c41b7835f0db6421c324864f0e7a60e421ec4c5056a34721afcb710ef60a2417b838d065e57ec39f95e1292e46fc1af82b50982542c1ed841285130e7c29a40ff8fae0a240c780fe851335fc3aa8e8284d7170c37a836f087a15b40d680f901d6036caf081b12ba61cb4abb817507020e0c1c297811a321bd43ba85cf292e1dec8df83a300da50bc97f825704d625f429b982305125d3c42287428513235414485ff0e870ad4a128743185e428484b90a51e72081400047438fda244c7668fcb0336060c69c472d8dea0dbcbc0872d0b9e148221ec1752ba61bd41b795e1036206b4395843c8e832bac2c28578887b432407c8741065e0cc4bc0877f0e0e57843a185c30b9e1cb4a4e91871a8e1d5c21e84750fca1fe66d281831d491d5e68c835e8e87432407580f90e820cbc1988d190efe1c1caf085c30e5a52748c3835f087a130423a87e519b231723a0c175287a435c11f88fc86f308cc3a09578816302c41bc474184665274aad958301e206b40ae87cd2a7e53841c38741069e1b8ca614741aa6e023c0da89068dbf080c0fc900e802f1b7c00b8c4a8e531bb428587308e432b8c82146df8b4e05b2355c04724ad18267fa8fe7224e3c0a116c02500561c4c116457187861a84b2b834f071e3c222adc55b0ae2321a302c3b10dbd15c62b8877d0d2115c63bd8c89190a1bdc2b8824d180a10fa2b8cc8913461c3a2adc2970ae21a44406816d19120ad42c3855b19021bf41d894ab2895156e2c3865b0cfa0ec4a258283115a2ddc85891670d96156c8168c028ae320340b68c89056a1df43bf82c7190a197c37b86ef0762) (ReplayFast.packedGroup 6 0xef497d83010eee16dc3b887750e7a16f42e085af0ec216b43b283d1009e44d48c381732742021c047858908c2026c15b820b05ca01f4207872f024a446c2888483007e0dd2092c07d04fa49544478fe92d82275495e83290b9a5f7c6ef81250f4a1eac3d787eb280238722e6ce5b1c56394c9278de6865349542e68e8f024a1e943d083288b9b066c73692891df2493c7754589944a19e4447446185ba1cbc2308966809f1d84027452589420bc41de85b70e7a1494a1186970e12072488785bd07a201b49f591350caa0c7c2bac5e10a4114961de84a109e2235429287610b5a255c984452591aa57e489a8319134913c6b1f83bd0392564c18f85b70b7a1d84984806d0a421784b7744a1877a0bc41c9938f0e7a12844b292fc89430a7c47d8151273512760c981971bf5124e725818f1e3111ce0018e2288c705a42c28f5088c31d044144375985e0f9c557858115290bce4148d0b0ae90b4e16982f315b62b14abf8a9085e70b4c5628aa1088e2a44938873d0eee1dd45698861003a37fc2d7817502de0bcc1938681044a55bc03588d10932166c4338cf1229d0bce3bb90f910c10b4e169858115060bcc3bb877500e22a7400e86ef2a3222b41ba86110b2a1d6a179c2d30b020bcc55142d395322a2432f83a908c22b1c0bd832705a61dfc00e86f70dde54648cd97d3115a2afc34490b1154e4e1c8d8829685a72b1c54c865f15820f9c3c0820f0bde0dcc35088bf00d608bc3c287450d96558499c81cf0ce22afc306980517ae074c15c82d304ea534c15844618eee2b041f385af0d3a127222fc4292a7511763cd953887cf2a640528ac0879b029456a436f8d421f521afc63113b90c868df8707268e1cc217cc6b70d7a195213fc0510a4a0c8208fc141023d093e2e085d50d7e13a4127931b029a585c135c73f24e603bc8e082e0849f13cc27881dc8493543c04a862d0a9508fe39f83ed047e00c2121d6ab03bb0d8c1b2805081f3056cae987530246093c07c83550792202485894d10ea61fba07cc6f706aa03e494c832681f30d543a98123049e092403581dd065e445c07880f901d60d7c1218319246a0e82121c24900d61c543a997272dea0f243c08a9114aa5bac11093e10d062b320eec3550ea6048c127824900d6056c38a826b01d61b4c0ee86330742548480f96f5079236ec5488acd14aa090c34193e084d7048c0ad82ad299a0cd40f7826b0baa1e0434a861f0d9109aea6682ad01e209ac2e185cc84d70c641d087372b59093e3a98123049e1bdc38a835504d6432419396ff118e1e241e682bb058658a415c827f10520934569427f8efa295411987cd2e1d09ae127815b0dee1c541aa929907920c9c40490b12c52123ca689199072e2b4c56681ef2451093e3a9835502465bd2124d4132dea2a420eed3390f824c4a091c3b102463b2c124836715b20e941aa89552c5a4e440ee8adb14ae208437792eb11721e241e782b905925d2c56a4249874a01ac765873f05ee048c1d896290e0e525c04f91bf0efe0774a04948715b6285c27b8ad515622b3c55e86f30ed65fca0eec15b0d42574c88b80eb22bd048e1d68326823f011c01a811e801f109400741058aca00e2081c15b04d50046008815b029e357c0aa8d3b040e355418083031ac2356412e95772a9d00462e7814f1aba056c6af82071aaa004402480451ab6349c52082a7078a358a008c24902ba053c6b581551a7635b46ae85d51ad2039c214815b1abe080c01a8cc51986081c6aa813f010255248e48791299e1e4c3cb87ab107a148c37d87190e36048c6b88011020604142e188971ade461c2938d67081e55a424885eb0bfa135c26d8d5b08c6117435381dd04fe18fa124c14f027e055469d815b1abe35740ae8d6b0baa35a421480e7010235b46b08203006a081c6aa8301060635641248791299e1e4c41e85230e3635c42e18d6f230e149c6b3840f0922135c22f85df1ac90926663804b009201146b38d5b1a4e52844738820840f081c0c982490baa170c6ea4249840e06440c98107031e011c2e7816302b605540ae807f0b86354c5b88dd91b7234e46e5829d1b5a080c0739524840f173c0a7815b02aa057409f807f1a7635ac6af82071ada50b43d587ad1086201c12485c31ade06642c48d630f6e1b646b8829d1aba080c2ea8d6917261c546ae8035099610a422f80e7132e35948e485270092359c6ad9357049d092669385c304910a7690c93b729de0a7433594948493063c0cb8d6e840f35b40bf8d3a836f125c2498e5283070be4b8941478b4215e208acb9d018e31fa087c115094100e60d680eb0b86043c01c9781298e1d0c2b18115833e06840cc8dee807300e40d680f92bc21bd40d8826b2ba604540a38d4d1b6a369c0bf8d7b0db64c5c1e28dc4828f06040c18eb91cfe3a9c7599317078a3b0208ac10f0072173c2e981ad01d6036caf086f5036209acae981b7022a06040c18465028e081c7408ebb1d524c5c1e28ec2840f00cc24b8045029610a4a1595e31076080c0fc81ff0f323a8c74e80890482528208ac10f2ba609acaf086f5036206b406d80eb007206dc2e981151a8a081c0cb8d3c840f353c0a58d4304060114103852320ce06846a4931727c9081e9bb819d1a750456ae9826b2bc21bd40d881ad01d600e408781b70b9e04540a3cd771b62))) (q (ReplayFast.packedGroup 6 0x33402881dd03e6079490e834f1dfa271c333944d269e3e943a686572dbe3f0484a80af91ee47f2049d1f1006202460e4959080df1a8426189432b220c7c3a84061a3e2104a027c1752876532c9d595ef017602f452e88fb0052024c048807d0b660f0c35094a90d3e104a026c00d0d220dc40ba83a906761cec2db866d0966059c01d94cb27565b1430e8a090d4216ca01dc70b16e1008637787390c56224ca8c40138b022772006c00d004200ec00985c30ed205d40b3803f87523d1a009c03f004200ec3bb87750752004c11296392e120b0c8f481ab11721bbc4cf8ef7217621e45e590dd1889004e3bb8021007600fcb1f8167075200340ba85b70eea1cf4026865900462e1c377899f2a32251c96c8b45116622dc45c8ae50dae234442b87bf0f12004c5bb83c9079616d4101804f0b0e243c5b1404f82ce000c7c38e0d2d863e0c2d285550f1901361d481ab2d461bbc2c2835f10f100fe01d80210eee1dc43ba873d007e58fc026804f173223444cf8b4a809f58e41619613133e23445ee404d8eee1dc40268b7f2f52324a026c00d02ea059c3b8962f0eee16dc026804f044a58e45758455085e0b0c2cd84ad233a313a027cb7317124a7c2cd8b670b063e1a026c00d02ea059c2db87710b4a1ff47c38f711712160c1d0839f21ba2d9a01fc03b00420ea401f403b80421c3400687770b6e1dc43ba803b184e308c02680ab0b160f04b1f8bf12c8a16542de85ad17fe302c2a88c150892297c42f88752e82013c545404d804200343b8803b0eee308c2db873d04fa0eb4161803f02ea154402688d10aca0e7c01c8f44809b302c0ba8551182a166c4bd95f71ec100fe00687710b861da40ba85511e8d00ee010800d0b6e1dd401f804d00261c3401d80ab0b160f044b9964502ea118c6018beb17ee304c4c08a8b139a55f41f58ec8809b00fc010800d0eee301c00687770b6e05d43e78c110b0a166cbd08462807f008400687770ee21cf42d6803f11a215941cf803902ea1f3c7a2403f801a16b4b1f80ab00421dd401dc659050659fc2c2880b0f0a558a010c0210b5a1c342db873d0ac2234407e9322804300343bb87710eea126401d803f00422b5c5698ac52c7a183c2cd884d009a2aba010c00d007600fc0ba84990eee1dc43ba806128be01bc3b483c1064e00849b4816f0b3643f47b882d321ba0e82037c3a90e1a59144ab81d300de44343a78aad155622b47df406f95862b044c08aa680c30ea4386839f00d6260c4388061064e0f047b4816f15862b04ba09645154d018637982e90e020dec010403f8ee21ddc3ba85b7001a126401d803f15a6004c5668ac52c7a13e43dd804d10c22abc9508327009f4c7cabe404d801a05d43bb85b70ee216bcb1f8f87064e0b4c16184ad237900fe1d4803f0b5e1a74b1f8327044a0a3c0d58ac102de13e43dd97b50c5e442a01fc03f03562aac3778ac107521d3c27c96e1115a5da201fc03f06d22a542cf83e6807f00fc3778aad0b3e2b0a01fc65907521844bf98327116a22b41e088690e9e2a9c0578abf0cfe249a01dc00d09321c343bb85b70ee21dd45488a8f151a1bbc009803b15161a5c01f8a8506d22a0c98f957d0c160c9c0e980c7075a0b0c14589790fcd00fe01d800d0ee22a443ba8a8f0dde1ddc54685af2c7e2a2405587bb2cc60b0c54184ad074246ea01dc00d0ee22a443ba8a8f0dde1ccc46e8777151a236c33d89810c1e2a14a3185af0d3a291402684ad05a500865608021158500363b885b7077a00341aa803b007e508c2de873d213a28944d281ed12ca1dcc34b83630a4100fe3b883bd001a0d5401d89a5213a0bdc386873d009e1d9401f809b11aa13c49c7403f85ee0e34088803f27425b4c95a927902a60e8a027c771077a00341aa803b134a4274386963f2bf600fe9bb807f21c500ee4d2909d0e7a5a3c2d6813b144a570ca1191a32bf656dc9f5806111aa19048ae820b04ea223a00dd1d30ac601bc707400d80360bc41de800d0b86508c39e870d28be25ccafd803b29c6009c888403b85e25304c11401b801a170c3bb87710eea25cc8d195fb2b6e190437a96292bee0e8c030909d134a45740dc400d824a0ef40069423007e00ecb1f801b04661c344d291a311aa1904027820b21c5013eb07915d04e9006e027800d8b8216f401f803b077a16dc09285ad1f7238547da8faf1f6e03840cd84291de24ddc0a68081027e3a2c8ae961b1b1211943d88043001a3ecc7d883d30035049601f803b077a4e6a01fc03b077a083409285af0b5a21bc955803e824b0494afd420dac7e4e44b47803b0b5e5b2c94d403fadd23eba01dc03f0eea539c17b89650076035c94d938e807700fc3b882f7077a0e3401f87750eee0adc8ea83bd00761d948af85ad0b7a259417b870d29ce19e48658d35041a055c19490e303da0d8e386873d25b65b742ed93f929660f441eb8030865316dc29042b780760bdc1de823307261c343b2873d206e0f44b69403b807e013c3ba83bd2152193432094232c7e57ec17b870d05f6539ca7281732aee023ca7196c929aa00ea027c03f2b6e1dc41d1403f807e12840278125ac7e2594955409b85e20492027c03f0a4a0bc41de87770b6e1dc439e804f01360496512832481370ef4a1187770eea42a41b186412185013eb1f92fb08c100fe29284a105e2) (q (ReplayFast.packedGroup 6 0x28d42db80a70022365c2c18cac802317542e195d52c5200e46d38dad1b4636a400884d109a60d5c84441b9967a06ac164948b18aa5dfc0dc41cdaf062cf40d582c9072e27dca45970718aa06e605390af2baa36920a3c0830ef60034656877b01060034614877d03560ea42db8147167a544c011809f02ea2b44090880318aa1e1ca5c81251931051e3be877b0356020c0c4809e810706e43be877b010606ac0a382c90762204c5fc41b987621df43bd80830356051c164867d180a0f2c407880910d242c48b197bb2b42132c2ca86ff18ce32142bd8468828f06e421a874d028e1df43bd8083035619f45818a53039a2c5c0f68ae92aea168459541ed8e2e2c3c59595a10b4243c433941cd876216a45fc9575118623144638ae910ea1f1c3c4939107760bdc4ea83cb0792058c59982b906aa069c0d280bf02620ab41a681d30e26455459041b987561df43bd8083035619f40dc81cd04424f841e541cd828e020c3bd957f165506e6abf81470efa1dec04181ab05922caa0cdc5a70b42156a0c4c2c9105d051e006877d0ef6020c0d581210b6e544c125867d246e0e640a385050312304c1748c331382518464284690b525d9c6334189ab4255fc2d088bf0c722fba0a3d23707321dec53380838b6e40040a385b70e9a020c126930f03122bf43be85b70e9a020c9878147049a062457c8b01148a5c8c45f91890ce60f7457b41898efa0134041877d049a062433e86f72afe15e4a274189810609340a38189031b55fc526418983120eaca6888c70f1222fc86888c310ea19f42db874d010609340a386f70e760cec4688093031a247448c8b1d1d5e4c74a2786d1059a0b2c2da9833081106362db874d01064c3c1d594d1118a1f1c45f90d1118621d4006824d028e1bdc638818d1d5e10041fe8c710cfa0eac23b843f12424c74a278377034a0bac16682cb0456455a049c8d1217a1a6c85585010a0655f43ea8092831b020c1268147164d0626041824d028e1cec306860f2812293c4688b1d18e22c9a041c1b901061df40cd804d03123062041c1b90b6e020c1d886f106b614344ce82c30c1a183c0e6818c810707b43be808283db0e740dcc1470efa16dc3bd9783076206e20f0d487087d06e60dc94d1118e1e244d1874d2cfe0d2c56e41b995e230642d08b2883131684608414784821bdc3be81890372051c57381e103da520c3638b8483db1a2c4df868916de5d9c4dc8b7a83c306e43bc8326828f051c0dc86f70d8e02aa0dcc14703121bdc3be873b03720ec40f681f317f641045fc88c31182231c43a88490f120f241aa88d1180e0784545877d117a100c38d8597182107ce0c4877d009907b60c4877d009a06e439d88d1028e06243be86a1076206e437b800d0e76301c3489387118222fc46288c7109246243e38789151a0f241aa81e10f9e069c05f8c1105222fb44f693bf0445078617790bd2156595c27b93b2837306e40a381890efa0ec40cd919906b649220dcc14703121df40cd804d0dee2a2ca04860d2f2e227485895a51821066e0268ba6828f06243be85b7028e066c4aa89d517a630642d08c9c833724c40dc8b4706b60ec4924819a837324c412086f7216a1a2c0dc419b8dee5bfc9c385a11709051e3be85b7033624c412086830dee06e460c8147289d06e640b944e83371df43bd895521921d34120834a831b5f5405541898dee3012092c7132f1a0f6407e40ff8e2e0b7205ed541065e0cac46b8052817715a463485a118fd02e616d8e3d050102be39f82f70722191c326865321ca1312048cac3242e2b5a03ec00d0f0101be955800280b74aac70c83811c2d008e035807d02d216dc006802300de5e0c5f2980d0cb2016c45688b723661efc82c8187107e2f1a011c00d00d605a45d681750752008c5f28121176a160c42c80031ea21ee401c818902aa053c05080fe810701f4abf867d00fa16840358169001a0ec4ad088bf118a231c8c487c70f12460433988eb0262020c5d58121173d020e2db800d00de1decb4983c916960d54199407d80d616dc0068bd11796024445f80830f0a2e8c037877b179e01f4a25409187622fe4bdd9199176e1c3cbb38bc881070dc40ba806b02ce00345e883b11796230c45f88c5118e20d443490d10f0a1f1c3c497c30f6a5c2486283cb0c6208a417382ed168a2f3c15c877b0242092c5d885b50cea1cec5e883b112e225b44cd8bbf140a02e40d38bb7017e5d3c35082612de61f540f5892c80fb161c3ec8bb080df5e0c3c0404fa3322fe464e976718c9013600687150f021cec1b8804d2f1a234438983fb01f9013600685b7075201340278ad5039a01aa027c00d133e2f7cabf8bca809b003438a87810b6e0cec0269451291501360068781049a020c0b3869106e205d439d85b7009a0474512804f00de170c2ea95d51f0e07847b88d811ec20c7c2328f59048a2c32037c00d06e21e0439d824d009a0474512804f01061a440ba833b0b6e01f44bd81370b8201ba041c371096501f61b883a907860b747d18b972afe15e2037c12b0d4201cc05d807d01060b947d2806f23e212e411b803080df01f4248812b0e7628940379509015e02440c640af8832020c03e812b025a03541f480312b2206d418f831d138e5b7c7e08efd201602ba05dc0730d421244095812d0e762894177809300de) (ReplayFast.packedGroup 6 0x99e67e8495199909366c58a2524b60c4c044c28f02c2063c6b9846500220514214852309fe15644288a310f32460c0448541048207ce50383a282c33b640c08d5680df004406b806f02c22e242c192a316cd058606b806f0b0a161c9518b6280df004406b85c10b8616b42d580190b2a01bc0b28e2303e6496c9ed8543144a0b440b084951fc505860088b6d16e62dd40b4816083e7004400c85c30b5601bc711816501ae17042d6859502c605d40f98543144a4574b808e911d2612545b68b7316ea4cec5a141f3802205d400c85c30b5601bc11440d78022170c2d5801901ae01bc0f98e22845324ec39741f3802216ac00c80d700de170c2d68595018e07cc0b1816702d2496c6358c6917ee4d84b8088bf14422eda0f9c0110032035c2e182811ea106a6397893b02e9059668c81ae81af00442e085c30b7a16ac00c85950a4607cc1d2824d26c223143e3826701ae05940b1931722ba54fc0d38fe9018e0304617845b23fe3f0a0b2c0110b56035c9f185950032170c2e081f3049a4d8446287c704ce16f42918165018e4a8c6174165a6c223143e383a51c0206a47108165028a10a442740d7802207cc2e085c30b5a16ac00c85950502362c01d83c30e7e0df4389828b018e0a3c06b807904510a3e70081811a550a2e0088c2f0a22120a140d48702e9099e1d28cff04ce0a041688a2506250a0698b8fc084cf02fc9f181a70302364a126c24d002216b465785832546315a126c5ad0b0a161c9518c4a848f00445058585147108a638984ff04cd07ce00885c3003207cc1148247075a27fa123c0110b8600640ba82472f0e0eb425e42478022170c00c95831a7d08a600885ab03e6479c2e185ad003208a447d8d1902ea55dc8c3810b006208ac00882dd00fa4e4c97d8705255108ae35d86c127f108a6512873f045107ce00885c30b5a16ac00c822b03e508de7588dde84570044114873f2e0208dc512828722ba53d2114c1751ef627fc67d8a2483e717042e185bd0a4607cc2c28587254626ac4d3822883e700442d585c304560ee42e085bd0b5a00642ca852303e608dc47d82472a7e3a3c01a8fab0451091e47d84bd1f7a446c123807f093d091e88d83e4846f1cfc9f180d725564bf46c588cb00f2163c1c9422b802217042e185bd0b5a148c1158a39147a08a2115c5ad0b82170c2de85230b0a283c5058229875a3e8c77a8fcd1f9e0afc160814520cd0896001925a84470bdc1dd834c841b051426a41f5952a029455541f380220f0c2a881751412170c7ba41ed8226575a0f4cf851daa05f46ec41e19e7a360c0c08f90839b0bbc3899836837308848ef41b790261d620c4c6630f95051e0f48a46824b129c155412180da27ac402404d809a2af207fcfcb036e395424d906e814f00441d1409f8bb21a0c3de40938b7e597c19640838a424d3cb2e404d8382292a011caa30382291a008c00d0efa020c00880ff0046013461240238106027c05380ff002216dc00680930312500c090802317e604946068083013e003407f85b710ba05d460b859b0b06051a092c0ff0249008e0068083013e004407f80a7012606243be8022824b05d40924023933e008a0c4cb07133e2bd20a3cf510b865922049c0a701060034126873b01fe2344592809f160e0ea419d80110efa16dc336900128a22c4432d8147172e024c59a860f03122c6422284cd066d06260068b11164a2c1c0b386a1165e05d421f96c50e9e160c01d87b92ca9051e1d4963907962bb4407809310d2580c59a40a78106027c0a385b7200219b418082c90cba03fc0088083001a1cec19d945103122fcc05381b9101e59fc05580931516580c444888722b21f7cb4081f5048d051e12080ff0b6e0e7480040ff8106027c3be800d01fe32a40b4814681ff03fc00681cd290e0ad207fd29f01fd073639d877d0106027c21a8399072e0cec07f800d039a0b242db81e103da07cc2c987c483e7531cb4f911d021605cc853809512cd07b6bc0846e83c31cec3be8083013e10d43a68399072e0cec07f800d039a0b242db851b2f1a16cc0f085d508de574488841e183e603120a3c0ff067610d41cb83990b6e003439d83f5253e4a8ca758521269e16cc15a8146839b16dc0068b2f02d20fd494f92a329d614849a7843f0b66051eabb965d1ea503fe041809f086a0e5c1cc874d0efa00343bd814701fe2c4459781cd2cfe0d2c57641cd901646240f0867281ff020c04f8435072e00341cc81470e9a00443be85b70ef60b24bbf81cd01fe2ed41ad83cf101e0d2c5b4868114c103fe053858301fd0736041809f086a0e5c006814700222f44164835b079e203c62581b990d21f8432e80a72c4a091c31b8974828f020c04f843507321df40068b3b18a232a40b49389290e1a4207fcd972baa36aa008c77d0ef606ac00680830b6e051cbc18b3d05920cec39d809f039a06e43a680112a425dfc0f681f301fe21b4b4f90d30aba3ea44b3807925a503febc1886301fe164a0f9d5210bae576c2388863052a0a7a0f6c5b7028e5e0c008881508dd00463bd800d0efa16dc04181472f06027c0d581cd03721d3459e82c906761cec0088c552d4207b42e195d50072053c0aa844f284907b60d5800d167a0b242db81ed10c63a24b4f810b144a4acc2e0853683db429c28b4011849606ac0068b3d0592))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc0cb8f5080ab174c0828c8907b232b437d82670dde0f74127860d04ee2e2c06f8b2f2d4a229c45a88b3115a21d442b90f30f861c7c36283550d2a01541d283a90b76305c9c892790b6e27c428d40558d2a068c151939100aa49e4651816303a602fc2f98527034d068e60b885d1101037e13b8b8b020a32241ec8cad07ba093c30686a50df6099c3778a0b141e090416a8307116622b445c88570f861e2438e97970e3e15542ab8bd106ba58b460b885d07520f2ca1080df034e14a40d1430787b232b413393992f3a15fc62584ed07ea242c2444277820a32241ec8cad07ba093c30686fb04ce1bbc1838b2f0cd609dc9cc979d0afe312c86e83f500720554290427784ce1bbc45988ad1172215c87987892f2e1c7cb84962717a20d5460b82b9072a581c119935d2a7e09da127c2670dde0f7c45688b921e61e241f48b8b075a589c1839709218e0f2415c8b2f182e2f441aa83952c0e093c9ae953f26810fa61ef88b504ce4a54b8b881d18960f840de85870fc62cbc2ea811687bf099cbce964a87bb01f41ecc1052bc2099c2b6877f1952196438383d90b1a0f7430683e518f60f7c5c596db280e59fa1f2c6430c9e4814bdb982b09150f7e2c687070ada3224030929f0b7e0fd42d9852108ea0c7cb2e43ddaf225abc08143d99912099c625858705062e2c2db87070ada059463d83d900c3403403043d98b860f6479a8f2f1e710f661ec90a10a5a42421eccf2f2641041608284ff00320f64c1481ad01d623449d88d19281a21746358cf31996125c67643d980321592082c019020904ee17787070a2248b2016c02d004a04ec5b24017802e0b1a1ebc56d10da146a1e8c23925f90f3e04a8173021616dc25e425d84ba029a1d1c0452921057e220815f00a10e86512925a81234e747e3401180220242179c01105e502ee00880ba85a700441694115802204521cfc01110c10e76008894a8733004421343978022154201ec01100790b1e00882c6871b0044713431180220c421bdc01107190dde0088d0a803b004400e4375802230ba1b8c01115d50da6008926a80fb004403e43638022288a1afc01107410d5e0088b8886a300445a5434b80222b5a19dc011192d0cde0088ac48667004452a432d80222aea195c01115210ca60088acc863b004455742ed80222a82175c01115a50b960088caa85b7004456d42cd80222e62165c01119810b060088b72857f00445ce42b7802232e2158c01119250ab60088c76855700445ca4295802231fa148c01118ad0a2e0088cbe850300446114267802232ba12ac011194d09360088cb2848f004451341fd80222f920f9c011179d07ae0088c4e835f00445f8413d80222ce2086c011073d036e215842d0841034ea7981e501d201440f593e31046023409e921500d20f7c20340b59f8e3ef40cc8f4481130f0c34a822f065e0ac203ac331029a4d72037cf2b1e52022403a8ef5016a5e0408589f12e06446c18f8f1530563c140378f24816b461c57080f1011e445c883941d16c9022677a8f2b011200342e98f27052e152c9918aef02ee13fc40883f7016a16841628ac3278603e438d8f14816b00447948f2b158e2b6c2b985811dc22a8ca9f89f128365802044c5d51de90206006829680eb33840878ee1287606046b1406f83fe00dc6fb80e11e56125c2b18ef5008a174c2db8f271e52052c21495e308b61194aad852a805716dc7c34019802200642d585c3050201d49f18081005601bc4fe8109052101be008806f05025c6c2e185ab00ea4f8c04085c105021654126850713c500ae00885ab00ea4f8c040802500560a042e085c30b7a00642918e011e9a3d3c02280e1011227f473c80b5006a0524ae59067040607f47a189bb1e7902262de85c305023d3c2e08f4d0b5601d49f18081004a148c08480891e8a004476c81451c02038402280b507460f8c1348f3d006e447a044c10d0212141ca88407580220204140806f0b82170c2de85ad0b5600642ca803b1b1639f4084807524b60c4c097808880eb009406991d901b6000c0978d870212362c2918161008e05140d78d731e9a00cc833820303ee3d0c03a8f3e835f04240018161025e05a40c081911b2636341538d8503ee0514023810d0a46419c095897d048e25b460c8a008103004414085c30b5600640d793e300060204097cce503023322040c0110b2a0a0400c85ab035e4f8c01d84ff0b86362c03782550a82281c097808100f2034ca84802908221a6c829801103e6362a12ac0110b7a165414080190b5606bc9f1803b144a0a2a0d7c011050201bc2e085c30b7a16ac00c8595035e093412a925b1c4614f42a28543144a4f6c16889fd13fe0cc49fa83a304d23d447f193e702d212545db42558022165412682670a82150c29d831304aa05fc9078291140e5c6a148d0d91c2d09562918f4f0bee3b64214814504aa156442a8f4500223b64a958a072dc60e8c1a882691e7909560088ed9028a3eac4fe920f006a4fd4a6783a304c609a412a83e284cf00442ca824d0a46099c7008f4b1e9a3d3c2fb8495185e116c51891ff1db205245128e7884cf16541268267051713fc687426782fe05a40b38a2524be4e445fb424d8e7e484c67f8ce504ce059c0b48bf6835f004414085c10b8616f42d580190b2a00ec73e824d035e484c9178c2f19fe) (ReplayFast.packedGroup 6 0x1542c087d9154500863bf8013861e02c4059957f154e0c3c0bd80b307560a343a984b3031a004c16a869501660c3c2d4970b02c605ec37b89f91182215c1d5973100420ba4035828d0ea602c4377822f04fa09049899339039e185403091390c1a1cdcaca871f27c65edca74835d23ee4b844e283e303a608642e08819300a0c4c16781850fb61e52058c0b10167003412f40b182f60634009830f07565cc414686f700420b9c174806b05fa19ac16a84e5022e16dc16282d32dca4734059843b2b3a0774b93861f0162049c1c642c5861e05ec1d586f70dde20b43148683268609c4bb382c485fb1d4c259417b861e00345354013801a0634009832714ce0c3c37b83a72ada0bf445f830f02f6197c50f830f074e0cae0c6898304934374035418d801a0c3c124818d14ad0926124830f1d960db445f877f04be55fc59f88af233212645539767157d0926330830f0966273c1b989dd04920b4a187c3c907420c3c3bf8a8c861f0704522830f014a04143ec83a0861f0e843ba8a93067612642d383cb2bc21bd4195877f151a17bc03582ef038229142e185b706d60c3c5448175127e041498f86772c6a24441f280b32a6231eca1c943b222e15c431043cb86d60e843ba8a9306560c3c30e877f0b2a2a34544893f253e04121b5c56d07410cee1d0877515260c3c195877f151a16ac2b3861d0e0a148c2f78a890b4216dc49f859107ca0412187c3a10eea2a4c19584cb09ca139c2718a8d067612642b387050bde083c03588c306d621a4398860d061d0cee1d0877515261394546867d0656137c19d8a828793003454943a1801a2a4c5448a8f0dee0cac37785a12b4a0af44609169148a215c1278104870702cc028433b946e2a22186c3f50bd21d2c28c404190ea21a4b40960303a60ae40204309930622fc9e891e521a90c1e52683330b02051a17acab905ea0c1c184877703550bd617a81ab06130c240068c9886130cec0658c8485eb1ddc64c82f505be317c19d956b19090bd65be877719320cec9b0878b19090b7e16f82f50b2a5774183c19b19310bd616f800d19320cec17a816d0b0e3214652867285eb19bc38b42df98120b7c64c85af18120b7cb1f8c9885bf1d4c0cd8bdb0675036e84a80db083e426a151c9c504ef0e04b0b427387a24aac1c9426787760c9a12fcad9158e097c55182db0cbe16044ee8a930dde598ca438abc84bf4a8c5638abd15b2148c16d826704be0fe403e425f84e622d412f4273959e0b6c56c86ef10ea09cc5589771117a5164551427385b6148c94f826795460a5c946425f95b20b6cb52826714ad004e16d825f00d643743468aa31526197c0098ac684bf099c55e8ad905b6097c30692a3154622ac56c86f9159e185403e425f85b613fc94a8aa3217622cc3f9825f27622a4a133cac705b6099c0358ad904e6183494a86d5154509ce1ad82db0df61bbcbcb88ab113e2a8c3f883f50b7e16342f481bd0e960c3408e93a484cf0b6c86e84a51545097e99c942f131601aa127c58d121d0926164857f049222d443482db0cb24a5494f860d2cda2ac2124c2db2d4a503c56c806b0ada097a11dc4470b02514c4d74235835206be56384ff157a140c2b6877f15aa0b6c2db806b0de6503c45a88b910561e240d7944106aa4adc29083e1252a2a8c235928b0996165430e8123079106be56a82db0c1a0b7c193940f116a21a443a86f309fe2af437586e70cb2185c567867b117a5ef435685f11562295c15c81d30d42235c338823b00a506a616d8ad90efe2b5432c856d0b6e146c28c811d035201aca6386f3281e22d445988690fe61c1ca4f8a93021a0ba4184830b06aa06f4398860d07de176c30b8625159e19ecbde86ad14ae0ae411a827283532b642db856d0a320b6c3bf8ad50cb206a4391930915260fd456382d313b906a62f18ad883472b64551877f079904160068bf3035e2fac0828bef09f62a0a082c1050efe2fb2082c00d17e606bc5f580cb1505037e17a951080c33a6cacb881c80ab2b1c01fc05504ce00fc28e8061003218749518c4b2646161c6818a251cc60924b08406184ce01842c38c4b1912015401f851d020a4c7c06f85c109de13ac26f8c6b056a103c7e38d050f8a3f940ba83810706100c7e983ad2d7a37a2082c26700c2161c6258055007e01f427680df8c3a4a7c2d940619912015401f851d04ce282c03085c10b663fac24880df029a04143bf8cad273222cc42486fb0d4a3fc474b81490262165468181510a363ee427b835d0e3614cc7fc91430d8a3e9a082c14d0a423fc46818ca900fa1c540a88fb91b9a5e441fa84291416283c62584d30f26177c0ff8f9081bf4bdc77f84b903523072030c055007e14747f88c8904ce3fdc30e82b50a4e138c2728fe3195201f414180611715028600183a1119500fe2b680550b6e174403e85bd0ac215bc06f803f0e7e04149bb80a1259214544f8953f25f6120caf69608814300fc39f81050346585cb6080a12f0e1714b4696ac83471cfc082826728760f3c22c80c5070a0ad40cf93b91dfe161c6254105853e3beca1d814d119500fe60b817510ba00fa06fc05504ce037c60b817510ba0f0cb6f897b1ea233941af82b50b0e50e462540df84ce1cfc06f8fc51f8e161c15a8c4b0cd2278449240df8e7e099c98b837f12f60ad49dc8c4b0b0e)) (q (ReplayFast.packedGroup 6 0x2cc458a8b1f0de60ba418587f51179011e2c6803d8b7e072494a821507ea19bc01e93a50a42140c2208059253a123407a85b8807b16fc0e4812b025a016425740158b6e005403e803d05020bac00c85e5002900f612a800d2afe0a2a00ac04904aa011c175804b002a15fc2c194a703d500561d8801502c60ac49f48a0d0556275401e404b802a058c15882ad001a0a2c2d1935904a901260ba8015802a011e006828a802b0ac42d3825501b2033c15886ff017e030400a83f7215605bc15581d326ca012442d4015817e036415880cf008e22fc8c48a5f088e01240e9801502dd012622381eb088618f406786990562012405f8c910ea6034c1e1804b22da0dc2069d39103de0a0467381b9287204f2023c04927020ac200ac0ed056213e437f852f0a6604cc09a81310bd6012405f8c91019e12441b181eb09be05ec02f883d10721f4c069801514be1e1c46293650eba0aac0f18637272206cc4518280802b0d8c123863d002a07540d982ab1146011a069c4290dfe0e8c06988330f9218d4949417b82f6033a060c255017e03b415884f9019e124402486ff06c6093401e8903118622fc462887523121f1c52f818d088e07ac26f80c10a6614bc44685f5026207ec21680d31ef205ee7c084b90b860c4a069c3a3034d030612a80bf056201241268903117e462452f844703d611344f988c310ea034c06094591141034e158939101a60a02060c2b107fa012448188c50f8e0d8c15581d703b205ec8ab80c1034d05ee02481a482df1a649e440ed80920ac437f88471092462446093650eba0aac31a939114be05bc14040d980920ac406c828102de324494840cf819e0ab206cc8e3073901263a983ab0091034eb2d82ea819f0ac434485a30dfe0ec43ae88bf2312033c14080d310ce0952069c44904a9033e34482b10b461bfc1d8875d118a1f1c9c882ab05d626a412a40bf82d20baa057c1110232404ca86834881571bdc37f82f480af0c0c714404b855643a41584049858a011e9c88280805b5a0c1098e9a8017607ca4e4009805a001c19a802d00120364003800b27520d047c6400b809200b400480d9000e002c02b804b054e3e340758821029e131c00685d50b9e148c0f7939105ce0ea4838907520f6011c100906c809300b400480d9000e02fc024903d066a41341e29079054e5f5a024c007001200b4024804b0ba63f92024c53908660d0419f89cd10dd011e89c81e7240100b612986d3000d00260248009005a03341698f9c805b012c0248009202e12ec0e28f5b015e00b480a8047076605bc4a6404781560ee485489a0805b02bc00683c28013001c1a080af038a001c19a83472a3a00240a680cf1d36011c0f7802c808f001c0a68047141e261406989a0808f011c024804b01da2a2c4c489910d0613e442540ed876e3dd496b816f12e1034e0b78bc4819f034c0668209000e071405783350012033c7c6814f2bc20142069c007038a02bc004814d005b53cc01680eb1a26511a067c14d01da0a6468994f3288e00b694180608013001c17e8539095612ec19a8347005a04e4069817b2e7e54740578309080e033c46a98091ef6002402b9031208e41e46e5900920fa091438d81bf25f2537c96b430985fa12aca1980070a72187217ec17b009641c4003833520920f1481c42e78092012c54595bf134102be0e29391015d0b4ea708006815f001c05783410da6094e0248f9c815f07140248253015e3e72129c0eb166e0342057c007066a02bc1698f8d0e7e03b4129966a85a7071402582d31fca03ac4ec917c85a7071417b876d072502be0e280af095642fc0258049202e0d0400340af838a3f1c0759391015d07160e28006859f11f403b41418286050475b42c585160ebc15542498c921944c034235854e5aacb2b8412846303c4a02420b8d4a01f20fac58500a9077600c8165089e289499141cf91be3bb20e2c0952349062e38983230a0e0444116930924c5004e0e2800d0316295c0c583b10026073c0a385a10cbe160436a93150efe0bd20e7c0130316051c2d0893f0daa2c7a0e2ca4d031700340e28013087e062c02a8b2509f205a42bb8787116e512c9cc8b3b0efe2cf20c5c3b126de1f440c5878723021dfc59441c58b0a161c01f8b0b00260ec458d88af118622fc43a878507ea4a54337929f0c1a2c4c45e8b272d0e270c595828d1ded062e0c58cf71655004e27f80210e2623449d881af1a32004c23b8ce880431c4c006856109fe16dc9919487298e153400c8020835f0d7c98480a683471614183418d826606920c2c0372d6105ee06c80ed0532082cb9f9504824f0bbcbdb935d2f6e0e32058d261093a1cb2052cf511c46065c7fb4061801a008600982db061e55fc19b4013831a004c38a80610922008400687d9034501c638a800d04690086030830f07560084038806b0bde0c242ce8ac080e30184248818d00e2437454e919107cd01c6187820f117e1e141d590d1218a018424880a5143e0c3c10788bf07560caa030c18d004201840388aab03ea17bc1244071861e01841d5802100e201ac2f782e90de6257caaa84990dfa5d9c5644071802615b40308021031a4374ab082d300e208c43a481c51591018601080130e2a063418780b10eea018456a88cd064e06a437381af0a06567403493488163003455840618eea) (q (ReplayFast.packedGroup 6 0xc9c1d7868b26c2230c3f48085014616cc11f810b0232146a051c2f704660e4c8c395770e7e1c4c2d593f706160634a7182fb0272028a042c1c5030e0bdc11983932aee435c39f824108b6076401485b302e61c4c042811106a60bec49e854f031a17f41b1928903aa089c215978726f6363212cc093041602be17b823307264e8400f873f030e096447c807681270bdc119839321ae0484135978101260254247817302ba046404d851a812709ac37a81212c520bdc11983932aee01ac0b190d7001a1cfc105809b04be061c0e28327015e5b344de809284d70bdc11983932aee0034090806b02c6435c39f826b0416026c12f8187038a0c9c1d789bd00de0444049d15d02e608241698a17154e0c74a788a9480df3f4c049806e84d70bdc119839321ae048439f943b012a05cc08581110416026c0c3826b0bae498c12c864b1252061c1db8f6f061901de32581870e7e50ec119928100ee0cec13a85df04250966119873f0516078c13941dbab0616dcac382332af21cfc0c381db04660b5412c81d50bbe0c2c036873f070e1bb411982d52a7e24a2090c233072a082c09082d507924c6cb038233072a44d439f886d2a810f260908395041608cc16a953f2c0d048610596070e7e069c115830b04660e5489a96070e7e55dc09043bd8e7e0cc4512931a876f15ac2b7828087675084002893918322572086c17502190eae7cf8efe82f305e492e43a9812606846f84315846e388a086c10d0629084621481610422061489395e308ca36421d1c1850c110c561d483a300c2531c86f85b7062a362a1d4c3a300c216dc4fe43a380c2170c08683a31ee2173c01c906902aa557a1d1c06107460e841d3c14f00710e8e03083a319d2381ca1d83a702aa173c29a43a78746123c70343a380c2064c01c814f02aa37d466f943b1ce10e860cb819d1dbd0abe0ae803884b7096ca798cbb278a0aba1cfc0190b650e760e08332862f15b430e406580ca0c5a1ccc5d502aa5edcae992ff2852232418f933087073b3c5b886f52bc206c40ad812686f716140b2437188fe173c7e9436d84061e42100c8350fd208040df83f7257e0d8a1b5d49907ea094a118c20b02610056118801486c7599c00a40c3818600521aec485002902260448014845708ac00a4117822e00521a3c6a52bed0bce35282f285f30be400a423f847e0052135c26b00290b861708014867f200400a433baf320052195c6a5073d0c8e35295d4861f5c5400a430d90f60052185c5e7002900a6014801486130e6400a43058c020052181d7cd00290bf635a801485d716c400a42798d4a09e2174c98700290b9eb78801485bb1d9c00a42d7a936005216ad70f00290b4e8418014858b172c00a42b1a71a0052156c43700290aae8fa80148533491400a428ba33e0052140c2d70029095639a801484a7440c00a424d89120052125d7b30029091eba58014848b1a945cb4243903a0052110cc210029087630d80148437492c00a4215a6a60052109d77d002908261f680148403180c00a41fbae9a00520f7c9df002907ae875801483cf5b9400a41e3ab0200520edd589002907669dc801483af53f400a41d5903600520e9c6a52725072626c8014838f1a941b841c5a3ee00520dfc615002906e63bf801483671b1400a41ab8d7e00520d3c6bb0029069635c801483471a5400a419b8d2600520c6c68f0029061e335801482f719a400a416f8cca00520afc6a505b9056635290a6827b0b5400a413589da0052099c4e1002904c62728014825b13cc00a412b8dde1bcc12540f58de21bbc1a840eda90e037e006804f171616842cd8b8081b30ef4069c2f706f5033e7888f61031e390a060c59d25e502fe1778242805319dc014409b8b9e14c2049c19f27d901f639f809a80cb140c06f404f8ea6066a025c21b02bd01260048e60805300a448b40158092012c00a800d009e2b5445688b70b0a05a48d987bf0a92061c64a811d0ac201662db93228093012c00a8b6b0096168400a8049153a45a40309487115e2ada027c04b002a10140248c508097013c03288bf001a012c654404f9906013c3ba8ca9002a2b0445788bf0f0a0162027c01503561bbc02788ad216201f2027c0150e8a197c027407d801a22bc6544065802a1e14560805980925702027c0491889012e1d8804e80930124025858d0b7e071c3a593a48097012402392a30b7e4a5410a83f50b1a24a4290856d0ade471c0ed806480934a7c94a8049009611042c6830c809716fc02481c7252a08541fa858d0e9614640ac83830a2d01262df9295042a011c02492a32d5216342df9295042a0fd4313804b269e0564236404b8b1a16fc94a821503a2009c1fa809300ca1ffc277910480934a8c02496410eea5722024c7d9252a4bb4951860d002a01245948b31162a2c7c0d1854680930124023929525da4a8c306801500962f045e58bd31772151c2c2821c8097005433080150de64bb495192950c1a012c43888bf0eea016464a91dd1915016600a805918f230d46364059917a45ec65a404b8de65232024d2ed008e4a8c94a860d002a01245458ba7180e2c045fd88bd0de60c12024d2ed023a011c95192950c1a16fc0de80150e660124330822100962f045e58bd31772176434288bd089245aa025c661023a16fc0de86f305d21fda024c01515e2) (ReplayFast.packedGroup 6 0x232c03096071cc60c1c77d82f100a237ccb0e82bb04cd02be7f6846505d9028e0a486b08137517caa583410491024e7638e85032a37b2041c64d0ca6020c97e40858c9a194c1e8823901071db425f405d87524fea00dc10f003501061c0949c807306e40004037a5723f4a014d6e32876582a000c00100820eec1d2800d024200e40b18381255600dc02e8029017616842d48c672dee2eda014c121001a01041dd800100720e0495583a502c600dc02e839f04661cfc728820b0b6e41a40418375005205cc0858111087a585c1578379034e1202041c0c7012655ac051405d807e0e7c2db805d056a02ec2c2808280bb41a47288585022900de1938a1704be01ac9b088c1117e1fcc8c4803706962b0c556812b2322462c2248a9f0afe15f436e86c2806f1a2c37b86f1010a0c7401b971912de18c4317805c810b1bdc40f40778892030452f855909fa4e2a01cc2f704660e44000804107760e9400681210b6e01dc1cf803908ae0ad201cc73f02420bdc0068041077600041198391074a01dc1cf85b704161f14157803902aa2dc4134852107aa0be4a1740838ac2077203bc20b030e0c9c50b80b326be1a2c46188bf0f0a01dc36589d10dee1bf41a58ac3155a2b2c3a284490c62080203bc0b3142e01ac2db820b00ee51dc1a54077a6be22fc3c288c30fd21a2c035812b25be4cd44b786310c5e017400e8aad026a4ccc15c85bf04d2093202ed35f118e1e24460885721720d6cbcb83c7085a01741278a9480bb08149af88c3106a1fa434580c707fe128c14986af0bda184a01bc5ef063900561a383788003082c000400b807e16142c182908003002c2e180830016007c0c3873f05d208cc2de859511f20a2c00a8077096201040068121000214642f4805280031cfc17480bd2dc63bf409883130432066c0c3849107760bdc11982410a220fcc3888343039e235c0fc820902520a040ea8df907c6177c042803700ba3bac7c783b300020a147174085843247f489f84291fc1020e09880150466002c39f818711f2007c17481d90b7a0a2c03b8313045200742588491008204847f484a9241e00d444c80bd03665b8c1f18083040608dc8a1918280ef0ed40b940158082002c2de8121298e0d0400f82f704661cfc0c3805b11ae0822005c20b026200540cd82330e7e076417b804100160d141a0818711ae044c10440178f8a0b1c2c380168017003430e85b7030e01041dd812104661cfc03b943b05c2002c9e394e71cc6583471f830f03aa00742ef85610106144c0c08d8f002d020e1ad806a80ef01044e28381076e076a00ac12100820eec10582330e7e07642db81310336061cb6780150ba601dc18781d70bbe020a03bc0410776082c39f85d30336061cb6795e105d206ccae981550aca16dc098830505b2016e281851a80170e0439f943b0015010602d804104fa0bdc11983930e7e01dc389976705f605cc10582e880ef016c17b823307261cfc03b801f2aee082c2de818705160824036810b0a3501de03b805b05ee08cc1c980852a4608c430e408580ee016c020808505ee08cc1c990d702421cfc105809b05d204c48c381730bae042c9318711272e086ca1d83ad24b901de020827d010a0484b1486f50072053c057406f801a0e7a02dc1210466435c17b83930082016c006808500de09f403b96290dea608c057d5c32d9901de86b82f7072601bc34580ab289e4a6415c8355009e0e7c7c6406f87720bdc13e82730e2602bc06b80fd01360d648ae806e80b70bdc020808504660e4c86b800d024201dc057827d075a016c04d811503ea3f42057c7132c5200e409c834c80ef010417b82330726003409080af052a0eb403b40af8082021411982f70726003409083ad00ee31f46318bbd218e202c8c4854900a901de17b827d04e6031c70c96292bc2608c2e185d52902105407f40418082048403b80af06a20b3460c85a106ad02be042804116d601dc09080a387622e1cb7b8b4481270d4416083bf059901de09089d5012604ac05180772fe622b485886590762466c5fc828d18dd028e042809316d6048409589d508d2181417b82330726461cabb86a10e7e028c042818705d6071411f818b2876042c02783b106e1028e042809316d6048409589d50b2a11a449180af0389024e4ea808505ee08cc1c98163001a0484049859500320da405181f318320b92051c595073e0ec4ad281b7118a0ae43e391a72e9d024e042823305ee0e4c090873f01ea50e404985a107621d7cbc0955b06e1024e07a812101261a8417b82330726048439f82eb031607cc172804f1831024e0f989a305c9010604282f704660e4c00681212aee461c01f80930146010407ac20b00ef0bdc119839321ae1cfc0c381c50346078c9fc809b00ee05ca020c00d059604840fe86f106b6275415b82f704660e4c86b873f28721a841488041030e08fc0e281fb0136042c08c80cd03ca1142020d6790cb6010445240a3810a003401f8233024204ac2c28747115a46cc2a482f70726058cbfc80a3290e318a051c085001a00fc090812b0b0a1d1c45691b30a9222cc42b89d50e7e521c5e382df191e0d6c37c96790e3e0bac306811681270afc5cd80f50b0a1d1c45691b30a92521c5c04085801a0bdc11983932aee461c0498595003e0964105825f0b8216f42e18187038a)))) (q (q (ReplayFast.packedGroup 6 0x12413d86d329be1e3c9d493cd1e6e050482682a7053a1b7c3c84063883a108c84991d7210900ae2ea80168013005c01580090baa426202fc0030062005c01a8f3703d2063ca6f8e668057005c0018031001216dc10590a1005600d46ec808b01ca11949059539210a1e7c41384dd00be018c20e849121264b6c57786b1144a3b5201ac6f52bc206c4a1d814f11e100ae0bf81811daa5edc6ec40098ba6005a001c017000600242e98f848013000c0188017010200242ea8f8101c20394707943b1b010026041807b002e000c01a8009010a0554bdb982b011a36047c08067104e082cb0a802a810b020c00b8003006a002474280850f26157c42887a7011a053c0ad8ee91ece121c1018301178a3d8412e8f70811b000c00b95d3035a3d84075820303ee3d9c7ad832f066a006a042c003010601ec00b8035001a1bd4af080852ba660a40d681b11ec23e040758e0f1b0200242db803b0056097c07c982f1ece0db43cd40858aa600240a7815b1dd23d9c38d85b70baa082c7c593230a423e040d98f61040647f4893849125b63df2041c003006205240a28e85144a3ba2040c003002e10a42ea8f8080f7005c001803500121c542e985d503723e147c0842900f63d8407386a91f161cac7b3814b04061e4a01ac03500663a14bdb8d80801301140048e0e80f7000c00b85d51f02174c7c281b90b6e1c5419195d3027e053c0aa8ee91d0a0acc01d82631ee101560068075052d000e00b86f52bc200c40018a250da63cc42e985b7001a01541d38297142e130429f851a80ab16dc00b85d3000600c4028c8d1005b005c0188a25283a31ea001c0170b9e014401680170dea578402a80eb001a000c14b8a17017e5d9c1c74003802e03ac0d6800d00061ecc03ac2c7009e07d202ac05100aa0bbc01887fb01010156058805105de00c43fd804f00aa00340054055801a2032028c10d00960144000939100aa067400b81b9068e03b41618eda80ab005c0dc834701da0b0c7014051814e0e84703404b821a0bdc9c880d9005a005c37a803101d61e3c9d480d1004e009404b8391014e0004174870701da0d3c1c79767016e19dc02782c7052e002c141402d805a034c086402d802e006c3c780eb035a0574144834929be003401882ef26ba3a6c0169131036a4e4415486e306be046c12b8069056900c60258cf3006201ec39e86e90dc21cfc00b95e10dea014403c9011029e056c15a82c7009e15c402a839b06f5014639f810d0dce574c0d680eb0136332c0ce8cda809701ec39f810d0e7a1b9c370801710ba05a40b38397009634742db81af1a460e0c2c383990209012e39f804f0b5240445fb9829035a03aca064031802e00c46908cf3032a064466a86d319c500c600b80310332065c0c98ce10da6333a018c01719d6067c0d08cdb0da6332a00bc0170b6e340c8ba864922e2190c9e380510e7e0434374864f010604bc67c8075011a03a4a9094f327c6607409a835d03aa5674181861d0872012c1e98325046a04240184083802e01ee39f806080eb005c2db8d0322ea014409793e309be0c5c10540518b6e45d4aa2873f1a0604bc030401780a2147400b8a5d023a4c8c028851d002e297408e89c5053e146c03d807502d6043203dc017053e27141988a5d023a014428e91b700f60e34465806080f701ec028851d002e297408e941d053e271419887310c1a55340dc861d09960e949c881d30106581c04287c52b960b0c06f4085801a01c414b83272f76230c43482c30d65020e00b89c500a2147452e811d283a01ecaa68079053e0cc4398860d014a06e4290800d0c3a02ec05384f5056a04ec22d87c5037a051c056832680f7005c028851d001a029430e820b034a04b409a8131044204dc03089d101664e4400083270d8e0c1a028c017138a0a7c2b095d7068a044a00bc0170ac2005c0288a250a3a18742a584ab0131005e0418051144a021428580af00f64c243868051144a020c04280af00f6142ca1d80b50a2a17442e384831cc6007400b80b3052e0c1c23382bd05d902d63929308815f15b40004085810618742e480852af20144512861d0a3a3bec09281ab001a398ca1d80b5017604dc43980ae8177137c00b8023060e0dcc2c081c105b502d60288a250c3a147477d81250356003473180830cee0994b0e801701230eec53e408380a2289477d808300c202441af80b50a3a18747318125001a19dc00b40b580a22894048810d1df650ec285800d07864f2c1058308810701445128efb021a28940e6810d0c3a152c00680ef08620f0c15380be80a30144041851d2645020e2b0805080f7029c048405180a2020c03d8091021a029c18b800080f7020c028810d287602eca1880b5174a0cf4198806b0722191c32682a504664394006807b052e07444f340bb821a029c00086070836175a041c051021a1724042917d01060e44092864124e640dc053408385ee0432028d43b0b6e232c03082f12c0e01442eb8083037209e405d872700fa146c2ba812511d102eea1d88cb1cc602beb0e82c9060d020e2db80510bae49cca1d88cb00c2146c0b8820b053101462db943b11960184178805103da4e4438883452266020c1c940518b6e50ec465856d0ade15ac03096071c7e398c183805101de003414b820b016602bc1fa833a815f007415e80ae80a3) (q (ReplayFast.packedGroup 6 0x46011806100720042009c1630011004601f803504e2018401991ed260a004c01e9169117e1e1446088491186004411c80230346198439f87332d4a4bac17a8a9f0d9e092c0ec87630776110c55684cf159500f601f803504e20af45614033804606e2008c023064e06e401a8013007e09c415e803f006a09c48f69365117e1e148c488c310d21a2c009866105ea0044019887f153e15fc1b54037882e07ba01ac023037202ca011c00d006a16dc01e8061006a0104b038023006a00fc02180370daa0dca020c03500c2058c023868d006a00fc0208042808f011c01a4043957a25dc0264041804600dc11d8372807f521c030403780c2003416d839d0d1a00d60868035007e0c9c01b8041065a010c1948337001a0b6c024832b063a51644794049801a0b6c39f943905da5a2452c4043821a003401b82db00820cb437f803f064e0cdcb8f859909f2230442487628083043401b803f064e00d4000873f0b6e159c020832b06721a6ca0c84530a11010600085ab0bc900fe0868035000201c410783af2dae231a01ac035006f01ac2f78071041500d6006839d05b500ce225831d057a2ab2018c01f00620f5c22c40319a3228940dc85bd006254fc07d851f0e5600cc375802b122a188c13f40339a324d1c39193f5070e0432018c01f1a3250ec4f88458805700ac0868031001a0e7c1c383810e7e00cc26f8035011e05cc08c851f268e082a01ac10d006200341cf803309be007c1c383a5230e55dc39f941b097a120c085851107e24e842619531041500ce019802b021a00c400f83811f423f1486482f2805700cc018810d07020c8c0154033821a000401b8035006601040864035803e00d201bc10d000200341cf801f07121cfc36684df283600d6a9f83d6806719c40868031001a0e7c00f838907020e9439f94f9131e170c25e810b223a05cc1b781d2806300341cf85c3021a1cfc1c481d90072567c00f83a5230e55dc25e802d821605bc11f402b821a1cfca13801f08b200ac08581592c465b4c19f402b9a7e44746c5401b834604f497081c4802f05d4001400f83c612d40e2400780ba00da001c0090416001c0bb800d0005001e004820b000e005c00783a700d601c42d085ef066d003e00b80310b6e174c02840098062005c2e985b700122894991802c8013001c00780090b6e00c405888d100a90026006801701d606b40ae94df00b2000e0018009000d003e0dc8003000e064c0cb8031002e003c369804a801f043437a96290002029c6fa94311c8e28941d381d11bca015c0354009852e013c0b4803e800f005c003814f00622894af086f5036200cc00b8003001200c40038a25029e574caf086f50362003c015801b01224e4419382bb0072004c199402b806a36b200dc061002e001c0188a252bc2053c37a81b10065003e00b800700622894007801b287600ca00dc00f002e001c0188a250006024c0bf801b032a173c83d401b801e000c0188007144a024c0bf80170b9e39a2007c0070006005c2db800f20f606543698e68801f005c2ea8031000e28940048003001e3b1c83a942d0f561e7403089ad1b960bdc07893ff0725003e00b800d000e053cae98003032a048c3698e43078a392a003c009000600c400b8007001e003400d943b00860124033802b0246064478c8f110406038c031863b0202549402f4063a9be005a015c00f00ce40c479580030062006ca1d8043000e002400b94df0f1e00ac31d90471c26077c10187a706c2018a033c003001e00c400d943b0086002400b95d302aa18ec0158e13285a1eac3ce89ad00be0644031c5d520e9017e2ea8f328093000c0078031003650ec021801702fa537c31d40439ade06446e540358b6e1754021400f802e003c02485cf0012000c00b80b10baa017c17180630852039423295390f361e7c41387a909ba50b410580350e2a0554ae980cf0d5e019c0a5814509261cac79d406788ca0394a9c879b10a62e4a031ce65031e3cca02fc009000600c400b80f12f6e445c7378035092650b43d688430f6e175402f818f1cca39ac5c9871500c2082c00082e72ab1017ea1687ad108604046fe8f3308522e4c322871500c2033c1058001055901260078003002e16dc058818102fe0b8cbdb80359bda063c73b400f802e00c4a1d94df001e00ce2e78b70801f005c018943b000603ac0d682070dea0a743c794df0012003c0158e6f000e175401a804301c6080c0198f331cee10a4c1a40439d5a40fc81d8465014500ce1018032806b3adc8258b79014500ce0718033006a3b5c768846508be117201ac0e3011600d412080a8806b0d7c053837d06020c9408f842d084a10a484f85df210100ae2e78016801f005c0018031287603ac0d68207011600243c794df1cde1bd414e800720561c847918203020e173c14e902b01c63afc83480a9001e5494937905b20c617840924009801a005c2e980030062005c01a800900be28940f44009806200242db802b02ee28944a2402b802e00c400180351bb200ac84c80e50b6e428423295390f3e209c3cd800903721c54af080490086018cb5386172145018e1fb85b7092219fc20792db07b6120c0d4816d0a1e2a62021c009002e00c400180351bb2424c0218e670f1e519a024c0170062000c01a8dd92132039401986f52bc2018c26b8491082a) (ReplayFast.packedGroup 6 0x12e425a800b003a361c7d2871b04060e8c1d882f906fe004a007c0052722003439f8003003e00640a6800111f6003c10585bd055a0e7c0cd801702de5b1200bc2f70e7e07640f7825304aa072411e8db308f60d3a007c005001a1cfc001801f0032053411280011b16029c18f831b030a05840f08029028607fc0028003003e08941478161031e35cc06e8fab041616f42e08d9506260e7c2149784800b34640ba80050b6e003c008810b144a05cc04a80078546001a008c011002e457413b8006802f0d6422c401180020254a908173097a0444008400f82ea16dc2e9800f0da602544f8878f2f5a5074111400f8ba6175400095e10dea05d42db820b000a461c68c800f045606cc0d3876f01ee05cca0482d721920464116830527ee1324053400f801e174c2ea8001102a1bd40ba800d0b6e082c0028247002e0e0400d8173013a0bf421e8021077a0e9a010c5d3001a16dc002844e803755dc68c8001023208b440281d10d4610f403a9005087d005e00785d302ea16dc17b80170716016c9f54017801e00040ba85b704163464053801711a2608a00bc001014e0e142e986f52aee3464b6683191202027417c8242801f1bd4105957702ea34640858a2502aa5e04ae98247001e5b343729702801f174c2ea8d190416001408593eb02e6027417c978111a257848c382fd081e036c0ba800d0b6e289422781552ba6091c000881505a6058c1d283812d660dd40058b57017209ec48980ab103e22fc1bb814516c6462403b400582ea00341cf9577230e007c00c85c10002082c2de85c3000a00b40074015a1ae029c18d934f2261003eabb800108b20c441c2800f081a5b02007cd19022205bc10440058336461c68c95212b3e509c8ae927903b207bc109838905ba00bc4764001800a005c002800102ea432400780150071003e00281750ada147438380051a320004ac182f7293e21b4888958708b2027404a8a25054600ac2e0935506ce00c41288033069d001600680012be2000400280031ef60f0cac540058006000400285c319f1001600786a100024e4408680052b3a000c10585b70b861c1c9b893551b1644dc034826c801f00049c8810d000a003c1cf8002801f1cf41e0892b041500160018001000a030c1e0839e800b00140d18001042a04f49c8810d045e003c1558261065e049c86f400f800a000410a9391021a567400184b900ca5512002c001042a4e44007800527c5003e09e897f003500161178187000600043698cf911f100060028001021a0bbc10580210006165400c85c1003e00340118117073e003c0a6801b007627240668cbb071a0d9406a400f8042000c002820b001a008c1cf81a3027a007c2de85c3030e000408682ef044a003c01380892de600946728cdd1999009e00182a7289a1b84097834f03925512007c0050042000c2e1801f044a082c0068023073e068c09e85c1022e0004086974f001e0334097901306ca096a011c00504160084001800d003e16f42e185c10032061c000810d07863dec4ff831b029a404c47d943b059e008c1cf4021800a005e0008174800b00142e180050042000c00b838130460e540819442800b008438385b7001a0014177839506ce005c2e08175073e009c0128165025e0e340a6943f069e595c15388370541009e1e18f7b287e05344ff4025a7ea0e54177959d0d4200941c68ebd226e01a2012c07300a5001608682f730721c1c00292a9298e072c03f815704460d3c012802728ce07c2012c707021a0bdc28885e911f90016086823305ee60e40dc85b700421c5401a800307264e4446585c10b7a098c134943b04de0b446fc95cb0d520c540128045006e2404290958f03764efc002832f06823734b0f920f2306080c0bf841d0f263d3a01bc5b705ee08947fc8341268e06ec02940258b6e232ca1d83150372000c2e082d10d5200341cf84910b7a1c540138025010e549c05b84b7000a00dc71a803d066237347fe82c301921e8c8968790807b1c1c0e7834f03ee1cac3044037868260244ac4035821a0bdcc1c80210e0e0e048658037011e025401a4037aaee23f201ac5b724ba55dc0dc800d004205e4b60839f02a24ddc088961b00d20f1474481d30536054a010c021072a05d400c8002806719242fc8728804712440ba810d1f4a39f4465960b1b0e02840a5831f029a080c01188fb09720842011c1750c31004e39f80092876537cb198224802303140cf83aa801300440048033069500260048011001a0b6c19b831d0dee00d4b9c88bf231200fc0088337063a112400682db0b42008c19685b30026297a01ac011001a0ec416d40098022003416d83b1004600f40b1800900220cdc030800d05b600d419981310b56007c19680410086191c11c83271396230c3f480470652062401b82ec808f004400682db064e1a2c01181bf06c5010e008800d05b61bdc19b85a10eb2004401a833300c21cfc01181d905da198c19b803d02c60104098800d05b6230c3f0809f0652066c0df81ea8083004403080350666087c10b403d807a01ac008800d05b6018401a8333014e42d499b403d80220cdc01e8011065a008c0cd800d05b61bdc2d080610e7e00d498288d3117e15fc8c48a5f088e0bb40bd81e704a604cc0ec9521055a11e411e82dd05fe08fa01ec4e900c100d603080230071))) (q (ReplayFast.packedGroup 4 0x1dbc1578103074e1a8c1a781f10e06004c10e4007800a181c00180050e0e00040058007012a54840b98119021606bc22c400b800a1c1c0018175001a346400083bb2192029c0d78367287e060c512841b00fa004403696af0bba280c1cf4007800a000c0ba80010016001c2e081b902be000400280030e0e05d417b800f1a321e0c30e8511064205c400a83810061003e002800302ea0f5c472400b800605d468c8a250022000400280031a3228940dc815f02ea003400c937700f2157474482871d1a071c20582448007000c00f8019000a0004005800d0372003c39f939102be005c51280132b95005e000815f00260f8ca908d86802700040e38245019648f2007c00106be362c4fe9521029a437a005c5c30005001600280030b860014005800f0416000c00f800113fa0d7c39f80a702a24e44465807d01e6572cb0f80190026066c16280792a9a0d141e289fe802701bc001400f80020014001801f001627f41af873f014e0bbc18088cb2a420c54112920f02fe3b6410585bd0b820ab47a782d1279e10a4243820d0f564ab441284db0fba12440e18e1a80170014001801f003200040a6800b06be362ca9090de80171cfc0028003003e00640a68001001e54846c580a7063600a418f93912a860034112820b0b7a36541cf81e70562) (q (ReplayFast.packedGroup 1 0x55dc1dd834f28ce6022000c0030002001c00287070016029c18881af06ce16ea005c0032aee16dc0008007102a1bd4002870702ea003417b90c926e2) (ReplayFast.packedGroup 0 0x480050e0e000c68c817505ee001c0008a2b2f021e0ca1f83672d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37163 : (runProg 6 (evenMask 217) (s37163,get4 s37163 0) p37163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5963 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37163 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7502 u30 30),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z4637 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1779,Z5541,Z1779,Z1779⟩,⟨Z2659,(R Z6917 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z3806,Z7805,(R u68 Z172 68)⟩,⟨Z1132,(R Z4798 u78 78),Z1132,Z1132⟩,⟨Z1969,(R Z5791 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2810 53),Z7063,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4040 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5111,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6332 u16 16),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),(R Z7199 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z661,Z4308,Z661,Z661⟩,⟨Z1476,Z5284,Z1476,Z1476⟩,⟨Z2356,Z6776,Z2356,Z2356⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7385,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7644 u30 30),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z4709,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z5581,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2705 114),(R Z6941 u16 16),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z228,Z3860,Z7843,Z228⟩,⟨Z1165,(R Z4847 u78 78),Z1165,Z1165⟩,⟨Z2001,(R Z5830 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2848 117),Z7091,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4157 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1336 u122 122),Z5162,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6592,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3075 u64 64),(R Z7252 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4419,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5329,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2417 15),Z6812,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3382,(R (R Z7424 u16 16) u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3694,(R Z7693 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z4751 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z5678,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6978,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3883,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u32 Z1190 32),(R (R Z4879 u78 78) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2025,Z5872,Z2025,Z2025⟩,⟨(R u128 Z2900 128),Z7139,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4208,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),Z5194,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2232,Z6734,Z2232,Z2232⟩,⟨Z3158,(R Z7295 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z888 u50 50),Z4510,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u91 Z1597 91),Z5386,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z6844 u30 30),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3458,(R (R Z7447 u16 16) u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,(R Z7755 u30 30),(R u4 Z155 4)⟩,⟨Z1115,(R Z4775 u78 78),Z1115,Z1115⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z7019,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4001 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1232 u96 96),Z5061,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2059,Z6200,Z2059,Z2059⟩,⟨(R u121 Z2935 121),Z7179,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,Z4257,Z595,Z595⟩,⟨(R Z1418 u27 27),Z5249,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6754 u30 30),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u128 Z3243 128),Z7340,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z942 u27 27),Z4606,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1712,Z5415,Z1712,Z1712⟩,⟨(R u114 Z2605 114),Z6889,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3531,(R Z7469 u16 16),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,Z7536,(R u1 Z10 1)⟩,⟨(R u68 Z999 68),(R Z4644 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,Z5556,Z1803,Z1803⟩,⟨(R Z2663 u113 113),Z6923,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u1 Z176 1),Z3828,Z7812,(R u1 Z176 1)⟩,⟨Z1146,(R (R Z4818 u78 78) u109 109),Z1146,Z1146⟩,⟨Z1973,(R Z5795 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z7070 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4045 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),Z5129,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2164 106),Z6388,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),Z7220,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4387,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1487,(R Z5290 u109 109),Z1487,Z1487⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6782 u16 16),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3339,Z7393,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7648 u30 30),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),Z4716,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),Z5585,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),(R Z6949 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1174,(R Z4854 u78 78),Z1174,Z1174⟩,⟨Z2008,(R Z5834 u109 109),Z2008,Z2008⟩,⟨Z2878,Z7113,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z470 106),Z4171,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1340 u122 122),(R Z5168 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2196,Z6715,Z2196,Z2196⟩,⟨(R u128 Z3095 128),Z7261,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4482 u109 109),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5337,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u15 Z2421 15),Z6824,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3415,(R Z7431 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,Z7715,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R Z4757 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u53 Z1885 53),(R Z5685 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6988,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z3955,Z304,Z304⟩,⟨(R u32 Z1197 32),(R Z4894 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2029,(R Z5972 u16 16),Z2029,Z2029⟩,⟨Z2908,Z7148,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),(R Z4221 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),Z5205,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2236,Z6739,Z2236,Z2236⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7299 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u114 Z899 114),Z4533,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5392 u109 109),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u112 Z2493 112),Z6852,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3467,(R (R Z7451 u16 16) u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3749,(R Z7763 u30 30),(R u68 Z160 68)⟩,⟨Z1119,(R Z4781 u78 78),Z1119,Z1119⟩,⟨Z1943,(R Z5730 u109 109),Z1943,Z1943⟩,⟨(R u117 Z2782 117),Z7031,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4016 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z5070,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,(R Z6256 u30 30),Z2066,Z2066⟩,⟨(R u121 Z2941 121),Z7185,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z603 15),Z4278,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u91 Z1429 91),Z5257,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2275 112),Z6758,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u128 Z3247 128),(R Z7353 u30 30),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4612,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1740 106),Z5523,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6895,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3540,(R Z7474 u16 16),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7576,(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R Z4648 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,(R Z5562 u109 109),Z1814,Z1814⟩,⟨Z2674,(R Z6933 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z207 65),Z3832,Z7823,(R u65 Z207 65)⟩,⟨Z1154,(R Z4824 u78 78),Z1154,Z1154⟩,⟨Z1977,Z5811,Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R Z7075 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4122,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,Z5137,Z1317,Z1317⟩,⟨(R u106 Z2171 106),Z6457,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7235,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4391 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨(R u112 Z2388 112),(R Z6786 u16 16),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3353,(R Z7407 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7657,(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z4722,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z5658,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6956,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨Z1178,(R Z4858 u78 78),Z1178,Z1178⟩,⟨Z2014,Z5863,Z2014,Z2014⟩,⟨(R Z2883 u64 64),Z7119,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4182,Z493,Z493⟩,⟨(R u91 Z1373 91),Z5183,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2212,(R Z6721 u30 30),Z2212,Z2212⟩,⟨(R Z3102 u122 122),Z7275,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u1 Z823 1),Z4497,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5355 u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2444,(R Z6829 u30 30),Z2444,Z2444⟩,⟨Z3424,(R Z7436 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R Z7738 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R Z4764 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z5704,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z6998 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3982 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1209,(R Z4898 u78 78),Z1209,Z1209⟩,⟨Z2042,Z6077,Z2042,Z2042⟩,⟨(R u57 Z2918 57),Z7160,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4233,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),Z5224,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2240,Z6744,Z2240,Z2240⟩,⟨(R Z3209 u122 122),(R Z7303 u16 16),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z911,Z4546,Z911,Z911⟩,⟨(R u1 Z1663 1),(R Z5396 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6865,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3498,(R Z7457 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,Z7779,(R u68 Z164 68)⟩,⟨Z1123,(R Z4787 u78 78),Z1123,Z1123⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7043 u30 30),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4020 u78 78) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5084,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2073 112),Z6281,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2950 57),(R Z7191 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4283 u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,Z5265,Z1447,Z1447⟩,⟨(R u106 Z2284 106),Z6762,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7359 u30 30),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨Z966,Z4617,Z966,Z966⟩,⟨(R u106 Z1749 106),Z5530,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,(R Z6902 u16 16),Z2635,Z2635⟩,⟨Z3564,(R Z7479 u16 16),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7633 u30 30),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z4701,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u114 Z2696 114),(R Z6937 u16 16),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3841,Z7834,(R u65 Z214 65)⟩,⟨Z1161,(R (R Z4841 u78 78) u109 109),Z1161,Z1161⟩,⟨Z1988,Z5815,Z1988,Z1988⟩,⟨(R u117 Z2844 117),(R Z7079 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4153,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,Z5147,Z1325,Z1325⟩,⟨(R (R u106 Z2183 106) u122 122),Z6509,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3068,Z7245,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z721 15),Z4411,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1535,Z5310,Z1535,Z1535⟩,⟨Z2413,(R Z6790 u16 16),Z2413,Z2413⟩,⟨Z3373,(R (R Z7413 u16 16) u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,Z7670,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z4729,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R Z5672 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R Z6972 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨Z1182,(R Z4873 u78 78),Z1182,Z1182⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,⟨(R u128 Z2893 128),(R Z7131 u30 30),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z529 91),Z4189,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),Z5188,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z6728,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7287,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4502,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1573 15),Z5369,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 Z2484 112),Z6836,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,(R Z7440 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3733,(R Z7744 u30 30),(R u4 Z146 4)⟩,⟨Z1108,(R Z4768 u78 78),Z1108,Z1108⟩,⟨(R Z1919 u109 109),(R Z5717 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2755 53),Z7006,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3988 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1224,(R Z4902 u78 78),Z1224,Z1224⟩,⟨(R Z2054 u48 48),Z6145,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2926 57),(R Z7173 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4246,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),Z5231,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6750,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3234 u64 64),Z7317,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z930,(R Z4590 u109 109),Z930,Z930⟩,⟨(R u65 Z1698 65),Z5411,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6875,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3506,(R Z7463 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,Z7788,(R u68 Z168 68)⟩,⟨Z1127,(R Z4794 u78 78),Z1127,Z1127⟩,⟨Z1963,Z5749,Z1963,Z1963⟩,⟨Z2806,(R Z7053 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4034 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5104,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),(R (R Z6312 u16 16) u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),(R Z7195 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4298,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1472 u30 30),Z5280,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2319,(R Z6769 u30 30),Z2319,Z2319⟩,⟨(R u128 Z3301 128),Z7377,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4630 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨Z2646,Z6910,Z2646,Z2646⟩,⟨Z3585,(R Z7484 u16 16),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7506,(R u1 Z6 1)⟩,⟨(R u4 Z987 4),(R Z4638 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z5551 u109 109),Z1782,Z1782⟩,⟨(R Z2660 u113 113),Z6920,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z173 68),Z3823,Z7806,(R u68 Z173 68)⟩,⟨Z1134,(R Z4814 u78 78),Z1134,Z1134⟩,⟨Z1970,(R Z5792 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2817 53),Z7064,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4041 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,Z5112,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6336 u16 16),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3027 121),(R Z7200 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z670,Z4310,Z670,Z670⟩,⟨Z1479,(R Z5287 u109 109),Z1479,Z1479⟩,⟨Z2357,(R Z6779 u16 16),Z2357,Z2357⟩,⟨Z3317,Z7388,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7645 u30 30),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),Z4713,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),Z5582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2706 114),(R Z6942 u16 16),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z242,Z3861,Z7846,Z242⟩,⟨Z1167,(R Z4848 u78 78),Z1167,Z1167⟩,⟨Z2003,(R Z5831 u109 109),Z2003,Z2003⟩,⟨Z2857,Z7095,Z2857,Z2857⟩⟩,⟨⟨(R Z464 u42 42),(R Z4158 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1337 u122 122),Z5163,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2189,Z6692,Z2189,Z2189⟩,⟨(R u128 Z3083 128),(R Z7254 u30 30),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4470,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5332 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2418,Z6818,Z2418,Z2418⟩,⟨Z3385,(R Z7425 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z7694 u30 30),Z88⟩,⟨Z1079,(R Z4752 u78 78),Z1079,Z1079⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6979,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3884,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1191 32),(R (R Z4880 u78 78) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,Z5961,Z2026,Z2026⟩,⟨(R u128 Z2902 128),Z7140,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4210,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1385 91),Z5197,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2233,Z6736,Z2233,Z2233⟩,⟨(R Z3179 u64 64),(R Z7296 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z890 u50 50),(R Z4521 u109 109),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5387,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6845 u30 30),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3460,(R (R Z7448 u16 16) u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,(R Z7756 u30 30),(R u4 Z156 4)⟩,⟨Z1116,(R (R Z4776 u78 78) u109 109),Z1116,Z1116⟩,⟨Z1938,Z5724,Z1938,Z1938⟩,⟨(R u53 Z2763 53),Z7023,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4002 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1233 u96 96),Z5064,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2061 112),Z6224,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2937 121),Z7182,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,Z4259,Z599,Z599⟩,⟨(R u91 Z1422 91),(R Z5250 u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2271 106),Z6755,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u128 Z3244 128),(R Z7343 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z943 u27 27),Z4608,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1734 u42 42),Z5416,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z6890,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3533,(R Z7470 u16 16),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7567,(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z4645 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5557,Z1805,Z1805⟩,⟨(R Z2665 u113 113),Z6926,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u1 Z180 1),Z3829,Z7818,(R u1 Z180 1)⟩,⟨Z1150,(R Z4821 u78 78),Z1150,Z1150⟩,⟨Z1974,Z5807,Z1974,Z1974⟩,⟨(R u53 Z2821 53),(R Z7071 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4046 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R Z5130 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2166 106),Z6425,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),Z7224,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4388,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1495,(R Z5291 u109 109),Z1495,Z1495⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R Z6783 u16 16) u30 30),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3341,Z7395,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7649 u30 30),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),Z4718,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z5586,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6950,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z1175,(R Z4855 u78 78),Z1175,Z1175⟩,⟨Z2010,(R Z5835 u109 109),Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z7114,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4174,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1368 91),(R Z5169 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,(R Z6716 u16 16),Z2198,Z2198⟩,⟨(R u128 Z3096 128),Z7262,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4483 u109 109),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1557 32),Z5338,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2432 112),Z6825,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3417,(R Z7432 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,Z7720,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1100 u30 30),(R Z4759 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u53 Z1888 53),(R Z5686 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z6989,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z311,Z3971,Z311,Z311⟩,⟨(R u32 Z1200 32),(R Z4895 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2030,Z6040,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z7154,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4222 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1389 91),Z5206,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2237,Z6740,Z2237,Z2237⟩,⟨(R Z3183 u30 30),(R Z7300 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z901,Z4534,Z901,Z901⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5393 u109 109),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6853,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3488,(R Z7454 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R Z7764 u30 30),(R u68 Z161 68)⟩,⟨Z1120,(R Z4782 u78 78),Z1120,Z1120⟩,⟨Z1945,(R Z5731 u109 109),Z1945,Z1945⟩,⟨(R u117 Z2783 117),Z7034,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4017 u78 78) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),Z5071,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2067 112),Z6260,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2944 121),(R Z7188 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z609,Z4280,Z609,Z609⟩,⟨Z1435,Z5259,Z1435,Z1435⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6759,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3263,(R Z7354 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z954 91),Z4613,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1743 106),(R Z5524 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2613,Z6897,Z2613,Z2613⟩,⟨Z3546,(R Z7475 u16 16),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7586,(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z4693,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5563 u109 109),Z1815,Z1815⟩,⟨(R Z2689 u50 50),(R Z6934 u16 16),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z208 65),Z3833,Z7824,(R u65 Z208 65)⟩,⟨Z1155,(R Z4825 u78 78),Z1155,Z1155⟩,⟨Z1982,Z5812,Z1982,Z1982⟩,⟨(R u117 Z2835 117),(R Z7076 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4134,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R Z5140 u109 109),Z1319,Z1319⟩,⟨(R u106 Z2175 106),Z6469,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7238 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4406,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1499,Z5307,Z1499,Z1499⟩,⟨(R u106 Z2391 106),(R Z6787 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,(R Z7408 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7658,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z4724,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z5659,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R Z6961 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1179,(R (R Z4868 u78 78) u109 109),Z1179,Z1179⟩,⟨Z2016,Z5864,Z2016,Z2016⟩,⟨(R Z2884 u64 64),Z7122,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4184,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1374 91),Z5184,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2215,Z6722,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7280,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4498,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u15 Z1567 15),Z5360,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6830,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3427,(R Z7437 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R Z7741 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1104,(R Z4765 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1907 117),Z5705,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z7002,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3984 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R Z4899 u78 78),Z1211,Z1211⟩,⟨Z2046,Z6088,Z2046,Z2046⟩,⟨(R u57 Z2920 57),Z7163,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4234,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),Z5226,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2242,Z6745,Z2242,Z2242⟩,⟨Z3211,(R Z7304 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z917,Z4548,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6870,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3501,(R Z7458 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,Z7783,(R u68 Z165 68)⟩,⟨Z1124,(R Z4788 u78 78),Z1124,Z1124⟩,⟨Z1957,Z5746,Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z7044,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4029 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5085,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2076 112),Z6284,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2953 57),(R (R Z7192 u16 16) u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4284 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1469 u30 30),Z5266,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2299,(R Z6764 u16 16),Z2299,Z2299⟩,⟨(R u128 Z3295 128),Z7366,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z970,Z4618,Z970,Z970⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5531,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2637,Z6903,Z2637,Z2637⟩,⟨Z3566,(R Z7480 u16 16),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7635,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z4702,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5578,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,(R Z6938 u16 16),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z218 65),Z3854,Z7835,(R u65 Z218 65)⟩,⟨Z1162,(R Z4844 u78 78),Z1162,Z1162⟩,⟨Z1995,Z5816,Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z7080 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,Z4154,Z436,Z436⟩,⟨Z1326,(R Z5157 u109 109),Z1326,Z1326⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6556 u30 30),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3072,(R Z7248 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z722 15),Z4413,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1544,Z5311,Z1544,Z1544⟩,⟨(R u15 Z2414 15),(R Z6791 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3375,(R Z7419 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,Z7675,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z4730,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z5675,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6973,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3880,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1184 32),(R Z4874 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2022,Z5869,Z2022,Z2022⟩,⟨(R u128 Z2894 128),(R Z7132 u30 30),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z535 91),Z4190,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),Z5189,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,Z6731,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7290,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z859 u113 113),Z4505,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u91 Z1590 91),Z5371,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2485 112),(R Z6839 u30 30),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,(R Z7441 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3735,(R Z7745 u30 30),(R u4 Z150 4)⟩,⟨Z1110,(R Z4770 u78 78),Z1110,Z1110⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z7007,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,(R Z3993 u78 78),Z334,Z334⟩,⟨(R Z1229 u96 96),(R Z4903 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u48 48),Z6172,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2927 57),Z7176,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4248,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),Z5232,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2266 u42 42),Z6751,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3235 u64 64),Z7329,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4592 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1700 65),Z5412,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2598 114),Z6878,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3517,(R Z7464 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,Z7791,(R u68 Z169 68)⟩,⟨Z1128,(R Z4795 u78 78),Z1128,Z1128⟩,⟨Z1965,Z5750,Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z7057,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z384,(R Z4035 u78 78),Z384,Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5106,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2100 57),(R Z6316 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3002 57),(R Z7196 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4301,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1473,Z5281,Z1473,Z1473⟩,⟨Z2320,Z6773,Z2320,Z2320⟩,⟨(R u128 (R u112 Z3302 112) 128),Z7379,(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4633 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1771,Z5538,Z1771,Z1771⟩,⟨Z2647,Z6913,Z2647,Z2647⟩,⟨Z3589,(R Z7486 u16 16),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R Z7527 u30 30),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R Z4641 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z5554,Z1787,Z1787⟩,⟨(R Z2661 u113 113),Z6921,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z174 68),Z3826,Z7809,(R u68 Z174 68)⟩,⟨Z1135,(R Z4815 u78 78),Z1135,Z1135⟩,⟨Z1971,(R Z5793 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2818 53),Z7065,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4042 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1308,Z5113,Z1308,Z1308⟩,⟨(R u121 Z2123 121),(R Z6340 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3028 121),Z7206,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4311,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1481,(R Z5288 u109 109),Z1481,Z1481⟩,⟨Z2358,(R Z6780 u16 16),Z2358,Z2358⟩,⟨Z3331,Z7389,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7646 u30 30),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z4714,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z5583,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2707 114),(R Z6943 u16 16),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z244,Z3862,Z7849,Z244⟩,⟨Z1169,(R Z4850 u78 78),Z1169,Z1169⟩,⟨Z2004,(R Z5832 u109 109),Z2004,Z2004⟩,⟨Z2859,(R Z7108 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z466 u42 42),Z4169,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1338 u122 122),Z5164,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2191,Z6713,Z2191,Z2191⟩,⟨(R u128 Z3084 128),Z7259,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4478,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1553,Z5335,Z1553,Z1553⟩,⟨(R u15 Z2419 15),(R Z6819 u30 30),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3412,(R Z7428 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,Z7701,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z4754 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R Z5683 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6980,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3885,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1193 32),(R (R Z4881 u78 78) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2027,Z5963,Z2027,Z2027⟩,⟨(R u128 Z2903 128),Z7141,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4218,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1386 91),(R Z5200 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2234,Z6737,Z2234,Z2234⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7297 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z895,(R Z4522 u109 109),Z895,Z895⟩,⟨(R u32 Z1611 32),Z5388,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2491 112),Z6850,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3462,(R (R Z7449 u16 16) u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3745,(R Z7759 u30 30),(R u4 Z157 4)⟩,⟨Z1117,(R Z4779 u78 78),Z1117,Z1117⟩,⟨Z1939,(R Z5728 u109 109),Z1939,Z1939⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7024,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4004 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1234 u96 96),(R Z5065 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2064 112),(R Z6236 u16 16),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2938 121),Z7183,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z600 15),Z4266,(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R u91 Z1423 91),Z5254,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2272 106),Z6756,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3245 128),Z7349,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u91 Z948 91),Z4609,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5417,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z6891 u30 30),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3534,(R Z7471 u16 16),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7568 u30 30),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4646 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,Z5558,Z1808,Z1808⟩,⟨Z2666,Z6928,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3830,Z7819,(R u65 Z202 65)⟩,⟨Z1151,(R Z4822 u78 78),Z1151,Z1151⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R (R Z7072 u16 16) u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4047 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),Z5134,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2167 106),Z6436,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7228 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4389 u109 109),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1496,Z5303,Z1496,Z1496⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6784 u16 16),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3351,(R (R Z7401 u16 16) u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7650 u30 30),(R u65 Z32 65)⟩,⟨Z1044,Z4720,Z1044,Z1044⟩,⟨(R u4 Z1838 4),Z5654,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z6953,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z251,Z3873,Z251,Z251⟩,⟨Z1176,(R Z4856 u78 78),Z1176,Z1176⟩,⟨Z2012,(R Z5836 u109 109),Z2012,Z2012⟩,⟨(R Z2881 u64 64),Z7115,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4175,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1370 91),(R Z5170 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨(R u128 Z3097 128),Z7269,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4493,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5339,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2433 112),Z6826,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3420,(R (R Z7434 u16 16) u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,Z7724,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z4760 u78 78) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u53 Z1891 53),Z5702,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),(R Z6992 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z317,(R Z3977 u78 78),Z317,Z317⟩,⟨(R u32 Z1202 32),(R Z4896 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,(R Z6044 u16 16),Z2033,Z2033⟩,⟨(R u57 Z2916 57),Z7155,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4223 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1390 91),Z5207,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨(R u128 Z3199 128),(R Z7301 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u114 Z903 114),Z4538,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5394 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u112 Z2495 112),Z6859,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3493,(R Z7455 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,Z7773,(R u68 Z162 68)⟩,⟨Z1121,(R Z4783 u78 78),Z1121,Z1121⟩,⟨Z1947,Z5743,Z1947,Z1947⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7038 u16 16),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4018 u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),Z5072,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2070 112),Z6272,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7189 u16 16),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4281 u109 109),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1436,(R Z5260 u109 109),Z1436,Z1436⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6760,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u128 Z3291 128),(R Z7357 u30 30),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4614,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u114 Z1744 114),Z5528,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2623,Z6898,Z2623,Z2623⟩,⟨Z3550,(R Z7476 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7602,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z5564 u109 109),Z1816,Z1816⟩,⟨(R u114 Z2693 114),(R Z6935 u16 16),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3835,Z7825,(R u65 Z212 65)⟩,⟨Z1157,(R Z4838 u78 78),Z1157,Z1157⟩,⟨Z1984,Z5813,Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R Z7077 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4143,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,Z5144,Z1320,Z1320⟩,⟨(R u106 Z2177 106),Z6471,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3052,Z7239,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z719 15),Z4409,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1531,Z5308,Z1531,Z1531⟩,⟨Z2401,(R Z6788 u16 16),Z2401,Z2401⟩,⟨Z3357,(R Z7411 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7661,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z4725,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z5661,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6964,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3877,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,(R Z4871 u78 78),Z1180,Z1180⟩,⟨Z2018,Z5865,Z2018,Z2018⟩,⟨(R Z2885 u64 64),Z7124,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4186,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1375 91),Z5186,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2221,Z6725,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7283,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4499,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z5362,Z1568,Z1568⟩,⟨(R u112 Z2481 112),Z6833,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,(R Z7438 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3729,(R Z7742 u30 30),(R u4 Z144 4)⟩,⟨Z1105,(R Z4766 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z5706,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7003,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z330,(R Z3985 u78 78),Z330,Z330⟩,⟨Z1212,(R Z4900 u78 78),Z1212,Z1212⟩,⟨(R Z2051 u48 48),Z6092,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2921 57),Z7164,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4238,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R Z5227 u109 109),Z1394,Z1394⟩,⟨Z2250,Z6748,Z2250,Z2250⟩,⟨(R Z3232 u64 64),(R Z7305 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z918,Z4549,Z918,Z918⟩,⟨(R u65 Z1692 65),Z5409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6871,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3503,(R Z7459 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,Z7784,(R u68 Z166 68)⟩,⟨Z1125,(R Z4790 u78 78),Z1125,Z1125⟩,⟨Z1959,Z5747,Z1959,Z1959⟩,⟨(R u117 Z2788 117),Z7049,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4032 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5087,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,(R Z6300 u16 16),Z2079,Z2079⟩,⟨Z2999,(R Z7193 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4293,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1470 u30 30),Z5267,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2316,Z6767,Z2316,Z2316⟩,⟨(R u128 (R u112 Z3296 112) 128),Z7367,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨(R u4 Z973 4),Z4620,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5533,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2639,(R Z6907 u30 30),Z2639,Z2639⟩,⟨Z3568,(R Z7481 u16 16),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7641,(R u65 Z23 65)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5579,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2703 114),(R Z6939 u16 16),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3858,Z7837,(R u65 Z219 65)⟩,⟨Z1163,(R Z4845 u78 78),Z1163,Z1163⟩,⟨Z1998,(R Z5828 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2846 117),Z7083,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,Z4155,Z440,Z440⟩,⟨Z1328,Z5160,Z1328,Z1328⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6560 u30 30),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3073 u64 64),(R Z7249 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4414,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5312,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2415,Z6794,Z2415,Z2415⟩,⟨Z3376,(R Z7420 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,Z7679,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z4731,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z5676,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6975,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3881,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1186,(R Z4875 u78 78),Z1186,Z1186⟩,⟨Z2023,Z5870,Z2023,Z2023⟩,⟨(R u128 Z2896 128),(R Z7133 u30 30),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4198,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1379 91),Z5191,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,Z6732,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7293 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z4506,Z864,Z864⟩,⟨(R u91 Z1592 91),Z5372,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z6842 u30 30),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3455,(R (R Z7444 u16 16) u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3737,(R Z7749 u30 30),(R u4 Z151 4)⟩,⟨Z1113,(R Z4772 u78 78),Z1113,Z1113⟩,⟨Z1926,Z5721,Z1926,Z1926⟩,⟨(R u53 Z2757 53),Z7010,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3995 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1230 u96 96),Z5057,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2056 u48 48),(R Z6176 u16 16),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2928 57),Z7177,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4249,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1412 32),Z5233,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2267 u48 48),Z6752,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3237,(R Z7333 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z940,Z4601,Z940,Z940⟩,⟨(R u65 Z1703 65),Z5413,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2599 114),Z6885,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3527,(R Z7465 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,Z7794,(R u68 Z170 68)⟩,⟨Z1129,(R Z4796 u78 78),Z1129,Z1129⟩,⟨Z1966,Z5751,Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R Z7058 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R Z4036 u78 78),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5107 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z6324 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R Z7197 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z657,Z4302,Z657,Z657⟩,⟨Z1474,Z5282,Z1474,Z1474⟩,⟨Z2321,Z6774,Z2321,Z2321⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7380,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4634 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,Z5539,Z1773,Z1773⟩,⟨Z2649,Z6914,Z2649,Z2649⟩,⟨Z3591,Z7490,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7528 u30 30),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R Z4642 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,Z5555,Z1802,Z1802⟩,⟨(R Z2662 u113 113),(R Z6922 u30 30),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z175,Z3827,Z7810,Z175⟩,⟨Z1137,(R Z4817 u78 78),Z1137,Z1137⟩,⟨Z1972,(R Z5794 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R Z7069 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4044 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),Z5114,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 Z2125 121),Z6377,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7212,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4386,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1485,(R Z5289 u109 109),Z1485,Z1485⟩,⟨Z2368,(R Z6781 u16 16),Z2368,Z2368⟩,⟨Z3337,Z7392,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7647 u30 30),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),Z4715,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1834 4),Z5584,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,(R Z6944 u16 16),Z2717,Z2717⟩⟩,⟨⟨Z248,Z3864,Z248,Z248⟩,⟨Z1172,(R (R Z4851 u78 78) u109 109),Z1172,Z1172⟩,⟨Z2007,(R Z5833 u109 109),Z2007,Z2007⟩,⟨Z2869,Z7112,Z2869,Z2869⟩⟩,⟨⟨Z469,Z4170,Z469,Z469⟩,⟨(R Z1339 u122 122),(R Z5167 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2194,Z6714,Z2194,Z2194⟩,⟨(R u128 Z3085 128),Z7260,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4481 u109 109),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 Z1555 32),Z5336,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u15 Z2420 15),Z6823,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3413,(R Z7430 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3718,Z7702,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1097 u30 30),(R Z4756 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1879 53),(R Z5684 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R Z6982 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3886,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1196 32),(R (R Z4882 u78 78) u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2028,Z5964,Z2028,Z2028⟩,⟨(R u128 Z2905 128),Z7142,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4219,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),Z5204,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,(R Z6738 u30 30),Z2235,Z2235⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7298 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4524 u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5389,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6851,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3465,(R (R Z7450 u16 16) u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3746,(R Z7760 u30 30),(R u4 Z158 4)⟩,⟨Z1118,(R Z4780 u78 78),Z1118,Z1118⟩,⟨Z1942,(R Z5729 u109 109),Z1942,Z1942⟩,⟨(R u117 Z2781 117),Z7028,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4006 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z5069,Z1235,Z1235⟩,⟨(R u112 Z2065 112),Z6244,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2940 121),Z7184,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4270,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1424 91),Z5256,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2274 112),Z6757,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u128 Z3246 128),Z7350,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z950,Z4610,Z950,Z950⟩,⟨(R (R Z1738 u42 42) u50 50),Z5521,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6892,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3538,(R Z7472 u16 16),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7575,(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z4647 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,(R Z5561 u109 109),Z1813,Z1813⟩,⟨Z2671,Z6929,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z206 65),Z3831,Z7821,(R u65 Z206 65)⟩,⟨Z1153,(R Z4823 u78 78),Z1153,Z1153⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨(R u117 Z2833 117),(R Z7073 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4048 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,Z5135,Z1315,Z1315⟩,⟨(R u106 Z2169 106),(R Z6456 u30 30),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3039 121),Z7229,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4390 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1497,Z5304,Z1497,Z1497⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6785 u16 16),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3352,(R Z7404 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3680,Z7656,(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4721,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z5655 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6954,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,Z3874,Z254,Z254⟩,⟨Z1177,(R Z4857 u78 78),Z1177,Z1177⟩,⟨Z2013,(R Z5837 u109 109),Z2013,Z2013⟩,⟨Z2882,(R Z7118 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R Z487 u78 78),Z4177,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1372 91),(R Z5171 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2210,Z6720,Z2210,Z2210⟩,⟨Z3098,Z7274,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1562 32),Z5354,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2435 112),Z6827,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,(R Z7435 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,Z7727,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1102 u30 30),(R Z4763 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1900 117),Z5703,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),(R Z6997 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z323,(R Z3980 u78 78),Z323,Z323⟩,⟨Z1205,(R Z4897 u78 78),Z1205,Z1205⟩,⟨Z2040,Z6068,Z2040,Z2040⟩,⟨(R u57 Z2917 57),Z7159,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4224 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1391 91),Z5223,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6743,Z2239,Z2239⟩,⟨(R u128 Z3200 128),(R Z7302 u16 16),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u114 Z908 114),Z4545,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5395 u109 109),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6860,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3495,(R Z7456 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,Z7776,(R u68 Z163 68)⟩,⟨Z1122,(R Z4785 u78 78),Z1122,Z1122⟩,⟨Z1949,Z5744,Z1949,Z1949⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7042,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4019 u78 78) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5080 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2071 112),Z6280,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2947 57),(R Z7190 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4282 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1446 u96 96),Z5264,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6761,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u128 Z3292 128),(R Z7358 u30 30),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u91 Z961 91),Z4616,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5529,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2634,Z6901,Z2634,Z2634⟩,⟨Z3563,(R Z7477 u16 16),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7615,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z4697,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,(R Z5565 u109 109),Z1817,Z1817⟩,⟨(R u114 Z2694 114),(R (R Z6936 u16 16) u30 30),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3837,Z7827,(R u65 Z213 65)⟩,⟨Z1158,(R Z4840 u78 78),Z1158,Z1158⟩,⟨Z1986,Z5814,Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R Z7078 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4144,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5145,Z1322,Z1322⟩,⟨(R u106 Z2180 106),Z6473,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3066,Z7244,Z3066,Z3066⟩⟩,⟨⟨(R u15 Z720 15),Z4410,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1533,Z5309,Z1533,Z1533⟩,⟨Z2412,(R Z6789 u16 16),Z2412,Z2412⟩,⟨Z3359,(R Z7412 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,Z7667,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z4726,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),Z5662,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6965,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3878,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R Z4872 u78 78),Z1181,Z1181⟩,⟨Z2020,Z5866,Z2020,Z2020⟩,⟨(R u128 Z2890 128),Z7125,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4187,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1376 91),Z5187,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z6727,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7284,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1569 15),(R Z5365 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6835,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3430,(R Z7439 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R Z7743 u30 30),(R u4 Z145 4)⟩,⟨Z1107,(R Z4767 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1913 117),Z5707,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z7005,Z2753,Z2753⟩⟩,⟨⟨(R Z332 u79 79),(R Z3986 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1221,(R Z4901 u78 78),Z1221,Z1221⟩,⟨(R Z2052 u48 48),(R Z6112 u16 16),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2922 57),Z7167,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4242,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1405 32),Z5230,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2252,(R Z6749 u16 16),Z2252,Z2252⟩,⟨(R Z3233 u64 64),Z7316,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z924,(R Z4589 u109 109),Z924,Z924⟩,⟨(R u65 Z1694 65),Z5410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2502 112),Z6874,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3505,(R Z7462 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3791,Z7787,(R u68 Z167 68)⟩,⟨Z1126,(R (R Z4791 u78 78) u109 109),Z1126,Z1126⟩,⟨Z1961,Z5748,Z1961,Z1961⟩,⟨(R u117 Z2789 117),Z7050,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4033 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5103,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R Z6308 u16 16),Z2083,Z2083⟩,⟨(R u57 Z3000 57),(R Z7194 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4294,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1471 u30 30),(R Z5277 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2318,Z6768,Z2318,Z2318⟩,⟨(R u128 (R u112 Z3298 112) 128),Z7373,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4629 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5534 u109 109),Z1765,Z1765⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z3570,(R Z7483 u16 16),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7643 u30 30),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z4705,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z5580,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2704 114),(R Z6940 u16 16),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z225,Z3859,Z7840,Z225⟩,⟨Z1164,(R Z4846 u78 78),Z1164,Z1164⟩,⟨Z2000,(R Z5829 u109 109),Z2000,Z2000⟩,⟨(R u117 Z2847 117),(R Z7085 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,Z4156,Z461,Z461⟩,⟨Z1331,Z5161,Z1331,Z1331⟩,⟨(R (R u106 Z2187 106) u122 122),Z6577,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3074 u64 64),(R Z7250 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4416,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5328,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2416 15),Z6800,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3380,(R Z7421 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,Z7682,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z4732,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z5677,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6976,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨(R u32 Z1187 32),(R (R Z4878 u78 78) u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2024,Z5871,Z2024,Z2024⟩,⟨(R u128 Z2899 128),(R Z7134 u30 30),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z546,Z4206,Z546,Z546⟩,⟨(R u91 Z1381 91),Z5192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,(R Z6733 u16 16),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7294 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z885,Z4509,Z885,Z885⟩,⟨Z1594,(R Z5382 u109 109),Z1594,Z1594⟩,⟨(R u112 Z2487 112),(R Z6843 u30 30),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3456,(R (R Z7446 u16 16) u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,(R Z7751 u30 30),(R u4 Z154 4)⟩,⟨Z1114,(R Z4773 u78 78),Z1114,Z1114⟩,⟨Z1935,Z5722,Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z7018,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3996 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1231,Z5059,Z1231,Z1231⟩,⟨(R u112 Z2058 112),(R Z6196 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2929 57),(R Z7178 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1413 32),Z5234,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6753,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u128 Z3242 128),Z7339,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4602,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1706 u113 113),Z5414,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2602 114),(R Z6886 u16 16),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3528,(R Z7468 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3805,Z7803,(R u68 Z171 68)⟩,⟨Z1130,(R Z4797 u78 78),Z1130,Z1130⟩,⟨Z1968,Z5752,Z1968,Z1968⟩,⟨(R u53 Z2809 53),Z7062,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4037 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5110,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6328 u16 16),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3011 57),(R Z7198 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z659,Z4306,Z659,Z659⟩,⟨Z1475,Z5283,Z1475,Z1475⟩,⟨Z2348,Z6775,Z2348,Z2348⟩,⟨(R u128 (R u112 Z3307 112) 128),Z7384,(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4636 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1776,Z5540,Z1776,Z1776⟩,⟨Z2658,Z6915,Z2658,Z2658⟩,⟨Z3593,Z7492,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37163 ok37163)
