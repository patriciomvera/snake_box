import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s15789 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 936830091722489876) (lf 155659) (lf 155659)) (lf 16912982202) (lf 13355992208999971373098) (lf 125356808634426)) (node (node (lf 9731956877) (lf 122056796831776) (lf 9731956877) (lf 9731956877)) (lf 15638143177) (lf 2007269) (lf 9298122879135705120814)) (node (node (lf 17044242358287) (lf 12348538936) (lf 17044242358287) (lf 17044242358287)) (lf 14832836757) (lf 3227913) (lf 1022431474018287628)) (node (lf 3959808043) (lf 1144037465621446814) (lf 3227993) (lf 15235481688))) (node (node (node (lf 1384601) (lf 14899380244) (lf 1384601) (lf 1384601)) (lf 4765294659) (lf 1957999) (lf 136353804124246)) (node (node (lf 12013723795) (lf 13153894432) (lf 12013723795) (lf 12013723795)) (lf 130306155323533) (lf 16577781975) (lf 126456320278586)) (node (node (lf 1297089471455674384) (lf 13288128574) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 119311441649815) (lf 3211543) (lf 1044959918186889238)) (node (lf 34637904994319) (lf 1876195) (lf 3391851) (lf 7674638245168773726220))) (node (node (node (lf 1155085) (lf 7674674279463350894614) (lf 1155085) (lf 1155085)) (lf 56630151028807) (lf 16040714415) (lf 136354877866086)) (node (node (lf 1677910037) (lf 936838887815757860) (lf 1677910037) (lf 1677910037)) (lf 122609439695047) (lf 1121530463204868280) (lf 9150621000632472748108)) (node (node (lf 1368103) (lf 127557308317776) (lf 1368103) (lf 1368103)) (lf 66526963769369) (lf 3440943) (lf 1022435873675477028)) (node (lf 97318457376912) (lf 108203214782563297027211302) (lf 3219847) (lf 675618013592076302))) (node (node (node (lf 783713206245908618) (lf 84666556350490) (lf 783713206245908618) (lf 783713206245908618)) (lf 7047028807) (lf 2056403) (lf 136350046027806)) (node (node (lf 972878684850667668) (lf 8560226090190170095654) (lf 972878684850667668) (lf 972878684850667668)) (lf 123709085556881) (lf 2089087) (lf 136354877866086)) (node (lf 7046766629) (lf 9150593986187843141784) (lf 3260741) (lf 124808529051710)) (node (lf 1531963) (lf 8121032805) (lf 112160789856286) (lf 828740400922951694)))) (node (node (node (node (lf 1335435) (lf 90169885884436) (lf 1335435) (lf 1335435)) (lf 69823216705583) (lf 1941675) (lf 1671244)) (node (node (lf 14026940557) (lf 122056931065888) (lf 14026940557) (lf 14026940557)) (lf 13758980235) (lf 8121147479) (lf 136351119769646)) (node (node (lf 122606218076311) (lf 1044956072177893432) (lf 122606218076311) (lf 122606218076311)) (lf 1098999269854691524) (lf 3244301) (lf 15234859020)) (node (lf 12550758539) (lf 193520556769360) (lf 3375457) (lf 78074720927756))) (node (node (node (lf 1006739467) (lf 84672461881366) (lf 1006739467) (lf 1006739467)) (lf 1613893) (lf 909359) (lf 1867876)) (node (node (lf 151734215417874) (lf 13288128544) (lf 151734215417874) (lf 151734215417874)) (lf 8707800064226900869260) (lf 13872496543863466164280) (lf 9371972912422530613306)) (node (node (lf 11208532131) (lf 14496235582) (lf 11208532131) (lf 11208532131)) (lf 122609976533143) (lf 3162395) (lf 1022431474957811738)) (node (lf 97318524477583) (lf 1876069) (lf 3408241) (lf 936825693676224524))) (node (node (node (lf 13691363466) (lf 936831191234363414) (lf 13691363466) (lf 13691363466)) (lf 12027736550504451858498) (lf 202317522337840) (lf 139654620758136)) (node (node (lf 2214797333) (lf 14765293604) (lf 2214797333) (lf 2214797333)) (lf 131406606491791) (lf 2072827) (lf 8412724217184495861838)) (node (node (lf 95668787273890) (lf 15571058792) (lf 95668787273890) (lf 95668787273890)) (lf 15101272279) (lf 3473717) (lf 1022435873809694758)) (node (lf 3825508373) (lf 9076870068535266394310) (lf 3441021) (lf 693632412101591054))) (node (node (node (lf 927837191354310794) (lf 96767358402586) (lf 927837191354310794) (lf 927837191354310794)) (lf 5973352521) (lf 2007157) (lf 9150620975343705309214)) (node (node (lf 102815008776331) (lf 103365904662576) (lf 102815008776331) (lf 102815008776331)) (lf 1008921229322190992) (lf 1720444884832075838) (lf 9150621013826612281444)) (node (lf 11342766245) (lf 138553499295948) (lf 3260743) (lf 1022435875957178438)) (node (lf 103916399648923) (lf 8121032777) (lf 123155906297886) (lf 114358739402766)))) (node (node (node (node (lf 1597603) (lf 891794094777942036) (lf 1597603) (lf 1597603)) (lf 69823216607263) (lf 1859787) (lf 139651667968076)) (node (node (lf 1543675923) (lf 972878680487821344) (lf 1543675923) (lf 1543675923)) (lf 44535388872717) (lf 1040503) (lf 7600977394952135344186)) (node (node (lf 122056462254230) (lf 107764756545596) (lf 122056462254230) (lf 122056462254230)) (lf 1098999269451923604) (lf 3244303) (lf 1022431474555158548)) (node (lf 3288637453) (lf 123710025179345) (lf 3375461) (lf 82472767504396))) (node (node (node (lf 10403029131) (lf 122055857274902) (lf 10403029131) (lf 10403029131)) (lf 13490495683) (lf 8523735119) (lf 2080894)) (node (node (lf 118208171548823) (lf 14496235552) (lf 118208171548823) (lf 118208171548823)) (lf 1695823) (lf 136905641238745) (lf 9371873843126332932172)) (node (node (lf 12013887651) (lf 127556503011396) (lf 12013887651) (lf 12013887651)) (lf 9076798002144061571222) (lf 3244321) (lf 16845586458)) (node (lf 1071953480082866342) (lf 128108474179749) (lf 3506545) (lf 114358605185036))) (node (node (node (lf 9961448981879765196810) (lf 114359276273686) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1035941177416278210) (lf 13651140118578578866258) (lf 8412553054010376405022)) (node (node (lf 5972959257) (lf 7674674288259443916838) (lf 5972959257) (lf 5972959257)) (lf 53331750412365) (lf 208915598884980) (lf 9298167937122211463254)) (node (lf 126455515504802) (lf 136904298930391) (lf 3440955) (lf 16845766704)) (node (lf 3825524759) (lf 1908841) (lf 3383707) (lf 936826793187606542))) (node (node (node (lf 3288473615) (lf 10335272986) (lf 3288473615) (lf 3288473615)) (lf 14027399367) (lf 8389566565) (lf 8412553062806469427246)) (node (node (lf 102264984453258) (lf 108863462883376) (lf 102264984453258) (lf 102264984453258)) (lf 1728707) (lf 140204511772894) (lf 1022395190134030348)) (node (lf 11879653541) (lf 123710025097375) (lf 3457357) (lf 124809469624400)) (node (lf 1126003273486385306) (lf 136904835899593) (lf 138549069316126) (lf 127552879132686)))) (node (node (node (node (lf 1188989886728962064) (lf 8560226080294565445652) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1540272) (lf 9224444023323630321834) (lf 136353267253326)) (node (node (lf 10403094675) (lf 12616957984) (lf 10403094675) (lf 10403094675)) (lf 121510062301381) (lf 16712130791) (lf 8265069188806141919290)) (node (node (lf 53328528793617) (lf 14765490236) (lf 53328528793617) (lf 53328528793617)) (lf 48934106488855) (lf 3195157) (lf 124804636344342)) (node (lf 1433647) (lf 123709958062288) (lf 3359079) (lf 936825693675978764))) (node (node (node (lf 11476787339) (lf 7674593214670058078230) (lf 11476787339) (lf 11476787339)) (lf 15369609413) (lf 16040911055) (lf 139653010145376)) (node (node (lf 117657945956498) (lf 91270471270436) (lf 117657945956498) (lf 117657945956498)) (lf 122609573945543) (lf 1121531563521933496) (lf 8412724216084984234060)) (node (node (lf 125355601207458) (lf 127556637229126) (lf 125355601207458) (lf 125355601207458)) (lf 1777753) (lf 3375405) (lf 1859616)) (node (lf 1450033) (lf 1892455) (lf 3408249) (lf 7305577264003856629774))) (node (node (node (lf 96217938927759) (lf 14899396630) (lf 96217938927759) (lf 96217938927759)) (lf 1646665) (lf 2007219) (lf 9298086841542593069086)) (node (node (lf 14563877015) (lf 936839987327385638) (lf 14563877015) (lf 14563877015)) (lf 6510223437) (lf 1139548161054703836) (lf 126458870415456)) (node (lf 3825541159) (lf 16711950553) (lf 3547567) (lf 1044959920468590648)) (node (lf 991289) (lf 8121032807) (lf 3506559) (lf 738668408375377934))) (node (node (node (lf 5435957261) (lf 14765211674) (lf 5435957261) (lf 5435957261)) (lf 14564270277) (lf 16712114405) (lf 9150503890549486485550)) (node (node (lf 34636831121435) (lf 14899609648) (lf 34636831121435) (lf 34636831121435)) (lf 14832836819) (lf 3514795) (lf 1022408384273760268)) (node (lf 15637815465) (lf 140202699579551) (lf 3457359) (lf 13959651408)) (node (lf 8389107771) (lf 1049465172316979368) (lf 112162668904506) (lf 82473304375316))))) (node (node (node (node (node (lf 548875) (lf 972858889278324756) (lf 548875) (lf 548875)) (lf 4228341807) (lf 1958125) (lf 136351925076026)) (node (node (lf 11879456911) (lf 1044925280483049504) (lf 11879456911) (lf 11879456911)) (lf 1663051) (lf 2023543) (lf 123156980039726)) (node (node (lf 34636696870935) (lf 8560226100085774745656) (lf 34636696870935) (lf 34636696870935)) (lf 16443449541) (lf 3260681) (lf 1022435872064864268)) (node (lf 11745452195) (lf 1144037465621381278) (lf 3277145) (lf 1859804))) (node (node (node (lf 1646745) (lf 127553281785876) (lf 1646745) (lf 1646745)) (lf 13356277955) (lf 909415) (lf 138552827412566)) (node (node (lf 14161207443) (lf 936857579513495584) (lf 14161207443) (lf 14161207443)) (lf 121509793800333) (lf 2039929) (lf 138550948364346)) (node (node (lf 10625756950164884619280) (lf 120960238354494) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 135804250415255) (lf 3227927) (lf 15234940950)) (node (lf 34637770711055) (lf 1892579) (lf 3457387) (lf 96766418878476))) (node (node (node (lf 1207006482650996746) (lf 990893083158052886) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 56630687948871) (lf 7449944145) (lf 138553901154406)) (node (node (lf 2214797335) (lf 11006361636) (lf 2214797335) (lf 2214797335)) (lf 122609439694991) (lf 1024123) (lf 123159127523406)) (node (node (lf 6912598055) (lf 14765719640) (lf 6912598055) (lf 6912598055)) (lf 12691792317210438467608) (lf 3457327) (lf 1044959919126413348)) (node (lf 12550824099) (lf 131407277777063) (lf 3375485) (lf 999881590177972238))) (node (node (node (lf 927828394321764490) (lf 122056125710362) (lf 927828394321764490) (lf 927828394321764490)) (lf 5436416069) (lf 1859795) (lf 138549069316126)) (node (node (lf 1269787) (lf 118758396592166) (lf 1269787) (lf 1269787)) (lf 1008921229322191048) (lf 1720444884832141422) (lf 139654889193596)) (node (lf 3825606697) (lf 15101305037) (lf 3293509) (lf 14898978878)) (node (lf 34638710399003) (lf 7047258185) (lf 113260301500446) (lf 103363622961166)))) (node (node (node (node (lf 1597579) (lf 96766955749396) (lf 1597579) (lf 1597579)) (lf 4228243487) (lf 1958115) (lf 123158993305676)) (node (node (lf 14027202705) (lf 936845484885409824) (lf 14027202705) (lf 14027202705)) (lf 13893198019) (lf 991351) (lf 139649654702126)) (node (node (lf 122606218076303) (lf 14899675192) (lf 122606218076303) (lf 122606218076303)) (lf 990910679371776148) (lf 3260685) (lf 1022431474152505358)) (node (lf 837765199679471754) (lf 193520556703776) (lf 3408225) (lf 666609712812425228))) (node (node (node (lf 1812045835) (lf 828744798566613014) (lf 1812045835) (lf 1812045835)) (lf 1459208065542299714) (lf 8523735143) (lf 1884262)) (node (node (lf 10201768082) (lf 972891874627551264) (lf 10201768082) (lf 10201768082)) (lf 8707854109071898132620) (lf 136905775456473) (lf 8412643151291691417676)) (node (node (lf 12013838499) (lf 1802302) (lf 12013838499) (lf 12013838499)) (lf 135804653068439) (lf 3195163) (lf 1022435873004388378)) (node (lf 131403519221927) (lf 57731139018789) (lf 3441009) (lf 9395748876))) (node (node (node (lf 13691388045) (lf 1044917583901868054) (lf 13691388045) (lf 13691388045)) (lf 127008023044291) (lf 202317522141232) (lf 139654889193596)) (node (node (lf 3825410069) (lf 14899511332) (lf 3825410069) (lf 3825410069)) (lf 8781650092566125297862) (lf 2089211) (lf 9371954909019137376334)) (node (node (lf 1035923583082487970) (lf 15571075176) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 14564384969) (lf 3424567) (lf 1044959919260631078)) (node (lf 1387172460931514404) (lf 9076870068535266394278) (lf 3473789) (lf 84671925010446))) (node (node (node (lf 1187857) (lf 828746997992718362) (lf 1187857) (lf 1187857)) (lf 7047094345) (lf 8389599349) (lf 7527109347266800336942)) (node (node (lf 86871821664394) (lf 936845484885524528) (lf 86871821664394) (lf 86871821664394)) (lf 1008921229322158224) (lf 140204310388959) (lf 9298194966416557129828)) (node (lf 11879653543) (lf 140202833862871) (lf 3342663) (lf 1044959921408114758)) (node (lf 103916399583387) (lf 8121032745) (lf 125354929586206) (lf 14765113358)))) (node (node (node (node (lf 106663500726410) (lf 972858889278570516) (lf 106663500726410) (lf 106663500726410)) (lf 12685090993) (lf 1859755) (lf 1687630)) (node (node (lf 1812111379) (lf 122058139172896) (lf 1812111379) (lf 1812111379)) (lf 1495239061920104516) (lf 7986798679) (lf 112162668904506)) (node (node (lf 122056462254222) (lf 108864268189756) (lf 122056462254222) (lf 122056462254222)) (lf 1098999269854576788) (lf 3260687) (lf 1022435872601735188)) (node (lf 4094042125) (lf 123709890961617) (lf 3391845) (lf 6789095450437302304780))) (node (node (node (lf 11476770955) (lf 1044917583901622294) (lf 11476770955) (lf 11476770955)) (lf 13758931139) (lf 8523735087) (lf 125359358771296)) (node (node (lf 118208171532435) (lf 1802272) (lf 118208171532435) (lf 118208171532435)) (lf 44535523106831) (lf 136905641238713) (lf 123158993305676)) (node (node (lf 1351717) (lf 114362497499206) (lf 1351717) (lf 1351717)) (lf 9076770979996205891734) (lf 3277089) (lf 124805575901216)) (node (lf 1071953480082866318) (lf 9003074085041039229124) (lf 3424627) (lf 14765096972))) (node (node (node (lf 9961593097067841052682) (lf 118757322850326) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1035945575462789314) (lf 2023669) (lf 7896134291938117009438)) (node (node (lf 5973155865) (lf 990893084231794726) (lf 5973155865) (lf 5973155865)) (lf 5436465229) (lf 1711436586065756220) (lf 9298194958719975735382)) (node (lf 1384489) (lf 136903762043081) (lf 3473723) (lf 1022425979412856888)) (node (lf 4228177943) (lf 7047274597) (lf 3408255) (lf 122055320403982))) (node (node (node (lf 5435957263) (lf 8560226083593100328986) (lf 5435957263) (lf 5435957263)) (lf 14564270279) (lf 1024117) (lf 9371783754641110941742)) (node (node (lf 1302559) (lf 114361021104176) (lf 1302559) (lf 1302559)) (lf 1728659) (lf 140204511707358) (lf 1022399588180606988)) (node (lf 12416524453) (lf 140202833862815) (lf 3359055) (lf 1044959922079203408)) (node (lf 1126002723126591642) (lf 136904835899561) (lf 113261375242286) (lf 675621310113693716)))) (node (node (node (node (lf 1253521) (lf 114359142055956) (lf 1253521) (lf 1253521)) (lf 1507504) (lf 16980484325) (lf 1753174)) (node (node (lf 12013707411) (lf 127550328651808) (lf 12013707411) (lf 12013707411)) (lf 114912724033677) (lf 16712130775) (lf 117660227125306)) (node (node (lf 1297054836638023696) (lf 14899707964) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 119311441748119) (lf 3277077) (lf 1022418280549646358)) (node (lf 26941189349391) (lf 123709823844560) (lf 3424615) (lf 9395503116))) (node (node (node (lf 13624270987) (lf 990883187553255446) (lf 13624270987) (lf 13624270987)) (lf 1026932878649893058) (lf 16040911023) (lf 126459138850916)) (node (node (lf 117658348617879) (lf 96768029491236) (lf 117658348617879) (lf 117658348617879)) (lf 114912858267791) (lf 1121531563521802424) (lf 8486529206778466173004)) (node (node (lf 125355601207458) (lf 118761215164496) (lf 125355601207458) (lf 125355601207458)) (lf 66526963769431) (lf 3440941) (lf 2056224)) (node (lf 401455) (lf 57731273252903) (lf 3424633) (lf 7674512145478718750734))) (node (node (node (lf 113810124972175) (lf 127553416003606) (lf 113810124972175) (lf 113810124972175)) (lf 4899528773) (lf 2023651) (lf 8486466131094915432478)) (node (node (lf 12416393365) (lf 11140579366) (lf 12416393365) (lf 12416393365)) (lf 101553310987325458780586000) (lf 1139548161054703804) (lf 136354475212896)) (node (lf 7046766631) (lf 15101272217) (lf 3178821) (lf 15235219512)) (node (lf 16711622825) (lf 7047274569) (lf 3539327) (lf 91268994875406))) (node (node (node (lf 3288604689) (lf 14899429402) (lf 3288604689) (lf 3288604689)) (lf 15638012101) (lf 2040053) (lf 9371864819434403758126)) (node (node (lf 18144022421519) (lf 127555160834096) (lf 18144022421519) (lf 18144022421519)) (lf 14564352197) (lf 3383707) (lf 1022418279878557708)) (node (lf 15637881001) (lf 140202699514015) (lf 3244369) (lf 16846028880)) (node (lf 8389107771) (lf 1117020816129196200) (lf 117660227125306) (lf 84672327663636))))) (node (node (node (node (node (lf 548883) (lf 9932374036) (lf 548883) (lf 548883)) (lf 4228341791) (lf 1941731) (lf 139650460008506)) (node (node (lf 14026940559) (lf 11006148640) (lf 14026940559) (lf 14026940559)) (lf 5302231115) (lf 8523817079) (lf 125356003328046)) (node (node (lf 34636696870927) (lf 114361557975096) (lf 34636696870927) (lf 34636696870927)) (lf 14564237461) (lf 3326217) (lf 124809469067276)) (node (lf 12550791339) (lf 1843297) (lf 3342681) (lf 15571116136))) (node (node (node (lf 1646761) (lf 693636810148102166) (lf 1646761) (lf 1646761)) (lf 14161600707) (lf 1040495) (lf 139652339056726)) (node (node (lf 12013756563) (lf 972886377069330464) (lf 12013756563) (lf 12013756563)) (lf 8707854109071898132676) (lf 66527500640313) (lf 139650460008506)) (node (node (lf 1297089471455625232) (lf 1044949469739221054) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 122609976631495) (lf 3277079) (lf 16845553686)) (node (lf 91277957943850287122169894) (lf 1859779) (lf 3285391) (lf 7674674273965792755724))) (node (node (node (lf 9664831626) (lf 101165136543766) (lf 9664831626) (lf 9664831626)) (lf 12027664488512367419458) (lf 7047094321) (lf 139653412798566)) (node (node (lf 3825410071) (lf 114360215797796) (lf 3825410071) (lf 3825410071)) (lf 131406606491847) (lf 1040507) (lf 125358150811726)) (node (node (lf 10847144907794660253730) (lf 14899937368) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 12691900403601495359512) (lf 3375413) (lf 15235055652)) (node (lf 12550824083) (lf 135805324288167) (lf 3391869) (lf 82472901722126))) (node (node (node (lf 927837190414786698) (lf 10335027226) (lf 927837190414786698) (lf 927837190414786698)) (lf 5973286981) (lf 1728691) (lf 8486529181489698734110)) (node (node (lf 1270031589404983306) (lf 14899527718) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 8265082710607389065360) (lf 14093884496544902529086) (lf 9371972933313251541088)) (node (lf 7046832169) (lf 16980386013) (lf 3342661) (lf 15235317828)) (node (lf 11585104751533025091626) (lf 7047258153) (lf 117658348077086) (lf 9529966606)))) (node (node (node (node (lf 1335443) (lf 828743699457835028) (lf 1335443) (lf 1335443)) (lf 8523341871) (lf 1958091) (lf 125358016593996)) (node (node (lf 936845489248256140) (lf 11811553312) (lf 936845489248256140) (lf 936845489248256140)) (lf 13893197963) (lf 8523800679) (lf 9371954891426951331886)) (node (node (lf 122606218043535) (lf 127555697705016) (lf 122606218043535) (lf 122606218043535)) (lf 1098999269854691476) (lf 3326221) (lf 15234875406)) (node (lf 3288686605) (lf 123710025212121) (lf 3473761) (lf 6789068428839538032652))) (node (node (node (lf 1812062219) (lf 82467533094934) (lf 1812062219) (lf 1812062219)) (lf 11953940561512800755778) (lf 7449927759) (lf 2031736)) (node (node (lf 5838725143) (lf 1044949469739221024) (lf 5838725143) (lf 5838725143)) (lf 8707854107422429315212) (lf 136905775456441) (lf 8486430127586663841868)) (node (node (lf 11476983971) (lf 1818686) (lf 11476983971) (lf 11476983971)) (lf 9076798002144061571270) (lf 3178785) (lf 1044959918455324698)) (node (lf 131403519221903) (lf 13134604255219359170596) (lf 3457393) (lf 107761535320076))) (node (node (node (lf 1171471) (lf 10066837526) (lf 1171471) (lf 1171471)) (lf 127008023109831) (lf 974965) (lf 7896044219945569435678)) (node (node (lf 5972893717) (lf 127554355527716) (lf 5972893717) (lf 5972893717)) (lf 8781587041621250719886) (lf 2056379) (lf 9150611994532729618510)) (node (lf 126455112851618) (lf 16711885015) (lf 3359035) (lf 15235072038)) (node (lf 4228325415) (lf 9076843046387410583718) (lf 3506557) (lf 792711602964267022))) (node (node (node (lf 1140973581) (lf 103364428267546) (lf 1140973581) (lf 1140973581)) (lf 7047159881) (lf 8121131109) (lf 102266258800686)) (node (node (lf 102265185853586) (lf 11811668016) (lf 102265185853586) (lf 102265185853586)) (lf 1008921229187940496) (lf 1148555360443678942) (lf 9298276031209849946212)) (node (lf 12416524455) (lf 123710025162911) (lf 3375437) (lf 15235334214)) (node (lf 1126003273486450858) (lf 136904835916005) (lf 126454441230366) (lf 1044957168870948878)))) (node (node (node (node (lf 204817) (lf 9932619796) (lf 204817) (lf 204817)) (lf 12617973936) (lf 2056363) (lf 123159127523406)) (node (node (lf 1812127763) (lf 1044936275599491104) (lf 1812127763) (lf 1812127763)) (lf 1495239061920104460) (lf 974951) (lf 8265060181606887161914)) (node (node (lf 122056462221454) (lf 114361826410556) (lf 122056462221454) (lf 122056462221454)) (lf 1761367) (lf 3326223) (lf 1044959918052671508)) (node (lf 4093943821) (lf 123709958095064) (lf 3424613) (lf 84671790792716))) (node (node (node (lf 13624254603) (lf 10066591766) (lf 13624254603) (lf 13624254603)) (lf 15369543875) (lf 7449731119) (lf 126458870415456)) (node (node (lf 86871620378770) (lf 1818656) (lf 86871620378770) (lf 86871620378770)) (lf 12322920481182758551622) (lf 136904835801273) (lf 125358016593996)) (node (node (lf 827429) (lf 14765572166) (lf 827429) (lf 827429)) (lf 9076798002144061472918) (lf 3227943) (lf 124805710135328)) (node (lf 1071953480082833550) (lf 9003074085041039229092) (lf 3252619) (lf 127552744914956))) (node (node (node (lf 9961593105863934074890) (lf 14765178902) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1035945575865450695) (lf 2007267) (lf 8486430102297896402974)) (node (node (lf 10268893333) (lf 101166210285606) (lf 10268893333) (lf 10268893333)) (lf 6510223439) (lf 208915598884924) (lf 9298276023513268551766)) (node (lf 2751782949) (lf 136903762043033) (lf 3522875) (lf 1022431476971077688)) (node (lf 1396180759832100902) (lf 66527500755045) (lf 3441023) (lf 1044913185855111182))) (node (node (node (lf 2214731789) (lf 114359544709146) (lf 2214731789) (lf 2214731789)) (lf 15638012103) (lf 958565) (lf 7600977388355065577518)) (node (node (lf 18144022454295) (lf 118759067680816) (lf 18144022454295) (lf 18144022454295)) (lf 14430134467) (lf 1148555360443678942) (lf 1022401787203895308)) (node (lf 15637749925) (lf 140202699579599) (lf 3408207) (lf 13959454800)) (node (lf 1548349) (lf 1117020816129425608) (lf 1425454) (lf 6789077440436839301140)))) (node (node (node (node (lf 1384593) (lf 118757188632596) (lf 1384593) (lf 1384593)) (lf 12617973936) (lf 15906676941) (lf 123159664394326)) (node (node (lf 14161191059) (lf 507936) (lf 14161191059) (lf 14161191059)) (lf 130306960662733) (lf 17114783975) (lf 123157785346106)) (node (node (lf 10625756950164884619280) (lf 127555966140476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 122610110881991) (lf 3326229) (lf 1022431474689376278)) (node (lf 34637904994343) (lf 827491) (lf 3457383) (lf 738667308863750156))) (node (node (node (lf 11476885643) (lf 91269531746326) (lf 11476885643) (lf 11476885643)) (lf 1630279) (lf 17114718415) (lf 136354743648356)) (node (node (lf 117658348609682) (lf 990893084097576996) (lf 117658348609682) (lf 117658348609682)) (lf 131406606508239) (lf 9187586568371679461560) (lf 9150611993433217990732)) (node (node (lf 15302172834) (lf 14765654096) (lf 15302172834) (lf 15302172834)) (lf 53332287348761) (lf 3457325) (lf 1022408385884373028)) (node (lf 11879702697) (lf 108203214782563847118798918) (lf 3449251) (lf 5682272792713718054926))) (node (node (node (lf 113810124955787) (lf 738675003700281370) (lf 113810124955787) (lf 113810124955787)) (lf 5436416071) (lf 2023635) (lf 9298122870339612098590)) (node (node (lf 14563877013) (lf 108862791794726) (lf 14563877013) (lf 14563877013)) (lf 123709085573325) (lf 1139548161054572732) (lf 126459138850916)) (node (lf 3288670245) (lf 16711885001) (lf 3195205) (lf 16845865020)) (node (lf 16711622809) (lf 7047274537) (lf 95668115193886) (lf 7674638246268285353998))) (node (node (node (lf 5436088337) (lf 127553684439066) (lf 5436088337) (lf 5436088337)) (lf 14564335817) (lf 16980549861) (lf 113261375242286)) (node (node (lf 34636831121431) (lf 103366441533496) (lf 34636831121431) (lf 34636831121431)) (lf 14832787653) (lf 3178761) (lf 124803965501452)) (node (lf 385067) (lf 1144037465621446862) (lf 3178841) (lf 124809469689944)) (node (lf 1024061) (lf 1117020815994978472) (lf 1523770) (lf 738671705165398036))))) (node (node (node (node (node (lf 1204363) (lf 738671706910261268) (lf 1204363) (lf 1204363)) (lf 8523341883) (lf 1941707) (lf 113263388508236)) (node (node (lf 11879456909) (lf 828753594659684384) (lf 11879456909) (lf 11879456909)) (lf 13758980291) (lf 8121147495) (lf 126455514972206)) (node (node (lf 34636696838159) (lf 118759604551736) (lf 34636696838159) (lf 34636696838159)) (lf 14832672917) (lf 3195149) (lf 1044959917515800588)) (node (lf 12550758563) (lf 53332287299617) (lf 3318163) (lf 6789041407241773760524))) (node (node (node (lf 109962438312080) (lf 8559982887014198624278) (lf 109962438312080) (lf 109962438312080)) (lf 8338874188302428700867) (lf 909391) (lf 1835104)) (node (node (lf 14161240211) (lf 122059078811680) (lf 14161240211) (lf 14161240211)) (lf 8117504253868195217548) (lf 13872496543863466164312) (lf 9371954898024021098554)) (node (node (lf 2617548835) (lf 13959299134) (lf 2617548835) (lf 2617548835)) (lf 122609976631447) (lf 3326231) (lf 1022418280818081818)) (node (lf 97318524510351) (lf 1859747) (lf 3375473) (lf 103363488743436))) (node (node (node (lf 112159850864778) (lf 103364159832086) (lf 112159850864778) (lf 112159850864778)) (lf 12027736546106405347394) (lf 202317522337872) (lf 138555109113976)) (node (node (lf 5972893719) (lf 1044956070835716132) (lf 5972893719) (lf 5972893719)) (lf 122609439662223) (lf 1007675) (lf 136353267253326)) (node (node (lf 127005338427555) (lf 1818844) (lf 127005338427555) (lf 127005338427555)) (lf 12691900407449987383320) (lf 3424565) (lf 1022431475763118118)) (node (lf 102266595197074) (lf 128108608413863) (lf 3416479) (lf 6051225688587089690638))) (node (node (node (lf 927837191354318991) (lf 90170288537626) (lf 927837191354318991) (lf 927837191354318991)) (lf 7047028805) (lf 9224480056518695862450) (lf 9150611968144450551838)) (node (node (lf 102815008776339) (lf 101166881374256) (lf 102815008776339) (lf 102815008776339)) (lf 941365585509941392) (lf 1720444884832141374) (lf 9371981940512506298464)) (node (lf 7046897705) (lf 16980353229) (lf 3162439) (lf 1022431477910601798)) (node (lf 94905178124558541550600218) (lf 66527500738601) (lf 1294366) (lf 990906276760911886)))) (node (node (node (node (lf 1597587) (lf 103364025614356) (lf 1597587) (lf 1597587)) (lf 8523341855) (lf 1958059) (lf 126457528238156)) (node (node (lf 1204243) (lf 101159230963744) (lf 1204243) (lf 1204243)) (lf 1679437) (lf 8523800663) (lf 9298194936729743179822)) (node (node (lf 87421510402190) (lf 12616974396) (lf 87421510402190) (lf 87421510402190)) (lf 1098997070428668052) (lf 3162383) (lf 1022418280415428628)) (node (lf 4094042149) (lf 123710025212113) (lf 3490145) (lf 7674512144379207122956))) (node (node (node (lf 9597722763) (lf 972859988789952534) (lf 9597722763) (lf 9597722763)) (lf 1459221259681833026) (lf 7449927727) (lf 2064508)) (node (node (lf 10256777031044749778962) (lf 13959299104) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8707854109071898083468) (lf 136905775325369) (lf 9150512914241415659596)) (node (node (lf 12013854883) (lf 15570108478) (lf 12013854883) (lf 12013854883)) (lf 8191327264458147414166) (lf 3211553) (lf 15234973722)) (node (lf 792729753094504590) (lf 134705812644005) (lf 3482023) (lf 8560226075896518934540))) (node (node (node (lf 43433863667727) (lf 107762206408726) (lf 43433863667727) (lf 43433863667727)) (lf 963883583378350274) (lf 958563) (lf 102265185058846)) (node (node (lf 3825475609) (lf 96768163708966) (lf 3825475609) (lf 3825475609)) (lf 8781650092016033906830) (lf 2072701) (lf 9150621001731984375886)) (node (lf 126455515512999) (lf 14564384921) (lf 3391803) (lf 15235153968)) (node (lf 4228325399) (lf 9076870067985174806694) (lf 3359103) (lf 78069486583822))) (node (node (node (lf 2214731791) (lf 1044919782925123610) (lf 2214731791) (lf 2214731791)) (lf 13490512069) (lf 991349) (lf 8264979110216524578862)) (node (node (lf 102265185853578) (lf 107763951239216) (lf 102265185853578) (lf 102265185853578)) (lf 1761491) (lf 140204511772910) (lf 9298276032309361573990)) (node (lf 15637749927) (lf 140202833862863) (lf 3391821) (lf 1022435876628267088)) (node (lf 1126003273486450842) (lf 136904835915977) (lf 136350046027806) (lf 14899331086)))) (node (node (node (node (lf 598033) (lf 990906277163565076) (lf 598033) (lf 598033)) (lf 1540280) (lf 1663147) (lf 126457662455886)) (node (node (lf 10134659219) (lf 12348489760) (lf 10134659219) (lf 10134659219)) (lf 114912724082829) (lf 17114800375) (lf 113262180548666)) (node (node (lf 53328528793625) (lf 118759872987196) (lf 53328528793625) (lf 53328528793625)) (lf 48934106587207) (lf 3178773) (lf 15234924564)) (node (lf 1351112876781551652) (lf 123709958095056) (lf 3457381) (lf 792710503452639244))) (node (node (node (lf 10403045515) (lf 90170020102166) (lf 10403045515) (lf 10403045515)) (lf 15369576645) (lf 17114718439) (lf 138553498501216)) (node (node (lf 963857191877664914) (lf 15570108448) (lf 963857191877664914) (lf 963857191877664914)) (lf 12322920481182758551566) (lf 1121531563521933528) (lf 139651667968076)) (node (node (lf 11275640994) (lf 14899789894) (lf 11275640994) (lf 11275640994)) (lf 9076798001593970114710) (lf 3309863) (lf 124809065988128)) (node (lf 1071952929991475342) (lf 9003074083391570215076) (lf 3375481) (lf 6789068429939049660430))) (node (node (node (lf 9961593105864873607183) (lf 1044957169407819798) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 1035945575865442498) (lf 2007251) (lf 9150512888952648220702)) (node (node (lf 12416393367) (lf 103365233573926) (lf 12416393367) (lf 12416393367)) (lf 5436465169) (lf 139104127525053) (lf 125359358771296)) (node (lf 3288670247) (lf 15101272265) (lf 3350935) (lf 1022435875017654328)) (node (lf 1515577) (lf 57731273498665) (lf 3473791) (lf 9529720846))) (node (node (node (lf 3288473613) (lf 118757591285786) (lf 3288473613) (lf 3288473613)) (lf 14027399365) (lf 16980582645) (lf 112161863598126)) (node (node (lf 18144022454287) (lf 14765391920) (lf 18144022454287) (lf 18144022454287)) (lf 14430134419) (lf 3416479) (lf 1022407284762116108)) (node (lf 12416589993) (lf 122609976598687) (lf 3440975) (lf 15235416144)) (node (lf 499771) (lf 1117020816129425576) (lf 126455514972206) (lf 7969669061156398088212)))) (node (node (node (node (lf 1646737) (lf 14765162516) (lf 1646737) (lf 1646737)) (lf 1597507) (lf 16980484301) (lf 126458199326806)) (node (node (lf 10403111059) (lf 122058944577568) (lf 10403111059) (lf 10403111059)) (lf 121510062301325) (lf 17114783959) (lf 125356808634426)) (node (node (lf 1297089471455674392) (lf 13153894462) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 122610110881943) (lf 3162391) (lf 1022435872735952918)) (node (lf 26941189316623) (lf 843875) (lf 3359083) (lf 90169349013516))) (node (node (node (lf 13624369291) (lf 96767089967126) (lf 13624369291) (lf 13624369291)) (lf 47834058006599) (lf 17114718383) (lf 139653278580836)) (node (node (lf 1253401) (lf 103365099356196) (lf 1253401) (lf 1253401)) (lf 122609573945487) (lf 1121531562716496056) (lf 9371972922318135263308)) (node (node (lf 15302197413) (lf 14899871824) (lf 15302197413) (lf 15302197413)) (lf 66526963769417) (lf 3359023) (lf 1022418281489170468)) (node (lf 11879702673) (lf 108203214782563847118798886) (lf 3187075) (lf 675618011578810382))) (node (node (node (lf 113811198828687) (lf 828746997589868570) (lf 113811198828687) (lf 113811198828687)) (lf 5973286983) (lf 2023603) (lf 126454441230366)) (node (node (lf 14564139161) (lf 990906278371524646) (lf 14564139161) (lf 14564139161)) (lf 123709085556937) (lf 1139548160517701820) (lf 136354743648356)) (node (lf 3825541157) (lf 16711884953) (lf 3227973) (lf 114355853721662)) (node (lf 136351858360472) (lf 66527500754985) (lf 102265185058846) (lf 96766553096206))) (node (node (node (lf 5436219409) (lf 972867685371379744) (lf 5436219409) (lf 5436219409)) (lf 15638077641) (lf 2072821) (lf 117659421818926)) (node (node (lf 34636831121423) (lf 936849882932035640) (lf 34636831121423) (lf 34636831121423)) (lf 14832836805) (lf 3211529) (lf 1022425976460066828)) (node (lf 483371) (lf 1008928926440472734) (lf 3211609) (lf 1044959922616074328)) (node (lf 16980091067) (lf 614443) (lf 123157785346106) (lf 828743699054985236))))))
set_option maxRecDepth 524288 in
private def p15789 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28b606b80b485ef0bdc0078250945705ec1fc4a2982f60fea0c1c1b3036a060c0a64a27830a07b22a2c1350a89289601b8068944702740554a21909a0c644944a1f8902258a2e8c47d12c50d5624d802106aa12fc2e884ba943b00dc0314a1b837e06f40134a19887e254250bc41d090208e44b14a15893e25c21fbc2d107ed284e0ff84da9423106c4c54067810a019a507c41f12ad13b621e84ec941b107c1b384d8863b0c741b04a0b89f20e22504c43d06de13d2503c87b01ea21623e2c7d701fa1f12502c477097127b60bc83f8937b094400780b492a7027c05a42f7865e0cb417b80b48ba311e41fc45cf8676129a2e3c171026d17060bc83fa8b7b03ec45a45bb892e10f427a45b58106019a2d7c22304a5151623a854488030a14200419b886a066a2d6c4c30b9d14fe0dd853e87670e841d94493892626f22d0c4cb0b410fde21683f68637117418d45a5898e27b22d1c42912a5139e26284e683cf131c0f343bd873e0ef21dfc39f077d15be2e3856e8b27171c2c945998ba216622b0c5a50ac1142e2d2850a8a27169428945698b4a15a22afc5b50abd14d62da85348b0f16bc2d145858b5e16b22b2c5bd0b75151e2de85468aaf155c2b2456b8aae16122aec5570ad514de2c385368a5717042ae45058b8214aa00cc505003113fe27f801889fb13f400c49a588460e7c4d2458f898a163a0f2c4c703c9134626184d089ab130c26a43ad873a0eb2279c43f09e513b626584ec835705ac0d54a03810e01122cfc3a10b3d26462208990940310c44cf49ff80620112278c4cb09e113be26584ee89eb132c27a4227874a089a1e7c3a3079d0ed61d083b4879b0e8c1e643cb87460f2a1e4c3a3079107b626681ec83df13340f741f1899a07c24adc4c312b50ede1d083b689bf132426f44d989921362371c4c30dc527f60c9818f0f3d00ee030803900761062112c253074a089423342f585ea0bdc00949fb913224541c3891693bf03344ef49f988aa116c25b49f78076018a4fac135032d1b8e26286e293e70a1416882b693e311ec1af84ba92c31f940cf88da876711e44b083b293df126c23d834d0975278e177830e898311ec4f144bf897e114c26042fd88f60bf423345c588f60d7425b4591873e10bc24a85908b17162c2e2459182860efa18dc457063612ea2a0c541034915161ce85910a8a0eb40e583d103ae12e2269c4c309a514f62d7853c93db06040f245798b5e15e24f5c1c708cd165e2638181040607922cac1cb0b2e16bc2a4453b8b2a16f429d49e98a86154a4f3c1550e95166e24d8351096d15de2cd85bd0aed27961a6832c93c70d6418745018b6a140400c49e181ae009a2dfc57d0a3f16fc28f49d1823a148e4e8852293bf276c05489dd8afe14662e0851893b709941a345818b0216d44ecc531024916ce04880ae8a9716f42a544518b7a16cc22849d78b6a16024eac52d0a1f16fc28749d38b0227462da85308a0f170428349cf84fa12da4e6c3470a07006428185828627021401340ef81be009a076c0ef000e03b2185c30b08ae0c4a4e5c22504460c224b8c4cb12e126ce265849d086e13ba4c5c4c9131516864d984ee8803109c16984010b420ad24a5c3f51295156604580268aab15642aa459d8b5e16724e4c37312a1271e263820703c9271626281e4938715342e1458b8b8e162a2b9c5d10ae52706246842b09c526fe0418062937b090c1de49bb821600dc07549b984f6009a294c5bf0a5126de29989b58a0600622d0c5a10b8e15d2279c4cd09e526ce22f81ec9363109427145a38b461002276c49f09d913de27b85c4935f0b4c22549ad899a06140f849ab88b2119418644e9898a13a22c7c43109d10ba6174857289cf124427344f989f2163a4d4c09f01792676212899c866b0bc4179801283e713340f9432f866a117419744e588661314248820d09c90a2e146828b00250f061cf83c08b3f05bc0b483b489f70e8c1d3814a851313ec2cf8400850f0a241438012934f003c07549a587a60efa4d1c98d0ba926861d283a70025267e24784e28ae316bc2b8499d8922138a4cdc449133317142e385a8932f25342d3453f92a6112429f85d10b4d265626284e493270e8423e841b0769173e26a85c309f6173c271499180be06140d9498f8376112a4c4c9890b9d15062a0898d8b7a166a4a9c17d037606921ffc9530801066e1ff844b03360ada271c4c509c5262e1b2847f09b126262e885c28a8716bc2a148ab829210ec0a645038b4a140a1e1c22304a106ae1e181ab029504e60b48138914b14642e0852e813b027404d84669147228c452825d1155228e12f82691145261e06d8026827304a409c498582da009a4c1c0990155260604c897f81b602aa4bec27105720baa4bdc275004d25e645b8445115d25de0b48129029925d60b5814e8acf16fc2b349738996125c4b8c43f09dd136e264841b08fa136a4b7c1db03ba009a4b6c27f004d25ae22082ce8a9b17442a6496992be0e22174c5d10b110b8e171801f05d1259e168838a92cb13340ff84db081207b24b1c3a10765258613c84b692bf25342c444dd899213724aec3a104720eda4adc47303fa134a4acc5d30a9f171c2a749578992136a4aac2d10711254e2e385a092a3132c279494f838605324a6c5d10b9d0fde142824305690fd61fa802507ed) (q (ReplayFast.packedGroup 6 0x2a9e0948aa697030afc5bfc08505c90d0e1a1822a96fb020c01d4b7b850a0a4a18dc32f09360c6c1964abd84e209420dac01f157906be0da840f035d2de618c8912955701141534aa981822aa2053c0a715552dde0148b7692bb0fd420e895c96ef01b40214b75870e048a5b9c273004d16a601685a896b3030c5ac4b2b821a2caa5b8c2710576093a5b7c0a913ba0d1259ec0891679018e15f808500c50d0e2c183429547037c5514b6d878e05325b5c2a3008d2da603c829100852d9e015804293a3030c07a89d1015d2d960bd802696c700a4036805296c309cc1274b5f813e02e25aec09715492d6e21e895086eb04241ba4b5981ea26da04ec0ab08f602725abc221147d2c1e0648aa0806b029c0784033806600d420c4375863e0dd2540c1a300a105a60b48b068b530acc029424784420eec12344ed86ca16a21bac0d9150106b61ba84ec834f069c0d6841896ab04245404b53863202ba4e9c11d13a60d0a1d7c3af02712d4606c831f016d2d3e05489dd06852d36177834d08f60c3a5a5c11d114a02a25a4c26f058e282a4b6c08b12d9052e0d4814b001201925a3c26513692d1601680508e430c6439049a1806e26824f3c72b070e1ca2385c06f0e151d0e1e986c08e7b1cf44f3874296870344064871296830204017806095330e841d38a98967f02140178b3d853e011a39ec16102b61cf259dc07500fa1c0259cc773070e1dfa59bc02f00c91df63b883870ef92cd638983870e212cce04989de8b7f02bc2df834296630f641f0863a961f03545874b1d87420e9c58e4b2f8c6a0f543194b2d818602ba595c2bf15392ca63c08777070e1ce2593c299164b09dc11d46418c7a0f4c3204b2386f60de413e8abd05d52c861e98600853709dc044829b05d92c7e0a681b09577022455d49cf88b6115413f89ce9477116c22a8a3a963b05cc09d4b1b8062268258cc02300420fe258bc27f162b022c1754b13884a12144ca45038a060d0a588c403081206ca552c0d915492c3e04b80aa961b0bcc05c45838ac2160a585c16d02992c2604b80d501712c1e0948136941b11fc5064b058386061c0f64a45879e29141e44b03876e05d44b14b0181ba260a57fc49709dd2bf60458218931326242714493873e124a57dc489067628c62688a31094d2be606b80ba95ef16642e14af58b96161422349d98a022762579c3e1094d2bc623f895689bf0d9c26f495d89022572577c4a70b6e0ef2576c4a90aca16aa575c4a107912ba61b785ba95cf05d409f4ae586120c2c22e82f312fe12ea571c45d05e212dc570c27b04752b7e1218a010bae15e415a4add84520a4a54bc42505b2111a0f2c17f03c916a623f84dc8b27164c2d445d5952e17522dcc5930b712b6e23981f909a5265e4cb84e295b3265c22340a38142028c258c4b10956119a56bc0b915ab028c050846695a700bc04080448a2b157428a42af8806103415442a7855e101c1534ad184b60884054851d04552b3e1dd8144959b035c0b681de959701d4564c091158f13fc28c80a88b0316041a145278aba149a562c3871289143611585570a192b0e1fd8ac180420d8255fc08b05d92af600d836095770a7c1764ab981120baa55bc47b092e12e255ac27504a92ace229845d06190aae201840d055514762ab851c9563009400e82ea955f09842804aad82f60a0425a83fc86070bec1818466814b029401881e901e12aae0528466955302440544aa782d20522552c32101712a8e25a81de9543024c0544a9f8062011a02ac02900a92a76017808100c527162c3855313892a6e4ca895903c92a660b8813a9337266c2684a978aca12a254ac07100de222a3e6c07d00e61f32549c2690ee516be13785ae952315942ea4a8f89d2257c1c545218a321482546c03101d52a2e040804a8f9f04043e74a89830a25c422f81f2950f07bc0f8845f081e13ba285c50b0a352a160c281f2950726d42c183449503027c05b4a7f881e07ca53ec28107f910ce09a84750759084610884328b4b07e42d24433886613a22d0c1ff14be16844ab4451890e114253dc2ef08cd29e609a81ca94ef125c1ac84b68b3f11e42cf4a75892e13c2539ca1b036529c606a80b494df07f44fd4a6d93461642535c4a1079529a60c481f094cf02f44d480a103dd26de4db811a94cb11ac2684a6381b202ea530c16d029d168620184090b41297e229845909de103c0f64a5d887e06142d04a5b803e08ea52cc2ef061927ce00d82ec8b1f10c42c782d113e603fc1c540698ba613dc2684039807201a219ac18703120cd22cfc4990b3d13d624e843709e9295e1e884b694ab00240e34a51896e0bfc4b1459f87da0f241e684030876167c5288148931326242694a5388760f221dac47709320fb420d8a05076a076c095813694a304a41da4a0b8446093a2e6c4d105a2282c2e64a4f886e127413982810791293621b849d079e0f240b783fc94970bbc1844a4981ea2132523c8af11520acc3eb4a4582de0522521ca0d04760c3c520c0db144528fe1158a3d8aae006223ec41b08fa136251dc27304ea12da51cc03b059916de2cc85b687e322c4454831910690ece1f883b29467126c1a980250046007c23d82ef0b8a25ec13d8a328ba3106c2e84a37806e018251ac477140a0a0425d4a33861e0ccc04b80b4946313dc2dc4a2f813e) (ReplayFast.packedGroup 6 0x16a607b85a898ab03d42df4c5381a2030c38f476b8632140a390c0d1019e1d5a385c07d0e151b3e3bf87210ed517ee0ea85fa8b7f02542df46cd8d9e0f4c3664ac981822b22628c3a1074627b25c7c25f171d313e11d82790619313622d840b09de0df2625c4bb07420e8c1fa4a5b87420e9401882a314b62daa58dc09f163531265388332988f1d9418387829873025c61c4c4581120a7c02544fb82d606a427d4c43805e280a4ccc4491332134a618c45b07420e8c22a8c3109713106296811a964f0db453847478e8e1d9a549ca9304da09ac3b74a9395261dfa3c2c3a1074a2c9a3a3c77307761d1a3a6c74d0f0930fe1d183a716151d363a683bb0ed91d163c2876507561d12397c71716661cba61ec02303bd30ee22d8455097530e60868b508eb71d143ad81c90e2d30de1d083a3003e00741fc4c3587460e946114c3380022db2618c4bb050227b24d0c09f134130be14083f885d709f41754bcd82fa2f324e0c0751347032408d431384fa0c4a1e0c9c113460f02616c8b312860e1c49e4c2b869a12da2bbc3f70aee124a518c46b146130a649f893705661fba56fc28515bd303e2188c0e97670dbc50c49e982da052201dc1a7007512560148bb2885f035c5aa42cf83fe13b20d2c42f03490a360bb81c0823f125408f405d851a01741674597873a161a0d2c2030b2e050c4f481a4984f211c07d87e2984b044401b8114929713d44a54aef8912090c2168aee8b9f12242e74c2384ea0942610c8ef075622ea60fc3d1047a10da577c3d515dd2a464a684e4938b12145e88a9115e508462eb8210898b13142188285138919a61e98668983b022c1734a31890e0f645184af7877e2bdc2684c1b86e613c22eac4850baa2f42376c3d907a61bb260cc359182f11ec25d4c1584e6094a56cc42515b226c2609c22906113046056885496cb09fc5b245bb86f616ea2c5c2d50712162c2684c0f890a138a606c26700ee302e0688165136d0abe15582ff055d3026177834d06610b2e16582cd00be0e02603c02900a1301605d80b509362b52601c47709b129ee23d8a7a980307140f94bcf810e0a9a581c3a1179d061e0c38b02878312341e04a7788f629da521c45f1485165621981350b292ffe0648ac6823f047c2cb4bfd8806255a21bc49d086d05460118bfc825b04b40a849c9887e27224b5c05f12d52ff600d82e697f7127c1b584f097f3109c16a844697ef08a41e885d09777127c5dd4bab884e0b545d54bf5844608ea5f9c2d508952fc616c844a97df109422345bf818e16fa156c40d05592fb6263817f0b0d2bce2368af297d70b5416c86aa97d309e41884be784520c425f2c26d0a012f8e19884a107852f861ec849283ab081c0ea4bdf85aa0e2254dc17f084a2a6a5eec01d0036077a5e3c40f148914fe1ec81430a7d2bae21d8aea8143028405e4b1388060aac156827705d5299e0848a66930f05dc4c3454b803607020eacbc7162504860bf8a9a823f050c2a8854b03a9016600e80590305005608f801502412f6e56a80bc97b306bc0b7818297af035c05c4bd5898e05fc142858697a7050c1df4bd1890a26c24cfc425133d00f601e80f0979f0e8c1fa8784979b06ec219853b8a7627d25e5c1b91793075c10d4bc78ba6153c0f24bc589de13c421e837e9787137c08943c188560f020a5c16b02952f060b581c0977f245c48e84a511f9164606a85909163159425448779162214c07a8876977b0454088803700c92eee1bc84f0977300f45d64437886e0f225dbc5850b1911461cf845095db11e45764bb589320f222d1c1430b450efe21183d9090e0efa50eca1d03652ece0298bb193aa0472254c3d9090e12a24f5c00f002227aa5bdc2d316f52ebe02c808c9753109c5d44bad814e03c25d5c3e1088d2ea616984468b27164c2234ba7810e011a4d7c427135d2e960a185b68ddf0f843774ba3810e012a152c403081a0a925d0c27b07f92dbe2148448934f002c4d345998b32169a51cc40f0826105c51c49bf836226fc0db4b038386270c0f945b7890e108c1ec83bf0b6e12a2576c3b7160604da56dc03100911eae46181950f55164604b80b68a83050c2a085909387002400680ea8b732bb4224448b88ea0f8424585b90865169656d89c30b4916461e9859083cb07dc0f2448b83b2122c254434384ca0d0a5a5c0c916952d5e0668b6e95c7096c5ab42fb85f62b8a54dc4911535160e12f858293a302544e84acb81862b2a538c09714e12b7e2188ade95870a04561435580460d5229fc4290a7d2e6606b8b98971b09b45c645a980e616a2123c267048d2d4e0638b528297020c0a54b6d819202a2567c15b159d0c8e06c8322954705ec5514b3782de2db2249c42d092501560368054952b01cc54a47cd80fe1f322d9c0c10b65137e0408b36883f107c26f4a0b84de282a1e1c26f07852e7e220805f036d2a6e1038a9a938f05fc4e344e980d213a25a7c0cd169d03be0bb80ee973b05e41fe4583818e088418c822f0b060d12191c32301712e6e13882b904a92e660ef849b01712e5e01280230292003405c4b95810a0afc5c9c10b14392e4622082cc971f034c2804b8d81a612941a34b8b810e27fa5c4c083146d2e1e044829f153d2e1652683f4968b03dc5a2496d810a019201fc17912d900f601f803d08312e0e04581790381))) (q (q (ReplayFast.packedGroup 6 0x10023b8c42705aa1dc2286cb69052214320f3c17f17da154c0f347ab874211e4233472b80da2ec439542bb84e20aec5bf4785837e25bc10b477f89320fbc2e2477d88fe0c3a3b9c27f05d90f161e289768ee30e245db84468ed706ec5b747698156003409b453982fa2a4429c476788f60d643b2c49709751d8604381c08eb32e6406b81df14f602e23abc4cd01d91d56063876a8ea71e9c0c888be8e9f118c5f380428e97053c530816f097d1d1e231845d08c2115c5ed455984fa156239fc7c5020e03fc41a459588da2bba20ac4150b2901761bb805c8e230b4c388443382fe10ca39ec1bf175d1ce62358af6823f080c08f450b84b6142a129c27304a513ee0d484fa8e5b01bc5a2472b80da301a394c47f148510362068b128b2b102451c45418846150223ac4750b290bee22b82fa8e4f02644dd42db80fa0b6a0c7c2910e2904f609e84db0c0204d4461813f02e605c60b88214827b243c26d8b05027a230c3d5818f11da2e2c0f781f108b210244ab472190aa1fac07d88b28e3f03d442a46fd85de0d3438d42cd8806101c16645bd8fde16f442c4569863e298a289c07b01f226da195c0d7016a02ec1958ad48593010c37e82910ec109162da82c916f9000e289856900a6000c122432782da035c61f8c0502261c7c0a4814d1156126456a80b906520c9c2338aeb038e0fbc0c28a728e3f30fc06b816d001a04bc5cc80b9064e119a117c22104b608ba19bc2c715390bd626b89fa85170bbc24d89e4828f007c00e83fa80bb1104250824d079e25ac02e814705160bd405983368e3b121424686e08e3711ec186471580ea2d9a389c48906762bca388c285084e0ad20cbc49b08f630aa0bec17d0376065a386c00b001e03c2383c26504551a6616c82d30d311c160c281b08643009c07781790971094e1908aa5001e094a381c7e70346237a380cba304311bfe03a8b588df70dbc12742a9882e0aa22d2c2030b491be647487a3032a22ea0c0c18103491bde23a8a788deb0f444cd46f389a211344d844e9884a083c27446f1884a1122238c47109a11b3e0c28b9e8af707640e5456b92aa257c607453b820220c2291c45308ba0c42280c8610f9e20b21cec46b15f50a261ce82890a7227d2219c43303ee14ea27dc083178109be1378bf485d7148c08d40178e72005c035804300ea01bc280857b16761bc42b584fb0e0e1be436786ff04420eec37b86f30df61bd404a80f505d609242938b2c85d71b3c37f83190e0a1c0c15f839105d51bee5ca87048def01d42bd806f0de2268403a857b0dea140454c857b00ea140403786f109f61be437b8043167615ac38383ab0d9e1bfc1dd83a107461bf407c8665021a1c122bdc06f0af61c32367c2bb07460e9455e457b988614022b5c27f18a1142e11082448a0301ec3a740438eca010c17f8782894b01d4583850b16cd104604980f716950b6e12e89b480871d94021827b07420e8c515804308b6115462540438086054c20883a1074e04ec61f873c80871d943c1830700861c4c39c8b430eca1e0c3c2876f00fa2a4c563872b05b6296c38142db80861ce43b287830f0a2a4c5a187130ede01f420882db09fe14643bf8769155e14c42528acb16da047438f808f097b03cc51642db894a1ce43b287830f0a010c3b7807d15260e841d183a5078609bc158823b060e0a3c5a182db0a0215ea252c7650f061e1459440438eca1e0c3c28739097a1ce437d838708221d943c187851526129406883a1074a1c4427f80190a0e14642ae856b008608ec00f86cf158e0d144f384a30e2a2a7c38047158ece2db456580050e3a0924566874680871d943c187850e720e1c14782a30e0230cc02147118e721bec3b287830f0a0c1c59a470f81e62be237dc7650f061e1439c84bd0df51c2e0418b928df71e0c3b2878515261ce406885010a62049439c46cf862a1ce406887650f0a1d9c18c87710e3a035c5aa8729158e0c1c38844bd80d61c2c59d802f16d512963b287830f0a1ce41d083a3074a09bc2d7823b062a0a8c25e8b3b094912f63c1876507420e94137823b05460c1c3c287390efa0e1c59a8c5d0e011296068850288231d943c1878515261ce41d083a50e421cfc20884a50efe1dcc3838b3900fa0c1c1518715047609bc28184ff0d9e146458d8b070e5912963b287830e7e104439c87210f0a2a4c1d083a5060e12943ab87550df61c3c1c3807d054608ec13787530a0613fc18c85190e362c1c58d8726894b1d943c187850e7e104422d8455097a1ce43908a930f061d9418387850e7212943b787130e0601f452d8c590e9512963c18765060e1e1439c84a50eb20e1c59a87010546296c54589e70e162b1a3acc7830eca0c1c3c287390e961b6c03e870b06c62a2c380474b8f061ce43b284ff003214642b58b8d0e261c0c5838a5b0e551cfe1d083a702a61d2c0b3816102761cfa3a5c15307460e9c3ac8159029a1d2a208c4110e7201d439087650f061e1454989d888231ce43b287830f0a311c59a84110eae0e841d381c9027a1d02208c7390eca1e0c3c28b39188e2cd43be838500ea1c8454983870eaa12940b38c5b18ba13fc00c85190ad6102c2088aa9068a1c7418a810913420b341bf4c5d8e721d941d185af06522b2c38e4c5b8e721d943c1878500ea31664f38ac781262b1a62bc17b1371) (ReplayFast.packedGroup 6 0x29c0f140a3838e084c25680a3014e03b461280f08147251441088cb126e21ec49688b511f2033412f815d0a25015e02a81310452010c506801103fe11dc2648b0f00ae028c0598235017604ac50887e7092e0e0431381e105b6065c44040a386be028c05b4057941a004402a81ff08ee132411a828b021a04240798055161e04c4114804304f6283400881ff03ea11dc25184c908fa0ed450883f305fe16bc059821b025620b45d1849706fa0ac402b80b91372286c047806b02460b6c2a6886b0fc22034208888e824702fc2a681230392032c1d887d9092a1e72091c813100e204412f80d302be273205fc32503921e7c44289c1114a2db202bc2b1003602fc0e0819917220a0c0f381230f3e20244428075138214b4297850f0a32015c55087c68763217445187fd076221fa0f3c2db03ce224442f88a30ffe0ec61a389dd1541079e0f3878d0e561eda0f3c1e70f4a1e4c3c3807d0821079e03a8b4b0c6a18e42ff8093073e108c10381e685b7225c48383871209048e0af81c905b6048c192c81b100a0e1c40e42db85b61e3c03e878a85b701e403a88008247048c40188a31399048e091852d0a66143c02b87bb05b61ee2145c1310452010c0088477099202cc58781c6846b2b8417d800f058a02e424c8b18838f242c465819783922082098c3b115cd02ce0ee84ad15ad004602a81ff08ee132424d8131051e0044177819713de0d340ed81dd04260b044c583ef169a09ec4dc82c5076a1eac11a83250166071c004804901e21014145811300b60942202c377021a0b8c0464325869a0bbc24d8c0906660ddc19243ef869a0bbc24d8b0f013a3024199837718690b161148ae1008627aa160c4770992101426b809d061904c6506805503fe07d42fc819713de0f440eb8475002218345dd8a1107dd004624d805503fe11dc26482ef032e27bc1a68a3303ba084c4b78c3708ce027460280110dfa2d3460483330e52135c1da83c3058a0b04163841917b204c20c5c083043504c6098818b000e071a1f7c53d0c210eae09f8ae703b628121a9ca1b04350c9e0d78327021d0bd652b8bee852325a427341e394aa03c202ac4ed08ee283c02a813d0c4e11dc02a895708062bfc31882d909ce10942eb8585089606e410c41e1958a24fa0d4c60b05a618520cac8311112074444941718c62081c2fe405589da0d4c0fb8195043205c423b8a0f0e0222fc3d3891d02c2078455f82e30d2a09f4138827704b20ac40cc89171226244444c807501a22abc00c85110aba015412387e30352235a0f0c195123a11dc50787010f4e05c445f835312ae100c57f84db09ba24540f1891105fe12dc0f084990aee0f4c22181210dc9078e14883ab040e1afa0f0c47712ae0bd426e419586a6078410c847712ae100c57f84db141e065455f8785042e2ab40fb89fb0a9906560ca84ad042d065610c801f04f60fbc13f828102f20f441a981e108ee255c2048405080613242158195175a002401b814d036d06560f1817108ee283c3808407032a1e52215c35303c208640dc8477141e1c044fd89150f4e24441488544880f22fc0f1886686a7086423b89570812136c348835303da117c23281c50f0a12244bf85c5155a09ec187435384321a440df81bd08ee05c4507870109b6085c0ee896f06a61dcc2ac8277096e1264350840716422332203c4db08561eb420387b48857136c0ca8911123a101e1d5860086a705c423b8a0f0e020d4c3d888c5032a24521a9c2190d2206fc23b8957042e25bc0ee81bd141e100c57f84070cea10ac1a98b73059510ae23b895708062bfc10c81b9042e1a440df896f0d32136c25b8605090612643508601085608640dc84e30bae0f4c224469987a20fbc30286a10856123427185d708931614224469188ee283c26d895708062bfc0b882190d2a1a443f78697841a17d2348c54d0c0a19c409a88c505b217e2338c20d0ce1007e00f86908d2b2bf455f8691804a0702346c49b181119d634c869505aa1a42337c86910ea111443e417189b604fc0ed81708aef081c373454f8d3615dc34b454d8a9a1a9c101868c8a9b081c106866e8a8b136c23b8a0f0d2a10cc35c40eb81d614f6103813c81d704f410680ea82fb0e8409540eb8bea03ac2fc413d82fa174c2a781e5027912c622481b9043904f609e8692876b12641d184c908fa0fb41da82fd0ba104f60ff813c82fb139c0be81a50d6d04ae23e841b08ee132409541a5887a2bfa095c4bb140a0be417f84b115da04ac1db417d8d6611dc46f81f702fe07942a9854d0a7a255454d86b112e6125c33a8545037605f4355813313260fb40d286ac92ab237c27386b705aa109c4b9867703ca154c2c2898e91bf139c3f78692864b0c941288c3513d500460078011038d230e2ec84f912cd12260ff821688a3058c4ec4317891226342b28451077a0c5c25340e7838a039c0f7482d8fce00fc55f82370ba108c6416814881d707fc23b8957081207b40e2846503e22c1420180eb01d2230c0d88013042e1e144bf823106ba0c3a461c1ff08ee255c20481ed08be230c416894e918707fc3bf8785043103ae23b89570812100c0758037036606dc0de87850efe0532416c16d02de12e23f7c5a10c611fae4df8037036d1f9e01189f28f23214414887908f9f2fa418647c580ee26d2200c39f0486)) (q (ReplayFast.packedGroup 6 0x3641b041c78a2a142a028c11b13aa01420d9c51d045d00ce5d18045083a00ca0d2c1090659065e5348012832b0b6416a86ae82fb07dc2198bcb08e901764c88a2700ba1b3c0de894e8287209443080fb0f91015e02b810501f2040c3df40578a0203dc07a87c0800b001402b80f50f85001643180570fa500064ef8001000a143209ec7df056623c2099c6f913fa1d4a098c1430e7104be2d58bf882570dbc5ad411f9186303a078c5850ae20a4c5fb844681d729b427240e185de0d2c18740bf895e0c0a05bc2690b7d017e06889d280b708ec14784a480b30c640488b5680af03dc29d40498042152a01ec12f02990046506801114220d941ac819701d60bec25f871b12fe0e6c0078b24806b125c09184f0802300f401a8011024500f653a803d002200d41c0892c807b004401a838100aa07fc076803d03b6077405d8049027e216443d88cb020618c410381350ca101260088035007a077405d838100ae05a442c81d311c900f600880350702012400884bf14c600f2024c011006a0e04024849913e202ec01ec859039e242a01ac05503fe00d44b98171006a25cc5068055007a110402f80bf093202dc024805b0306016401282ec817f017c220805503fe11dc26480bf07461dfc07089f106a50386109832716222ee205fc05f088225cc02a804900b628140ed8182816f00d401e897300be1104506801100aa120c24c804900b606cc02c81af082e012c0a08169059608f405b88c10f52064447540b7941a01540ff81f5016e18e405f8425132a25644e340bf87821a8205bc2d90279016e10984bf06be0d7450d403d807a00d44b98a0d002201540ff82e3124e19d41be813d0ec607942a982d90d96109405b403d806a25cc506801100aa07d415882e3007a05fc493837d027a1d8c16884c50c7100f650682b105c601540ff80be806b283402a81ff006a00f4171805b017f19d4493405b817e00d40788a0d007a016c2f981e50aa6150c2d1861680b7016c09e842d073e038202dc2e300b617da078c9b3023d016e0bf84c7086a04f414282d10ebe161c02d40e197aa016e2a981e4807b00d42dd811e806b04ac506805503fe1a4c09580bf141a004402a81ff007a125c57f89b30b76100c350805b180611dc0be803514a1016e34f83d303c500f609580bf141a004402a81ff08ee03c407084990efe0eac3188671007a04d416c800d11962314118837d05720af41e7403d81c212641d583a300aa07fc00884c90ce204d4465837d119210e426b803d05b223143f382ed0172016a070c05503fe07d4350813100aa07fc35483d301c104c63388135038d03c6008805503fe11dc20d847d076a015c024896305fe08dc25b84bf03b604dc004800d12de03c45cc805a825704ac2dd81308257283409540ab804602ac3e7412b82fe00440e4812b136604c63188209026104ae2638203039502fe02a81ff017e1a741018682817f283409586390b7601540ff85ff15fe26cc210813d017e0792095c4e1023d015e23b841b076e015c4c9411f80aa07fc31885fd03ca15542ed84e681c301540ff81f50d522f343394049806a01540758197141a00440ff8477043605e4024845d09560c3c1848b0f09ae047c1db8aed105a0f143b48009001a006c07880e10381047e587817907f22c6400f827f0156260c006814d01c303841c0862703c20652070c10f0222017c1be404982f230c40958a3507f100d602a80eb032e0f4450681ff08ee13240ed81dd042612b425a8035061e0b043b4897f013a0edc0038413081630fc61b804915fe06c45b28b2901c215341644035896a12b402a821303ba076c0758197002207fc23b84a30992119423182f30eb2027418584d7034a0ea41d983b5076e2bb41128169001225bc01a811f12e606bc02d80850702251409981e10c4d04ce453889f0b0620c208fc05503fe03ac0d28011141a0ed40eb819707a204cc57f843d023e1a8434e81e38a9e1a4a08fca0d00aa065c00881f5098e05fc0e4811f03971a1c33f84010cf9047e08f862a839319dc101813c8267015407584b503ba12b42648463013a0c2c26b81a508ee0edc09981c90c62075c02a81f5084a081c0f285510aaa151c2ed81cb089a26520e4c05503ea07fc07584b503ba12b42648463013a0c2c26b8477034a0edc09981c78cda14e435241a587a2075c02a81f508ea18a20cbc47706ca0d6457240eb941a01540ff84770992015c17d80eb095a0b12075c055141a015c13d82fb03fe11dc26482c5093227b410d40e1827a038410180eb0cf5038602a81ff01c219aa098c2070d15038602a81ff03ea08345e686a8817f154c05b839f0db102de5ea86c280af015c508862680b70444087805b06f9028e134834680af11f417f8055141a0ed400885af060e106c1f98a1100ae04c4114804304f607fc23b84c9014602dc0958497070203cc0708adb04362afc16d80bf011e065c078803d001222ac0d28805070e206a070c21b021e0384013c083004d06960e4883703a222e20cbc8530122207205bc5af060e0bfc0988229008609ec0ee8213095a0bf40598123021e2a2c5c08c570e7a01ac53080b682470e040d2837e816f043c5c080b710a624a40e988e2816f02dc44688a3110a201441a815d159102de1c380d111e621d446289331036057412f8ac68167) (ReplayFast.packedGroup 6 0xc1415341a98b2226cc0c180571366285c11a418385020fec0ba895c824726cc0c1405b81020dcc531808100b60dcc1b78a9d0585016e006808107220e341b782a7141609e41ac82330472079c5c283b30f6a22dc411805b10f9040608088fa810300340408a0d13662f1424b8a631586285c081839c818b0a9429184ee81030204591800d02460c1418082a716122b4c0874073864e23344a08939121a24c43f8885b02be03140398ae28247003404089b31586285c1bd82730352048c0da828f042e03bc13c83b3104621f445b8939126203240498ad0835302040068a0d08c6048e04083f28203233c1dd88f081bb100c156409d846e0822040c32106be11ec24b84cb013a0034040810e813b0fbc2774081803a0d7c24b831301020abc277405583a60744480404b909a20f40e68844804f086410b808701dd00360068027071a015402583690bce136c531832513660b32025c027071a01540da843506020034079837b03520da44d984db15860ecc02588ad10e61ebc40c8075073d0156013838d001a01541b44027801a009c1b9835b06ae086453185e7042e106c02b4027804e10d421c84070bcd009e1ac835d06be003404e8123157e25cc2dd81a9042e26cc49181db12ea17d40138702813b003410c403b87ea19bc07a820d0566111442d400d813a0d5c1b7800d0202164401d80dd0bce105402b410388ee219441a8103113902760068101013a03741b08a4f063a08c40da8591060210d45e2845f06fe0f6c100847d0bce0b361d983b5113620cc0818864846b0b244a441018076027421a800d06f60dcc10980dd06c2293c0808c3902960f02080cb09021d00ee04e843500760e3420b8281085900ee04e8435001a03741188301082d003604e84cb02020e340da842b059a135c006837f087a08d401d845b178908d60068a63058500362158101013a0e3416682ff086a0dec23a85d1001a04344d9814b04260f02006c3dd042607fc4d9810f058a25c4191800d029a08d41d983e4846b08d41db817d0ce911de23b887101fa20a223bc0f9149111d61c6844993662b0a215c09d02020e341f9c3dd07c6086a1e7c1a90766250216dc42b10150b36080838d06d10406080835706b60dcc1b783f314c6105408083730587015c2f34101813a0fcc21a83dd08920b0c23f847d06fe298c26c8a7d058a25c4109849d0a4616bc16684fb05b60ecc08042db879e0b6a161c09d08c60fca01dc2c30075118e1628a890401112604e8443886a10e61bd8410886b09f41c884338fce0d82216c9b31452086a215c823088a206a20ec0f70fc90fce04e83f307220d5c4d9821b1452105a1f9c09d036a0bb44d98ac3082d02761f983010139106e0bb80268833058c4db409d87e6125c265809c882f24f447b84451291027606e87830139105601381bd0b69101e53184068827308447d42ed84fa0bb2208c1a91279101e20388b287e70fcc24b835917890ace1598868880f1c7c43c44058bba177c2d285f087e70fcc190c405096a125c1af835d08f60c8410d43f38b7603cc03583f3010610441ac82e30cde0fd400883690352101a208c4b50315101e1cf8816880b0d7423d849712de12e21fac97911190fce24b847b06be132c277810f07df102c56b4101876a04021cec5eb073a0f842f7439d8bde17a42f2839d0be10f6e542841503e50ed61ed886f01ea212a154c4090551041e1da83b3020d0fa61ee83e287cb249447081cd1205079e50582391499041e0f38106832f2c14073819687c7037c0ef43dd804a2b021edc0f901fa209a1e7c5e105b217a2193c32708e60c9c59882830b161b321e0c1a905b50ede5f586c917d60b4c35c43b58bda17ac2f285e30b2a17ba134c3e107b21aea065c2690195040644d8101106506a60d482d905aa181a1d9cb310c8109ce13982548763037451143ab81b20d8458687ce87532d7c08a4195832a1b6a1cfc9a3114a2c1a1c0c0d916bd0d4e57a84d4864f1bb437786ea84ff0324563407f84fe01fa065c0cb0fe603143ff432585020ff45c280210639079e0f387ec84ff01ec13f407f84fe01fc03b8798820f1f54083883285930b2433383d90cc90c76139831c820f041c44d430f87c60fa41ed86e885830b040af8167118d0bf622a874e85b70b6c47f884903a2236216dc2db1082073441c42db839e074c46842cb839e074c4694101839e074c443405780ae0402164c3e10cd10af61fa82bd031e2252162c01f00920d8211bc07b046d060e21f81828413082411b4269819209a2104c07f04110b0645e816112110af60af8167110503ee44687df01f620fa159c88d01ea20fa145c73f0fca227407d884c834b0694199407980f201f43cd4235846a0a0e59786da8197032c06480c11055063e1f583e507ba1ba20a1c8690f46063c477405780ae050c07f80fd0f79097612e894104c224ca12ec26b04ba24e213fc27f00ea01f43d0427f8f2e01e4445410190ca1f5c080883484f71fa407d885084d3033c06187f4846f2a543e687dc846b06541f08bea84630a041b0422588d62662111c27b044609bc1f68250841b21d445780f510a1033606480cc841301c43e8420790b603ec3f841e781f6215a066c0cd018220ba029c0530a1e31020f2c0c301a21fda0f1c08905d9078619480bc839716cc2908aa88393)))) (q (q (ReplayFast.packedGroup 6 0x3e43e54197857e019a02ac8db00aa2132001c3f10005008e011802503bd03a614f82e2806300c416c82828027065c07480128007228c40287d7106a291c00188a884d305ec61e83fc84bb074c46a40e185de09c413b832d08a603820b4c8bf02d2235a06cc0d911da233c0d187de84830bbc120406b859601ac4214257961e1a32066c2ef0665029605280cc839b114c22b8330819b03340e680c70fe5092651381c0816f0e1c05b4241961e0c04198412f931a04ba11dc47b14ad08de139823684130f64104423983b21b5211bc9cb04ad08d60aa89cc846310ec5da417d87c205f2112c0d715ad034e23583d9090e134c11285cb0b9216742c28565077e0ef422384a9094e055c12082d701a6140a113ca0d04761df210cc37b16b508265e985990ed5081e22f84ba80d311ac0348bd083cf10fc38241e5899a0ec20ebc3011231044e1d48112836b11940da41d193d2085a0e6c0a5019a200a0dac33503e506c6015802d0f1106a6045877280132e9c00485c6820b21943eb81051139062e23683e1084a2f442ea85d703ae161425841839552214a0a3c94310aa0c6449a413f83fa192a029c06f00a504ee13b8271044d04560ea85fe822327dc0d3410787420e8c1d98b0281b325840ce81a10fb5032e04282ec818b088412d8248800716cc0018524817f030c08d40af812a0bac05740b3813e2a32030c37300c1026e04d897e814b03240f2408191da20fc0e788e680e716cc28f852d134501ae0e781cd1075015e2c983ac806309a4018404783aa17f201dc997089500de50388b4806b021451b40318e861af2006c00d06020292006c00d16b6003401d80311432298c1c08bc2806300ec006806b006228645a0808117160012018c06b007600dc04080a500e600340188b5b153900c600684f500ae00d40188183028e011a052c00d128d01ce14f8072810301ac2f3407f812620a2035c03b001a28645ad84df022900ee00684f5006e00ec0c18a1709ea0ecc4a5403b80d6298c0068b5b006e01ac01d80b3017e0294006807f09ea09cc19c836509ea30a41458080817f003450c82c4816700ec052800d072e104201dc0370352003450c806b006e0ce4059807305fe00ec51284f512a2100c50f81068167003401b84f10436114c22e80df0f9e0d841cb8bdd05cd029613e8c1c80ff28642da403b85b60fd403f803b073e19ba040c6590cae28c432a405b80b613c203cc791109d01ae0068b5b00d501ce13e8393086501ae0068a19006e13c4229845d035201cc022806b07022ef408a801d07c6062a035c00d143203cc01b81110226036405c8007011e019403581b501060e1416d8b4b07e901ce3e7807907022ef4039811480f3044408983ab072e02141734073810a0e5c0da40619836016e4a8845f14fd01161c982e2800b001443d4037801a29d2013cc27113100360138b010019009e01b8ad3001a00dc018802700b60e340da804480b70034013805b00c200dc17e80730306127454682810996003c0538481064a1bec0e84073801a2b6c01b406186e6112202dc00d006e009c02d838d036a27fa02dc05b0722003401b80311406105a02dc02700b6285c030800d06ea26cc0f3405b804e016a030c02706e62c8c03080c5004e003401b827906c2037c0524061804e0dcc02dc00d036a2a7c01bc02700b602040068073006e2e54085805b051e009c1ba80b3071a0dfc07689c3036a0f7421e82c7141a285c17f8061086e0aa452e813b029a06c410980cb073a01e41d9892f01fa216a03cc2bd115e22a4450807915c502ce0068073021602cc1b780ed138602fa059c00d00e62e5402d802702160a9c50b8b4904f20dd41ee836101be270c09d80b280e7016c0138073010326cc0c1407381020dbc039800d134e2d841c6802706ea04fc21b81e7851608d209fca1700b502060138449004e003402d8073142e28341ba828b073901ce02d802706e62c8c006837506f626cc5068ac3142e020417f828f00e502061398ac31292063c040407384e62b0c1ee833907c604fc03941d185022e1202dc05b001a07441b980ec83a3016c00680ed004e00340d489b303ce016c21a837b0e1a074417f85d1079d079e006805b01da009c1b4844283a311fc23e84d9080613bc22e8c4f0a45016e02d836f06e600341ba89c3017e03ea0d4c9b3050217042164137907e03f447640fb8516179a05fc9b317261c2c512801d087e061458f405b804e0f741f1800d004e10d402d83dd06ea16844d98bc51586114c22e83690622270c2d7813701670b04040c7b31166215440f825d1595016e013837b086a16841b48410806b0fd410380fb088a0202013c359092e009c13e8035157210f42774035804e125c01a84b501662f1201ac035092e11ec25c800d004e09f4265837b05c62c5462684ef0432016c05f40dd83a6233a05fc40b08f602fc23382f901b902ce1bd8b170435009e0598027096a029400640b3806a125c2778011055e0da424b837b09de0aac20840a59716086a013c0270069020613d88ae804f003424b84ef01020abc018840b0996171423d802705f2119c0528a030431009e277840b001a132c1528303014a009a040c00d092e13bc2058403099611ec21c82f908ce0da44ab805b83d202ca006c08106e6016c1c6839106de00341ac81a9153a) (q (ReplayFast.packedGroup 6 0x1360268315013621a447c8109107e223447a80d100de03cc08d852d0102147c4c085b31015013604d8869111a23dc05f88f3170e1e8c01488f501a203cc02988f911da0134010813705620df409185f51366068c0a788ce817f223447a8137070e189a057c315015d026e06480bf01c601343a888ed021e068c467821b012e026c5eb80351599035628c852f13450326446880b00de03cc4d1880b012600b4079852d0a52039205fc88d0e5a143c296806f01e602fc4d1880a817f2234396850f0a5a01bc44680f3019202fc41f40c9911a03cc06a8b090192239c067811a8193223401080f303be0d3408d80d111e900865e48020804b05143ef40218042007401288e7130a05cc0bd88cf117623ec093888d01ba04040f388f303ee23c4064828f11ee0a8c4778413044208b42b1855b0a6e159c567824703320ac426f813c819323cc0bd810111ee054c00e8a9f10d203fc06880c902a103fe03e84fd0a1e16a407f41f791ce05ec06e8101111a079c479807d02a607dc07989b683ef030c06880c9107e23d45ae880a83cf03740128137157623da080c8fb026e09ac13388f3053623ba06ec8e7111a1e8c0b988bb003a00940108985119e049c0bd815301e623b408087df01ba20fc0d0c10d11f106064348145821623e206ec8ed003a0094010898501b9040603a88cf11f600a40d18a810a2214d40a281d30772040441f825311ea03445f2415191ea0c04405413791ee000c1c688f881ff2a2c3ef40f9826e086c25e809f10d203e447640e195a61f7a05ec17b12f502e607f81a100a102961b4893c814312ec25f84690de902760018394802b00540fb86a280f3045405e405b856e15e41084037828206e40f34035893611ec1778106801f26cc315800f002200d42fa82030a7e080c0bf81bb030215040fa84db0c7900d601a8a0d0c1100d650a800f02fe186c00784c7142a00d4313828f0022003416c8401006e086431685e70676081449440378c320b8c19d893a806b28545d9861b0802184a007c5a10bf900161c6800386ca000c052800513920e3c5dd812b006a02144b68bbd000e003c05c4035871e044c007c36302a1001602d8035014a000c1c78005001e0e3c50c84f50c5a02742fa400f871e13d4265849715d2028407082e105be25bc007831a800b286427a8241006e019c00285f10bda17bc09885dc806f13d40d680370be217b42f280790bdd09065748067000a101211ac5a50bb9016e01a8003071e016c05240e182a2038204ec62b026218ba007c251013a003c516403581da000c052838f09e600d45fd89a90b7a179a070ca71017602d407082f681431d1c57c80bb014212fc3d58b1884532b7c3154225813e254c5168354841b0a142b88adc840f084c0f641e588821c12000c001044906d60008a22834f00040f2418380022b5a019c001006505d6000832a82e3000412241258002069a053c001014d04560008ad4820f0004233409d86aa26f2001c363014a027400180a504520e641b78a0b07320dcc08a861b024a26cc30482d3020e24cc12185ec820f109c169810701fe22ba092c9b31242249c12182d30c1d04561b78612820f0a145bd82d30ada15cc15b40ad83aa18b2052c62f0c62028e0fe8114813b0dac1cc4099820e07ca009cb05002502364d4828a800718bc04c808d000618b403486308133000c317862d0c1211ac26885cb0af216742c280990c620e641b7836b0c26186c5f087111752307c31540998c5a11ac27485e680f311ac26885c90986108c1ec8316802f116422f824113c5000e001801700f20db412b407980f21b8c1cc83710c62109430d86090c26267c14282d30bae174c3ba85710b0a0ffc14a818d135d01e623d84cb092e01fc3b34017800611ec1c2839900f20c5424d89ef00fe1d5c39d877b0e6201f44e880170e4901e62f385910206164404c8a8d0c3601e4304407f8002290203cc0ad00f1000e03f8003011b0dcc1cc400380fe03cc260845d070a30641cc80a30216042400186310c5e045400ac1f90bf9000e0ee80a508f6117425b817b08ca128c19a81ed04262b6c04e808d12de25ec12c8003002a14bc298851913ae0d1c0c1881c8147128c0da817110e224a448f8b33102901fe000847b0732130422e85e708c2306419582f309460e1409280a5041a21dc051857f0a3205d40548aa900fd05d640287fb01ea1fe20aac9710be904460008083022104964dd828a822b13542e1894d1339041e22c820681c309f4070405180de014202cc25f0ea9010e08a86da8003041c3c180010602010c22d845509720004021875b07420e8c0ba8c2e80870e8c1d28001069a305425a8b1d008608a41d08c3f0e9a1d1431d4001987601640008b290c4d000661d800100b3116c1d083a308aa12dc4e78a2a8003115422d80010975005e5938b08800300041318385163a128c1d183a7161e005c1398b0b00b21cdc39982350e6901662518043024a276429889d713b61d040aa874880030e1400089f907420e8c13d8b1b00b228aa13dc4a3070a010c397878084e7314c13942638086098c132876e8003010c3c082650946010c3c087770e2e000438440599476096425187810eda1c5c02c872284f313fc295822e84e71cdc063871884bb0afc171406b80d624aa025c04b039e0972082c10501fe) (ReplayFast.packedGroup 6 0x15c309842700f2010c01d8339069a013431380b7089a1732026c4c3050a109c31c862501c6013c2e683890ee2191411e844f0b1a0f4424c8a530b0e15e42c280a28077010c02b80450c2601e401d804f047a0134312849b019a0a3c587895b013608342e5404f850a109c15a85750ae615bc27b85a7052a13540c9844a809b08f41218645009a172c238859f0c7d013624c847b084e161452b84468077010c3098079009a189c247803b1402175c2c28bef02ca0a142138579056e01c415a823f0ae2174c27b80b708e22dec19e8278809b010c026861d133a253402d404d808611ec1778613008a0a1431380dd00b615c44a685cb0de5010e02280570c2601e43258043050a109c026804f0aea15e42b9856f0b1a169c5bd829507162f7c54b8c0d0895013e1428427056a0adc248899d007602dc2eb85d900e2097c2c284f9152e302c1c5404d89460a14213804d009e2a5c22585f507a20594248899d041e02dc2eb8a8f04da15e408c8117056a2a0c11e8adf0462190a04dc3690615015e02b8a7500ae014c30980a506d629dc1e88ba90b56263404d40a5808a01e414782e30149026e24b847b096e0f4460b84cb051e001430d849303ba18ac0da83ed01c9015e316861300f2015c142842714ca172c2bc8585056a111c11e83d107b210dc31540578c5e011600780110c5a01142768056812f025c002893e80af184c142842700f2015c07880b480af01e430984cf0086026c30984cf00862eac2d3894d00ad026e14284270c7e1214607856b023e175c01d833f068201ec2b885790b0a2dec15a8a97045e0fac51e4045808a0044309800f03ea109c32481ff0242180a022c079051e011417187790eea003c26780430c2601e404d80b58bae015e6078630808b01e402b8005051e011449f405783ea00443098285084e01e400781ff08fa02d407580570c0103ae0ea817d0c7d02d6301863d098e05fc2cb82890a9206e45e486f681370a1421385710b0a161c14a818d0135028e0cd85f4812f0b8c022c045000501e616986128087010c31b405788de0f8409a80568027039c009405d8146188c0088621002e17ea02dc06905b210942c485a707120e2c225844704da034403d8165150501362d385b1129a15cc27c858e80630bbc04b8b0f00b5008e03c8a6314e22aca00bc023002e284c0ff841f059e1fbc008862d0c4e186c4cf833b0bae271402640238062122c0188023002e284c0ff82cf0fde010c36e83d9041203e4342805d0d8900c60088a130dbe008c00887ef059e1b6c00b81ff0dc20f4c07c80eb0d8e01743444023802e00443f7871d062a284c0ff841f059e109401186db09c6175c2ec859d0b0a13e407f80310db6109438e8a97088e1bc43608195037203ac4d2867902820792018c6db031e0b24018830f071602d41c440ff8e3a109427185d909f2175c2c286670d7a083c5f882d9152e0a440b2838b061e02d608b81191505008e00887ef059e109400b871d142607fc20f802309c6175c026c5850d6a1b5c36e83d9152d008e3f781ff0315005e0ff847f01fe008c00b817902d6040200bc023099211fc07f82ef0942041c0e281c303fe284c00880170026092c02681a506960d3c53e8a1b02920f32026c9ad178e07c200bca1301fe008c264847f05de128408381c503fe107c16780110b42043c05a830913c6005c026824d070502d6250826f02360ccc02480b4821f132423f80ff05de128408381c31426008c0ff801106960d3c53e8a1b029204065fe8a6a8047132423f80ff05de128408381c503fe284c0088af10806085425082ef004609a44bf8a6b079205b412583e3044d03fe0ff82cf083e2bc420484031426004408080ff144e043c10b411b84de2e84529410f88ca117c1f4826913021df413783c881ff07fc23f8a13160a2bc4201801101fe117c4b2410183fe07c207fca4503a20f2c1348275173a087207cc2d5091a2b62072c30d05f60c2a071c2d107ee0ba41c440e182c209fa06fc373013901fe24d807e81bb0a3c16c829306d2304a03fc47b13de01fc37e40d390a620d41c388508193109c069403b884a00ea05fc83d11ba0c6447140b792d2138a04dc42717e5016e5598a5906160cb4240826e809f10c4027805a812f0cbc0e682ef17c6292a040c0cf00f61142039c89d083a21c2026c1a71891010e008800f0c72010c0ff84db009a18ca029c34d00190136008848b0db500ae0d980a8804300844464025812e28b2010c0f90bce01343ef8181009a1f7c01288f3111a01cc3d180750056141c01088f500a620fc06180f3026e025438a828f057623c4017c2eb16a50096039802b0a0e008447a8053107e01343ef888d01e600944348143016e0c5418c88f9169223c2012c04d004900ae02687df005600bc297802111ea2234029883f018603cc47b8b3d11e601f45ba402b8a5e22343d18075111a014c41f80c301e6046a010c88d004223cc029883f01e6030c015852f00fa046a015c50500a620fc02687df11f2042c434809501e601cc3d1802b01c901ce02680e08043014c41f804d0fbe008418980df11ce073c4764053809a06843ef404d813621a4026888d11ee0c04405806f01e6014c18a88f906ea01cc41f4053809a026c4348053070220fa029c04d111a23dc180880b012201bc07980d516d9))) (q (q (ReplayFast.packedGroup 6 0x2eac0168bf8805f173c389802d87a2285c314402b86ce18bc014863106c6125c23d862712e617d421481bb00a6028401084b71706084c5374029892200a421281fd0b5900a61b3862e804f0d4404e401989e20dec5e240098402002200ac04b00a9002600a8007800e00b444c40078012001c4238019101e024406080271131002648d8041001200a448989fb0012245c003884706322e544368019101e001c423802b113100a602080090032203c0038847005222644fd8b9510da00ae07a81ca80530b1c1c28009122e001c4238019101e0244060831516922444054851b0ac227ec042827116e20b9410f828f0e0d002600388470032203c0488009070a22640158b4b1132001c0178846801300240198914804f009c0144033800e211c00c880f113201f404880c1005200be07e890e80132264004886d123231143d38007108e00644078091018203d405484a50a2e0a3c287827d03c60b8c06587a705620132004c91b172a001c4238019101e02440608899004e0024014c0d50151006600c81d7122d006600c8911060e246200cc3391132246c0048019000e211c0618265005223a4043802f006623f406d803d017a2d9448989fb0632088462a834310da0a3c54f403d923a05840ad8168801301f403789150fc60afc00440338032021c3ae816702be056448e88bf11ae04a40d58033027100a644c807b005e058c01488fc805f0ce400c891b00ee001c423889901862d1c2998059023a244c0798337004d00a60b2815d02ae22fc46b803d12fd006648d8007108e226406187a700ea24641808307122e2444132804113f60064436809501ea00a401f8043005e244a021c0211736010c0b28157123a0f1c46b4043800e1bfc423403f80522464180804113f6245c183891104ca22643d38075007e246c00388470186022c021831912260ae41388b17049e261c172891d043e23f41478167147d010e30d80298f4e00644368899000e211c07a8075018602ba00cc919060201044fd83071222245c3d3803f1236001c423889901861c9c3f180270052010c48780b911d2022c58b801912fa244a021c007108e0ae45bc82b105722d8c0e389128083189c01fc91b000a2462015c07d00562452016c07500e21e9a015c07500de00243d387e305ba2a2a004c75d00f601d403788e90f4e1f8c54584df052e0a840924007923622640038009007e245c4fd8217085e21b4487870f00561c3c06887e3005a02e4474817701162784028819903462e5c46b403f807e04342b4403f86ea21b444c87e301ee0dd4436889900da24641cf8301101d00ae08685e6801301e400480f30ad1002603c837510da00244078093113201b45a540099612001e44c806d062a0c7c19489171226034412f8b0f000e00ac00487a70b02245c12f889901a21d741c289fb12320104021803f0fc60a3c14c8b77122214242af805a8083226448b89fb11fa203c06880210082058c3e28b950a362a84436403f91fa245c0d4891d177e059c5414009800e23f4587880f063e245c194891304be2264068831500da00241c289fb165624643f1829f170e21b404980f7083223a40d48bbf16ad0026407891704be226418a80088057001c44c806d0162013a004cb4f00be023c04980f3151a21b2003c00700560024059886c80130024587880f063e245c194891304be0c540498b4e8013001c06b8b0f101e0c7c48b83291226097c44c806d13f6022448c8b65053e2e1c48e886d01260024010816517fd002606b808916ca2474407800901c222fa015c007063e245c194891304be226418a806d01e60ddc1b6805f123203a44fd400781ae2c3c407831f122e0ca4489825f1132034418a806d000e03cc084810d10da243c3f181b100be024c05c89fb11d2011401f8911123a00ac13f83e716ad001e18f8899010227ec517886d0bce03dc51687e3000e018a040c31f00f32464001862680ef27ec622891880db01f403a806f122a1e9c59587e2809f23f418f89170652244c12f889901a20c54079805f083227ec474803f136e059c48e40418fc6226447e804101e603dc013891b10da027c5a88917113200840b1807b12a607844898b8f009e14241c289fb16ee0a3c3f340418052010401080cf00a206640cf88d7154e04ca00cc0c70632244448e826100ee23a403c822f0b06156c2ab8567018a142c1dc83bb07be0ac446b806d003101e648e89110632031c13080790ace15f41a283e709fa01d444c407980ee23a413080c50a160ee41dd83d507ae0ac446b8a8300db052c03687e280ef098403b816509fe13f4541852b0ace08bc1ea80c480e301f40378919122a2cfc3f1404d96c61f8a01ec91d078a04a41d7816f0eba023c053811510da211c1798107007a2a8c59b83b9122e244c02680f51131016e110825b0455015e06c85f4809f097c040404d96a6149c18c80c4808b05dc13b808b13c1010e12e8197057e0a74088403b88f605d44f740319776003406f40258c2601e402280250c5e18b4142842708d613442e585c90ae216142a382950896064c0c8857a804b015c318803b06b211ec03c828f0086025c37e8a4b00620db424d835908f6166c4f78223004a0332018c043051e00ec1ac80308087184c01d807900861264114861a8087186c1ac847b1402175c2c282f48077) (ReplayFast.packedGroup 5 0xd340c3849709de10f42078403002a086c01681f308b2119425b833304ea007a016c4cb03d200d2015ca7506f2125c277843d081e26cc52f8a8703da269c232834d096e308c199401f896e0ccc51583c315d9007609d8b14802b005421281f5009a11cc2488988802b18c400f85e7003a127c277801f002a06b42da802d005e00ac313401d802a007c00e401592e20054004402b805a007c2658403087a05c40158b8b002230b4045840d05c500be14583750055007e5dd8213005e25cc00f8049156e05e44d983f908f21d943b08219162a2bfc1578043092e25cc2658975030601aa017cbbb04320024007862712e200440174033801e055200ec049003a02ec5c48102804700dc4b88453143200145fd89c90996008c0068039007a00cc081403997f600dc4b8812b13662724007843f15fe198401c83850cb60154329864d03f6032201cc037139225c450c800508a62fec006812b136608dc2658023028d00de5fd800d006e02741b985e6806f2fec006804f025603cc01b8039005500f6079803c809f04ac0798037000a13c401ec02b001e03b201bc003007900c65178c0114590076046802a801f003c00a812b093a00c421f8185139200740c3804e8063005401880150256127c4d48a2501f5003e00a812b08be2a14030800f0056179a00ac6270022005401b8497093e016460885e6802b0054016c011128d005622f8219009a127424b849f00a600440168a8503e617d40c4812d00b200541098bdd00ca036202cc45d08a62c2455987cf039100be00f804906c22c54616402d89d6127424b810b021207ac016802f0282256c2e5859d0c560efc316402d88be1274016821b12ea0052016ca61040e00b2029c45f006e127424b849f03de299c10b83e9002230b45cd8146801f003c51281f2809f05343f5401d803a06f450e4045841614fa01cc9a90e4100de24b849f0c42127424f861f006e00e410485f4807311ac22f8a2703ea134c2e481d9116100de24b849f009e11bc02c849d093e011424b804f09060f642118ba50b6e16e401b8052801f061401c4009801e002202dc00f027d0166007823880af003c3474055801e1972029c00f0d0101460078646809f003c36a404d801e18ba025c00f0c85011e00786d0808b003c3694043801e0da2020c00f06d20d24001403f801e198a01ec067073500ce5ca839a805f042c0db4017851628940814011805e003e008800f002e011a007c00f0c610046008862c804b0094304402f80520da2016c1af00ad00ae082807280530d9c31783630c4e00ac316846b09a217242b285cb0b0a00a4318802f0c3600b40d68612805b)) (q (ReplayFast.packedGroup 4 0x2c011800f09e200341bf81bb00420054001400d93662eec006803f0cc204c432f400d93660034025804500a1003631581310c59002e5048018800f0db40134005801e25c2001c0030046004400480e700262c14001821900460014143800701162ac400e84650491001e00480050026002c1198bcf1555001600182190049000e00380051256000c34b805a800b000c10b828d0036020c0148011008200140894003842e06fc004800d0022000c1ab80ee801b004c0738a2705e225fc22c89ab015603ba000c017001a125c4b88001004206ec2fa4001892e000400b897100460054003821703b607040458023003e07f4023401f802230b2000c017001a125c23d84b7182e00bc016802b002e13bc21e89711366008c26580310002007c0ce8021162e074c0694031896600043a580be805f005c24b84ef087a26cc12a8ab50b8900b601186268057125c4b880230d06005c006849709de10844b889b3006619b4015802f047600b2017c2d500ae07e411d8352805b04bc249402b892e25c4277843d0cf9007e5108920802f29d41bc801f0056005c327402b802e29d41bc849712e208d401f4017892e25c453a84ef087a0de400b8a7506f2132c01d401f94ea007c18f8379092e13bc20789b3044a00c404c401f804626cc53a83790056) (ReplayFast.packedGroup 2 0x1800100ba267c2e984f712b60132000c0010011000e00180050012001c005400580120014000c0010c61001602684730bce13a402640038006000400240038bfa000c056863080171334008807e800b18c402680690c59000e0048001800a17d4000800d001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15789 : (runProg 6 (evenMask 217) (s15789,get4 s15789 0) p15789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4017 u14 14) u45 45) u78 78) u109 109)
  have u66 := (R (R (R (R Z4018 u14 14) u45 45) u78 78) u109 109)
  have u3 := (R (R (R (R Z4019 u14 14) u45 45) u78 78) u109 109)
  have u67 := (R (R (R (R Z4020 u14 14) u45 45) u78 78) u109 109)
  have u22 := (R (R (R (R (R Z4760 u14 14) u45 45) u78 78) u86 86) u109 109)
  have u26 := (R (R (R (R (R Z4791 u14 14) u45 45) u78 78) u90 90) u109 109)
  have u27 := (R (R (R (R (R Z4805 u14 14) u45 45) u78 78) u91 91) u109 109)
  have u56 := (R (R (R (R (R Z4879 u14 14) u45 45) u78 78) u109 109) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u56 (R u53 (R u22 Z2757 22) 53) 56)
  have good : Claims4 f s15789 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7076 u80 80),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R u53 Z2736 53) u54 54),(R (R Z4820 u14 14) u78 78)⟩,⟨⟨(R u68 Z361 68),(R (R Z7408 u47 47) u80 80),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u68 Z1864 68),(R u121 (R u106 Z2980 106) 121),Z5283⟩,⟨⟨Z716,(R (R (R Z7704 u64 64) u95 95) u128 128),Z716,Z716⟩,(R u106 Z2175 106),Z3353,Z6006⟩,⟨(R u53 Z1038 53),(R Z2450 u109 109),Z3727,(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u1 Z1663 1),Z2806,(R (R Z4873 u14 14) u78 78)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1966,(R u121 Z3039 121),(R (R Z5561 u45 45) u109 109)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z7781 u64 64) u95 95) u128 128),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,Z2224,Z3424,Z6226⟩,⟨Z1137,(R u121 (R u117 Z2538 117) 121),Z3803,Z6823⟩⟩,⟨⟨⟨Z228,Z7242,Z228,Z228⟩,Z1771,(R u117 Z2848 117),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z7533 u95 95),(R u4 Z548 4),(R u4 Z548 4)⟩,Z2014,(R Z3104 u128 128),Z5699⟩,⟨⟨Z917,(R (R Z7842 u64 64) u128 128),Z917,Z917⟩,Z2261,Z3539,Z6382⟩,⟨(R (R Z1231 u86 86) u120 120),Z2639,Z3868,(R Z6908 u95 95)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z7298 u80 80) u95 95),(R Z328 u67 67),(R Z328 u67 67)⟩,(R u4 Z1828 4),(R u121 Z2940 121),(R (R Z5033 u45 45) u109 109)⟩,⟨⟨(R Z595 u80 80),Z7621,(R Z595 u80 80),(R Z595 u80 80)⟩,Z2071,Z3211,(R (R Z5829 u45 45) u109 109)⟩,⟨(R u4 Z986 4),Z2293,Z3637,(R Z6578 u95 95)⟩,⟨Z1447,(R u56 Z2677 56),(R (R Z4739 u14 14) u78 78),(R Z6983 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7094 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1568,(R u117 Z2741 117),(R (R (R (R Z4841 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u68 Z373 68),(R (R Z7420 u47 47) u80 80),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u117 Z1907 117),(R u57 Z3002 57),(R (R Z5289 u45 45) u109 109)⟩,⟨⟨Z744,(R Z7728 u46 46),Z744,Z744⟩,(R u106 Z2183 106),Z3375,(R (R Z6026 u64 64) u128 128)⟩,⟨(R u117 Z1069 117),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3758,(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7187 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1712,(R u56 (R u53 Z2810 53) 56),(R (R (R (R Z4877 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z7473 u64 64) u80 80) u128 128),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,Z1973,(R Z3074 u64 64),Z5576⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2233,Z3441,Z6270⟩,⟨Z1161,Z2560,Z3827,(R Z6850 u95 95)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R Z7259 u95 95),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,(R Z1789 u3 3),(R (R u56 (R Z2881 u54 54) 56) u64 64),(R (R Z4902 u14 14) u78 78)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z2023,(R u121 (R u117 Z3136 117) 121),Z5732⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,(R u106 Z2269 106),Z3568,Z6430⟩,⟨(R u26 Z1302 26),Z2660,Z3876,(R Z6923 u95 95)⟩⟩,⟨⟨⟨(R Z333 u67 67),(R (R Z7342 u64 64) u128 128),(R Z333 u67 67),(R Z333 u67 67)⟩,(R u4 Z1836 4),Z2946,Z5048⟩,⟨⟨Z639,(R (R Z7651 u64 64) u128 128),Z639,Z639⟩,(R Z2080 u120 120),(R (R Z3235 u47 47) u64 64),Z5854⟩,⟨(R u68 Z999 68),(R (R Z2398 u78 78) u109 109),Z3647,Z6634⟩,⟨Z1479,(R u56 Z2683 56),(R (R Z4744 u14 14) u78 78),(R (R Z7026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7138 u95 95),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1573,(R u117 Z2747 117),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z7439 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1937,(R u57 (R u27 Z3012 27) 57),Z5521⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z7747 u64 64) u128 128),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,(R u106 Z2187 106),Z3385,Z6146⟩,⟨(R u22 Z1088 22),Z2485,Z3775,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7199 u47 47) u80 80),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u106 Z1740 106),(R u53 Z2820 53),(R (R (R (R Z4882 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨Z526,(R (R (R Z7482 u64 64) u80 80) u128 128),Z526,Z526⟩,Z1977,Z3092,Z5662⟩,⟨⟨(R u65 Z854 65),(R (R Z7817 u64 64) u128 128),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2238,Z3471,(R (R Z6292 u64 64) u128 128)⟩,⟨(R Z1177 u95 95),Z2602,Z3831,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z7282 u64 64) u128 128),(R Z302 u3 3),(R Z302 u3 3)⟩,(R Z1814 u67 67),(R u57 (R Z2929 u25 25) 57),Z4973⟩,⟨⟨(R u4 Z564 4),Z7582,(R u4 Z564 4),(R u4 Z564 4)⟩,Z2032,(R (R (R Z3179 u46 46) u54 54) u64 64),Z5800⟩,⟨(R (R Z969 u67 67) u91 91),Z2274,Z3593,(R (R Z6492 u64 64) u128 128)⟩,⟨(R u27 Z1349 27),Z2666,Z3881,(R Z6940 u80 80)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u68 Z1851 68),(R u57 Z2951 57),Z5229⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z7672 u64 64) u128 128),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u121 (R u106 Z2117 106) 121),(R (R Z3260 u95 95) u128 128),Z5954⟩,⟨(R u68 Z1008 68),Z2436,Z3675,(R Z6662 u47 47)⟩,⟨(R Z1497 u95 95),Z2706,(R (R Z4749 u14 14) u78 78),(R (R Z7036 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z7161,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u117 Z2752 117),(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1961,(R u121 Z3027 121),Z5535⟩,⟨⟨Z767,(R (R (R Z7765 u46 46) u64 64) u128 128),Z767,Z767⟩,Z2198,Z3413,(R Z6174 u80 80)⟩,⟨Z1129,(R (R Z2505 u80 80) u128 128),Z3784,(R Z6787 u80 80)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7221,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u106 Z1755 106),(R u117 Z2844 117),(R (R Z4888 u14 14) u78 78)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z7500 u64 64) u128 128),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z2008,(R Z3100 u128 128),Z5687⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z7832 u64 64) u128 128),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z2242,Z3527,(R (R (R Z6346 u64 64) u80 80) u128 128)⟩,⟨Z1182,Z2613,Z3859,Z6894⟩⟩,⟨⟨⟨Z315,(R (R (R Z7291 u47 47) u64 64) u128 128),Z315,Z315⟩,Z1818,(R u121 Z2934 121),Z5010⟩,⟨⟨(R u68 Z581 68),(R Z7599 u95 95),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u56 Z2044 56),(R Z3205 u128 128),(R (R Z5818 u45 45) u109 109)⟩,⟨(R u4 Z978 4),(R u106 Z2280 106),Z3620,Z6526⟩,⟨(R u27 (R u26 Z1398 26) 27),(R u56 Z2671 56),Z3885,(R Z6950 u95 95)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u68 Z1859 68),(R u121 Z2974 121),Z5255⟩,⟨⟨Z708,(R (R (R Z7686 u47 47) u64 64) u128 128),Z708,Z708⟩,(R u106 Z2163 106),Z3337,Z5978⟩,⟨(R u68 Z1015 68),Z2446,Z3684,(R (R Z6671 u64 64) u128 128)⟩,⟨(R u26 Z1507 26),(R Z2715 u120 120),(R (R Z4814 u14 14) u78 78),(R (R Z7052 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7077 u80 80),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u27 Z1564 27),(R u117 Z2737 117),(R (R Z4823 u14 14) u78 78)⟩,⟨⟨(R u68 Z366 68),(R Z7409 u80 80),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1871,Z2999,(R (R Z5285 u45 45) u109 109)⟩,⟨⟨Z717,Z7721,Z717,Z717⟩,(R u106 Z2176 106),Z3355,Z6010⟩,⟨(R u117 Z1062 117),(R Z2451 u109 109),Z3729,(R (R (R Z6698 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7172 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u65 Z1689 65),(R u56 (R u53 Z2807 53) 56),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z7468 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1968,Z3052,(R (R Z5564 u45 45) u109 109)⟩,⟨⟨(R Z783 u32 32),(R (R Z7783 u46 46) u95 95),(R Z783 u32 32),(R Z783 u32 32)⟩,Z2225,Z3425,(R (R Z6230 u64 64) u128 128)⟩,⟨Z1146,(R u121 (R u117 Z2544 117) 121),Z3806,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z7244 u46 46),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1782,(R u56 Z2865 56),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z2018,(R u57 (R u53 Z3110 53) 57),(R (R Z5725 u45 45) u109 109)⟩,⟨⟨(R u27 Z935 27),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u27 Z935 27),(R u27 Z935 27)⟩,(R Z2264 u42 42),Z3540,Z6394⟩,⟨(R u121 Z1279 121),Z2646,Z3873,(R Z6914 u47 47)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z7304 u47 47) u80 80),(R Z329 u67 67),(R Z329 u67 67)⟩,(R u4 Z1831 4),(R u121 Z2942 121),(R (R Z5034 u45 45) u109 109)⟩,⟨⟨Z599,(R (R Z7626 u64 64) u128 128),Z599,Z599⟩,(R Z2077 u120 120),(R (R Z3232 u47 47) u64 64),(R (R Z5837 u45 45) u109 109)⟩,⟨(R u4 Z987 4),(R u106 Z2385 106),Z3639,(R (R Z6589 u47 47) u95 95)⟩,⟨Z1450,(R u56 Z2678 56),(R (R Z4740 u14 14) u78 78),(R (R Z7000 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7117 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u27 Z1570 27),(R u117 Z2742 117),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨(R u68 Z379 68),(R Z7428 u80 80),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u117 Z1909 117),(R u57 (R u27 Z3003 27) 57),(R (R Z5291 u45 45) u109 109)⟩,⟨⟨Z746,(R (R (R Z7731 u47 47) u64 64) u128 128),Z746,Z746⟩,(R u106 Z2184 106),Z3376,Z6078⟩,⟨(R Z1070 u86 86),(R (R (R Z2478 u46 46) u47 47) u64 64),Z3759,(R Z6733 u80 80)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7191 u80 80),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1734 u2 2) u42 42),(R u53 Z2817 53),(R (R (R (R Z4878 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R Z7474 u80 80),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,Z1974,Z3086,Z5657⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2234,Z3443,Z6274⟩,⟨Z1162,Z2576,Z3828,(R (R (R Z6855 u64 64) u95 95) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R Z7263 u95 95),(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,Z1805,(R (R u56 (R Z2883 u54 54) 56) u64 64),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2024,(R u121 (R u117 Z3142 117) 121),Z5737⟩,⟨⟨(R Z966 u67 67),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,(R u106 Z2270 106),Z3575,Z6442⟩,⟨(R u26 (R Z1310 u25 25) 26),Z2661,Z3877,(R (R Z6931 u64 64) u128 128)⟩⟩,⟨⟨⟨Z334,(R Z7344 u95 95),Z334,Z334⟩,(R u4 Z1837 4),(R u57 Z2947 57),Z5223⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z7654 u95 95),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z2081 u120 120),Z3254,Z5855⟩,⟨(R u68 Z1002 68),Z2433,Z3651,Z6646⟩,⟨Z1481,(R u56 Z2684 56),(R (R Z4745 u14 14) u78 78),(R (R (R Z7033 u46 46) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z7140 u95 95),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u96 Z1643 96),(R u117 Z2748 117),(R (R (R (R Z4851 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u1 Z392 1),(R (R Z7441 u47 47) u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3013 57),(R (R Z5524 u45 45) u109 109)⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R (R Z7753 u64 64) u128 128),(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,(R u106 Z2188 106),Z3386,Z6150⟩,⟨(R u22 Z1090 22),Z2491,Z3776,Z6768⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7200 u80 80),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u106 Z1743 106),(R u53 Z2821 53),(R (R Z4883 u14 14) u78 78)⟩,⟨⟨Z532,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z532,Z532⟩,Z1984,Z3093,(R (R Z5680 u45 45) u109 109)⟩,⟨⟨Z864,(R (R Z7822 u64 64) u128 128),Z864,Z864⟩,Z2239,Z3472,(R Z6294 u80 80)⟩,⟨(R Z1179 u95 95),Z2607,Z3837,(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z7286 u64 64) u128 128),(R Z303 u3 3),(R Z303 u3 3)⟩,(R Z1815 u67 67),(R u121 Z2930 121),Z5003⟩,⟨⟨(R u4 Z566 4),(R Z7584 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u56 Z2033 56),(R (R Z3180 u54 54) u64 64),Z5809⟩,⟨Z970,Z2276,Z3594,Z6506⟩,⟨(R u27 Z1358 27),(R u56 Z2667 56),Z3882,(R (R Z6943 u47 47) u80 80)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z7386,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u68 Z1853 68),(R u57 (R u26 Z2953 26) 57),Z5234⟩,⟨⟨Z705,(R (R Z7677 u64 64) u128 128),Z705,Z705⟩,(R u121 (R u106 Z2119 106) 121),(R (R Z3261 u95 95) u128 128),Z5962⟩,⟨(R u68 Z1010 68),Z2437,Z3680,Z6666⟩,⟨(R Z1499 u95 95),Z2707,(R (R Z4773 u14 14) u78 78),(R Z7038 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z7162 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u117 Z2784 117),(R (R (R (R Z4868 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u65 Z421 65),(R (R Z7459 u80 80) u95 95),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1963,(R u121 Z3028 121),(R (R Z5551 u45 45) u109 109)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,Z2219,Z3417,Z6190⟩,⟨Z1132,(R (R Z2506 u80 80) u128 128),Z3787,(R (R (R Z6792 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7223 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1761 u66 66),(R u117 Z2845 117),(R (R Z4889 u14 14) u78 78)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z7511 u64 64) u128 128),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,Z2010,(R Z3101 u128 128),Z5693⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z7836 u64 64) u128 128),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z2248,Z3530,(R (R (R Z6348 u64 64) u80 80) u128 128)⟩,⟨(R u56 (R u22 Z1186 22) 56),Z2623,Z3860,Z6895⟩⟩,⟨⟨⟨Z316,(R (R Z7292 u64 64) u128 128),Z316,Z316⟩,(R u4 Z1822 4),(R u121 Z2936 121),Z5024⟩,⟨⟨(R u68 Z586 68),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2052,(R Z3206 u128 128),(R (R Z5820 u45 45) u109 109)⟩,⟨(R u4 Z980 4),(R u106 Z2281 106),Z3632,(R (R Z6530 u64 64) u128 128)⟩,⟨(R u96 Z1438 96),(R u56 Z2672 56),Z3886,(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u68 Z1860 68),(R u121 (R u106 Z2975 106) 121),Z5257⟩,⟨⟨Z710,(R (R Z7687 u64 64) u128 128),Z710,Z710⟩,(R u106 Z2164 106),Z3341,Z5986⟩,⟨(R u68 Z1016 68),Z2447,Z3691,(R (R Z6672 u64 64) u128 128)⟩,⟨(R u22 Z1509 22),(R Z2717 u120 120),(R (R Z4817 u14 14) u78 78),(R (R Z7067 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z1565 27),(R u117 Z2738 117),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u53 Z1874 53),(R u57 Z3000 57),(R (R Z5286 u45 45) u109 109)⟩,⟨⟨Z719,(R (R Z7722 u64 64) u128 128),Z719,Z719⟩,(R u106 Z2177 106),Z3359,(R Z6018 u47 47)⟩,⟨(R u117 Z1064 117),Z2454,Z3732,(R (R Z6710 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7179 u95 95),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u65 Z1700 65),(R u56 (R u53 Z2808 53) 56),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z7469 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1971,Z3072,(R (R Z5565 u45 45) u109 109)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7785 u95 95),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2226,Z3427,(R (R Z6232 u64 64) u128 128)⟩,⟨Z1151,(R u121 (R u117 Z2550 117) 121),Z3823,Z6833⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R (R Z7247 u64 64) u128 128),(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,(R Z1787 u3 3),(R u56 Z2878 56),(R (R Z4897 u14 14) u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z7556 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2020,(R u57 (R u53 Z3116 53) 57),(R (R Z5726 u45 45) u109 109)⟩,⟨⟨(R Z940 u3 3),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z2266 u42 42),Z3563,(R (R Z6398 u64 64) u128 128)⟩,⟨(R u121 Z1280 121),Z2648,Z3874,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u4 Z1833 4),(R u121 Z2944 121),Z5042⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,Z2078,(R Z3233 u64 64),Z5842⟩,⟨(R u4 Z989 4),(R u106 Z2386 106),Z3641,(R (R Z6626 u64 64) u128 128)⟩,⟨(R Z1469 u25 25),(R u56 Z2679 56),(R (R Z4742 u14 14) u78 78),(R (R (R Z7008 u64 64) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7119 u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1571 27),(R u117 Z2744 117),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R Z384 u80 80),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z384 u80 80),(R Z384 u80 80)⟩,(R u117 Z1913 117),(R u57 Z3010 57),Z5297⟩,⟨⟨Z749,(R (R Z7732 u64 64) u128 128),Z749,Z749⟩,(R u106 Z2185 106),Z3380,(R (R Z6098 u64 64) u128 128)⟩,⟨(R u22 Z1079 22),Z2481,Z3761,Z6737⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7193 u80 80) u95 95),(R u1 Z186 1),(R u1 Z186 1)⟩,(R Z1735 u2 2),(R u53 Z2818 53),(R (R (R (R Z4880 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u27 Z512 27),(R Z7477 u80 80),(R u27 Z512 27),(R u27 Z512 27)⟩,Z1975,Z3087,Z5658⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2236,Z3469,Z6286⟩,⟨Z1165,(R Z2582 u54 54),Z3829,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨Z281,(R (R (R Z7264 u64 64) u95 95) u128 128),Z281,Z281⟩,Z1808,(R u57 Z2914 57),Z4970⟩,⟨⟨(R u4 Z561 4),(R (R Z7566 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z2026,(R u121 (R u117 Z3149 117) 121),Z5740⟩,⟨(R (R Z967 u67 67) u91 91),(R u106 Z2271 106),Z3589,(R (R Z6446 u64 64) u128 128)⟩,⟨(R u27 Z1346 27),Z2663,Z3878,(R Z6934 u80 80)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z7361 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1838 4),(R u57 Z2948 57),(R (R Z5227 u45 45) u109 109)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z7659 u64 64) u95 95) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R Z2082 u120 120),(R Z3258 u128 128),Z5860⟩,⟨(R u68 Z1004 68),Z2434,Z3671,(R (R Z6650 u64 64) u128 128)⟩,⟨(R Z1495 u95 95),Z2694,(R (R Z4746 u14 14) u78 78),(R Z7034 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u117 Z2750 117),(R (R Z4852 u14 14) u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z7442 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1948 u46 46) u54 54),(R u57 (R u27 Z3014 27) 57),Z5525⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R (R Z7758 u64 64) u128 128),(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,Z2189,Z3390,Z6162⟩,⟨(R u22 Z1093 22),(R (R Z2503 u80 80) u128 128),Z3778,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u106 Z1746 106),(R u53 Z2822 53),(R (R Z4884 u14 14) u78 78)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R Z1998 u47 47),Z3098,(R (R Z5681 u45 45) u109 109)⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,Z2240,Z3501,(R Z6298 u80 80)⟩,⟨(R Z1180 u95 95),Z2608,Z3854,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z304 u3 3),(R Z304 u3 3)⟩,(R Z1816 u67 67),(R u121 Z2932 121),Z5007⟩,⟨⟨(R u68 Z574 68),(R (R Z7587 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u56 Z2038 56),(R (R (R Z3182 u46 46) u54 54) u64 64),Z5814⟩,⟨(R u4 Z973 4),Z2278,Z3596,Z6510⟩,⟨(R u27 (R Z1363 u25 25) 27),Z2668,Z3883,(R Z6944 u80 80)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7387 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u68 Z1854 68),(R u57 (R u26 Z2955 26) 57),Z5247⟩,⟨⟨Z706,(R (R Z7681 u64 64) u128 128),Z706,Z706⟩,(R u121 Z2123 121),(R Z3263 u95 95),Z5966⟩,⟨(R u68 Z1012 68),Z2444,Z3682,(R (R Z6669 u64 64) u128 128)⟩,⟨Z1500,(R Z2713 u120 120),(R (R (R (R Z4776 u14 14) u45 45) u78 78) u109 109),Z7042⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z7166 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u117 Z2785 117),(R (R Z4869 u14 14) u78 78)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1964,(R u121 Z3036 121),(R (R Z5559 u45 45) u109 109)⟩,⟨⟨(R Z780 u14 14),(R (R Z7768 u64 64) u128 128),(R Z780 u14 14),(R Z780 u14 14)⟩,Z2220,Z3420,Z6210⟩,⟨Z1134,(R u57 (R u53 Z2512 53) 57),Z3789,(R Z6797 u95 95)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7226 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1765,(R u117 Z2846 117),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z7518 u46 46),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,Z2011,Z3102,Z5695⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,Z2249,Z3531,Z6350⟩,⟨(R u96 Z1213 96),Z2634,Z3861,Z6901⟩⟩,⟨⟨⟨Z322,(R Z7293 u80 80),Z322,Z322⟩,(R u4 Z1825 4),(R u121 Z2937 121),Z5027⟩,⟨⟨(R u68 Z587 68),(R (R Z7617 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2058,(R Z3207 u128 128),(R (R Z5823 u45 45) u109 109)⟩,⟨(R u4 Z982 4),(R u106 Z2282 106),Z3633,(R (R Z6568 u64 64) u128 128)⟩,⟨(R u96 Z1439 96),(R u56 Z2673 56),(R (R Z4734 u14 14) u78 78),Z6976⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z7397 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u68 Z1862 68),(R u121 Z2977 121),(R (R Z5260 u45 45) u109 109)⟩,⟨⟨Z711,(R (R Z7696 u64 64) u128 128),Z711,Z711⟩,(R u106 Z2167 106),Z3351,(R Z5994 u95 95)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z2448 u109 109),Z3725,(R Z6678 u47 47)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z2718 u120 120),(R (R (R (R Z4818 u14 14) u45 45) u78 78) u109 109),(R Z7068 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7086 u95 95),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z1566 27),(R u117 Z2740 117),(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R u68 Z372 68),(R Z7412 u80 80),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u117 Z1903 117),(R u57 Z3001 57),(R (R Z5287 u45 45) u109 109)⟩,⟨⟨Z722,(R (R Z7726 u64 64) u128 128),Z722,Z722⟩,(R u106 Z2180 106),Z3373,Z6022⟩,⟨(R u117 Z1067 117),Z2472,Z3756,Z6720⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z7186,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1706,(R u56 (R u53 Z2809 53) 56),(R (R (R (R Z4876 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u65 Z431 65),(R (R Z7471 u47 47) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1972,(R Z3073 u64 64),Z5571⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2228,Z3430,Z6250⟩,⟨Z1158,(R u121 (R u117 Z2551 117) 121),Z3826,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z7256 u64 64) u128 128),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,(R Z1788 u3 3),(R (R u56 (R Z2880 u54 54) 56) u64 64),(R (R Z4901 u14 14) u78 78)⟩,⟨⟨(R u4 Z555 4),(R Z7562 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2021,(R u57 (R u53 Z3123 53) 57),(R (R Z5729 u45 45) u109 109)⟩,⟨⟨Z956,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z956,Z956⟩,(R Z2268 u42 42),Z3566,Z6426⟩,⟨(R (R Z1282 u90 90) u91 91),Z2649,Z3875,Z6918⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z7319 u64 64) u128 128),(R Z332 u67 67),(R Z332 u67 67)⟩,(R u4 Z1834 4),(R u121 Z2945 121),Z5044⟩,⟨⟨Z637,(R (R Z7642 u64 64) u128 128),Z637,Z637⟩,(R Z2079 u120 120),(R (R Z3234 u47 47) u64 64),Z5846⟩,⟨(R u4 Z990 4),(R u106 Z2391 106),Z3642,Z6630⟩,⟨Z1471,Z2681,(R (R (R (R Z4743 u14 14) u45 45) u78 78) u109 109),(R Z7023 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7136 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1572 27),(R u117 Z2745 117),(R (R Z4844 u14 14) u78 78)⟩,⟨⟨Z387,(R (R Z7435 u80 80) u95 95),Z387,Z387⟩,Z1924,(R u57 Z3011 57),Z5305⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R (R (R Z7740 u64 64) u95 95) u128 128),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,(R u106 Z2186 106),Z3382,Z6126⟩,⟨(R u22 Z1087 22),Z2482,Z3762,Z6742⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7197 u80 80),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1736 u2 2) u42 42),(R u53 Z2819 53),(R (R (R (R Z4881 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R Z515 u3 3),(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1976,Z3088,Z5660⟩,⟨⟨(R u65 Z851 65),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2237,Z3470,(R (R Z6290 u64 64) u128 128)⟩,⟨(R Z1176 u95 95),Z2601,Z3830,Z6872⟩⟩,⟨⟨⟨Z301,(R (R Z7271 u64 64) u128 128),Z301,Z301⟩,(R Z1813 u67 67),(R u57 Z2916 57),(R (R Z4971 u45 45) u109 109)⟩,⟨⟨(R u4 Z563 4),(R (R Z7577 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,Z2029,Z3158,Z5744⟩,⟨(R (R Z968 u67 67) u91 91),(R u106 Z2272 106),Z3591,(R (R Z6490 u64 64) u128 128)⟩,⟨(R u27 Z1347 27),Z2665,Z3880,(R (R Z6937 u80 80) u95 95)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z7368 u95 95),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u68 Z1848 68),(R u57 (R u26 Z2950 26) 57),Z5228⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7666 u64 64) u128 128),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u121 (R u106 Z2112 106) 121),(R (R Z3259 u95 95) u128 128),Z5866⟩,⟨(R u68 Z1006 68),Z2435,Z3672,Z6654⟩,⟨(R Z1496 u95 95),Z2700,(R (R Z4748 u14 14) u78 78),(R (R (R Z7035 u47 47) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R Z7159 u46 46),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u117 Z2751 117),(R (R Z4854 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1954,(R u121 Z3026 121),(R (R Z5534 u45 45) u109 109)⟩,⟨⟨Z765,(R (R Z7762 u64 64) u128 128),Z765,Z765⟩,Z2191,Z3412,(R (R Z6166 u64 64) u128 128)⟩,⟨(R (R u22 Z1098 22) u54 54),(R (R Z2504 u80 80) u128 128),Z3780,(R Z6781 u80 80)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7214 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u106 Z1752 106),(R u117 Z2843 117),(R (R Z4887 u14 14) u78 78)⟩,⟨⟨(R Z541 u67 67),(R (R (R Z7488 u64 64) u80 80) u128 128),(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z2001 u47 47),(R Z3099 u128 128),(R (R Z5686 u45 45) u109 109)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,Z2241,Z3505,(R Z6330 u80 80)⟩,⟨(R Z1181 u95 95),Z2611,Z3858,Z6890⟩⟩,⟨⟨⟨(R Z306 u3 3),(R Z7290 u47 47),(R Z306 u3 3),(R Z306 u3 3)⟩,(R Z1817 u67 67),(R u121 Z2933 121),Z5009⟩,⟨⟨(R u68 Z580 68),(R (R Z7596 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u56 Z2040 56),Z3204,(R (R Z5817 u45 45) u109 109)⟩,⟨(R u4 Z976 4),(R u106 Z2279 106),Z3613,Z6514⟩,⟨Z1394,Z2670,Z3884,(R (R (R Z6945 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z7391 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u68 Z1857 68),(R u121 Z2973 121),(R (R Z5250 u45 45) u109 109)⟩,⟨⟨Z707,(R (R (R Z7684 u46 46) u64 64) u128 128),Z707,Z707⟩,(R u121 Z2125 121),Z3331,Z5974⟩,⟨(R u68 Z1013 68),Z2445,Z3683,(R (R Z6670 u64 64) u128 128)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z2714 u120 120),(R (R Z4779 u14 14) u78 78),Z7048⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1659,(R u117 Z2787 117),(R (R Z4871 u14 14) u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R Z7465 u47 47) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1965,(R u121 Z3037 121),(R (R Z5560 u45 45) u109 109)⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R (R Z7775 u64 64) u95 95) u128 128),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,Z2222,Z3422,Z6214⟩,⟨Z1135,(R u57 (R u53 Z2518 53) 57),Z3801,(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7237 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1770,(R u117 Z2847 117),(R (R Z4893 u14 14) u78 78)⟩,⟨⟨Z546,(R (R Z7530 u64 64) u128 128),Z546,Z546⟩,Z2012,(R Z3103 u128 128),Z5697⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,Z2259,Z3536,Z6358⟩,⟨(R u96 Z1216 96),Z2635,Z3866,(R Z6902 u80 80)⟩⟩,⟨⟨⟨Z327,(R Z7296 u80 80),Z327,Z327⟩,(R u4 Z1827 4),(R u121 Z2938 121),(R (R Z5031 u45 45) u109 109)⟩,⟨⟨(R u68 Z592 68),(R Z7619 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2067,(R Z3208 u128 128),(R (R Z5825 u45 45) u109 109)⟩,⟨(R u4 Z984 4),(R u106 Z2284 106),Z3635,(R Z6577 u95 95)⟩,⟨(R (R Z1444 u90 90) u91 91),Z2675,(R (R Z4737 u14 14) u78 78),(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z7406 u80 80),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1863 68),(R u121 (R u106 Z2978 106) 121),(R (R Z5277 u45 45) u109 109)⟩,⟨⟨Z713,(R Z7699 u95 95),Z713,Z713⟩,(R u106 Z2173 106),Z3352,Z6002⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z2449 u109 109),Z3726,Z6682⟩,⟨(R u96 Z1530 96),(R u53 Z2735 53),(R (R Z4819 u14 14) u78 78),(R Z7071 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15789 ok15789)
