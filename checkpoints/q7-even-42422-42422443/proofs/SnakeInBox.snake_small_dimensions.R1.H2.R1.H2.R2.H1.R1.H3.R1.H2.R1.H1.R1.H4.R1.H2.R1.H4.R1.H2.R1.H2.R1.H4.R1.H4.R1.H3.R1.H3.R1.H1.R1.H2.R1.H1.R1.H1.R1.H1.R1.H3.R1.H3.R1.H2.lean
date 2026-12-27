import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 107763280150566) (lf 90117)) (node (lf 3825541157) (lf 1026933971449659420) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297806) (lf 1008919572671742006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 1859806) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 126452897726494) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 125351036895262) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070428668052) (lf 9371972922318135263308) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007269) (lf 7674521152677973508110) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 131950321729590) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 102258474139692) (lf 33539064504365) (lf 33539064504365)) (node (lf 139653010940118) (lf 124809469067276) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 122055723286548) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477275) (lf 102258473943068) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564270279) (lf 112161863598126) (lf 14564270279) (lf 14564270279)) (node (lf 16712081637) (lf 1022425978070679588) (lf 16712081637) (lf 16712081637)) (node (lf 3522869) (lf 999900282681229338) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3424633) (lf 118759067680816) (lf 1335431)) (node (lf 11745452171) (lf 16912449564) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461164236816) (lf 1117018059967332406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194321) (lf 990874390789013516) (lf 16175194321) (lf 16175194321))) (node (node (lf 80999653353768227677749252) (lf 136348368306220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538661720085) (lf 1080976068271767582) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 125358687682646) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 738668408241160206) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876947) (lf 1135009369605242938) (lf 10268876947) (lf 10268876947)) (node (lf 1515697) (lf 1144016568389681196) (lf 1515697) (lf 1515697)) (node (lf 123709890961569) (lf 1022413882368851988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260687) (lf 6493974572352735019030) (lf 3260687) (lf 3260687))) (node (node (lf 1288047087694561294) (lf 112155286667292) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 44535388921925) (lf 8855446057362144362542) (lf 44535388921925) (lf 44535388921925)) (node (lf 892971) (lf 15235072038) (lf 892971) (lf 892971)) (node (lf 3244349) (lf 999890387479085088) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1613957) (lf 3506559) (lf 13153894460) (lf 1613957)) (node (lf 25841409253391) (lf 95660598984734) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609906966728) (lf 117660227125306) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 783705509597364358) (lf 1080959577006932014) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796967) (lf 16107044894) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769417) (lf 131956831289446) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 14765113358) (lf 2056315) (lf 2056315))) (node (node (lf 2214797335) (lf 15301910628) (lf 2214797335) (lf 2214797335)) (node (lf 13758931139) (lf 15033172012) (lf 13758931139) (lf 13758931139)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 828744798835245078) (lf 3359007) (lf 3359007))) (node (node (lf 12013838499) (lf 1008905279020367900) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 9371783757939645825076) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 1022431476971077688) (lf 2056395) (lf 2056395)) (node (lf 3440975) (lf 122060555943968) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187975) (lf 229381) (lf 14899789894) (lf 1187975)) (node (lf 16040452239) (lf 1008901980485435422) (lf 16040452239) (lf 16040452239)) (node (lf 14832787653) (lf 8412643151291691417676) (lf 14832787653) (lf 14832787653)) (node (lf 9224480056518695862450) (lf 107761535320076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731956877) (lf 1135006071070359604) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 95661135872044) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 9372081028500401651824) (lf 16711885001) (lf 16711885001)) (node (lf 139105000063196) (lf 7969714097152671875092) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12416458905) (lf 1117018060839911524) (lf 12416458905) (lf 12416458905)) (node (lf 127008023044291) (lf 98967723868206) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 124805307662368) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 7674566195271317061658) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1008908577555300380) (lf 1368103) (lf 1368103)) (node (lf 122609573945547) (lf 9298167918430513791028) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980517101) (lf 124809335324742) (lf 16980517101) (lf 16980517101)) (node (lf 3375457) (lf 101166076067876) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 122060555993126) (lf 155659)) (node (lf 12416524455) (lf 1135020364117164060) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 1026938369496236086) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 7674485122781442850828) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 9060139052) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 927843783054671902) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 9372026965513663807564) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 6493947546356924235790) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 138547525812278) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 123151745204268) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1022401787338113038) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 118757188632596) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 245788) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646789) (lf 9150503890549486485550) (lf 1646789) (lf 1646789)) (node (lf 16711983273) (lf 11006664740) (lf 16711983273) (lf 16711983273)) (node (lf 3522871) (lf 10335256602) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3375485) (lf 882806686598266936) (lf 1335443)) (node (lf 33538124898317) (lf 1135030259721961500) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573321) (lf 7600977394952135344186) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177905) (lf 693631312455745548) (lf 16175177905) (lf 16175177905))) (node (node (lf 112709673787531) (lf 95666437537838) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025196665124454420) (lf 1008919572671741982) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 139652339056726) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371723990) (lf 7674638246268285353998) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1237015) (lf 1035940073407561804) (lf 1237015) (lf 1237015)) (node (lf 12349472928) (lf 1080976068271767596) (lf 12349472928) (lf 12349472928)) (node (lf 8302034753247350751392) (lf 1022431474555158548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195157) (lf 7969714098252183502870) (lf 3195157) (lf 3195157))) (node (node (lf 53328528777241) (lf 123151745122332) (lf 53328528777241) (lf 53328528777241)) (node (lf 12249124497688531386380) (lf 9298194936729743179822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 124806381404208) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 999895885037305888) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 9060057116) (lf 122059749982268) (lf 581639)) (node (lf 11142328842320922066958) (lf 112155286667294) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8855446076609906933904) (lf 125356808634426) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 6494001588452941152268) (lf 2007251) (lf 2007251))) (node (node (lf 927837190347636870) (lf 98964972421172) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437512781245968597014) (lf 1035951066443415582) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12691900403601495359512) (lf 136355548954736) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072827) (lf 6789077440436839301140) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 16107217008) (lf 3825410069) (lf 3825410069)) (node (lf 15369609413) (lf 16912449580) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 15234940950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178785) (lf 10066821142) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 102258474139676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 8412634130898297126964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 124807857881148) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 7674593222366639472676) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187973) (lf 125353251864604) (lf 14899871824) (lf 1187973)) (node (lf 62125695688745) (lf 98959670804510) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482329) (lf 117661435084876) (lf 16443482329) (lf 16443482329)) (node (lf 8121131061) (lf 114358605185036) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715085) (lf 112159246352438) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 1144009971319816236) (lf 16711622825) (lf 16711622825)) (node (lf 9150593986187843141784) (lf 1022405085738827788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884832141422) (lf 6789140490831622602772) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1269787) (lf 1144039658738401380) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 1008901980485500974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1022435873407041568) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 6789140494130157486106) (lf 3440943) (lf 3440943))) (node (node (lf 88858040197222780681601030) (lf 1144016568389681180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858267791) (lf 918836583665713206) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 1022435876628267088) (lf 16980484301) (lf 16980484301)) (node (lf 3375461) (lf 107763145932836) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 990893084902883376) (lf 548883)) (node (lf 1384613) (lf 1117010363385823260) (lf 1384613) (lf 1384613)) (node (lf 62127843418185) (lf 15301640246) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 6493920523659648335884) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 112155286667271) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1116994970222805022) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713690646) (lf 123159127523406) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800679) (lf 84671925010446) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 12483338298) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810909) (lf 927843783054671916) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 124804099702798) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195149) (lf 6493947550754970746902) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799962124) (lf 131948911771676) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5302231115) (lf 117659421818926) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664420122792) (lf 1022413883576811558) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3277113) (lf 118757591285786) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3473789) (lf 108863999754296) (lf 1089541)) (node (lf 59927477755949) (lf 1144039658134208540) (lf 59927477755949) (lf 59927477755949)) (node (lf 132505178595473) (lf 8855355991966666555450) (lf 132505178595473) (lf 132505178595473)) (node (lf 974965) (lf 720652910220017676) (lf 974965) (lf 974965))) (node (node (lf 112159850864772) (lf 918829990421299246) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973625493) (lf 1135020364117164062) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 131956428636256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 120955809005582) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84023517546404981246148614) (lf 1144026464464650316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 13825065004) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 15234924564) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326229) (lf 6789140491931134230550) (lf 3326229) (lf 3326229))) (node (node (lf 10625756950164750401552) (lf 136347495268380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 112713566560397) (lf 1135006070465806388) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 124809335144496) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 101165807632416) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 14899970108) (lf 1630343)) (node (lf 11879702695) (lf 131948911886366) (lf 11879702695) (lf 11879702695)) (node (lf 1761491) (lf 138550948364346) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 96766418878476) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136309) (lf 1080990361923141662) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 139654620758136) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756268) (lf 6789095454835348815892) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5973155865) (lf 16912449541) (lf 5973155865) (lf 5973155865)) (node (lf 56630687899719) (lf 1144037459110920236) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 137999044542490) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 114359276273686) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 442396) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898083468) (lf 123157382692916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 15235514428) (lf 7584194605) (lf 7584194605)) (node (lf 3424599) (lf 792723698397610020) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 138547525812252) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 1116991671687872542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449493) (lf 125358016593996) (lf 16443449493) (lf 16443449493)) (node (lf 13724936103172250566708) (lf 14765096972) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14027071633) (lf 117656670355510) (lf 14027071633) (lf 14027071633)) (node (lf 11585104750433446281258) (lf 927840484519739436) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16980353229) (lf 1022418279878557708) (lf 16980353229) (lf 16980353229)) (node (lf 17114783967) (lf 91269397528596) (lf 17114783967) (lf 17114783967))) (node (node (lf 102264984453258) (lf 1135039056419192944) (lf 102264984453258) (lf 102264984453258)) (node (lf 4899528773) (lf 7527109347266800336942) (lf 4899528773) (lf 4899528773)) (node (lf 16175128805) (lf 15235022880) (lf 16175128805) (lf 16175128805)) (node (lf 3211569) (lf 7969741122048971030554) (lf 3211569) (lf 3211569))) (node (node (lf 1035920284480454790) (lf 1035940071326973980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609439695047) (lf 1144016568389681206) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211023) (lf 16846028880) (lf 7584211023) (lf 7584211023)) (node (lf 3539301) (lf 14899511332) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 11811651632) (lf 1335429)) (node (lf 3154485291) (lf 15301640220) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 16912449590) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 81373255860236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 125353251864620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 13690830878) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 139651802185806) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7674566188674247294990) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 1026922978682372154) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2089147) (lf 1026922976333217836) (lf 2089147) (lf 2089147)) (node (lf 123710025179345) (lf 16845488142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 7969687076654419230742) (lf 3326221) (lf 3326221))) (node (node (lf 18144022421519) (lf 95660598984732) (lf 18144022421519) (lf 18144022421519)) (node (lf 13893198019) (lf 131953073193006) (lf 13893198019) (lf 13893198019)) (node (lf 1117024664285675688) (lf 1022425978204897318) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3440955) (lf 6493992592248802672672) (lf 3440955) (lf 3440955)))) (node (node (node (lf 565253) (lf 3383707) (lf 14765457464) (lf 565253)) (node (lf 90673421238059478307651596) (lf 1135039055815114780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556881) (lf 8265069188806141919290) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 87970325725196) (lf 974947) (lf 974947))) (node (node (lf 81605370651179753903570950) (lf 11678031918) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1098979476296319124) (lf 1135024762163740702) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 131956697071716) (lf 1777753) (lf 1777753)) (node (lf 16712114393) (lf 108861181181966) (lf 16712114393) (lf 16712114393))) (node (node (lf 117657945956486) (lf 14362386518) (lf 117657945956486) (lf 117657945956486)) (node (lf 8338874188302428700867) (lf 1144027563506122796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 1022408384944848918) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 91269531746326) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 11677319196) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 8264979113515059462196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 101161714024504) (lf 1958091) (lf 1958091)) (node (lf 3391821) (lf 107762877497376) (lf 3391821) (lf 3391821)))) (node (node (node (lf 598041) (lf 102263641554972) (lf 122060556238916) (lf 598041)) (node (lf 131403519221903) (lf 810743593928343582) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 9298185936127558189114) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 101164465455116) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 1035926879268028468) (lf 5435957261) (lf 5435957261)) (node (lf 94300641405253634983526424) (lf 1135043453861691422) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043033) (lf 9371981942711529554020) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347516) (lf 84672327663636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 1026943869269082208) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821735768226848774) (lf 1135039055815114796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 16845586458) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227943) (lf 14899396630) (lf 3227943) (lf 3227943))) (node (node (lf 1026913085091496068) (lf 138546787041308) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920481182758551622) (lf 136351522422836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501005) (lf 15235317828) (lf 8389501005) (lf 8389501005)) (node (lf 3277145) (lf 990888686051000356) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 9060139038) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 112155286749214) (lf 11879702673) (lf 11879702673)) (node (lf 16443285653) (lf 138552156323916) (lf 16443285653) (lf 16443285653)) (node (lf 16712114357) (lf 81373390077966) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675923) (lf 123154362794038) (lf 1543675923) (lf 1543675923)) (node (lf 12550824107) (lf 1026919677798285356) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862863) (lf 1022431474018287628) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 96766955749396) (lf 3260675) (lf 3260675))) (node (node (lf 102264984453258) (lf 2953035804) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973286981) (lf 8855274920576303972398) (lf 5973286981) (lf 5973286981)) (node (lf 16175128777) (lf 1022413883442593828) (lf 16175128777) (lf 16175128777)) (node (lf 3375413) (lf 96767358402586) (lf 3375413) (lf 3375413))) (node (node (lf 2751782949) (lf 1144026463994478620) (lf 2751782949) (lf 2751782949)) (node (lf 131406606491791) (lf 1080976068271767606) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927727) (lf 16846094424) (lf 7449927727) (lf 7449927727)) (node (lf 3457383) (lf 101166210285606) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 999913477626265638) (lf 155653)) (node (lf 3825606697) (lf 1035941170838618140) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125265038) (lf 1026933971449659446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 2056414) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812045835) (lf 95666437472300) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026295952) (lf 138546787041310) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1098999269451923604) (lf 8855473095452583051340) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 990874390923231246) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 131950455947318) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 112155286749228) (lf 33539064504349) (lf 33539064504349)) (node (lf 139653010940110) (lf 15234859020) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178761) (lf 9932603412) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 112155286552604) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646791) (lf 8265060175009817395246) (lf 1646791) (lf 1646791)) (node (lf 16175112393) (lf 1022431475628900388) (lf 16175112393) (lf 16175112393)) (node (lf 3408183) (lf 101165404979226) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3449251) (lf 122060556075056) (lf 1204363)) (node (lf 12550758563) (lf 17046683676) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573325) (lf 1135039055815114806) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194289) (lf 999881590043754508) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000833945388945089052676) (lf 138547391594540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337380) (lf 1135019264605519902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 131955757547606) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 7969732108252646506510) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1144016568860000314) (lf 12147925139) (lf 12147925139)) (node (lf 1515681) (lf 13690830892) (lf 1515681) (lf 1515681)) (node (lf 123709890896033) (lf 1022418280415428628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293455) (lf 6789122477532624715798) (lf 3293455) (lf 3293455))) (node (node (lf 1288046537603203086) (lf 113254932512796) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 42336231399437) (lf 9298167915131978907694) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 11141079078) (lf 909355) (lf 909355)) (node (lf 3350935) (lf 91270202834976) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3539327) (lf 120959567183932) (lf 122887)) (node (lf 11142328842871013457958) (lf 98959536521246) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8265082710607389065360) (lf 8855401027962940342330) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023669) (lf 7305649320498383061004) (lf 2023669) (lf 2023669))) (node (node (lf 927820697673220230) (lf 1116988374025961518) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772698647) (lf 16643981342) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987498056) (lf 136354877866086) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1024123) (lf 14899331086) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 15301927012) (lf 3825410071) (lf 3825410071)) (node (lf 125907840311491) (lf 15301640236) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 124809334931478) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 101165136543766) (lf 3408159) (lf 3408159))) (node (node (lf 11476983971) (lf 1026919677798285340) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 7600977391653600460852) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 16845832248) (lf 2056363) (lf 2056363)) (node (lf 3457359) (lf 14765260832) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 1089564) (lf 118761215164496) (lf 1253511)) (node (lf 8781442908838841073806) (lf 1080959575597105182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787605) (lf 8486430127586663841868) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 990900779068473356) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 1144013270325116980) (lf 10805715087) (lf 10805715087)) (node (lf 16711622837) (lf 918829986595848236) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 1022395190134030348) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054703836) (lf 999887088138846228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 127008023109831) (lf 9297969756748374245422) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 137999447195680) (lf 16577847527) (lf 16577847527)) (node (lf 3522861) (lf 990879889286758426) (lf 3522861) (lf 3522861))) (node (node (lf 30239724216359) (lf 1080966172666970140) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 9298185932829023305780) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 124809469542470) (lf 16175177933) (lf 16175177933)) (node (lf 3473761) (lf 120957285400612) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 14765309990) (lf 286731)) (node (lf 1384615) (lf 1144027563506122780) (lf 1384615) (lf 1384615)) (node (lf 62127843434573) (lf 1035945568885194806) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 78074720927756) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 102263507337260) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 12482723870) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 9298276018015710412876) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7231817309306648477710) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 139646903238710) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 138546787041324) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 1022405085873045518) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 122060555845652) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477269) (lf 123151745007644) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564335817) (lf 9371864819434403758126) (lf 14564335817) (lf 14564335817)) (node (lf 16712081609) (lf 15235055652) (lf 16712081609) (lf 16712081609)) (node (lf 3178809) (lf 107762474844186) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3391869) (lf 891813885987225656) (lf 1597587)) (node (lf 33538393350181) (lf 1144037459110920220) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595529) (lf 112162668904506) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 990876589812301836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 79174300680324) (lf 95666571755566) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 1035941170838618142) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 8855473100950141190230) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 96766553096206) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 1080976069681348684) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 1117004865827602476) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 1022435872601735188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227925) (lf 990879889018322966) (lf 3227925) (lf 3227925))) (node (node (lf 10625473221738958618640) (lf 125351036813340) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724082885) (lf 837768490630168628) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 1022425978875985968) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 96767761055776) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 95666437472284) (lf 13959299132) (lf 1171591)) (node (lf 97318524510375) (lf 360478) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609772716176) (lf 126456320278586) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 7969741114352389636108) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 837768495663366196) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1080987063388209182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987383320) (lf 138554572243056) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089211) (lf 7969669061156398088212) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 16107044871) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 17046683692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 16845553686) (lf 15906676933) (lf 15906676933)) (node (lf 3211553) (lf 107762206408726) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 112155286749212) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 8265069185507607035956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 124808529051708) (lf 7584194661) (lf 7584194661)) (node (lf 3260753) (lf 7969741127546529169444) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253509) (lf 126452897726492) (lf 14765719640) (lf 1253509)) (node (lf 62125695672361) (lf 837768490630152222) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832836757) (lf 8412679180088710447180) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 990910674673270796) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 113258623778870) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 98959670804524) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 1022407284762116108) (lf 15101305037) (lf 15101305037)) (node (lf 210015244730486) (lf 7231862348601457147924) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 32437673631771) (lf 1135033558861054054) (lf 32437673631771) (lf 32437673631771)) (node (lf 8486466157489772093574) (lf 1026916379263418414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781927) (lf 124809335013408) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 7969732114849716273178) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120685952419553286) (lf 927853678659469340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131406606508239) (lf 12482723894) (lf 131406606508239) (lf 131406606508239)) (node (lf 1135039063399366860) (lf 124809335406672) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391845) (lf 114360215797796) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 101166881374256) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1135024762163740700) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192781) (lf 15435874358) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040714415) (lf 6789068428839538032652) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 360453) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 1135009369000722462) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 131955220676686) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 6125039686479826386958) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570745373) (lf 963872580610506796) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212121) (lf 1022431474152505358) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244301) (lf 693636810013884438) (lf 3244301) (lf 3244301))) (node (node (lf 10478020865789331144716) (lf 136347495153692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13893214411) (lf 123156980039726) (lf 13893214411) (lf 13893214411)) (node (lf 1080990369708572840) (lf 1022418281623388198) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3309881) (lf 122060555894810) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106501) (lf 3506557) (lf 999913478834225208) (lf 106501)) (node (lf 33538124849165) (lf 1117019159478976540) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556937) (lf 9298077849736501100602) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 7674566187574735667212) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 963865986695086126) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1144027563506122782) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 136354475212896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 122055320633358) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83573018345606) (lf 963883579015348302) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624729795) (lf 1008919572671741996) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 16845537300) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 738672806287671318) (lf 3162391) (lf 3162391))) (node (node (lf 15100813465) (lf 138546786959388) (lf 15100813465) (lf 15100813465)) (node (lf 121509793849485) (lf 1144013269854765108) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 11811971120) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 120957016965152) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335889) (lf 8925921308) (lf 1802300) (lf 335889)) (node (lf 131403519221927) (lf 136347495268382) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728707) (lf 139650460008506) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 828739301277106188) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136297) (lf 1117019159478976542) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384921) (lf 139654889193596) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 693635710502256660) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10268893333) (lf 16912523388) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 1135032458745249836) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 1022431474957811738) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 123151745204252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 125356405981236) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 16846127164) (lf 8389501029) (lf 8389501029)) (node (lf 3178841) (lf 7231916400593078714404) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 8925839390) (lf 1384593) (lf 1384593)) (node (lf 11216124826914660876304) (lf 1135006070465789982) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443482309) (lf 126457528238156) (lf 16443482309) (lf 16443482309)) (node (lf 16980582645) (lf 14899314700) (lf 16980582645) (lf 16980582645))) (node (node (lf 14027202705) (lf 442373) (lf 14027202705) (lf 14027202705)) (node (lf 11585104750433446281242) (lf 963869282075574316) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 138553499295948) (lf 124803965485068) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114718431) (lf 6789194534027151147028) (lf 17114718431) (lf 17114718431))) (node (node (lf 10403070090) (lf 1144046255673950320) (lf 10403070090) (lf 10403070090)) (node (lf 5436416071) (lf 7600896323561772761134) (lf 5436416071) (lf 5436416071)) (node (lf 16711999717) (lf 10738425888) (lf 16711999717) (lf 16711999717)) (node (lf 3244337) (lf 91269800181786) (lf 3244337) (lf 3244337))) (node (node (lf 1035923583082487942) (lf 1080976068271767580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609439694991) (lf 927853678659469366) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584210991) (lf 124809335472216) (lf 7584210991) (lf 7584210991)) (node (lf 3359079) (lf 792724797909237798) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 107763951239216) (lf 1597573)) (node (lf 3959791659) (lf 15435874332) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192721) (lf 17046683702) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171728) (lf 5903633720499123699724) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1155085) (lf 126452763508780) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 1008918473160097822) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 8855473096552094679118) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 990879888481452046) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1035930177802911802) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2089135) (lf 1080966172666970156) (lf 2089135) (lf 2089135)) (node (lf 123710025179297) (lf 1022401787740766228) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 990876590483390486) (lf 3162383) (lf 3162383))) (node (node (lf 17044242358287) (lf 98959536521244) (lf 17044242358287) (lf 17044242358287)) (node (lf 13893197963) (lf 136351119769646) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 1022431475763118118) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 6789140497428692369440) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155205) (lf 3408255) (lf 14899675192) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 1135043453861691420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178579089) (lf 8412643141396086767674) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 6125057699778824273932) (lf 974899) (lf 974899))) (node (node (lf 81605370723237347941498886) (lf 1008901982968873006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002839869819446395028) (lf 15033171998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 136354743648356) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114361) (lf 114358739402766) (lf 16712114361) (lf 16712114361))) (node (node (lf 117657878806662) (lf 1008923970718318597) (lf 117657878806662) (lf 117657878806662)) (node (lf 1613893) (lf 14362001452) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1130494776001740822) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 792716001816215574) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 1135002771930857500) (lf 2617548835) (lf 2617548835)) (node (lf 130306960662733) (lf 8412553066105004310580) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 124806918275128) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 108862389141536) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598057) (lf 112159246352412) (lf 14765555780) (lf 598057)) (node (lf 11745452199) (lf 837765192095219742) (lf 11745452199) (lf 11745452199)) (node (lf 14832836819) (lf 9298239979323086733370) (lf 14832836819) (lf 14832836819)) (node (lf 1859795) (lf 120955674787852) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1080962874132037637) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750265880) (lf 1144050653250650142) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272265) (lf 9372063007504822370404) (lf 15101272265) (lf 15101272265)) (node (lf 1139548161054703836) (lf 6125039689778361270292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805780629) (lf 1080987064797626464) (lf 10805780629) (lf 10805780629)) (node (lf 118211393167559) (lf 1144052852273938476) (lf 118211393167559) (lf 118211393167559)) (node (lf 65427854647335) (lf 1022407286104293408) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260711) (lf 6493974574551758274586) (lf 3260711) (lf 3260711))) (node (node (lf 8412526037914533249156) (lf 139646432886812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920481182758551566) (lf 138550545711156) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389500973) (lf 16845930564) (lf 8389500973) (lf 8389500973)) (node (lf 3293529) (lf 96768029491236) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646761) (lf 102263641554974) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 113254932594718) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854691524) (lf 139651667968076) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549861) (lf 6124994650483552600078) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 125353251864630) (lf 1812111379) (lf 1812111379)) (node (lf 12550824091) (lf 1080962874132037676) (lf 12550824091) (lf 12550824091)) (node (lf 140202699579599) (lf 1022435872064864268) (lf 140202699579599) (lf 140202699579599)) (node (lf 3416479) (lf 828743699323617300) (lf 3416479) (lf 3416479))) (node (node (lf 102264984453258) (lf 95660598870044) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973352521) (lf 9150422825756193669166) (lf 5973352521) (lf 5973352521)) (node (lf 16175128745) (lf 1022418281489170468) (lf 16175128745) (lf 16175128745)) (node (lf 3391797) (lf 828746997858500634) (lf 3391797) (lf 3391797))) (node (node (lf 3288670247) (lf 963883575726948380) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297862) (lf 1117004865827602486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 15235530972) (lf 8523735119) (lf 8523735119)) (node (lf 3506535) (lf 120957419618342) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 90119) (lf 3539307) (lf 114360350015526) (lf 90119)) (node (lf 11342766245) (lf 1080977167783411740) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 1135020364117164086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 5903597691702104670220) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812062219) (lf 98964972404780) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 139646432886814) (lf 1466419) (lf 1466419)) (node (lf 1098999269854576788) (lf 9150621000632472748108) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007221) (lf 999881590177972238) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 136348368306230) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 113254932594732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621446862) (lf 16845471756) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025429) (lf 113254932398108) (lf 33537051025429) (lf 33537051025429)) (node (lf 14027399365) (lf 8412634127599762243630) (lf 14027399365) (lf 14027399365)) (node (lf 16175112361) (lf 1022435873675477028) (lf 16175112361) (lf 16175112361)) (node (lf 3424567) (lf 120956614311962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3187075) (lf 14765391920) (lf 1335435)) (node (lf 12550758539) (lf 1026943867054456860) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595533) (lf 1135043453861691446) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 82472767504396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000834017446539126980612) (lf 139646903238700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 1144026463994478622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 136353804124246) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 90169483231246) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147957909) (lf 13690830855) (lf 12147957909) (lf 12147957909)) (node (lf 1450145) (lf 1008918473160097836) (lf 1450145) (lf 1450145)) (node (lf 123709622460577) (lf 124804502355988) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326223) (lf 7231844335302459260950) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 117653515894812) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 16845684774) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 6789194540624220913696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 9060139013) (lf 13288128572) (lf 188423)) (node (lf 11142328842871013457934) (lf 3624239134) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8855378520966094717072) (lf 9298122885732774887482) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056437) (lf 7969732107153134878732) (lf 2056437) (lf 2056437))) (node (node (lf 7600842263877932630150) (lf 1135002772669693998) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512781245968695334) (lf 16912449566) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12691792317210438467608) (lf 138553901154406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 5903633724897170210836) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 15435874309) (lf 5972893719) (lf 5972893719)) (node (lf 15369543875) (lf 16107044908) (lf 15369543875) (lf 15369543875)) (node (lf 13134604257418382426180) (lf 124809469149206) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490079) (lf 120956345876502) (lf 3490079) (lf 3490079))) (node (node (lf 12013854883) (lf 1080962874132037660) (lf 12013854883) (lf 12013854883)) (node (lf 130306960629901) (lf 112162266251316) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 124807723647036) (lf 1663147) (lf 1663147)) (node (lf 3490127) (lf 14899478560) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384583) (lf 229383) (lf 122060556337232) (lf 1384583)) (node (lf 1450033) (lf 1116988373152940062) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 8855365009061525962828) (lf 14161584277) (lf 14161584277)) (node (lf 8389599349) (lf 108861046964236) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456911) (lf 102263507337270) (lf 11879456911) (lf 11879456911)) (node (lf 136901614280873) (lf 11677319212) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 1022398488668962828) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 87970862596116) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 1135032459483644004) (lf 14564139161) (lf 14564139161)) (node (lf 7896134315035445444742) (lf 918829986595913774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 1022425977802244128) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 999887088541499418) (lf 3359023) (lf 3359023))) (node (node (lf 30239724199971) (lf 1116994970222805020) (lf 30239724199971) (lf 30239724199971)) (node (lf 122609573945543) (lf 9298239976024551850036) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484325) (lf 15235334214) (lf 16980484325) (lf 16980484325)) (node (lf 3490145) (lf 122056797028388) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 14899527718) (lf 548875)) (node (lf 11879653541) (lf 14362001436) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 1117010363385823286) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 5682263784414951669772) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 112155286667269) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1026922976333217822) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 9372081008709192351820) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 7674539167076483022862) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 918836587491065914) (lf 14161207443) (lf 14161207443)) (node (lf 33538661785629) (lf 139646432886828) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769360) (lf 1022408384407977998) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326217) (lf 14765162516) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477261) (lf 125351036698652) (lf 33537319477261) (lf 33537319477261)) (node (lf 1712329) (lf 8265069182209072152622) (lf 1712329) (lf 1712329)) (node (lf 16712081577) (lf 11006861348) (lf 16712081577) (lf 16712081577)) (node (lf 3211577) (lf 990906277566218266) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597603) (lf 3416479) (lf 120958627577912) (lf 1597603)) (node (lf 26941055082509) (lf 1035953265466703900) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 8265060181606887161914) (lf 132506252353743) (lf 132506252353743)) (node (lf 16174948529) (lf 999883789067042828) (lf 16174948529) (lf 16174948529))) (node (node (lf 918813498284261508) (lf 837765197128482862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 1080977167783411742) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 9372026971011221946454) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583256) (lf 828740400788733966) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84022336846697872777953286) (lf 1117004866700378188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1135019264605519916) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 124809334915092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277077) (lf 999887088273063958) (lf 3277077) (lf 3277077))) (node (node (lf 87046200935750735069642768) (lf 126450682658844) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 121510062301387) (lf 12080037940) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 1022431476434206768) (lf 1941731) (lf 1941731)) (node (lf 3293509) (lf 828750296393383968) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 95666571690012) (lf 120960775290940) (lf 1237127)) (node (lf 11879702699) (lf 123151745122334) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 131953878499386) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 91268860657676) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 918833285130780677) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1135030259721961502) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 139654083887216) (lf 15101272279) (lf 15101272279)) (node (lf 2056379) (lf 999881590580625428) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 16643981317) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 1080987063388209196) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1022405086678351898) (lf 15906676901) (lf 15906676901)) (node (lf 3244321) (lf 108861718052886) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 113254932594716) (lf 29140078338083) (lf 29140078338083)) (node (lf 8707854109071898132620) (lf 9298086853637220974644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 124809065988156) (lf 8389533805) (lf 8389533805)) (node (lf 3342673) (lf 91270471270436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384581) (lf 136348368306204) (lf 14899937368) (lf 1384581)) (node (lf 62125695672337) (lf 12080021534) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443449541) (lf 8855401037858544992332) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 118756651761676) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 113258757996598) (lf 14026940557) (lf 14026940557)) (node (lf 1116994424494424216) (lf 837768490630152236) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980386013) (lf 1022408384273760268) (lf 16980386013) (lf 16980386013)) (node (lf 210015244730478) (lf 90169885884436) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 32437673615379) (lf 1135033558995271782) (lf 32437673615379) (lf 32437673615379)) (node (lf 8486466157489704943750) (lf 1135002771930923054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 124809469231136) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 90170288537626) (lf 3506479) (lf 3506479))) (node (node (lf 783718705347707014) (lf 13690830876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945487) (lf 1008908577555300406) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211047) (lf 124809469624400) (lf 7584211047) (lf 7584211047)) (node (lf 3424613) (lf 118758262374436) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 120958090706992) (lf 1138821)) (node (lf 1450153) (lf 1144031961552699420) (lf 1450153) (lf 1450153)) (node (lf 53331750395921) (lf 16107044918) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762097385646) (lf 666609714691473420) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11476885643) (lf 1089580) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 1144016568389681182) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 136353267253326) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 6493974567954688507918) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1008908580038639674) (lf 1220629) (lf 1220629)) (node (lf 11658617006051033448476) (lf 12482723884) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123710025212113) (lf 124809334865934) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260685) (lf 7231817313704694988822) (lf 3260685) (lf 3260685))) (node (node (lf 18144022454295) (lf 138546786844700) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758980291) (lf 125356003328046) (lf 13758980291) (lf 13758980291)) (node (lf 1117019166727536808) (lf 124805710315558) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3359035) (lf 14765211674) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3539325) (lf 114361557975096) (lf 172037)) (node (lf 59927477723149) (lf 1135033558256893980) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178579145) (lf 9371864826031473524794) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 990879888347234316) (lf 958547) (lf 958547))) (node (node (lf 43433863667727) (lf 963865986829303854) (lf 43433863667727) (lf 43433863667727)) (node (lf 828761849185206420) (lf 14362001438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 138553498501216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130777) (lf 9529950222) (lf 16712130777) (lf 16712130777))) (node (node (lf 963853893275631750) (lf 13825064965) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161600707) (lf 1080977167783411756) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1022401787874983958) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 90170020102166) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 139646432804892) (lf 15100813457) (lf 15100813457)) (node (lf 121510062301381) (lf 7600896326860307644468) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 15235153968) (lf 1958115) (lf 1958115)) (node (lf 3260743) (lf 122056528592928) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 9060139036) (lf 1818684) (lf 598033)) (node (lf 11879702671) (lf 138546786959390) (lf 11879702671) (lf 11879702671)) (node (lf 1728659) (lf 8855446063959214129210) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 7969822179145682452492) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1008905281503756340) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136281) (lf 1135033558256893982) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930391) (lf 8855473106447699329120) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065756220) (lf 990876590349172756) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805780631) (lf 17046683653) (lf 10805780631) (lf 10805780631)) (node (lf 98530627489893313900199942) (lf 1080990361923141676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 124809334964250) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 122060555862038) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436579) (lf 131948911968284) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535523139599) (lf 126455917625396) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693645) (lf 1859644) (lf 7315693645) (lf 7315693645)) (node (lf 3211609) (lf 7674638258362913259556) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 9060057118) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 1144013269854748702) (lf 11879702697) (lf 11879702697)) (node (lf 14832672917) (lf 131955086458956) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 6124985643284297842702) (lf 16712114405) (lf 16712114405))) (node (node (lf 7674638256168252850316) (lf 1089590) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104750433446215706) (lf 12080021548) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025162959) (lf 137998105018380) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443678942) (lf 792714902304587796) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12483518610) (lf 1135043454465704056) (lf 12483518610) (lf 12483518610)) (node (lf 5973286983) (lf 7896044228741662457902) (lf 5973286983) (lf 5973286983)) (node (lf 15504023753) (lf 16845635616) (lf 15504023753) (lf 15504023753)) (node (lf 3260721) (lf 990888685379911706) (lf 3260721) (lf 3260721))) (node (node (lf 1035923583015338118) (lf 1117004865827602460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131406606491847) (lf 13690830902) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735143) (lf 124809469689944) (lf 8523735143) (lf 8523735143)) (node (lf 3408231) (lf 96768163708966) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 108863462883376) (lf 1138823)) (node (lf 3959808043) (lf 16107044892) (lf 3959808043) (lf 3959808043)) (node (lf 101553310987325458780586000) (lf 1026943867054456886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792662171696) (lf 6051207673089068548108) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 24740957921293) (lf 126452897726508) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286613) (lf 1026932871938015262) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 9372026966613175435342) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114800375) (lf 999887087736193038) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836931263069331460) (lf 1080966174076698682) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 17114292399) (lf 1116994970222805036) (lf 17114292399) (lf 17114292399)) (node (lf 123710025113761) (lf 1022405086275698708) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211535) (lf 999883789738131478) (lf 3211535) (lf 3211535))) (node (node (lf 1288047087694594070) (lf 3624239132) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 927853687049044106) (lf 138550143057966) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893027) (lf 1022435873809694758) (lf 893027) (lf 893027)) (node (lf 3506491) (lf 738678303845810208) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3441023) (lf 972885277557686332) (lf 1220741)) (node (lf 1433647) (lf 1144050653250650140) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 8855364999165921312826) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 6493992581253686394892) (lf 811091) (lf 811091))) (node (node (lf 113811198713999) (lf 1026916381478387758) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098977826827436180) (lf 15301640222) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 138553766936676) (lf 66526963769431) (lf 66526963769431)) (node (lf 16711884985) (lf 118756785979406) (lf 16711884985) (lf 16711884985))) (node (node (lf 1253401) (lf 15033475168) (lf 1253401) (lf 1253401)) (node (lf 11953832472922519257092) (lf 1080981565829988396) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 1022418280549646358) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 999895884366217238) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 918833285130780700) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 8855274923874838855732) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 138001057808440) (lf 1859787) (lf 1859787)) (node (lf 3359055) (lf 114359947362336) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 14899773508) (lf 79791760605869320014184452)) (node (lf 11745452175) (lf 918829986595848222) (lf 11745452175) (lf 11745452175)) (node (lf 14564352197) (lf 9298276008120105762874) (lf 14564352197) (lf 14564352197)) (node (lf 1859763) (lf 122055186415628) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1080962875541815348) (lf 5436088337) (lf 5436088337)) (node (lf 11511308765289616048152) (lf 1144052852273938462) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711950553) (lf 9298240003512342544486) (lf 16711950553) (lf 16711950553)) (node (lf 139105000128748) (lf 6789122476433113088020) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 118211393151171) (lf 810743594062610478) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219142) (lf 1022408385615937568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375405) (lf 720660606801412122) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682161262724) (lf 927843783054671900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920480632667160590) (lf 139650057355316) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 1022431477910601798) (lf 7315497005) (lf 7315497005)) (node (lf 3342681) (lf 828752495416639524) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7379454317793767374980) (lf 1089566) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849681) (lf 442398) (lf 132503030849681) (lf 132503030849681)) (node (lf 990910679371776148) (lf 8486529206778466173004) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2072821) (lf 6493929531958414721038) (lf 2072821) (lf 2072821))) (node (node (lf 3422724115) (lf 126452763508790) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 1135006070465789996) (lf 12550758555) (lf 12550758555)) (node (lf 1144037465621446862) (lf 124809334849548) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3514795) (lf 101165002326036) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 98959536406556) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 9297996778346138517550) (lf 13490512069) (lf 13490512069)) (node (lf 16711999689) (lf 124805576097828) (lf 16711999689) (lf 16711999689)) (node (lf 3424565) (lf 7969822186842263846938) (lf 3424565) (lf 3424565))) (node (node (lf 3825541159) (lf 13825064988) (lf 3825541159) (lf 3825541159)) (node (lf 8191291231262545068174) (lf 1135019264605519926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 1859804) (lf 8523735087) (lf 8523735087)) (node (lf 3539303) (lf 122056931246118) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 118758396592166) (lf 548871)) (node (lf 11879653543) (lf 1117005965339246620) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 14362001462) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 6124958620587021942796) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 8925921324) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 918836583665713182) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9298194953222417596492) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 82472901722126) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 138547391594550) (lf 14161191059) (lf 14161191059)) (node (lf 33539064438813) (lf 442412) (lf 33539064438813) (lf 33539064438813)) (node (lf 139652943757518) (lf 1022399588314824718) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227913) (lf 114359142055956) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025421) (lf 117653515780124) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270277) (lf 8855355985369596788782) (lf 14564270277) (lf 14564270277)) (node (lf 16711983305) (lf 124809469263908) (lf 16711983305) (lf 16711983305)) (node (lf 3473719) (lf 122056125939738) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3219847) (lf 14899609648) (lf 1597579)) (node (lf 837765199679471754) (lf 1080987063388209180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858316945) (lf 1144052852273938486) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177937) (lf 6789095450437302304780) (lf 16175177937) (lf 16175177937))) (node (node (lf 81000834017453136196747268) (lf 810743599364210734) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93091568007182266614972436) (lf 13825064990) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631447) (lf 138552827412566) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 91268994875406) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 1008918475643289676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416589985) (lf 1035940071326973996) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714764496) (lf 1022425976996937748) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178773) (lf 7674566193072293806102) (lf 3178773) (lf 3178773))) (node (node (lf 53328528793629) (lf 360476) (lf 53328528793629) (lf 53328528793629)) (node (lf 12249124497688531386436) (lf 8855473078959908634670) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 1022418282294476848) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 7674638256163890004000) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 8925839388) (lf 120960238354492) (lf 319495)) (node (lf 11142328842871013425166) (lf 102258474057758) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8855446076609906966672) (lf 123157785346106) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 90169349013516) (lf 2007267) (lf 2007267))) (node (node (lf 927837190414786694) (lf 1144009971790233646) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437512781245968695318) (lf 17046683678) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12691900407449987498008) (lf 139653412798566) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007675) (lf 6124994653782087483412) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 16107044869) (lf 2214797333) (lf 2214797333)) (node (lf 13758963909) (lf 16643981356) (lf 13758963909) (lf 13758963909)) (node (lf 13134604257418382426148) (lf 10067140630) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522847) (lf 122055857504278) (lf 3522847) (lf 3522847))) (node (node (lf 12013887651) (lf 1144013269854748700) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 138001863180348) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3178833) (lf 747687702123823140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 123154362794012) (lf 14765654096) (lf 1646727)) (node (lf 62125695688749) (lf 1135002771930857502) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832836805) (lf 9371873843126332932172) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 990906276626694156) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 102263641554998) (lf 14026940559) (lf 14026940559)) (node (lf 136901614280857) (lf 1135002771930857516) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930329) (lf 1022401787203895308) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884832141422) (lf 6493992585651732906004) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7969822190145161576596) (lf 1144039658604183652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486430125394151096454) (lf 11677384750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1022431475360464928) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 87971265249306) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 1135009369000722460) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 9372080995515052818484) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 16845946950) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 11006345252) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 828759092486406192) (lf 286739)) (node (lf 12416524453) (lf 1008923970718318620) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412305) (lf 15033172022) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 6051198665889813790732) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 112159112134700) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1080966172666970142) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 9298122896727891165262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 990876589946519566) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 12482723845) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810925) (lf 918836583665713196) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769312) (lf 1022413881966198798) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178765) (lf 14899380244) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 126450682544156) (lf 33537050976269) (lf 33537050976269)) (node (lf 1777865) (lf 9371873826633658515502) (lf 1777865) (lf 1777865)) (node (lf 1117024664420122824) (lf 16845668388) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3227961) (lf 114359544709146) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 12348522552) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1135032458745249820) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573265) (lf 8412634134196832010298) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919390896) (lf 84671790792716) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 112159649513604) (lf 837765197262700590) (lf 112159649513604) (lf 112159649513604)) (node (lf 99517816152213) (lf 1117005965339246622) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 125359358771296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583224) (lf 101164599672846) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 84023517438318590189256710) (lf 1135019265209892940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570601027) (lf 1144026463994478636) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976446263456) (lf 124809469132820) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293461) (lf 87970996813846) (lf 3293461) (lf 3293461))) (node (node (lf 10625756950164884619280) (lf 131948911886364) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724082829) (lf 1008905279020384308) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 1022435874480783408) (lf 2056429) (lf 2056429)) (node (lf 3342661) (lf 999900283083882528) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 98964972404764) (lf 14496235580) (lf 1368199)) (node (lf 97318524510351) (lf 126450682658846) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151171) (lf 136351925076026) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 990888684440387596) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 963869282075574277) (lf 2214731791) (lf 2214731791)) (node (lf 31339772813353) (lf 1080989262411497502) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 138555109113976) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 82473304375316) (lf 2072701) (lf 2072701))) (node (node (lf 5972959257) (lf 16644087928) (lf 5972959257) (lf 5972959257)) (node (lf 47834058006599) (lf 1135030259721961516) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 124804905009178) (lf 16443547813) (lf 16443547813)) (node (lf 3277089) (lf 999913476552523798) (lf 3277089) (lf 3277089))) (node (node (lf 55528357437477) (lf 117653515976732) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 9298122882434240004148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 138003205521468) (lf 7584194637) (lf 7584194637)) (node (lf 3408215) (lf 6789194542823244169252) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646725) (lf 138547391594524) (lf 1818844) (lf 1646725)) (node (lf 11215841098488869093392) (lf 1035926877187244062) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 123158993305676) (lf 14564237461) (lf 14564237461)) (node (lf 7852564533) (lf 122060555780108) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 117653515976709) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 918833285130780716) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1022413881831981068) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832141422) (lf 6789149498030877360148) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 32437673615371) (lf 1144040758115811430) (lf 32437673615371) (lf 32437673615371)) (node (lf 1646665) (lf 1144009971319881774) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 10738229280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522863) (lf 747682204565684250) (lf 3522863) (lf 3522863))) (node (node (lf 8486285992611741450374) (lf 1008918473160097820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967695) (lf 1135009369000722486) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 15235416144) (lf 8523751535) (lf 8523751535)) (node (lf 3457381) (lf 14765293604) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 122057602334768) (lf 1204357)) (node (lf 1515689) (lf 15033171996) (lf 1515689) (lf 1515689)) (node (lf 62127843418129) (lf 16643981366) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 990873291277369356) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 123154228576300) (lf 13624369291) (lf 13624369291)) (node (lf 837768498751226002) (lf 927853678659469342) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 138552290541646) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 7231844330904412749838) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 1026922978548154426) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532079) (lf 1008908577555300396) (lf 1532079) (lf 1532079)) (node (lf 123710025212065) (lf 15234875406) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293453) (lf 7674539171474529533974) (lf 3293453) (lf 3293453))) (node (node (lf 18144022454287) (lf 139646432690204) (lf 18144022454287) (lf 18144022454287)) (node (lf 13758980235) (lf 126455514972206) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664419893416) (lf 137999849848870) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3391803) (lf 14899429402) (lf 3391803) (lf 3391803)))) (node (node (node (lf 303109) (lf 3359103) (lf 118759604551736) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144040757645852700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353741) (lf 113262180548666) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 999887087601975308) (lf 958515) (lf 958515))) (node (node (lf 81604190059559036492267526) (lf 11677319173) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098979476296319140) (lf 1035945568885194782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 139653010145376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130745) (lf 107761669537806) (lf 16712130745) (lf 16712130745))) (node (node (lf 963853893275631750) (lf 14362001413) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161633475) (lf 1135020364117164076) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1022405086409916438) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 123156108083344) (lf 927837185984806940) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306155323589) (lf 102266661453876) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 16845766704) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 10737909792) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335897) (lf 102263507337244) (lf 7674737355146901635140) (lf 335897)) (node (lf 16040468655) (lf 139646432804894) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 9298167921729048674362) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 990893082486964236) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 1026919680013271092) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 1135039055815114782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043081) (lf 9372026976508780085344) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065690684) (lf 999883789603913748) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393367) (lf 17046741118) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 1144040757645852716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 15234973722) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 14765178902) (lf 3162407) (lf 3162407))) (node (node (lf 810740302977712260) (lf 136347495350300) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535523106831) (lf 131953475846196) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 2056252) (lf 7315693613) (lf 7315693613)) (node (lf 3227993) (lf 7969786163542802956324) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 95666571690014) (lf 1384601) (lf 1384601)) (node (lf 132503030849705) (lf 102258474139678) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482261) (lf 136353133035596) (lf 16443482261) (lf 16443482261)) (node (lf 2040053) (lf 999880490666328078) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1105974) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 1008905279020367916) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862871) (lf 1022425976460066828) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 990888684977258516) (lf 3162371) (lf 3162371))) (node (node (lf 12483518602) (lf 1144052852743716988) (lf 12483518602) (lf 12483518602)) (node (lf 5436416069) (lf 102266258800686) (lf 5436416069) (lf 5436416069)) (node (lf 16712081639) (lf 1022408385884373028) (lf 16712081639) (lf 16712081639)) (node (lf 3309873) (lf 999895884634652698) (lf 3309873) (lf 3309873))) (node (node (lf 1384489) (lf 1135019264605519900) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 1026932871938015286) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 15235481688) (lf 7449927759) (lf 7449927759)) (node (lf 3424615) (lf 828753594928267302) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 114361021104176) (lf 1204359)) (node (lf 12550791339) (lf 16643981340) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461298454544) (lf 1135030259721961526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 7969669056758351577100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 42334217805837) (lf 131950321729580) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 1035940071326973982) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 9298276019115222040654) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 87970459942926) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190675) (lf 1116994971095728186) (lf 99516071190675) (lf 99516071190675)) (node (lf 17047175342) (lf 1135009369000722476) (lf 17047175342) (lf 17047175342)) (node (lf 123709890961617) (lf 1022407285298987028) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244303) (lf 84672461881366) (lf 3244303) (lf 3244303))) (node (node (lf 1288047087694594062) (lf 102258474057756) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1679437) (lf 139649654702126) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 11140882470) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 90170691190816) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3473791) (lf 122058944577596) (lf 1351813)) (node (lf 26941189316623) (lf 1144052852273938460) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 9298086856935755857978) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 738667308729532428) (lf 811059) (lf 811059))) (node (node (lf 113811198697611) (lf 1035923580733145134) (lf 113811198697611) (lf 113811198697611)) (node (lf 1098979476296204436) (lf 15435874334) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882073) (lf 139653278580836) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521802424) (lf 122060555796494) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1677910037) (lf 15301640197) (lf 1677910037) (lf 1677910037)) (node (lf 11953940561512800755716) (lf 1135024762163740716) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859779) (lf 1022431474689376278) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 96767089967126) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 12080021532) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 9297996781644673400884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 1022424879901212728) (lf 1859755) (lf 1859755)) (node (lf 3408207) (lf 118757993938976) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1106053) (lf 117656804573212) (lf 14765572166) (lf 1106053)) (node (lf 11745419407) (lf 11677319198) (lf 11745419407) (lf 11745419407)) (node (lf 14564352149) (lf 9372080998813587701818) (lf 14564352149) (lf 14564352149)) (node (lf 1728691) (lf 9395732492) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1116991672560844852) (lf 5436219409) (lf 5436219409)) (node (lf 12416622761) (lf 810743593928343596) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 9372026979807314968678) (lf 15101272217) (lf 15101272217)) (node (lf 139105000128732) (lf 720657308266528788) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14563877013) (lf 1080989263820882020) (lf 14563877013) (lf 14563877013)) (node (lf 127007486173379) (lf 6862999539014284247086) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400242012121219110) (lf 1022413883174158368) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440941) (lf 7231844337501482516506) (lf 3440941) (lf 3440941))) (node (node (lf 1026919682362613892) (lf 12482723868) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912858300615) (lf 8855446060660679245876) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 1022435875957178438) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 990893084097576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 1105950) (lf 1138699) (lf 1138699)) (node (lf 16174686377) (lf 123151745204254) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854691476) (lf 8855464088253328293964) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549813) (lf 7231799294908138962958) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 131948911968261) (lf 1812127763) (lf 1812127763)) (node (lf 1126002723126591642) (lf 1144013269854748716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160269340878) (lf 138003474382860) (lf 123160269340878) (lf 123160269340878)) (node (lf 3547567) (lf 120956211658772) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 3624124444) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027399367) (lf 7600977388355065577518) (lf 14027399367) (lf 14027399367)) (node (lf 16711999657) (lf 1022424878559035428) (lf 16711999657) (lf 16711999657)) (node (lf 3473717) (lf 990893083426488346) (lf 3473717) (lf 3473717))) (node (node (lf 3288670245) (lf 1008919572671741980) (lf 3288670245) (lf 3288670245)) (node (lf 8781587041621250719886) (lf 13825065014) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 2056412) (lf 7449731119) (lf 7449731119)) (node (lf 3359083) (lf 11140562982) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p32458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191445586bf0c5a22d485151a5835a45fe8bf8736916b37e46db86570c9a170c2db804d0096013c0288d4b1a3236941318de7096a08fc24588b4a347466c08c91a18faa1ca64138728a33310fc21d9198a33f0c1458b519d95fe0c14590519b86f2132a8ccc4f31bfd465e02e80a1232b1c4438251938fae206c8c8c74d036122ae455843f08621344365894291571af4316858d09c601f42db804b0b86013c131804d1b8636dc6a58d191b4a0b0c11f88aaa31f03e4097518d82b204ca8c5c78f0ee5462621f807ca30f20f43c2c8230f09205e33786419046205c320477b905a1dea8c2c81b0fad460e3a4871b904a1c6a8bfc81b0e992eee34885f5177612d25f1c6910bea0ffc5ddc34d0dde446c2ae4b53a2c61e6a388c8270e212c660b18af981de01f24d5c309060a221248cc58112321b3465e8dd705c626ac58c8bba93570c1457c496581e201f248cd1830b1a162c6eb891912ca0c041828b52923316dc3668919122e45fc5f1807c92cb19642db864515f20ae401e89ab12ca01f42428be38c5e03c419449ab86120c2c4d54af995f22f8a8c1c6590c9a1b3432285811bae0bac35f8dc302be0ae4699829d17c62eec57cc30915f12c661878b18a303012c1ff494389fa380a4a0c943128201f28bfc919122e12128bec7510e091dfe8b1877ea2f7421c3c1517989961c2602e87090fb145d68ba8706a2ef0dec0a7850b099610843eb917590361f223a9c81b0ea525a64b3896900f905de073807c82eb05dc0118174890b0a0413f807c88fb11f43248484a2e7069c2885171866a0cc423d516f8d8e1f928aec69b22b91b8e36486e28fa3208c3e8516d8be2102c2d4880107b145ae3f387c4a2d303cc03e51678f4a1e7a8b2c78722c720443fc50f38d8e43ca374c8370f2a1b14374863b05e145868508828a2bf20a43dec8390f79158629b8560a2bb04ac165515b86a615728acc08f02e51b762f086dca2af10941ff515587260f1a8a9c38900f945463a7914f8e1201728a6c74d0f1f206c3c7514b8422165a400c801105a1efa3edc7db0f271f7c3c9513d899a44f23aec56d0b291c06380875ca293181c3174803900616a28a3c6030de945160958f58a2871a9437a482b86a6418237dc6fb1055450610f85c6a27f0d241e3513d88a212ca89dc64b0cbe11fa376c6c50dd944e603a8079036d1f9634a86ea8dfb1bf43f25137821204ea89ac5ef102944ce279906ea26319f423f51038bb6440a25bc45308aa00ba258c4b70ca212c2897c5fd102944b61cd8399005d44ae3b791298d8a1a442fa86e8a24f14f430583630d4e15ba892c53d0a8207ba891c5a9048620044168766a2431b643ffc5a9105220e43ff511f872e0e54017511d805605ca19bc097066e0444017511ba1f620f288cc53f0a8200ba88bc6930dcd1eee40887ba89df13bc2f486e0a22b17442058391013e0ea2889c701106e1ba2888c61d221f20ac416880aa21b41d4404510b8ba243e430e91098eca20e440451078bde1b9a882c5e70b8d440e36b88290e0220dc373510184ce187a3b7d0ed106d1bfe37f876ea1ff157c87ec76921f7208c3fb50f98432099c1215079a0f216a22b0c3530ac143de37790f5a1d6090a879c28b05e143c612485a707b543be10e828b05ed1b9e36286e68dc713b437150ed907220a23b5c8110ed543ae3b58811107d04d606480c7004601c409a460d809e07b430690b2a1d30b6c02e87910e13201c384456786620d9a129c04f0ace094c0f742bf807e08140de81da856b0ad432582bea1cf013c103825103d9439639488270e95438e06a81aa820f041c08286608157181c05880ab0bc6023411085c6a1c30dfc1f38444a1bf14743174495892a127433050dd807a057403e50c38ada0e0c86150db837a07640eb8683057143660de81d8a1af0144199839306c943562f385e30b250fc61f8833306c9434e86790d106d60da41f28331078d43461be837f078d433e1f88590a19b182c865c3930b8d430e02790c2a193040c09350c78016000410081d2a18b040c0ae8126a18707c40168368a18312a42528660a17f0dfc1f28448a17b01441c1807ca1770bb42b981daa1730c847d550b78a7a1b2c3518660a16b00ec0554751904e1d42859c205009e06f40f850b184a242be027820703e51ec641287b0a15b10cc03e479785ee068c3a1c797105a1d0a855c701215320a436c50a7816a067a852c6c90bca19ec36e50a385d20bac03e48158d8a1a5437745a5871a01f22cec59d0db220a43808795102a0bc42d286408b3b16742d0864105e2205c4118798a13b1b1484e9094a14320e43ca509f8d8a0a2c34a82f7213b422437444478fc21432220c44100ea111a84dc4090a2141fe29a866f0bae41fa84cc28d0579425e39b881b0e3d4256362816b060e086c17a509385c60ae23f0d0750fc11b7e36486dea12304ac0ce508f8a760d242aa508d8cda176c18786d2a1171b1437586ed0c62166c36950858d8a05ac842870110521b5431886370dd60bcc844c83b210f20b43cb50858d8a1e5441b82f30c761baa841c28905e1420636486dca0ff07442a447c78e3620943e3507d8d8a17f410c907b8dd216a441d9079905a200283bc6650bb21b4a83ac839106d1b8e33e86e2a0e71bf44205071813e06422c8c33306d9163e2c7807b0b21) (ReplayFast.packedGroup 6 0x7d602781f486d301441b4436d80a20db21b3c05106cd0d96028836486d701441b5459180a2164237ac6cb0de907ce02781f283b300fc0ec40af807602ba19cc53f0671049e01e8126818b012c06240c9809603222b7c53d0add04de02681368277013409d4139809a04e2063c04b018d030602580c08187012c06140ad807602b2058c03b016104ce026813283af00fc0eb41df807e077a0edc03f03b5077601f81dc869701041a542ff8d9a0bfa846c6c32119155629d85548dc31b2437046db8d921b6a895c04b225543de36190f692cf00fc4b35125809e4492400c8010b514716117822b1c8d470e18c8174a38312f475e46f78dee004a8dfc0c1012246f604985c6a3773dcc7d181971d4d46e625e8f52a36f0da429f83350cc146d633081131fe546b62df82250446198422b8459005d469e7db904b0a16413a7f9c5bf1fe5468e0a5803923453fce2de809922313cee7f9900f05863cea839c02b00460e723e2c3e10a2a110a377c6c50bf60f6c37790730f8944ae07383e321fd444e1ef833306cd43fe04980c2a1fb175c0e88236a1ef1b1466950e9872210241ed50af8cee138c35f50aba01a08fc7614fc79dfa05f47c14f5f8d4212cc32486be9e571a8433b84d10d7d2ea62fe85f517513bbe22884809db70d2c3ebc6770fad24ce29884e589ca24ca74dc17d031238aa74bc15902ae1afa71dc67708c219825a9c605072610024b3c0650042076a4aece971e4a066c7af49319ec63cac0cd8e9a9253007400f817292371814212862e91371814218862e80bf00fc01e895300be0c5c44d88d91db5226e02f8577062e0c6c4a985811136246c48b88fb12ba259c10d90f30f3e1e945a9491b8bb6246c10d892921e623d2494c66b12471b0c855491b862e0c6c361891b12461a442fa91029137160444d8899114a19ac4944837907220dc40a4929a25616047e3889880bf00f401f805f11b30b8c15a48bf8a6e17e434c8eee8ff3226c4438883111614dc2fc869903ce0874494405f92a622fc76d86c30b0238ec2bb805f114e235c46588d90a6a087414587f905e1017e4a988bf1db638ec2bb86c30b02017c45e891712ba420c47ec5370ff3079c34c85f90f3620443fc855e80bf254c45f8edb1c7623f42ed82870cda1b0c02f88ad043642ba02fc953117e3b6c71d88fd0032176c336805f00da07b436190ff03a215dc01f8931123523f645f88fc9ddf079c2af4edb9356232c187888a9d8f17f4374c6c30dd139d60a490e88f2b00f402091ac8e031c043ca4e3b917e38ea47ec66d0d861604441888b11fa226224cc64909321afa71dc8c90d86160433688e511f622a447ed0830ba642aa45fd1a7117d238e87e82428db31b0c3c087a5106a1b6245fc05f00da006403581ed0aee00fc01d86c30b02005c18c813311c623f434a88bf1cea0c3c45388d90bfa08640f38ec71c7608bc87b4ec7843217f411590f69ceb0054034805f018200f401f8883110a21cc44d81e71f9a0a6c1508eef1cea3b1c19181991db522fe2c085770632238c36188bf117a235c44c908d215317f434a9113105122fe2c085770632238c34a91b5117e17f485451b58d2a17d4854c6c3222619ac2e986c3215146ce3358fc78ba61b4e36186d291fb0c6447186c311f62324454888711fa174c33585fd03a21a4488987e891c7017c036801903da00fc46388e312ce242c452896f061e07440f38fc68fd314d43f48546a3633f7479982c31f8d1d864088760a35f3f9c781829f205d46b626e847ca357060c6a651a7807a00fc33c90988dab1b0c36a5083843a420a8cac265048545d677290ed9c72060c7b34f5d8c0a10b431746e98da643b437447c390221f0a718ce291c62060c7ae4e2982fa062471450ff843a0a24857c2f1215742ac3ca4497892e198245ac03d007e22d26f3c2970cc1376e363821d05e12d4e42191289263079c7e6475f8fda208c3af49298abe2d4c17849198b7618ba3fbc76b0f351f2627a852e848f17e434c81e721fe091a3b2c8390ec91f068ca805c8d831fdc41187c0839307243e486c0916b0b8c15d47c98c5a1f22455c4d1095d1f2644a803b007e1f223f7c8110fdd1f266db8d8f045a3412360c1c9007a00ec01f80410aee1b2c36086590cae170436686450796254c24086bd05761f244988929121a223c34885f51356440a3e4c03b00821f223ebc4dd09011f266f88ddb074a3412383c5f50ab9139e40d870700b9107e20f917500b9072627386450c9a162c2c685b7115618bc48c88b511ee15dc2a186590caa170c30b86ab1be235d406e87c90d7a0a0403e84d902b2057c6998035234e379c1b982b904f6077c3eb90af039145f602e917d03a546a63f68823105d469e699803501ba0da401683311bb60ddc13d87d79a9601146e1814d03de369416181fd21d11f266f886450c9a23dc6ba80dd0d5637e41bd814f0a16107c3e4881b0fae132a4a1c15700f9139e1e988ab116a16dc317858b0d9619343228281090a428c35f84d909ce250a8ccc25103dd23de58c88f70d7d2be63e98733904a1cca499c4e700f923de0b08af8916b16dc2e0804b00a20ffc45a86bd11ee24cc6f88de707ae3462499c657009a014432684b5126637e42458de691ef01346a548b5809a23dc6a588b50586370a45ac04f1b4922ae2c591990c9a)) (q (ReplayFast.packedGroup 6 0x20a42fa8836a53b20bc41e921f0b36205294dd297198217d440a883f1076458c84388bf17320c5c626929985160c2c92d4ba78bfa2e9a94bc69f0cf14a5693f8814a5234a1c2998513182a13d46668ccb19264a2c41d86fb143a4a44949c5d909d631d2948d21f17ae4a3c66486650da14a3e3508678a43f19b490f528d86262d12945c5fb10294a1e29984f709f2332c60a8ac11946324c0958319250d4a2634e8678a50f31341458ac1143a0c2c0b582f30f3a1d140d180b506362e62937c28b24dd19e633c82e30d7d14ce2998ac0a50b054c09950a7851a0bfa299cccb214e140460a8ccd0fca20ec37d853319921994941c6d11777176c5a245338d422874228867709a2203c93e8c4d17ae1b34171828d0572198409281230a7a14cc0998bbb19814a0618791a6a4ff446c45f51658d32079c45f9165058942162ff9084a4fb0c4433686d4a4f7086c18490f28d631f343585279816a17fc12252778f421cac08b50a7a14e2b028a8d151035549d6145915ca4e702d42ff90e8a4e319948f0526f850e2ef2849c6792125429e60a8cb1199628740d386c306320c6c6268b9902d643bc3ce8745214e0674649812b09f6328a936c28b05e549ae0ac8138a4d303a41e54be5a4d22f941818c5aa4d30c441858bbca4cf179c0ec5265841207ca931c07300ee06da930c16124bf06dc03982eca4bb01c4225525b82d60bca92cc28d0571495e0aa8132a4ab1ca4381525384360bd2928c6130b8d493e1468660a49b14ec330524b9076492637d86d0a48f174c33586d0a48b088c921c225096d490604590b4a47f058403e523d8e7e064291dc6a30c121bd291cc6fb20ea1b442cd86e6a46f1a7c29e836308a23cac2689220a46b1dbc36952338382075a918c33106c9474e8f0840923a620ca917c195091d48b60b591dea4571824351856f04161662914c45108f5489e0e29225841607b2911c107055a049a910c661096a042c904521f86221b4a90ec33d0f46017290dc5e50cf61b6a90cc82707fd485e7df8fbb09163cba90ac2cd056d484e04780c0a42319dc27086bea41f1bec40f520d87d24182890c3912241482e084920982ae04ca903c42f0a5d481622c802b06cd480e0da90a2a403085c2c951ff842e165a8fec7570e0947ee0ae8126a3f307443f451f7811e03228fac53b069212048f9c107024d47c6382875704e147be2758530a3db176c369516d8d4201dc26c916d0d7d47ae275834908a21334340847aa27f108c1c985e709d644fa8f4c5e7227d479e04780c28c2318448f2c69d0de9478e34b91e3107d09d613c827500f9478e8b18706a0e3069c83851e18bb21b428efc21d06161b4c8b082f4a3bb039c06351db8c1e450a8ecc5e909e21b6a8ebc0f1036d475624d84e8a3a71bf428651d18c1e13e437a51218d8608741859120a39f3e5c0ca8f58a39b08340ef51bf842a164a8ccc10b0265463e1b3802b026545de084813284e7409c83480df0e0a1d5c1394459896212bc22c8132a2db19d42c9515b897a1ab2885c21d05ed440e10681d6a1f308542cb50db83323f12869c69d2177183c37a50b981ca031a842c2190fbd0ff62dc83fca1070cc41b44e29a0f21fd23f4c66f0fd12eee3628bba97c71b145f14839872245b2416c20f21751e5e36387968b3b1b0c2ce4827809646fa412c6c32205208e133910a815700ec0554821807e436a123c537048d206e06e917690331a5c8ad481180a2434a407c30b21091f161d687c48933194424c4807831638a2402c6c72105200e022918e8e0f14dc38347f3809e46623f6c5f321f104d602681348fcb1b143f247eb864642e217ac6c705e9151629a8544822f00d408b455d8a6e15720e9c03703a50cf601c833c814b00cc05240a78066029a050c0330141028e01980a282630114098412f808a04ba096c0450259046e01a811a816f010c05b40bb808602ea05cc043017107a602381e8823b00d408e433f80720cfa0f5c04703d5046601a811886af01241ab435580920d521acc04906b11bae36286ea8abf14dc2af47b9905a1ee23f3c82d0fd51f2e41c87f28e8320e43a04013900e004a3d5c8070f551d6e403875a8e2b201c38a4775900e1dd2390c8070e411ed640387ca8f53201c3da47a590361ea23acc81b0eb11cde40d87368e57206c39547898f4a1e223c0c7a50f011d8e3d287628e8f1e943a347458fce1d1239fc7e70e7d1f7e40888028fbb204440747cd904620823bec8230ef91ebe41187ec8f471e8c3d747b78f461f723d3c7a30f991dde3d187b68eaf1f7c3bb47558fbe1d52338c8270ce11c3641387a68def209437b470b904a1d5a338c8190ce116a640285a880bb1c3402e47058e160172381c70500b91be6381805c80271be4009479f8f3e1e9442186e685e31b1c17842f78d8e0bda179c6c705e51b4636186d08daf1b0c36b50778d8641da2a3c5350a8d152629a8548a227014488950ff809643fa8c6c04d231922d633c88b496a710945a9491b8bc6246a0e4c6c903911b7636486dca28f1b2c8a351438d96450a129c20704a51836102860ca39703ac85a456780a2159a89bc04d226d13be36484eea39317ec88b50cf80a2433a1f8c05107e1436610290d8a18b00f486250c38416430a864c03d2191471e04490b483db013c0f641ef809e07ba0f8c04f03e1) (ReplayFast.packedGroup 6 0x1f6474347098e1213129f2c29f27c7049c73c53e18202049a3aec20b0eb91f660248eb927c24f8a3d5c7ab0fb14f8e0248eb9008e430c75353e189563b0a9efd36502754f7610481f0a7b704049ecc153026d4f5e0de81d6a7ab19f48ec53d382b6049a9e8d2250add4f3e1088554a79b104c2068b7ea797199c2a24fe59cba3f941169016a79303ac07983caa4d303c493453c781d20f329e2c0e324254f0e31586250b8d1ac6358883ca783163403e53bf8a7a1a9c95853bd89020f0423f53bb8bc24a92958c45125614ee691a86e6903314dc40c53b78ce61b729dac155026d4ece34684bd27631b44907d20f0d594ebe0958f2ca75b055c09c47cb8f9620a29d5c83127531f7430d53a7888241a29d2c3630d4e12ba8c8c4e723214e8e3308107051a47ea9d0c67d2101433629e90cca11f1a04847539f81ae09bc05087718e221dc29cec291020e0af29cdc6e70b460bc29ccc6af0f9a20329cbc60322854e5627c923aa72713e486953918422077a9c7d1fb0d7d114e229938d87120d2a9c5c33b074d123e31b86310c6a198c3c287d1058e123c16684b90d7d4e262f793878b9e104c30d538584360bc29c1c5e925494dfe2f7868926fd4e0633e86dea6ff4dac37352438cbe4d7492182fea42b20fc41e87ef0f9a151c35781cb24294df632982b6a6f7173436b5379a6ee20fa9bac5cd26ea1b5a97cd2f910791f9e3f3881ea6ef1f7430e537586262b929b9c5cd0da14dc633683050da54dbe88686e6a6db173433686d0a6d7443430d4789917e079c3fe878905950436086918c880b110422580e708090436085810d26cd4da60788525036d4d9e35c86b50cc14d96086810b0cc14d8e04380e121691dde008800907ae02e41aa87258eee1c929b0c0f902354a1e2d585b907950f462c992870b310f261e885b107914d7e1e283b30b8d4d76149822305fd4d6e08b82d726b31e4c397535786e20cb408c933306794d5638581e9047a03029a9c54b076e0d2a9a8c56909420da2313c029004a05e2310c6270c42171a9a7c18902310cfe386833f0a86077a9a6c0fb02fa04628c9c05b00ae014c8c984c4a6971af41c7859526961552991c3890bc64c8a9a5c6bd265a4d262ef8594a68f147c31746838d061552865c3830ada435486583668e7b1ddc39e4403865a0cf21fec3fd08054d16285906c8e330cf43d18718a68701dc274534181e6112a99fc07109d14cf60768448a6774ca42255339825a003e00781e8a66f0e0c1b553358b5616e41e653338f461cc2998c16309d14cbe03d807308914cb635e8596a65704248c652ff8b9a4bfa994c3af077e171a993c201006e01140a1914ea64b085c1c786bd0b3111b622e846d0cc14c8e2a5834a821f043c330532181f2046298fc1c103b54c7615781268eab08140f647178aa2166202ac05900aa016c0e987550e5e1c5c98dc1170012028298cc6bd05d94c5e3aa8716a62b03ec0c18118a6270f942558364a6230224056530f812a05ca986c11725ae04ba985c08101754c2604380e101854c1e3739305a1120bc2981c0ed01594c0610681daa5ff444436852d5a25a4b5297ec19902824bc407f871f0e6e04ba8a9c04122a54bee1bd850b01ba107a69dc047008a34ea97cc7cd0d5d4bde34284b709014bd68d485448c7718ec17852f381fe04b27d3c0d1019e3e9a978c08501714bbe06e80d31d294bb639b812c9dd700d401c80371dd54bae10e8244a1070df484152e98f9a20f23f0c1bb03a5144637687e10a214b9e2ed86d6a5cb1dbc36b52e387ee15ba970c0e901614b7e0aa8138a5bb0c8c8174ea183a23a8296dc0e3018d4b6608b92d78e521cd296ac60b0b8d4b3e0448172a4430384058427384e613b41398319199a14042818a1d1962069c3668c150d2a488466492cf25a70c5c5cc52d197ae0c345a252cfa14a32e433385350dd620fc42087ef0dfa144433e84f1210231d45a285c920fa0e842a25221a14a19cc84085ad244109ce1398ccaa59b17f437342a58efa0a92965c67f051a4b2684092c78b660bfa962c6650da94b0e38a872ca57f453c95f52c18d121baa95fc7d909914af62ec86d6a577042409b52b9850e0b1a95bc12b058d4ad661e840918614ace3448edaa5631a1433052378fca3052910c4510d4248dc2688f2b24420e0c90052af871e1662956c1d10cde151a955c30510094aa62fe86eca54f1a2c32052a58cfe4202951c30b060a2712950c1d105454a0e37d86d29297079c8ae4837a25a171a3b9c0b50722092437f85a88a671dcc3c782dc84e730545608533143a0c646668695128e252c1398cb109d631d42ec88371992199476dc6d10ede1baa41bc5331582252c4a38a1d182a0c64666869504e632c426e8edb106e328a139c1a70dd63f144208323064a1bf481d9055204e45cc287820302a20c4c203837b04e5493641d86fb25054666268867708a21a8479584b30cc20bac8cc4edb89ba13ac33b86cd08a21a8479584af09660bac1c181330056005c14a8101249a3b6a94fc4d5251d4a76043802ea537176c3685293816a091a948c5510b2514ce2998ccaa50f1a7c2b74533a5224a1c2998513182a2b046668ca30d2a4a6c66486650dd620ec37d92930da14a6e50e883782561a5494d8bd7050e4a743c282c7059a13ac33b8c750d7e176434f921f1982))) (q (q (ReplayFast.packedGroup 6 0x1b348d651b780a246da854c6c5215120e62e78838905b00fc416479f8d2a1e7aa6bc37f29ad425e0cd9096a34b03fc8d254ad8d1252b2a25c08528951dde0698776a50b0404942534b842e4d2a3c4c6990f1145b603c916c904717cc4114821840a2082a81c28b2709492e304924aa9e30854a7854e38292538a4b2c04d12c9029606b80a4a89b034ca265317828a4c5a9a7c147269d4da60ad936888070dd42015501828a4d82996c217265911e61088478a9ff0fb48ee5353871a4d4a1f3c38307cd154e1c28552a8cb058ca3252f782464bda38bc2110e2d4c6610b9318a89f0e24a275485841652123f0c1f90fc14f2e2e593ca903317dc40c5351871e4d42989c37f26254c2e066930aa5df08340ec4fa781a63e9a918c0df25dd200e09f88028e0f1a4438347f3840e1fca877c6c721dd1f6602187d8818b0384062511386fa48c22d7c37f222507262d781c88c1b06f4306456786fa159a86cc03f21b11e7e3cf90f2a4971a8c9e84815a4962052a6ac29129a948d691a8814a86b052ca1a54fda2ce20d436a54fb8d3a451aa7cc59b0b424c1a263c38d0c5a130e10a859880b3130c02c84c6a9ef03b405854f586fe0f941b5548b890a165a23cc3892915119623284790cc153ce022814509cd53c63148282a9df13ac28154ed81ce0fb48f354eb8b621002a74c61307fd539e0a884e6800f00e43d284e7000e0cf2a72c0eb238d1f1e0729212883b1f1c20e54d7a7da0d8ca6b54e3853e0472a70c0ed077a4c42a6fd22b0b1d53760cb8e0c8b4b08542d24095812e02542e354db81e608543168282a9b303c422543e78aca0f9c1b354d78c5a43e2a4dc0ed29355356147802e8aa70edc2a9834aa9a700b40ec4755837a1d52a68c6050726533e2f185c692cb05544b2517b85160b2c8bd82f08f571eac19e524f8d9a493aa66c28f052244b2a65c5e307262d4ca64c24f298f039441354c58c92194435f449989621a8424c84aea9870dfc1b346e38bc21b8a84bd44901fe425aa60c71b0e6602e4004812ca67f01d499f54bf8b661b6a848c66d27711d1e3a39090a97b0a3484947478e8e210c40a54bb861227822a4c8310fde1522a5ad4b5033d52e60aa9176a96f038c8f354b58e8a2102a59c48b208952c607491c6a95f178c10a862d22a60f1aa56c665277152ae85a83c8a64304fc99054a9a77e049a088c4ab026d043e088810ea94b0204a5254a78b1e423e2f3908ea94b033405154a380720ddc8a754a1803e005c0af838b00f951760a0945ca93f038ca31549d87ee4c228d0c11923421322a4dc3b90159526628b8175292f0c64280517d81da45f2a4ac3ed01ce030aa49c08328f152461c7948ca5ef008c00f801700524bdaa47c2990235425e84b812ca91b058ca21548b8aa21652a44c55703e1521e01190b48f571eac262531982ca4c62a42c56d03e106be8bf81aea907060ca3b548187060da26e0cdc1035551fe07480aca8fb045c872d0e5035551ee07490b4a8f303641d280a2a8ef020c05151a5828206548d2812ea8eb085c03e54738f261ceaa38c3a526ad51be04080cd017151b60d5914d05b551ae1c08364a8d31d2c0d85467842242f2a32c38b0a4a13a2a31c017003e01f2a30c1c1052d517e00a801d00f90ace15982ab0cc14d669ac811ca8bb01140ca9150a8b7049c33b8106a8b31a8434f8368a8af0124196921ca8ab085c2ca534d828e4d32a29c08b011a171aa28c4cb0fb71f6c16e544f8aa20d2a9ebc20527ad51361eb80b8a897066c11f80b6a893066c9785427806a509aa23c03502960deca13544589da4e02a21c03b01d201f21f1c3e307de171aa20c371065a0d54a1fc33d0e1a1eca8edc6650da5096627d91da849f093c12c85c6a62f122c09740a7814e4c5c3f040a5845a029238bc3890e2d50f628b81b6857f153c15f543b82b2127c09b54398e0a50de3c982d6a86b04648d084c4a8670fdc1b2543187ee479aa17c45109a219dc240542d835a439408c542386fa0fdc91845a581e6169297ec03906f2453a706c085016d36ee4038e0d030238526bdd423031a06046734d23819e4bf268fcd1f1af636ec1508d22a8570a740a48116a85304fc07c812ca84f453c3968118a84b038404380c0a847353c0bf8cf2a843020c05053018a7615049804d1381be0344689541f89e20d2a68fd41f1a4a0a6c68f541f853a0a7c6be541d81ce021c8bec3bd015906ee0dd917ca837506c0c581811a35506e692817d1a9d505ea0b8702a833035406e8cf8a637139c38187130e524c6aa0bc72902395046a088cf303123492a08c18b2821505600e80610159076e15881daa827191c8404d0d808e010c68640c5810e0312a08c18d19c94ffe1c093fea81f05f407d91a2a81b1eec1d4537f8b964dfaa05c73f0f392be60978af909895026864806322314f860a993e09b831d24399812c83b714ec2a081da9b7f37046df83a519e1501e01180aca80b050409754038046049aa00c3ed26114ffe29e853f09360da29fec84f10a201f29fdc84b109a01f29fccdf71bde142c6b853f7876a0e141a55119807a44629fac83b210e0bca9f9ccfd031234b29f8d1fd04dd076e10781da9a8b378c6fa848b1a894466081808922314fbe03c80770b254fb61c6862d27d703cc22453e98bde4f9e34486e68ebb0e0c3ae47d9808a) (ReplayFast.packedGroup 6 0xe4c21283c6ac1302bca94822505fd581e0118071024d433610f90cca4a3087c92855ff8bc657fab02c0f9284d43f629d90fca2831b348a043438bce0d0aa25c0d128951dde1b98776ab9b13d4ae655738bc655ca956c5d725594cb61c7932ca42b199c90a55fd85be57f2b01c0730b3158060a394269247248c936559d85165674af6554d8c86451a955c21d2a9a4aaaaffc4370c5d57f610882b4a46b176c91a55fb86022d6aafcc283065157de03c95f6a8170834194525b997e15c466345e58bca55ba838c16b24b6502c83855f58fba57d2afbc0710889496e145925aabeb17c4206861aabe717949524801872220023b6d16b0ed957c692387cb117d57be37f8248abdb0a2c6ed55eb89ee4e5a986c0f926195686198834aa5731cac9904925a2de568449292b8abcb18141ff55dd8bde186a91cc0d522a1207e18589a6903b207c91c881c906f181441b4af9828a2be2ae7c68508f611fc1a395dcab93199440a55a1ab9e0c2c4d383092b9d541e2dc83ce8cff19fc36f42a38cce0a2c16881d1270a0c041518798a70f19a4a834925ab924fa441f87dd0bde51149ea8925142e4e1c4f64925ab924fa441f87ef27aa57ac85295a126fe4f2c2098039124a5792ad0d5c927d220ec84395a1168557aeae493e91076421cad095e9a88a2d02ae4c67d0dba5722af2d3e9107e1fbc41e868f05161b1c29a866726f24be49bf93cb0c82037c16a82d308320cbc90e55c9968a086cae495e51f122874af3c16b158157961838a1cab930a2c0b495c905ed578e33386ac9787104c5e155e18ae242caaefcac50256329aaeec12500f9576e19d8482abb3576457d8303135d576618083071389575e33e86dcab7b10dcade55d589661a9c2b355d388a2133425884b30c861a9cae8c5670901573e34786652b65573622884cd2749572ea8195c9a2ce210c8b755c38436570aadad0872a06269aad9c28b29f21b4cad995b4ab8f3c0c7728181031a3b649888e18ab8b56fc19455c38bde1e7a91ed23d0f3957061818b62ab7f01cc03882ecab7b178c8a455bb830e38e2adcd0e70651078e0f19190ab6f09ec18f52b99076421c5a495a114411c0616892b884730874183809f04ce0bc43808238ab6b53e49dc55b39052168c85090f29047079c41155b1843a545aad7c21d0ba6545aad6c605299556ae085813aaa2f248c17852358612545a3bec5ef24690a8e3be82a2ab5316ac99a83cf070a1122ad3c2df03b15696038828286bb0d7419c55a382c206daabbc30f2aed0a96152882eab430c1ca81559f84361e7aacec1e70f321e1416248fd91fa43baacdc30f277156661c68442902b17bc40a5597a2c20bc2aa0c6c704360e44aa05595841607ca88bc5ef222d564e13d891aa1fb14f42c7475f8b96099c956875f21f951fe044947ea7eb17ec9fa514984f64522ac8c5f521394c1e2fe821d260d563e04a8170a7eb05ac9fa86e6ab1b099c30e558b84ce4de2ac4c5e10dc1561e2fe94ac9d8f0c2410d85db1d8d56162ed8eda900b0c144024bdf8bb6542a5e5c0e301852f1e5e38bdf08162f2aac1d4f72a7618baa8bc21b2a2d560601f803d057955fe1b186a70c164f42ab4c4252ad255d2a7ecfbf1ea606547c84805a9fa20128a0c607228155f61c184b0aaf712cc258845706cd532ea65891aaaf33f0c78681891ce155de05a8eb4aa571094a9555758bc61094aa45573884a55c61c983caa5b303e409f92d8aa8b0254aa247e38fba1f8aab7c041007e1552ab6c6a5095d55ae030802ea54f14dc9535569a6c60ffaab3c16b144555962f383caaac719d4a9652b7850e1a6c95b51218bb217fc8905561809e01442b7555f83d21d6c39c555d8bda18723f6c1e70fd907be0de81eeaab717b4345855eaab3460c0d652d9a5b204b2aabc68b0d5d555603894069bcf00ac0168de68fbf14dc2fb87de868700b41a1952caaa717c4aa75551811205e2aa7c40b0c3555363fb9278a5d720243b292eaaa9705ac5105547804e551aaa4c3930799551e015817aaa8b043c0bd554381d602b2aa0c5dd0fbd0f0e7a381991d650ec61d883c30b8d54fe3ee861eaa7b514c056553b81d602c2a9cc3890b3152fea5f82feaa6f17cc30e511d804e4472a9ad45323950d860288361005d54ce07691c6a43316ec2df85c5243154c60878172aa5f4f3c2cb42398ba208e2a96c555279e075aa95c3930bc62d4c9b183ccaa530224057552783ce0b1412195258ed61e1a9bec64326f9548e3f787dd0a8e08ac30e55219d5e4eb4743551fa3ee032404882feaa3b065c75a551ba75a04e40a982b8a49700bc028924aaa3300b419a924aa15b10e485655178da645848795515aa1a4d7297cd2f927d1238e0f388e3117d4de62f785cb26f24fa2a89c38306c954463b787e4aa1f42343b792a8a96b17f405a94b50dcd5436012802902e54e669cc861c8fcf175c33795070fce4ab271fc09f061a38fa974d50725d24fa23b1c7631069462621e9188aa174dc48b092aaaa130a24181925aa70b0a241809384aa0f0b44a82c68f0d5d1dce2ff8772a9170854a45545182a2514299dc0ed2675432e10590caa5ab14f496a51f58d0247d25f1c53717c520562e68814a46b173491a47ab86f21eaaa16c147285946860a591a0a8af0dc4a2b40a783f2029a9adc14926b54bee0a792faa35b)) (q (ReplayFast.packedGroup 6 0x33ca692cce5030e349268dd3f7008216d42de865b0cba14f4028856721063fcc20084750956044a673cce71bb237f423a8d1b031e353a1a3c0410cb614ec29f807900ee018c0388163068e0d2ab7ecdd92df703a4b7d8dfcad6317d49dc55cf891635221a3d5cf068d518e07480410c9e16d429d85ad0a7a0e24b5888f702b606dc86f92012c6a163a1a3c65b0c8e0d1c23f815b28c6049ab7dc3c101615be635f96f78b6a14ec2d6853d0b1e5adc31756a78a7614fc1c296a6adc75b8c70056f59bda0f5c6f152f58cd64bd2b74c155257559ae02681092cd55b8eb718dd90cb6191cb7493f708fe35acb79c5192de303c4b77c163036d5ba6b718dd90a7614f429f8d712dd2159c1be9083069613d4931853b0a7a0c9448d8592add302cc2da85bd07fe52e4327865b0a7614fc32396e906965bb425a847f0a2e13fab76c5bd0b5a119c28d8163079a5bae07481b691ef03bc3278647042a5adc47b8063036e0c9cb1a56e98cb6191c03a8079070e50f423f56b18cb614ec29f864707125ac2b73d28509695b960ad91d6adc7376423a8dfcadc3193c32d804d00a212d294ec04b25395b7e0af96dd871613a23add0b507950b6e17190c883d3050c16181e905b61d6c3c856db81da0ef405856d580965b52b6cc0e3036d59ae2a0853f007659aab6bc08301ae02828c3c2552425021e04391ca83d307f416181e88597461c165539b85a22c72683d6d7032a065c683510f8c3a443c9cd56998c9e14ec29e86472d311fce29e85410fe55b5e69b819b1a155b5601e85410a7e023c081802eaacf559c56356d38436545ab68c53d0a8257eab67c74903555b3629d85410c8e5b2e97782b6abf7082c0f84c5fabf60c441818c5eabf728fc18289e8a33b467462f95fb17cd504e2d69412ad93446403091c6ad8f19ac2e99664ad835b044da53f78a7614fc9fb45498ba619ac2a49246a81f14f42a093dca80f47ec27594069aaf34c4a078d56ad8b085c327853b0a7a191c90088f72d5d5b0eb608b5b136a2c861858b20ad835b0462f831313d15b061848307147d5afe07596bda8be42d2b5dc37b08415ae61c796b6a35746ac0c4817f1a355a4e10b9692ad6f08549824d7f9b0633ac1d28d7ead6b16f429d85ad0a7e507c1e6834aa33b4674187830917815ace01191faad634ef41a556af8b6a16b43174dc599e637141d28dcaaad7150429f80692ad55ab611f8d5c9a6b08fc0d04d099a6a34240cc8d4ca35746ac68e56ab86e6509ab54c64f0c8e1afab53c3b906955a96275834aad4700dc100919087a30e3c1e84d8b9b1636d41168d02a24b082c89256a18a7614f4b4fc07500e6164ab4ec53b0a824bbab4dc009269d5a6635f838f237d5a5e1c78592ad2b0e2c224475f84321d7ab49c38d26095a4606a8147031206aab47c4cf096905de1c58176ad1b176c8ed568b9f8641ac2859066a9d716aca75486f90de0c344705689861e0c4c9fe42a5854a1b4a9d5c5d90cca4eac8f056878b164f02345c6650d155a16834906107ae3b0a8abc60500a2012c1c99156a7cf17ec9f356838ba657d689495f5107d5a0630486a32ac159fe1c0838b07f5519e01f9466aa4b00ac1b24209841207b2929c8bf189548f611a80a0a1c3122c7ac43df86fe438422283df0b8d0d761c9834106b91e5e183809f247a494a124d15d2a4a09223a1c28b0f2d06763a1819ca4a70c1c92942438bf2090ab3ec309043617f4374559b8bb6566ab3dc5db06261b4a8bdc12b22f5158634b8560ab3b1a64ace463f8a6a174c3ff91b28c7b20a436b459d8c7a18cc31c863f0b3959e68b388350dad0bd610e82f4a60b14f429d8594a117459c41a884321151ba637496790c6e4c12b3cc6e70c621ba29cdc5cd0da51fde34a939a866715bc1999512848757b40f387f7048559de10b82ecaceb1a143aa81ed04120adab39c21103b159c67a481991d6959be75681991e8115862fb8560acdb0d14a96521f8bb2487ab35c089005d556e0ea90d92ab615bab34c31918a1599e7578f4303323ec2b32c30b2a2d43a68b091b2900314d42ea880121d1548605a812b2a41456e346915aaca314d4b2852f58ba64bd492356638116472ab30c5c5078d597e0f682df2b7159768278fbf2cb706347364c3797fe249461b5659862e2e72b2bc60507f5595662889251831594e4928bfcaca3175c842564f924a29f28a6c14d0362453416b564d860e2c2ab25c92513b1124625e8490ac930c5c4dc4a118d262842ad9c3092b65591e80a8eb1047e3feab22c0eb262118ee1898b468b471bb437585a30c75590e2b7859492470c2c49156418bde1bb23cbc12b0f2d58fe0798444a8fb03ec0a3947cac7b1a54ad9563b843a1e5ab1cc6892599556e1c182110b314ec631485c68d171a2c2e693b08da31734aad87cb0da158de0a19438a5f31a2497c4b8f8be217cc5c7563589ba58ce33b86beac63183c1fd562f87f658b61c08368ac570cec23d562989a213fab13c22f1ce15896047817aac4713749445475871a51d2b10cec303323d62b0fc029220510161c28404ac3b10b4297561b8df61b5ab0cc467250d585e22884d109654ce628083fa8f87081c0e1824b03d90f763e183dc837707e40dd47598e6e1d6499c5615810202dab09c13902661a849b256118ce61b6ab07c15b21915836396811aac17) (q (ReplayFast.packedGroup 6 0x14fc6fe93f707120d2c23a839f078234a410a88f719f2206c695818919f523de6ec8dfd27ee0e2429d8057034a4fe429f941f11ee34b2694cdd9071237f49fb853b0a7a34a4b5792009a5b289497a8a289a5337646fe93f7071234b267cccf9031234a2696c64f0c8e5be2693c0e5230d349638187111a4305fca3b4d1f9aaa05f46964d1b9aaa06046e8481b8a7614f498285930d56185c40d4cf7832a02ea678c14f02823502677c48b0e1133b60cb955929b902ee07f8af880af015c05d8d708377085c86e40bb9bb2193c2da853b0b5a14f432380bb03760e24b7b86bf24020c9c3174ce78a2e380247bc53b0a7e0e24b5240bb81761c8e29296f08177119c2378d250b6a16f42d6853d079a1c8c28d84cd21060fec05d472381d25bba0ddcdd927ee37f205dd3091a2d015e6ec8ce701761c8c6ec8057071206ec23a846f0a7a0f4c2b396f50b5a16f429d853f0696518c1e641bb8a7a0f4c2b396f50cb6191c47b847f0a2e193c29d853f2272498c1a593bd09fe140c25a8155036e032c07791c30a8214ec0ec853d07a6159c0f881bb07ae354c6cd8dad1b9633e4675c0850e1f07ec117823f273d06ee0218cf71bbe349c6cc8d810e1e3724019837b02960a8411981ba91ef14f41e985672dea14ec29f83872dda0d2a02bcdd900ae196c9fb864708fe03c447b4ce5827e4c323abcd1f10a1015e6ec96a70a7a0f4c2b380b30082056c02b804d02021d5c7f940579bb211bc29d853f070a0d2c1cf96a70a7a0f4c2b3864f0cb612d402b8713294a339468040579bb211bc29e83d30ace0e14b538ceb1bc6340402b8df499d711bc29e85670cb6193c25a8ce58a3a13fa500c51d2dc9015e0668033230a010c1ba805729e635141918d3c80af015c0fb83750a7614f42ca86ab2b9e1322391c53d07a6159c29d853f1aca0f5c6b38d6d070a4fdcb53834b19d20e7c01980cd294a1c4c39591850e4611bc6b48375250a34dc24594f3028a07dc26486ab26091c8e32d86471a3a11fc99085191a6e127c27f40bb99ce376405d87231aca280429d853f06fa0d2c29e90830ace02cc2da85bd080212ac69b8ce5078235aa672c39f0b7a16b467483cd294a11d438992b91a3928066b2853d0ace0f946b647239bb214ec29f8a01070a4fdc0788723069528060598dd9008216d42de853b0a7a0e2450080510ace420c20084f524c61654b628f2a940302cc2da85bd0a760ffc50085bd0b6a02cc1ff853b1bb20e24020864f0a7a217467285952d8a42bc6ec838910ba510cb5a8d2e99cb02cc2da85bf042a082c6d58d9904c608fc4db49fb8e2a0282387c0b30b6a16f432d853b0a7a14fc3238ddd0ace0df4841840106964ffc255839f1a7e1c3c69493bd264233e4396871529491c3e2da85bd0a7a159c20090830a7614fc1be834b09ea16b423a93c71b0d02ee6738dd913f602ec38748f78a4a361a3abd6e901e2193c32d846f095e14740db4347827e581205dc34d071202ec06680d1068e5a9c6a18cee817714ec29f838906960e7c1a680bb0e2652943ab83478a7614fc1c4834b016616d42de83ff19f20f041a3885d288608541058d1b1b5a08fc6cd40bb8a7e14ec1c4834b069a02cc69088f70176020468d8757a7ee03c4391cd791b0d02ee059834d11ee348429d853f07120d2c1cf804301761c8c38e87570e22028c68d96a719de339430b82712da207ec6764ce58e5614ec1c4853d0b2648040fb821119e233ac01b94e31a8a33942378cfa9b0f0d1c0db4d798c9e14ec29e8647086e14942c792010d7d346e29d853f07120d2c2da85bd0b7e0ffc67c83c110ba0d1c4db8d1b288523de1c4804111ed34861c48041047a44946908d9b047e23dc6d64d21847a44941c496a71a8634840198ced047e33ba6a1c53b0a7a350a690cd2101e208f489280431b220c8c6c982031a8a367429296ee9a4303c4395853b0a7e0e241a58043047e348421b862d1af20c8c6d34d7983fa3514b778dae9a8b0dd4a734d218a760e24327853d0c8e164c2c79201237e08446d38d7929c6348423786be8e1f14ec29e853f1ace0e14b53834b19d20e7c04080cd01461c3c38d80bb047a44946ae823f1abe350e31691be93f70d3467380b30b6a16f420383ff13f637646b5853b0a7e28041c4941f1a5f4bd450449fb9bb25bec6ec8ce70b7a0d342da80b3080e0ffc6978d4308ce27ec28b81750632140a4fdc64f0cb612bcb748d4513f5350e29d85bd0b5a14fc1e6938c9a5f16f41a685b50166101c1ff8dd910ba01042d68ff31a8634bc1e68d249a5f37641a685bd0b6a02cc20383ff10ba01047f98d430c9e196c323865d0caa46d44d180f701a6010c2338d2f19f637d40aa853b0a8250f428b926301de07646d7822d1b0934be0aa89a30a761504697943d0a2e498c07781d91b1534be4d1853b14021504697944703ee073c0ec8d869a870d34327865b08de040425a89fb08ea37cc2458d429a4b196c29d853f0c8e0d2c1c3847e9a37082c1314ce79bb25b8c6738d1b1ad614ec29f83c1069601d40584d1b99d246ac23a8d6a99cf5b8c6ec96fd1bfa11d46ec80b31bfa339c2de85bf01320104327865b0cba19543238d250a2e346c08991b52ad6018c0db4d1b816637f468d92de9a4b34bc0c18d009a37346c23380410c9e196cb7084b51fe6040469281850306) (ReplayFast.packedGroup 6 0x1a401f806d05063f6a431c23b04d625c443188b0874708ec135897111620e8c431c26711450e8e431823b007a00fc1d188d911c10e8e11d88a310c608ec1358971116217f4362801b00d200ec020806d043217440e8828312c6406c7288db30cea225445a880b125e0e8c83c4863847609ac4b888b10bfa00f401d89750d1236b477c8e511b02228c10c823310c62384334829f2731218e43188b09b5b01a4135801b00da0a0a6c0c23b04d625c42e888a2912b55bc2e4861c84d709ac44a803b1b0236b41168e5e9b5b225413588f191e2360601d803f238925ae035806d127322cc176886e925700f401d803f1dda08cc70c48b3807a00fc14d829d1dd921be01e803f1fc20a8477e426babae08ec01e803f04d6238434282b52132241c1718921124a25d2135c23b04d6225414c886e84d722c444a82190c2e08ec45995d7125609ac4b18571127225aa4a7c289260d24e611d89750d1223842fe89071b020a1ca93492b8476575c45988e1112a0744478c03f1fcd22ce9dd88b1112a0864431c5fd04763874483879f124118fe00d863f110508ee4788863105241d411d88b3220d23c6431882920ea08ec88b912f11e2218c4149075047600f4020942f27d2241245cc8b926e5232e2f785cd27512306209906690c708ec2e68863112a0c4c36b48b98c62441a458c01b117108ee4a48e15003622e4460823b113222148c391b3105241d431fd12f110d08ee460823b1da642344149075225e23ea11dc06b00d201b40379689043217f445886c500d601a4036806f236618fc41887ef0476027c1d1907f27f908ee8d9882920ea44bc4188761116208642ec823b03a22322460c01b1c2a387446088cb110523064588e151c3a17642fe88c11132245c10c88ea91833874460866b1d8e24ac1898856925719ac76391b3105241d489788e49167006c01e80410d121a4c461942f116522c64588894918300f401f82b5110e0b8c6d648b1803600fc4588939118224ac847895f0cd63b1c70e891c9273385400d8e1d1272232e45e88ad115219ac46549398bb617f410c891111d70c2437448b18bb6006c458869511d6230446e85fd127123ae367805f129e4244846882f0f9a4e1a458ce431202424418785db003623ac4969587116123ae846882920ea00ec0209573129e4f9c47550918bb6006c035806900da01bc45388df0bfa5a24a564ed39c2a235a721c9010d9e017a4d5c03d007e23644d54e1d807a00fc707c685213136b6342803d007e22844929099111525063b79372922b1f74aee48cb8d2a56ca45ac03f0082179c2aa487d8bde18723cad08d235241fa3bec03d007e236200dc06b00d201b4037887d11ea006c2f2894084db13b43ca426b92c616044b8401b80d6005c020917f007a50bc09b867710fa36b400d803f00de09b44b185810aaa15cc4b885c906d2228c89285ef226a567c41f83070fba09ac30e426d912a21f42ed826d0efa49ec18496788efb45fc95c85811da509b62ed806b002e01048bf803d285e04dc43e8dad003601bc2f7877d116a0c4c1848ed30ae60da4135861d236a2022135c03d007600fc020826b04da08ac1178e411c3a383c7218371068f01141a348b59b5a17bc2ed917f007e567c769908f127a186c18b890d1196104c45a82e3122a194cb1a493dac36202a3bec77d1b5924e618790908efb0c3c336877c90fb46ac43e917f0f2a13b4923895290fb23d449e917f00d6005c020803d285e04dc6d686e500d2218c49c850110fa06dc0d393aea5730c5c48e529d8cd647828dad0750fca36b28d5c8f52a2236b28c3c311108d21b6183886ca2ff253c6d688f5124a0c5c4885125862e24827f9c3630b293b7e04f886c9da70c5c48b4e15807e01043408df58bbe15526d3cda7079d205e29a88169be7074471f4ded891651026f1c19b1e59377628986f49bb300f401f8edd1f360a847d64dc18cbe120a6d8c6430ca2120a6d7c65f090136b618d8956891f04ac2474dab82d61e5a6d3c3930891366670a8edf02fe3b4a6c9c9170bca24826c8c8fb0bca241a6c5c5d30bb622626c3c6652765360648388e105a225d233dc5db2da5179633d85e486fb0df4ad04d79847e09ba6b6c07300ee500c85a4d5581a6528a6a9c195028237026a0d17f035534ae22f84710cc13456b258a3a9a1f343c695936329ee0ef468a83251aa534566d880d11a29343e6958d0f00ae0cec2de85ad078e48846f580d31a29343e6878d530196015c19d865b0c8e1204689c1630a4206da687cd531a56032c689948702b6197429d85410c8e350409396cb1a1d344e6a98d2b1aaa35041938d0f9a26343c0698dac9aab34ac06594869a8300ec2a0853f253934ae6818d2b1aaa350406b8ce31abe032c68b8d6580ae0cec32d86470901350669e8d411a05355669580cb2dde354e6718d709a8303646f74d2b9a0634ac06b8ce31a8234f46af4d418a4637f2695cd0301b2338c6b38deb0a2e37b268bc15b036d34060ad943c99c7345c06a8d2b019e338ca0c825529fe340268bc0cf1a82345a6a1c53d0a7e530a6a0c0871a5534fe12a80c09a7b0e346a14d2f865a0d52696d55f025934ae06d8db480af376402b84671bf934a638887292d36028a690c0db036133e606a934d2586348247bc373229d206e08e872928d1015e02b8dd90a76))))) (q (q (q (ReplayFast.packedGroup 6 0x18141c98b5307f6532c0728383217a191c32d864f260a136474b84b2910b160486c4883830a50aa15dc685057521ce24f926a90df055c0998139095a4d921fcd0b907f2531a409d16b102521b61e783cd070a039c2244869845e061cb6b4863802a428a42bd12b018e030c22484430122181ca67484f802a51d2425d13909d1211e0198d248e43033c67643558e421ea405c800d06a91fe601980cd0df11fa606a80dd1cd11df622886a111551bde366828d277d1b8e03a80730b2d1b062ae86c107b11ace00a94c5042e48fa341c6890d22330a31fc67708fd169634684bd2bc508ee2f887dd2a9d073622a817280df0a1c168884e80db3c0c0c48e5e80d30de419e401982fe006202fc145025d0106209840b187100fe00a821500f900f600a85a480770054026894280371a1419082b5057208340e081d8803300cc06a945c802f00e41d283772439005600a8017050a1a14ac0401791ea00f403780190612005a00cc017007a1fa40374017807a005c03791b31052428400c882f0f9a00ec166866b2a09006600c801b118657b4482403d807a01bc9238016807b005402f88e50032247c347803b059a01bc00b866b0a6a1b0c342803d008220bc3e68641089a1acc25c84808077005401e803f056900663be8014802f017c00a8685003601a401d8019007e01040368017115a245c34188b50bbe07b4472890d11160a0c48e8267039a247c2b988571896027c0f38e48839b017c00d8017115a010400a8917111600fc34185df123a099c2f9806f0cca4bfa00bc23b00de005401f8041039a18fc3418899061223ecaf6879b22ce1f7441a86e312c2005c2f2895e8dc7476c037463f847601bc00a86850c7e226445a8887111e1b8c45086f70fd30c2c42346f7abda458483b46e3910e0a2c02f806f0d86006c4d585730ff118fe0e6823b00de0c2431f85f304ce24f430e463f80de0c2411d863f2cf257b231fc8fb0bbe24022f2c5f32b1909b627c83648477005400d803f008222f434185c911061b8c0378309003622a4145959700de0c2436b41cd80de005401f80410b921a0c6c5417b8b8a0f2a00ac23b002a07344b988d304da22940bd823b12ee173400d88c70be64444846426d8476006c4638267114909ae2e6950a839b00544a4806f11a622c42e6950b06322442037c17b12a501ae9c281d121421fa202fc3190c7d005600a801782f6017a00ac03f02f6006c0358017003201b400a88df114225d418781ed05da241470a896103a204cc8d8401580d601b400a82ed119222140bd88e100d601a4036806f2d1201b400d801903da01ac00b902f1ffe0b0c0998f48802b00fc0bd801b00d6005c00c806d0cd207340f682ed1c2a0c6400a8133122e248444588e5061e07448d841cd847622940bd823b12ee0c3c00d88c700d601a400c803f00da01bc0f6890b05da0b447ee8ff703a2079c4b4857112dd00c6168902e802b006c00c806b002e04cc03681ed02f6005448388a917be221a00ac015003601a4060817b05a21a3c01888a3110621cc182966f1fee3ab46ec823f064a403a018c2890d8e00f401d8031007e010418093852362394c8148efb1b723fdc7568f410f3207341168641008e020407c900f065e1bdc1928727269e3eb20bdc03d007e09ac46c806904d64edc00d806d050605ec453888511ba218a135c5e500da01bcaeb859882f701ac01f806d053205ec135826d1fce0a7c176902e84db05ec14c896a84d705ec14c806b007a01b449c8f0282f701a401e8673210217a44258869064605ecae3892b108d05ee33990810b5a18fc34e86c900320c6400b8299052e198436f85e904da212c434832308b600540bd806900de4edc225806d003607b4060828304d600fc1508f9f10da142c7f5484b853200f44258f0284d701a49db801b00da0a0c355826d1176256c135889690db00ec01f8e451ed63a8c7e58fd7031e33aa425c26d00d601a40db863f0632005c00a817b007638c44254869916621ba431c03b007e235a400c0b51001214e10e8242909f19bc950484b8c7e0c642f2801b109621a44278857108e175c0e887e9214257b442946e38036087410d88828c7f08ec4ab43a383ce1582136c26d00da01bc2f286e30b3108e6145823884d7179430b8069007600fc020806f04ce09ac4ac88d503a238f47e993d50896249c1d28fd484d71794136896111be074413593d5125909ae01f803b1dbe38f211dc863074609ac47888a1047619cc034803b008201bc8408e5f208217a444783a5209609b4225423b925e0e8c43188f1114219cc458826b047621b444f85cb112a23742fe803d0076010415090811c323c142f4888f0c7e0e949b5492f91e200f401d803f1dda391c7f3818f108d23c6458826b0476225446e83a310da074447848dd91ba099c442489584d608ec034801b00da0a0c01d803f112a221446bcfdb1ca208cc80c489580d209ac00d806d050600f401f8fdb1df20a8480c486d80d2006c03682830bca00fc4af889911ae099c7ed9019007a00ec11982a11c21218e036826b00de0e8c2f286ab0b3108ee13588b10bfa08ec01e803f1c3a0ad416688630d1221b44808d91110e199c2e58267273121b613588b10476249448e888b2b16364a431ce1d0efa22c42fe88a1120a247c436959e8747218c1d1826b0036) (ReplayFast.packedGroup 6 0x2dfc12193b717e6322418d8259170e2a84636894b17f12fce59193850f321e148508b7f0486174463d8bf5063609648fc90a518d62a744a58b848baf175c8fc4b7fa76e2dfc34a964117f12dfe9db910718e9090e63793b716463644180821b270a42846c98c650ba236b4633831b16fe47e41338c610ae6318c1218bf29b5b4edc63285ef2b3e2fca6c9cb23276e36446c993b718ea31ec20685f106362e042e893850f361f748804d919b2236b40378c2a9b5b4edc6c9c5fb2c821b9c34a8bf89b234edc6328c292c8201ba0cecb07149605aca8481a7025606726c5c28b17593606013802d044d35e6015802d052d3556a21801d28f5354e8b38843259935165db828717d52fc65f88287178134fe12e912b0b8d34be21b91ee910f1a1414694be87f70fec44395ac9a5b210437e909a97170a3c0ec47f1836a06cc4ba47af8192031c012807303d91e0610191908abb198423d833b00ad122634690fb0f9a4a9c2ae84890d5901be03783191835131e0ec82df281501bea2293d50f020c64852806f062e0a349dd92a50b925824668868f0f5e32dc5a58ccd173e288c04f841304ce39a42638e508f5f32046448b8b165e199c40685e480df0c640378bdc8f0301bc18c951517ba429414682e32ce60ada333c6670f5e1f342a386af03960b3415b406fa14a1e0403783191696074433991d918f60a645639445196e545451181dd034e34b23c0c319197d01be18c8781197e3344511830d00dd1e0618c8b4a8dc31b7c370864b258d01be95687f10f0201bc60d4d2d861a0e7c7ce92e11c7d34a6133953f107d34962f48e5f29ee412a677c07924b933b67a883a51c4933ae10882170575330e218827d017a22643174ba78bea17bc5d34c39856e0a3c0f64bdf81f250aa4aac03301ae453a4a8c0e32861253614a883691530c1445449478be210343f14719a8f20e9438c49458a7619d4330475983f61d6438f80b70012002c696493f841a0ada102d0a50ce61b24171867908b611ac33082b5051e59ca0f7c20503dd24de2f0862e926b19f4240491d871a112a2b5c56b21651f8e28687e30c35243e1a28123005d0e561ca833891ff049c477c02903ad236e161890a91a3179c36685c7044a0d0c01748cf8b9a4b9488b48cd8cee137445bc69d0d7d111607684448ef73894736848b1cc91de648e88188a9303ac14142a7a88a25444a68549054e24fc4aa85870cea251401c80572726233449a869d063619d426e92890d7e0b3445b88cf10321fd4479877b0ef1233e47788cf050e4592466c69d27261b2c26a84f72af63a5cb0948938cea135435086bf0b0e1624175889300a2234449e48938d42135422c42a7854e24d44a689450a9224fc2c08893119923464ab9206919b00dc01c893709ea3fc42a8905c912723cc4a39117107e20ec8b19087117e22dc18b889324f6243a3bcc037006a0b34171877911a10a9e2a4893f128a17d4348894d054e0d4c8e4883f22c615723bcc66d17bd0a9e49b84d50d424a7c2c086750d7e0b3415385cd0bea44a441f89410fba19b430d840b23d62332153c037006a23fc46d866d050e0a9c3bc907525151526a22854912a12f7e14382a6971f0bac174895712e614c258cc6bd0651152601b80390a912c46938915f24e526ae16192d882e3040c0b847c181ae07ec3e096d682ef0a749ad4015802a05da4bbc0152d8925d600a9686906f005441b4361802a0d824b9c015215925c600a924a92df00548c44965802a25924b5c015299925a600a94d492c70054a454961802a4f024afc0152489256e00a924292b3005496a4275802a09d24abc0152405254e00a91ac866f005419b4933802a24ca272c01509c9121600a8484929300548964943802a447a25bc015096d24f600a90bc805f0054017407d802a01f249cc6cd02e924b60a28cee92570c8c4968103125605ca2b0c1e70ac124ae191892a925f2c4459b830b134524ae012892b056e0a340ba492da1260ad4147892b8b0259ca493ce5f045a3f9a490c0970739247e32d95db00ad15862b0891da236472248bc65b0ca2195c32493de922300541c59168825b050c09648ad809222b2425c1631095243606a8d28921703fc6a94907809235120f4c1fd03d1230e30288c2917b170c45e49058d9a4942480c0431aa923ee0aa81b691ef0554a1e43338b720cca368c6650da123d633392f8800f04fc003488381f6220a478c3711a5d115e0728d3e86bb115c1ae48e58bde2e3a471c0cd2c292386342925891bf1a1492742b78d0a0ada15ec68505790ae634282b8912b114444a48dd808a3d6246cc685242923562e5952291a702540b948c98b7256a2463c693245d230e1c99568917b16cc90c48bb8bda238a45ac6852a3522ce1839070900b19b440241178cd24ba200bc6852739003600a838f042a2c62003c0f9022d00161d280070e26028c002800d002d22c60819158857f1a1415f48ad81ba23da455c313061e271a454c6fb210e0a249b885a105e10bd60b582f4914f3d5c76081991f8522967ab819b1d81228e0cb8e82914306547ab489f80c2007485a463f88a2134431f48998b5616c41ff489783f647f46bc489580a2013426886a10969223e76190db1eb1222e3b79116910f10941c986050a7e14f402b948106760ffc9b1957287f7005448d8215084a)) (q (ReplayFast.packedGroup 6 0x112a814c2c32871400e7a18f8303363aba7fbcf8f1f7a06547a84b838d96182404a89708bd7152c2f5414b828e052a299c14926b20b72110c221237a098a137c53304dd081630b93cd040a2e0a7f2c0d11d313f7e2cb968100f90ee61dc944e9e2f066478b4fd9828e06aa7ebc0d101ae38127eac0f902610cd619a8482925b01144964ecd83323b320a5c14b027e3ca205cc0b90e365b3a765c141029e3b2a7e9c25f0ea93f2e076844a9f5f12ac09d4fad8bc6582a7d0c14702fa4d340ca90e49f3b13a42438f6b90064b5c9904f5b807248727a7c6cb0a011c661bb832d0e313c462d685bd07951c9639288f089cf036437c84e70e361c4ca37840901453c1e34282af0cc13b7e309831e9da73b4c80881ff1fbd3b4e10082031fb13b1e7fc81fb20253ab60de90e69d470a7418a4e8fa65202b205bc1ab230602da744d53b216a179ca294d159a2a279a742c14d2d453a0e28a83bb19dd39b610381ec9b7751cc16b4d999b3206346dd4e318d4e12d26ccce311b311d6611f8758992339b464881951d0939b67b28c911d3900268d1800900221c62732d0671ce20e9482d4c299d560f5c80e49278402080c7ed400586ee001246bc8d7238a249a501cefd1cf23b647678ef1028630a24dbca03117e26da724c2e32c6939161a0802e8493079c1a982489c87079c3684e41851a277a71fc58f0706159ca974e3d92860f2a70ec4f320a5216642c830910e1385615690c49a5b34b49f347c989aa1f22708c5cf2751378e29585271bb305846d9c0f1109d23ae10d88ea8fef428483a828b0fed36b62ed967c8f3f086c184879e8f0f49fc89745a788a2133c24043dd82064b3a124c0b50bfe457412487870b4e0f7200ac04b0029364e0a180f9053a046a6c8c1bf03ad362e2db85c107fd35162de85b507fd34a601a931a9a4b1544a69944e80030114a6080b900021be266bc55121b1335624580f9234132ae3aa820b187132460cb8de2990701dcad24c7f9d123d6c0cc8f1098df44a46554297804a0a5a636c1c503e131aea9480f4825304a4498819503323a3a633d1b71af20da2632c17d1e1d2ece144828b1765302ea6284808d231a5434886931815318e2858f8e970b2e146c58d44911b104c4464c6197e63e5a265c37b099530d62858f06985b039403e4c298586425a5fccefd1dca3b6470c8ef11d9e05fc46d4bf395762f46623816b142d2f167d890370a1640d25d0c55127212e367378f9303063c2a5bfc33b271a015c6f3489382d6069c3cb48018726182c1ff41c7838e089c14bc023052d19ce27a88928487013c105807c83d33c3c0cec17d1f8901ae33990a521024edc1218b8d033a51140358caf1972104c50c830d013e3492035c19d171a07a45d0806a8baf11ac9c7406b833a2e3433990810b9201ac4ef806f062e26e44e885d7225d0676af48b8d214a2d0c9db8b45048619cc84085c908262dfc0378b4b162a0c6c3638ae5149608742f9819d167609644008b30833b06744d34ba1861a074485293911fcd2e360f48af5276e07a45eb82430ce64204a228bd1137e104c04f8b8d176e0c1c6924b8da76e07a45eb8243082619cc84085c900de0c5c2f78bad16c234a43f24b87860e3e22121c1e90ce647645e29445048507060e081dc970b0a246a24b7fac822dc648a883e969b09cc5604b3386c60d6c9004b29862e05d2593c42f085201f2592d34520d108165d0840b171907a633990810b5a429436f82e3040a4df4b39950d05c619cc36f90810b5a081434f90a5276e4df41088593288a44e40f44ae388261024502489183fa5142197c1871ce507a696582e30ce61b7c84085ad040a194c15c846b0d3e42949db937d0422164c1c691d92ce600940578f2b005a52040dc812327b2436434e8687288a16c42d586ab06521fb411e933909fa07a4197889115c6469c285965a95c711345718c6f08163242571ccd5169a2b2cac88cd693ff289c4f7840b13fd07a67968fa103d23eba448c0dd201a3e5c81d88db1eb122362058b32902f145c82a47ed80ea01ec14146c58d42585a337cfe50a8b4714813444d80824ad462a4041808230b42068c28865f40cc7a781e920050b1601c803700663902121c2431076421c162938516450b16121883f058a0a1c58187ef214a4ab45fb42c5848620fc8b1883d0fda2c94587806f0d8a42945818b430d2a19bc40b82c50d3e1512162c44d00de2c0c34a8673210217242d690a5276e2ca42f7883d0f0a20fc3ee87ef0d9219845b882cd058e0cbc1624545964e22fc18b8ae2865f2d0c4468b2911224c942a2861d0c360cbc0fd80df08322dfc0a2921c96ff0bec1918a491f2206547df4b718ce642042e493b7165201bc2f788410dfa20fc3ee86bf097218741328329034a143a3f6c24316e220fc3f787ed214a4ab463e47ed84862dfc41f876b0fde4ab461590a517ee1fb418b8b8496ff4edc85285d718fd2dc6121883f0fde4edc2b98b71255a31fa5b8c5d1048620fc5b88c2f00de17bc18b8b8504ce4dda5b8c2430baf41d42eb42c58d2a0b12121cb2316fe01bc1218c2b0ae64edc9c290a10bae31fc9c290a10ba247e4638424396fe2c8c5b8828904852dc603793b7186a30c4625831b16e2099c10c88bb17d1090e59193b7270a42841218c830ba247e48528c7c84872c8c9c287990f0a) (ReplayFast.packedGroup 6 0x13fc1c9860f100a49ac0e082e321260ad419488c1051e59cc1a485e727910d7e039857f234642d216ec93d0b2602a41af8970838f2fe440390ec83830c6c27184e10de20e4c30781c1284a0ffc02891b51631070618c831b09c20e4c30786cb223e197414b8d79038e171c2f381c105ba03040728b1885bb0e4c365860f0d560ffc702805113320c8486589ff1b3214cc5fc8f150e5e1ca43c9874b1336599c8f581fd053a0b724cdc9ff03563a2a4ccc32901ea218a460c2b50422519c8c0807c900b138c27086f10f5e13fc1c9860f07a64f543658617036e498c192832306360c6493580cb01d2038c88f83ff21863c5c2b98b8b14064c7c46b8b430b9620148f588c1133226cc4cf950b1335230646090d58306061472f4f17a1aa3c5a807c64f26be403a403c80717f147e6b0c88c89fcb05040a68f429eef16aca834ea99d523f9274cc5b90b5603c40748e988eb3407c80290351ea23aec06881430eb114ce7e68ef10a663fe278bd69f069249a274ccf7724d13a3617182b69d033a6474081971e2d3a0674681951d0120165368a471482201452a4fdf81d63f7a8f5ceb51e92066c7c447af8c2e1ebc28991eb09e6429403b51ef86360a0a8f5c7af0a263d8603584f29e433aec7c7819b1ea123060c78e2e8f5f230479084f90a36136c7b089890f5e49ac4c4831b217204a23d7c61706521bc4379831b275a3a448ff80c90f5e009ca19856e9ec33c8428d91c49e4323044258f611e4226227b0c8c110964cfc0588e2a9183137427084e31ec2185c8ed8b19268223049358f630251476e0db92df01e2038c46088a5914a3e527b0c4e309c2476c7158f611631476e27184dd036e03a48ead0531f2a061c73851c59f86414c0c08f94a37b02c46cc51b581d600fa8d6c1291183260c460898aa347009cb1650e782be41da85ec25521713cc618d8f30a12f33bc2744e8b9e5e3b947d88fa321ce3e7a73fc20322a125764ae8e8b032e065473f4f6181d6505401f4e91a12e39f474881991e3d3c8693588a09def0e2c22548ef9dee08444774e95842248ca73ec197032a3a1a63fcc7f1d2a065c0ca8e7c9d2b3a540cd8f20914322847e14e999e4e3a640cd8f609dab42f47bc48a191423e52498c97b13022654a85897c9147468c7d541299daa04a445189309c2f385c7e151ab9e1a3f0c0be8f94a35315fc03e51a39df205f47bc511fa23e11a422d84671e22198288fc619223d361e6c389790bb626527bad24126bd361e4c9898b130e361c4ca4dc191be443a4a4d50d125205cc4a48dc09e7b0e4c8f44e4f9c9e40540c38f74872f050c79e417b8b6605ea04cc39701314626847918923d138d614696089c5738d47158e5b02fe3e12715c1811c55468690786d6a2ff3ecc8bf5189a7ae0cca8c3d113069248aa8c1c5ad0b7a0f1a7e7c5ad0b7a0f3a7c6cb8b05713dde23393349c8b250c722914a97172e2c15a4e679f1a411c0c38e6690b321644244aa992d20ae2150cef505420a747e74a9b952e2a6c2058aa89e7b0b0c3ac49eb831227aa1b4c60f2cfe0da278dc28f05753b560948f1a9d373cf40ca8f769b4f369c1e44e179d363b540bf8e16a2ff05941764d999b3245d27d9c07b26853d8e10a8c2c9c5706347154e359f6638d40c38f629a8b4ffc6a24ec9811207325e3d2eb0c3d2b8e0af8107263a34aa4ffcec9178d27ae30b89ff15c610344f5438187020daa88fc46d0791443e0af91f2a01f0ec46d84cd98a6a14dc66c4fd192920ffa77acfd1201e0a7c77a4b6596ca104c5b45011983e10346024ef7a23e51844a24bc39786010477b9011053e443a8b4ca47060a29528a5c02f096e0ce2791c14d28d93ba61c7914a9dbb080c0ff8ee8978f3c8c76281431db92a6e54b8a9a9787185c5e3840d178501de1c7859929be01dc577436986d258c28b2c2fb0cc1369e1c58da6a25b0ff41c0912c9b83023c2004aef8702475248fc39307fd223624d856e8c33191c48f42058c963702020c61900820814133888d165a542c5774de79bce0d9a8b0c5b32cc1457e04280b89bcf14fc6f34f318fda320c2744f15a6423cc273dc0451cf53a2e74581991e2944b6307839988020ff41cc8368a22300e406e91109e6f011479b4ea981b63aa27f2cfe51d513cc6798811c9d93051c7644f9b83fe080c7cd4fe581be3f927efc2151fbd449604a802ea23f07040ee85410cc144461bb9190a21f0a747e8453384020a7c2995101853a14ca873c29f13551fe63fc871b26153cde02480471e6d39ee02380431cf53cce9aa878a9e633ccc79882a11e813cce14e829f1e6543967558f7903363cfa86dcfab1d56066479f50bd9f56065479f50b383aa00ba84cc7552132597a856c035282d428e06c80dd1c71426e34285ab0b6e0acc2aa5099851e0af27d3c0dd1f4d3c8e0a48147027e3c8a719c72d0e2a520a616c04b18590b6616182d89c131c9c396871b0e2a51bc20594a49c0b38247028e32952f104c2068a969c0b03640698e049c6738cc0668e989c13035406e80cf1c11425e7b38e9f03363cba848cebb03323d42764c14d02823b2283fc04b01c201f27d3c0cf1d753aa67d392311d51206e0a3881aa0ef0e3c27450718b9a199488746918d221b9a82dc5ef2bba1a449b7503387120cc41be857306cd0d86147829112d20d8419c4da79b4e))) (q (q (ReplayFast.packedGroup 6 0x2a86550840915592c6658c8f2e9dfb3eec77e4fd5a1fe093a0c4c1891f89348e7608f571f2a348c7e144d384ae09442b744cf899e134ca2f4c6598ca45d20c4cf0f031239ca503cfc11eaa066475f49dd86c620024e6ca0b140e277449289cc98cb31947cb4ef781ce3bda7e7c32d06e20d5a7ddc1891cb126664cc8ef89007200c1aa87389f531d2cb484fa5828206aa7cdc0ff1a8204ba7ccc109259d35e64c98997130224944bf400581b200121e1c3c31f692fc69328d7897672ecc5f84f93812e05e2661c607198517962e885e4921b06244864ee7827e4d826a2cd451dcd3cc609f8fd49e43056cb754ecb828e3b2a692c2111a49225e02388968d8317dc360484781aa211a152c66d05493c5e2f693aa9e2b3e8c79c81991d4d3c2e7dd94411f713bd6adf91c6933f26c44cf892513393bce07884489c673c3c719903a9dcf16f42da84009c670a7c7f84ba581b238ca5a8cb5104ce2e9274dcf9b1f3208047d2487da20e443443e4e8b9646099c5c04e75a0a23e4c0c08fc09ccf274449289de9c9f3e4c785817d1f81369e7378f9302fe3f026bcc75503ea0a3c15b4d0b841a29225fcd4e52af12f0e01a8e74955729d45218a7314d636b452c4a9f860e2952524cf8d03bd232601290b49183473c7e247af81ce484a03bd1cf1f850106020846b00ed05c604481708eb3292453c8a5d153e2a1c55186b98612214a1c0c2e306510106935804080ef01dc8374041870201dc91d8617118201040588617070201dc91d86e2870301dc86980410d3a47942da86cb0c2e1ebc3ac838101121ae23acc3bd0c210e0603b90d300824c243ac923b07023a44b428aa68f5f01dc869804126121d6418c8175235623223acc6170f5e01dc91d88c10eb11ebe02083230d3a03a40b19635036d1d6697080408e5f03ec78f41c79e42071a1cdc0d301be3aaa0e3cbf90eb101060e380770c2e010491d88c0838f49ac03b831b008248ec3658617038e42ec307864f0f5e0e6ca6385b12cfe43e21cdc077038e42ec32987af06420ae491d804106360e6c18c86430c2e44b45e195790dbe05d439747af80ee48ec020831b038e0e6c91d8617265a0ca21cdc60f28ca44b407180c1004e0e6cb1741c78082071c6bc87af1b4e185c6858077217a48ec1c084b909da48ecb428aab23860d026d3c6171e611ebe6bc8617038e342c03b852d0f5d35e619281c780ee48ec18d80410c2e35e41c785970dc64cb410580c7063205d474881c7131135e603b923b07020c6c020861728ca4b6c42585211dd2163c90d831920aa235cb42892e9a170e2cb1f4aab95622abc3458aaa9a13035c06c901e80db01b47db4c9199da3d2a5e1c38b0a3e425a4dbc9b713992c6671281891d9d266e2e685cf13ed23be10081fd1f9923261a089888e5f0d04397486d831a062c70c46118a3e1102236c147029a3bf21a0cc911f2d0ce67ca8f0d030639c2020c07723ca48ec86983810d3a1b2c30b867709c61374020846d11de0a340ba86110cbe16e42dd85ab0682119c1e583392d2a00544cd43418b7216ec2d583cf119221b41a0899b80c202644b448ef80ee19dc26e80410d961a748f2846d0c2e434c30884e12476164c919908e8c2301cc99791f888db16d4236899a8083470c02084dd1ec1081674d8fa8808323bc102909309c601dc33b88ef0906115409b84dd21a6185c22080412af246b485e8b18808301dc18c84dd23ca16acb0890d30c2e11042718611036e03bc8ed8e670082393a477c07709c248ec30b88ef05c60ad4afe929091df01dc22e84dd21a6185c22083190f5e01dc8f285ab2c22137486986170882138c33b86110d3a1b2c0db832301de476c4778bc31ccd341e46f817497f33d4480282c320692e2eb388fb685430a8477a4a039b22171a4ffc6f122c91ae635c953093d7033c06a8e0a9337198422d8f76933306247284077a38601da4b8d0911f791ebe7e18e7120ce27ac7864387980202d45b440778c2e1ebc03b84f90a361464289838702be1bc426e838f2dee23048c383c91fbe1b2c238845f0cc2443c156832892273ec479782c31f4523061c785970422529a1c3d26b00ee146c2898387235613e49848870870f01dc3d785190a2613e41c348719d2226221c3c3c922260e1c30b84dd0692537a428c1c303d921360be818b1f11201e5398a43061229aa16ec39329d10a861508ef305363b9a0e0c12b0f1101de0e086171f664cfc8f781c100ee0e2c274816510960ca203bc2dd03821ebc27f860f26c64cfc6a286cb1eea07043d7807709fd0d7e641832880ef185c79e807685bb07043d784ff0726185c03b83492ac9070637887af09fe0e4c30786cb0c2e070423582dd07ca0fb4213835f1bfa1384920933a8aff341c68443d1ad5a342a1afc46b08de138c27086771b4e3f3c2d985e728b6041c6958099051e452c121806507a10b76235846f09c6138433b83930c1e1b2c1e4918322c23cf49b1945b020e34ac1ff828f00a2430c1af91b504c60b720e0c4e30f5e13fc0e08427036e15fc18d82e3100b536c194457f89c61ebc27f81c1084e06dc27093d5063215fc18d880705d2218c9fd93fd100a244a403c329007a244c428884d100b09ac438472f92fa26044ca826b12f5071e0e388a301b63f5a2bfcd99077a4712299c8d712f1070627184e10f5e) (ReplayFast.packedGroup 6 0x4d36adf80b0a42b085c90a8598a68b00d401c8f049f8f3f1cadd8f669f8f06040c68e2e9dfb3f1ca728efca687583c95c4efd9dfa3ec27e3cfc71f614d06a709338909b21340c28f66a677539499cc86d00d94cd624492a090db21b471c818f1dc94946787818b20a927ae4f592511c7112be228837f070a12bc32185a6a65f412c73481871f1d4cb664190c8a64b060476c531f86921a0424052f9a5c20ce296acf0d1f2a061482943d187a2357a122c5fd04894976266961d2ba538762448e1ca21f1224808502dabae13ca48cc5b312312d5e30294eb0c5d0e5e7ab900b207240941cb8ec0961b2ba458681e716ad3e1678f817f1c49379e25484a51bcd3dfe9ea92d69dff03ac77f4ed188a24be2713c4b506fa11ea709ce13030e063c7684e139c2606147134eff9eea54f20fac56d03e9127624e910e86af0cb41b8943f06ad395e8168f7f030e395a765c45109693b166b284810c8a514a57ec15d2ced207640e86ac82973b2c0a546498c86192425944a19cb63bfc7c244978942125a0a5c14b24ba0514762448995fa4b54244531d86f645e2770c149029a3b8282bc37506f2415a98dc4d909ae01f28d4c57d23512c162068b04a07b0dec1bb903ca61b35ec6b05309878213ca983c4512ba255b297cd3e108d612ca97ac37b0e11379e1c18de6a5e3034444b4f019f0e3c040c18e5ca5db11dc9754f7581d63dd277fc1831dfd40468088f88a5d7056c8f94a03a72208442f38a02a5d30ec423e5011a1aa3c0a611d01118452bc61898af0a5974b2c62652e5968e32ec6f98c7696bf101c8864b3f8cda56124ddc9bb06220c2c5af4af395e62cfa57ed2d515fa2efa96ac30d06060c4458f4b5ba5aa2d2a455cb5b11560c4457f52d9973e331c0f38c1a883b0f5c20e52d7815e581c0585165804a14e25a9c60526c62d4c8b252d5813e31ea606c69318194b362ef862ea58b07e48bc4af386220c4c57943cd886e178c1e64be78bb20a925e7c695180d2cae97392c5257a2caa5adcbe7061a2d6a59bcbcd061a2cda57ac31306222bd259fcbcf061a2cfa581cb2b124a2c0a965c92518293036344869518194b0e7db8e5f02fe3e2295cce7120a6063c7864afd86060c1c57e52b58ca21202356c6650d594ab69f3876f258949b62bd807ca22b1fd437d91b28b3b0c2c2ce50d1a14249b23fbd0d106d518f63fb94f90c792ede88a8b4a89130c2c5db42c1aaae0b0424445398bce4ab2227c539089e1902959c6530d7d4ab61a486812a591076069841d25e1492e2e7823a8abb193c2ae51218fee20a24a0c66512824fa21e3c0b1216a48bc9af83b10bc602341e34cb79966492c65b459d8b3a4482907c665241e4b128dbc6a9236d37063668dc09a3f347c6b552a7a8363582950cf031f6e05f47c4426f840609ba93fd167106a4dea934d1572829369e6d3846b18c907a60f48f96a3ff47fc829526588d6414a7bdcfff0eaa3f9a77dc46b20dd1fe602187f8872f03441cb4e539ca63bec0c18f7a866b58b4841833484130824adc470f81021c3a92ececb02963b8292ac03524aa220a92cc1fd04063fd2928c9eb019a3a7a788c05706763c422aec6470cba196c2ae4aa180f201c42244a97952e2a82921c8e12a8e2aa2631cc631ecd44ae101939e964b2c947e245858422292217cc5850b0601f20dfc1bf25dd044e9ae82f9044a044c017486990d23e5a62bd12b0c561894a644869a04e39cc78790552076220c9618868900f315c403519fa0a6589c812501784aa0c7a7fed0171d6608fc7fe491d81e618b448e51698d761adc330515faa8600948814ecd832e457a62bd16906020c3c5494be19d9a39da57bcbe115ee467a5a7c7b52d752bde5f0831106262bda58bd243169e0c4c1858b16969f2d3c1838c56a49f19b440a524b988e49164928c0e86bf4324862835ea48728a4a5d89a88db31b64154519f93820c3c4d44be1969e28a41868be08df3490c37c830f233d490e5f08bb906122bda37ccb4f0602315a000d4c100021be438f800325d948be076922ea47f033c14e947ca46f085449e82dd050548c6280906ea45f53dc9209328a0bf41ac7ab848b20bd48ae328847aa43b278c51c8309135d486609d8166a42b01e41765207a0a6480e7e1818d1ce147fe7e1818b1e1947f6aec8b1b061a2ef28fcc6930d2a273a62fca3f115626d25e0cc5f17820c2c5f351eb8206059a8f2c0752c05395658d830f1779392e106807c9c3f395470f82c31c9502e606780b8a3b703b49884ba7974e1bb28e7c7ed2681470e33c8653212546b6218842b23453eee2ed8fbaa347218c88fc62d0651322e184899e986730ccb298c8a9477279c88f8a3aa30f098c18f51818cca4aca4ddc9bb2b822df2202c37d08090b9617382e4886b10ec21a807ca2bf033c8af51758b6216e43175165a6c602bca7b808d080145867cb8e7303063c3a896cc2b124a2fd2892c92513a1447eb258a3e93c3274c49289e0a21b181449b50ff9cf208fc778485781ce215a747c0ed1d1d43b6313954702124492869ce87047e3ce2848cccf2caa334a358c6890cd21f9416886b0923f178c84842f19bb60bc410d8a4084fb181448f427784ee09f403e50cb8bc618ba84bc3ad0c5d4246943862e85cb0b9403e4fd78cf6545c7ddc5d31685354e4149075246d2ab634a8d532a05)) (q (ReplayFast.packedGroup 6 0x126c1ad93bd0b2a0ac46fa50b386ba0ae415b8123024a11ac108936f096a0d6ca338595015242ca16ec027290102ae08285010d0a1b747bf936326920c7cb6d80ab00c2140c27980a905ba0d7499a5349a38a4d0e7bf817507ba041470786cd051a1a1428082ed0dee11e299ac96921813dfe7bf8896a6670c1c1898a92a5cf1dbc9734f7fa40e3dfc0ba52ed8b6a16b4976532d80ce01949825325a50a0aea976d6930c5d3c6e3aa8f1b03d94ba63018ddea59b15c46ef457ba90215ec49e52b5a7b63662950d5012666100a930d1752bc90fce1f9860507da53243174a97895a129c46f43c5952e0f1292fc623276149661f68440a3df3fdc1bd94fca31753dc715510f828605347974ab38c064b32544ca89124a2aca84bc6cb0c06178c84b85c6a21b177c977510585020be282bc37b20ad43f61ff8504a08f080c138918b05ad3ca60a68f288dc3008c09d42ed892a3bba082c2ed0dc219742df810505fe14f429d91c700e601d42ca501180ae0ceca94953323051b8608282ed1486404437090470c96476487e50478d9a582417f85bb044a49047ba947b2b8940460828319148604149ae901105da4d8c823910d2db64b5ca778539220944369ae93632db64b5c6b683b329de14e428095e513ba0d6c2ca5047948604141769047109a03a4b77924105fe192c32f93bc9d8f496476350fda5c202c4a9d95c494e70c34539504789e6404280ac5e30d9a48bc317501194860bb496a8f2123893fce24d95e49fc718bc2f1952894870bb4a588a42966f0f748ff4a539d9e066473c4a4385da5394ae291c6872f11dc8f942ed85da2cdc082901524c60c8c192935d03ae235c5228a4314a60b4472c8f83030e40ba176cfe31fe62cdc08290152272498c1768d1701c6056c093829500520c5c19181ed05fe16cc1cb847708ea54b42cc4397a7c20e5a7f1c10506323f8c7f99263166e04149ae831703da44e40d29377020a4ae41398b37202222ac57b85ef0a2210345788597207b449c2804ff39fe60c640824ff3966e041480a8ff305da056c09391d7052a246417f4ff3a02a041459b935d24c60c5c0f69139064a3fcc81e85029fe70c9459b8ff325a940f630290a5221a1b741f286432c85405659b88969e53050c0a88f289ff718142e383e10c5d3fce281891b09e53f8e59b8d989fbb50446748d61031e347204bc09702e53b769f98d6a966f3f7402b833b020a0c6476e850321fa55cc8164af1966e0c445784fdd9fba498c89c8edd2a1a041418b9499063207b428191271efe165a7eec1051dba3dfc18b8fdd265a4ce27eed35506513dfe81686cd06320bf4a6885029ed303c485f4eff86220c4c5214edda686481a631cc631f212136950884d264a3b92758c3bd08813a6e0649607018d377e9a4862e991b0dc41bc8dde986730cc6464d938c021652691c7291b252a6e74d82031dba07fc0be8f68899f080c0ff8fdc878b2a6c56542ed81de345a082c2ed020a05d419284cf0c8a471407580b126c65b6c1e28eb10d961bcc77f86471a464a9a758c1750a0614044ee93351c3b42942c744cf820a0c940ba84cf112d348e8408488899f4f84082832505da05d407590b526c63dfc6b6802523de440c2818d230a010bb6082817505da133c322c3251b31133e1768105050202c492090b50c3209fc70e83c70c8a195c7a784cf27793876b5c8d64926f4dac27942ed820a0a0468b8619126e42d40588f7f0046178c244812700f2375cb5b9452820b387408282ed02ea49846cc4e1d820a057492f82ed126f05d444bcfc72585186630186050a0504161768619020a225c0ba91e5214a443a44bc1050c320bb4194937101e23fcc37990ca858b298c568959d151d0416162861900e2049c082802900e64f8419480f101c6225c49b86cb06361bc40f68e1d274219f42d692ea9c3b05d42798396926f140c2808e1d0d924e8433e85ad2182226244bc07100e623fc84791e4858b0bb430c8071024e0414014807311fe032c03a8175065203c407196f71fe61b2c301831b0de2489449b92ed08ca34ac2448fe3209a396c7589047058a405472b8ffb02a208b481e8896872f22941cb4ff381e245d4071807300ea140c280889b2bca177c7f9461985da4ad430c926322724ba49c35371abae05d49b8538782ea40442449377a14a1662974c2ed256a575c0ba910e8c334ad41768618a56b345c1944edf80f223fa52bca4714ae29144928a529ca7190c95a461982ea36622f4c4b7263d0bb62f482ed02ea186455586cb238a1bccadf924101624d7c32392a723b2122230cc6cb06521bcc074924125c25bbc729861925d1394e6b2935e955703a4ad145e99e4235b4729832885db05d428182ed24c63c8407495a311f64b84a3d9241004a075c55585e90d920e4c8ec86471dbe171a555d36309124b546eb8dd51d6a3e247a491af078a514c0cd86131555441628089dd0b1d348e24383d31a4613cc1de89dd294d0bb6281817506520bb485291c52db6443490a42ed865205d424492a102ba35b417641df9b2244140ef4e5382ba0bb2709ce131ca54dc6279848909414dbe1b18e30a6d755cc23a95749d8b008c8fd8ec489671a8425884b300a255f4359403b8d8a1df41c1803aa6c350bc819877ca6b343140c4530980d64c24a175355a18a4ce29a7c4711b81) (q (ReplayFast.packedGroup 6 0x3621685068013002499681a9064a06a400485ad0c8e4204b5b83831a7a5ae4544800d0b7e19749fc8d6503f20bfc58b8dcb1b92353c16d83b3155d0b6ea9d9363073e34445e8841c839f1b742c741a98352073c00680090a7614f42c7815b0b6a16b48eb862e83f3003488c82ec83b7312c4d683091469073e004853b0a7a163c9768328835335940d4800d071e0024931930483533594004853b0a7a0e3c02bd4550651003600685151c0100360e78ce7001a4a146b2400d80ae3594006969d00121974b7b80792192017619082b680af157468781a9151214240048057067614ec29e8541076600340ed87f306c2163c30b967300ba33c46df82011afd076e190800c8353002429d853d0b1e16d42d684eb2b05017602e81f903621d3c3da84210ca9017602b803900ba46443d384211acd003600485b50a7616b429e862f0b1d00261e8800903521494006806300c206da0d4c2db00ae0cec8c1800d00960f446a281a903b6219c42e885b081237aa29fc3090cf50b6e1e8800d08d606a432e853b05b6424c4b38756801b003400487232d5200240b08db3001b37f41e88009001a0f44004852102c616d42d6862f2d4206da1e8c6470c9e0b6c35f42ed9e2213ca16dc3230011076e004851b1bf5002616d81db0cba5b340048063003e049c16d930103b600240d487568013002427182db03b600241c78d1c85b7076c194422d8d2e5ac20edc6bd0011073e2898e0080135aa46b2815d05b637f46b2815d00120e34a078da1008e076c3238d3d1b6a29ec0d481cf045a14ec29e92010c2e217c2d690810b7e197417f8057007221641718975235a4f840738d430aba15fc646915107a247c2116c057007237346a782ed19e635f46d48d9506f208b402387c0839f45f401182e323f500266b2886b2daa14f42a093dd1a1a040c0ed96c91c0a4fe402b833b0b7a16b41e58009035214ec2a0853f13de289443389a91afe371401781cf046601fc6748cfb029e3352557c057067616f42d683cb13de2c5c6e2486b80124fe42df865d28262aba42fcce31abe035c67446c1895604e2004d6a900120bac20381a90a7616b429e838d1a7a085c9008f5d086e25bc43596e110be217442d869706a60e443604c8d991a015a004c6470c9e002435f4cf180ae00e438191910e22359c6a6949319d107e66ad81f91ab9335654481a90d56015c01c870322f21c446f4947919f500260048a890a120b8c0ed86ab00ae00e429e854127c2343c2ae93dd06c233546b48d5b258a357266ac1a90d56015c01c81b123221d348c2919b1b0a07e46ce42ed9ac2053c6e640098a1200242da853b0b5a14f466a966b29ca18bc176920099ab1aac2848d7100ae355c6fb455d99e21572544c05706ee0de46f4400980ae37dc1bc81a90d56015c6fb8def1a620024681465b84e62642176c38306de06a43558df71bca34c466a8d4883530bb432d81a902c6475c32d81a902c60bb454480ef036d2a262da85ad0c5e06a432d82ed0a7614f493196968353196c5448cfd151235dcb6d8d1b223222546bb96db1a3606a4a72838083532a246bb96db281239d4544865b02be35dc176846b01da14f429f962d00ae00e49f081270a0213fc687801f0046528402083ed007a02b40fb857f12360e7c5658de11ad606a4a2b4a899aee3f7454494e11a3d33f62358dd11ad6063467e4d779c02196c6bb8d7b08d6481a6bdc65b05da015c19d846b2c52460c9108d449aef3f7432d86bd1e56196c17684ff26c635124bbc211056d196e32786470d7e25dc32786470d7e359432d8d3985c6431232dd6a90766196c68dcd1b1ad52abe17f8b171ba9196e6b2815d1a6e015c19d85b50cb616b41718ec523962aba69bc3bd01da505442749779a6e01d403080f112ed34de176864f0c8e568c35f4d1f9dba404468f4d1d890a5a62176c2ed1c0115766b481451a6d0d8602380451a710bb6176851306c10bb632786470d7e0bb40ae855d0cf2432232acd9b03f2360a176c65505da3f7232ac6550a2637f232ac6550abb16fc2ae865d05fd19561768655011245f42da85ad29ca18bcb5091c68abb193c323855d1bfa145428986bf09d6359468e80eb0cf2501a68ec5b50b5a18bcb5080b0955f16d42d6862f2d4242d2544d2a7283635340c28d1c94f707fc0fd8d768cab193c2da853b0a7a191c29886bf071a34f48ed95ff240115761768175076735ec9868ce9030e35321b0c65509ba1572176c51b0c8e193c19186be855702ac082868505561b34942886f11c10aae0559285055621340849550855705d49428d98815704147bf80ab0c060bb4155828d05fe582404591cb20290aae7bf80ab0c061b2c15580eb0162178ca9a42ab9efe02ac17681050d0a1b7430186cb065229ec352845125620ab48e284f307664d7c1e0808b055655841b04a7b94f602ac30190cb14f602ac7bf936305da041434286dd01624cfc18d80af004a489427981292d162c5cb238a6094f702ac7bf82ed2db64712176c60329ca54cc7f142ab8d0a0bb477782ab269527760758f7501610d6e5578a8914f502ae9a18f7f020a1a1405586cd051a0bfc9b185bb0b8a48bc280850321825792055d3491efe041405586c90c9a195c32c8f4f0a0613cc93483bd078242cc16f82e106b641fc1fb968e86b7195c34289dd1b16) (ReplayFast.packedGroup 6 0x98a348c1930aee16043e4831727222bd4aca81d118f62fd46388b81215246ca0e8caf503a21e5441490750d211e5690f91b317a51a4689486910bfa2e5a0e8c5d90d8633646638cbf17ba2d2c5cf92d903a21e548d985f904323f241d087fe8f9316043dac67905c654541e8937c8da34b2c666468b943e250451144178cca2fac40a8c5283c7313c0f1830b2241068e3329373105e1f3441887dd0b9a1a2c3688f172aba555c02381fb082e068a0f1d37b06260c2c58e41938326332c0c98a1d03c6064c664866518ea17642978ac104e6313418586d31052428494c8c148f4f33243328d5323c1064e0f181931442266c50f89ed0cca4dcc41887dd0dda288c29784f92aa627f2376ca1f0cca20544e845ed825644dc79642c18cca4dcc41787cd0d8617b416086d08b6b2ffc9d28c128abb593c5454241a532306a11dc64b0ca63b4477741a382a24bd20c9c1e30a5e064c63c8ccf0b9e068c27b84f519a6325c9f4823b107d068e6678ac50a5e329c2ae90f719a64fa441d88410e8a42442f78c790b9e2b140d181690b6a4f6c42c41a3994e2b1463c8317173a306409581a3048216d49ed8f1e848302cca869137041225c478a8d471e9609041d090788abb13e464b831b063230645ce8c5102560a2c05a816b2c750a969ed85b4832714bc0f185cd032613dc27a82a7054a15748c0880f189d15760ba855d18a6559c7c742a79586250456342a5854e0a922aecc7b08163262152c3170aba0a947778d990d0219768f280b0854b4a14152455d862e1b34a8682fb23ee08242ae93392c8a5714988455d8012114423b92850cc22e2c78a86a706221fdc5b042a78012173418b86f7152e54543f9820923ee25c478a92d9230231dc2058c9483271734297819309f20c640ba826915862a6455386650722102c9b98fbd1f1e20c40bf940c84d309a418d85b527b60a9674d8e9084d34bdc09d8858832717340c982690bde0a945618a8b061652b2152c1750b6a4f6c3da426982ea2b1c63d8c532ace3e3c7c583a50aba38ba0c9c1930b9a1aec1899181168d064e6688ac7195219949b9882910661d0439f826917ba0c4415293db032605a47488c1b016648840958f8503410a9656385b519522b1c89b8c1b025654a458c4193822a2d6c0c9426998f632a4563826909ce1fcc60d83dd0f4d09a697b84e70cb9078e0f18a1d04d214bc3eb86511c92332c60a8b4d18ea2b045eb8c4d0bb219b40b5892284d3287413486a108c60a9c33b8f2b0f92057442f82a5251e30545f2926f0d2a2b0462693f519250a9608a8ce11912176415242698a5e118c1538ccd27b60454134827302ea2162134cad7182a2d34134869f252e58d45f2926f059a31d45f38bd684d333045608c4d2252422494c41e384d2118c0f182a78cee1b2c34e88671199078e13484630cee142429782a703c6121c3508f2b10ce24e46ba8df11ab203748d292851a95078e9ed89890a0e078c0ba8e911fee48841fb886b0bde288437689df107622a480b8381137d21ae0ba89f9142a27a43bd9567074a3e2a0f1c50713124f6c51185ef144254544358e9129fa47bc7fb922107ee428c18b86ed1372082441e883b1e6e1e1437d93730c6e283443089d1242e45740a781e290d74f6c08192cf141a27b43d389d0854f09a42318677054e1a84795815d10be05d44338d751ab206046eb4867801205749119168854b3cac166928f17662f041528bdc90bf002436688df23e5217660c8cc5252a2e7242dce1b1e4e0e9479242a784d24f6c153817510b22b1c3da8ac490b33a4491088968f6b05d435d8fc7061648847488a8a854f09a49ed84630cee1aac28487b50206543496791591a721afc34f82a72bf6216c56388591589216e3ec8e0512e2599c78a8f2903fa4c74b2e4859aa1a4f6c35d83130622597400485ef0d9a1aac18b82fb0dda0824330883b0d3e1bec9ba8a4b12e23c541bd87f705c62244b3347f7975a079c5ea47b5a7b61f043da8ac68fe738d444b47b58f6a2b123e0ce9126c6225a3dac6bb1f8e0c449108e351d2229b23d3c12b19211d5e35d853d937e0c144ef434797c23b8a134c0090cee14f429787d70ca2262432b963510de085c22a86ab0a12132c0ba950d039a4b3c8ac8e0506420c5c17590db01ea26e4104945f21fe09a4869836f068d132e0a58ff729fa132c3ea87290eae0464990872e8eaf3b9476c81951d9d19ee00480e51fa914f629e87d70012115432886570cee58d4297867b10de197456285cd26f620c43ee8ac727262a64aa98aa68a7b14bc3eb86510cae19dc77796350a7a115433d86bb158a197632e92cf26711aee9bd882920ea441c88b8bce8cf721b4764884c8cbb36649108e908cab0c44956464f8afe3192326d0bd1d21191e78e8e2302fe3cb22dfca7515b60b4454245bd8d1228422dacd990abb48842ae45ad8c964aca2c8cab11572299c541856115a915fe91085410681157674885418272555409d453d80121aec437403b80763caa29dc5910fed05f60be947c89cf56ac45a44af871612ba17bc28b05ed0b660a182d8898f054477040438086139a210cf3d231110762439520816f033c05b43d1898e07721d9c37512590d865fc91c48677193480742ed83163a8a16dc5db11d50b660fe82d883f319dc60541a993c232ca004c0091bf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e15d8a210012077446686cb011611cc297886f0d3a38ec319846108ea0aec064858103462dfa064c5bd02ea4e4c944831b052e03244984633863207722dec5cd0bb227ca265d125143d077626581dd0576288c20f8d148b6b0cdc51044cb81160aec265852f09ea18ec0e489ed143a27f42058df089970aec510852f01160aec23a847303ba132c2bb81a30ffe141a265c4751446068c3ab8a1c83bb0aec0ee841f14410cde2de8a1d0b6a20ec88341dd8a5e0aec045847308c21b340ee84750c760cdc28480090d561b344c484cb2c2621bc09d831700f201c474b85ad005651642f5c8bd05fd0cde19b852e8b6b1bec50f927113d90fce5118a210dda287219bc0090d2216d488e86cd011611cc23082bb062e0bec17e86610d0e0fcc27a84ad095238c42f590f7271a0cdc51087a70c650cde51f89f9141626d41fc83368bd7002488e89210d9a18542f585c687e711cc23083f30cb6288c3768a208d23022c15d86910cb6002436682fb1c761a1c35b87b48faf267409589a48f6b266c194826510fa288a2dad11d0b6a022a3d3c3f9230116d623a85b48f2b2ad453e8abf15820b0456141e39992078c60b47739dfe29cc52a4345868a076231dc46108e6077428342bb81160aeca94808b08ea4ce21f9c50707e618ea348c5810c7503260648e9087e7002436685df0ae20fcc84186a92bca19842e28293129918ee88e938c8c672d1c59f8bd88b6b513c70742bb88ea21320eec00909ea1a84795886f206612d20e8c7a718e9068e33c82e30ca6349415d4193982e23cc60381a30b69022e0ee8a2103ba26240ee89ed03ba022c0c981d10632092650f866513be269c91a89d083a3176429784f90b0215dcaf5831925120c6c29e81d11062458c4db8a1b141a27445c28249137107760ee8633158909a6aa58c5083bb077404581930a5e13e4af5831902ea09a454c45a380121b2c4ff41dd81160c6431981dc82970c4c0a541dd81160c6c0ee852f0b46297c56186650b3a2a2a31cc21d0432291a319c08b032614bcaf5831902ea13e413441dd83ba022a2d1c4f9154d077618c928902ea0772045c08b0a5d0cde4cb85df0ae2452451b89db137214dc0f382190ee5022e0458a210326022c19b841e8a83288c50f866513fa4f9c41d86fb23c227b220fca2307f2460450f43f98bb617644d043378cee072419b84510d4250bc4338f2a866f1e5400481c90cee0cdc22886a1285e4e8c79543378012141c30285810aee07243da8317066e288c4ad87d70fee16b4194862905fe0fe42e28be3143507468d986d30cda270a045c08b0d22064c29784f503a2107c56283131495107e5638ac5158608269568aa683a314bc87b84f503a208242a08ccf0d12325c5a48c79060e17741c8841e8a830c4c31d866516622c8c9f3876f23c108261048ccf0d1231e464b85fb07222d242ee909d083f3144b2c82190dd620fcb2887df197a15c4662420984124ab4595882920ea1f945ff420998ee08248a485df192a17ec5a38cbb0a6a46cc4189541062e313a104c5d9192a17ec1c88b9b168e0864104967b0c6218cc83d4209906220a484290750c721baa0e8c52f03a213d44558cd30626107c59c8e35062e1bdc1468ae917e22c34a8f80b51d26063470341d1a1ee13d46688cd30cca326463d85d907221b4c418882921422d2c0e88b9f062e15020e8c2192ca21f7c92d414b8616291a045c6910326052c0ba852f0a0e082429781d1212202bc045855d8aba2b0a057c31306162c52045c5070c0a168c91080af2a76560c44c808b0eba461a2d1c5a302d62c5462785db2301168e5958e2f1f163e3c41483a520ea42842d18c2a83a3334c20f81d1105242845a5854198a649ec60d41d1a36607445a185dd1901107e1898b208413177c2b88f5d0b06258c10481dd89120772104d2f7024a0b8490c41dd909a4b5c96141d18da646cc3328cda8297074456281930d2208240ee880f03a214bc28383d30c2e1424419917527222164910854125ae02c47548c7f2bca3a044ae8eeb029656fc54d875d06ee39ec20f483383261a4410481dd101e0744a9d91cd10b107760e881930d220824297952910660824a8681dd10b331e465e8bdb1be62d220e8c69103260744104880f10b20ca4adf8afd23792166a9d8896901f0a3417f951507a2017448c420980121b3429785070c0a177c2b886810aaa0fcc2c182092a2a54b2104c6810d9a4bdc14681d5236e3f420e8c6cd032614bc28386912a1a4474a94880f10660c5c004852f2a1a077442c86cd0a0e181489b820903a221747ae88d30af2121419091ea90bb17248c092e517b121665a58c7b197e37cc5ee41d183a231cc5fa8c712be22e02419c0092a1a141c97b809722b20f44af28e0f08c6341c2b486a8901f002430285df0ae21a04a9683f329024bdc7e846918326072434886a12c6a19dc2288867285d1a460c986910a5e1e5628386770aee1e543ff45918b222b72348c1930d2215dc18b8cd3175221723fbc0090392057435b945a866f18142bb950d223a1fdc86287d708aa0cdc8ac94812bc91fde0fc9481020645647e84691832614bc28386910fee19dc2bb87ff863e072413d83290b161adc4318c6719851fde29787950a0d1f2609281668f2b181417181f90b1604944b0848512320c7c66180bd2186) (ReplayFast.packedGroup 6 0x14dc2fb821d0bb20e4471483a283c7082415381930076022c28a826b03c6145418d923b143e0cdc4dc41e38a2a48ec365869d2726078c12084390866218c15d849884d70c6c91d826b058247741a08995131e25fc4c889931c8625ea160d23b04b223044ca898f12fe26444c382c1132509ae9c9928923ba0d044ca8991130225ec135897c848357dc1204337943628744e88e4314410aee1b386d100564822153c20902e90a9688e892084130c6401d41dd911e26220c9c1dd0326022c28a803b06360a9421f95eb063210dc0588ac502ea477410442a58a2a0c6c8ee923b063205d45628341250a0a941de8d98854b57dc1a09285048204e4321930684834a1409c8133095e48120f1c917027256ac4a293ee83bb064c045851500760c6c8ee81dd03c610fcaf58319086e02c41208ac30cca2a9c54c8a8b0b3a297a120c17504134ad41a041e389d6145418d923b2bee477418c817503c61a9422c913d06fe463a0f1c13906821e520eec1930116145401d923b251253ec18c817503ba10e42198863116e19d48df832883bb1454a7d869d0d9657dc46683971a6e36620c9c08b0a2a00ec91d831b0632064c6628c1918a22b145ce954b11f9064e01d808b0a2a0c640ba82592726108c216923b054a1e5201dc1931442064c045803b0a2a108c21c83bd158a3f14739817f0ead00ee0ee803b03c6064c0458407158a31e464b8391199e1a2484886ef016a59620eec2090076078c0c9808b080e10b4ae68c791996173caee880920ea077201dc08b04121454275803b0ce610c434842098116064c6538ac50a2a3064095820909d6191a104c12b29c244dc2f68e23031a3d1a0f1c19319a50746909888e832707440458193086e10b421f81e30a2a00ec2a041e383a2022c0c9842d087e145401d82a70482078c10481e91f8a3e5c942818111824ab41ad4209854e10b419b81e91f8a3e5c9f08181118208220f1c43f00762b0c0f18c4f061605ac7c341e3885a325421b8c77066e305c0f18bd8848310dc6688c7b158e19942ec82bb18a60c2c36988292142090215dc42d193210dc63d83910bb2101c19b8bdd243e20c43dd8b5b07510a9e2288437085a05d415382bb2416431492e41d183a2022c20f8192854f0a9c0ba441f886e107c88f93ad086e10b421f85150efa16f4214842f0afe0d046cc96b3018510be5618aa70caa29b2214d4e126b10cde4ad82ba854f1b3488e832912420bf44194297a3ba098447941d1811607440c941e3a43e1dbc94541d1887a10fc8d1419389d6064c14b808b0a2a19cc21441938116145414b8673054e064c19b81d10a2a078c5538a9908e6492c4184337854e022c28a82970ce60cdc0e8441787221eec9c5433783260a9c0458515052e19cc0f18ac314fa18cc492841683c757dc19b88c1250a12bc2228d988327022c28a82970ce61144153850903c607441e984870326572460b924f17b1078e14b83d3011614543398451054e142423081a308a2121c0f18417124a064e0c98bf4866f291c8bb888e854f0a5c0458515080e31ec66682a70ce63342153c6651e2e478466388312b9a1eec5db8c98852f13ac21782a701160cdc5068a1d111628749b68297137d10be1538a2288531a2c50e42a78c9e10a4153808b15821aec188829714d910a60458a7114e610a4153c2a7158110a6539808b085e10a43278863080e58d454c8ac10d3e176482d4a738116145415294e1226e223c047817302060622152c2a5118129c6afb851514e2230494281371b32008c9814a71948e4aec4474a4781ce479a3becca9158e306c095864729c244dc5ad8e228c9f022c28a8ca9158e306c0958f59226e191e2bf864f27b6191a01dcf2b042e00ea339c6910efa3cac3398b328013002454b4621801218824eec00913b92846004925e9407002484b41df8012077a1cbc009072d02ae00480aa8557002415549ff80123fea4fcc0091405125e004849693e700249a7449d801212724f4c00925d5278600491f2938700246e043c780120f1a4dbc00922d126960048c56933700247834967801248ba4b1c0092b1d258600490ec92bb0024747494d8012341a4a0c00915c524b6004909a924700245c1490580123a22110c009044123ce0048d3e91a30024468486f801221ba1d8c009076123ae004890490af002442b48df801234aa469c0092a690f7e00483de916b0024b0948a98012551241bc009106d22460049140812b002404a446580121192436c00929a121ae00488de90bb0024a2943e380120f8a127c009049d2166004945a821f002408742b380120aca419c0092785209e00492b0901f00249b240178012005a086c00902191ffe004935e8fef00249b347f380124ca23efc009104d041e00481068f6b00248604495801212523d3c00911a5171e00485c68cc3002433047579f2e3f140c491e7250a5882368d16d231d1b1600486cd23311ade36991df105243445b746918d8a4a149b0463b89ce1f22319c08b0a2a1bdc3f994e1223a4ce494294c309610aee004843d087e237c15d85bd85be0b844b74473a3c24db43328a7088c30024217842911be0aec16f82e1164d0aee470832926fa04947254297a3860e04092803c811713ac04541dd8fca44a461293e919b9068e3688cc88193079c78a408b857618cc04582491441)) (q (ReplayFast.packedGroup 6 0x180c91d8647014e193a136c6a30c061b2c2b783330af20d946c08a1080630c64548810718961a8c00b827f0502180c05586cf06420c6c018841f0ade15c449e81251f1900c653588070061041e190831b06320c940838a5b0c72157a083c017050202ac2f6831b06320c9413695eb020e2dd4095836d03a249ac064436d86360c645ba85570bda0c9427c80a716e619341a9954706da3d32083c26d0aae42c400b86030bda0c6c18c86cb03ce403427c90b9020e313a136c557216202ac18d831904da2dec58e89e503ce0c4c7ff426d84da155c858832106360c641928b7703ce17e47fc82d1085e08642fb442f96262bb409584e71e7109b600b86030bda0c6c18c83250d9609649cb90b90556313c4dc81078aae42c4190832503ce3fe48dd8ea71e2a0b4405a928512c22ed42ef801a819300ec2954017802e0c6c3f690f8814f13dc02b9137238a277a00bc32506320c6c19080ab0192005c35186092476191c3f68c8329b6029c351860924761b3c2b786c11d22041c5778b8b2cce3c5448989710df20b0c2858f52820f551c27b826c814f56e401481330c4e3a4200bc107056e0a3c15a92850d961a8c00b841f0c1215bc1c184c3042a1a1414c923b0c8e1524a6d842f0a962e2cb338f1512260b0c7438f351e9638946768233031a0204053442f8aaa0cc432a4107883e1a8c304856f0706130c10a923b0c8e556c2a68549020e4ce421741078d0a1a8c365899b020e4a14a8c865592463a42064ca91151e19942e680c92492202a20fc207083d03261328a5b0b9a54da055c31b0632099405586430d46312c0648a9314b61b7454786391175032618c80ab0d46312c35286f10d0e190c190831b064a032414086dd163e31745be8c450432079c2fc812b0afe1da43c28701177e139c0e840c9863202ac3518c4b21620c6c19286551c3a09940648b7c8cab02ac352831b190604e2055c319015648ec37a85ab21760c6c13293a118962df45499293187d02ae05586550de64a1418c86cb048205d419291c513ba191232ac0ab064a0c6418d85ed0caa4a1433a89e70ce6191233acc8322ed19ce3f68c831fbd19568a388730caa19ccaf5803b226e47144f346738556279a32ad1470c065624239824785560902055c319063602ac62887ed214a130a055c32506320c6c1238c4b2476182432385ed01562a4c327c1751d2102ae304923b2b1211cc05589de8c8f42e407280c107ee00949e8424786360c642ab824716fa4294aeb858e848f17e40f3832106320c9412388bf0ffa1bfc31c857e848f155c858832504ca032606480b3048d17b618d8319064a0134025804f2d0217b462588af10f6032447345ed86420c6c19285ed0c8e1954035864f12111956b40864700ca019c3278909214a1652327c3091111191eb40864706120c2c4dc804f0096013444e80c910e9191e03080650caa191c32788c48cab0184032896d0c9f19f436e82828c8f08742af45f78afe1da487d88be8abf1a640f385f90afe1da487d855e8bdb0c6c19282650bee012c02685ed171621da319cf4905863ffa2fbc879009a0c940258b8a8bdb5a04025804d10a62e2c44045d7a15e484424245b5820e175a160c2c118a22d241808bda8327145c28981928b3b176c8f68763046d15fe8ca83288a83203c09d453d80824a2229bd0a5168512be01d852889331a2414688d927d111ce6ee803a88c31a8433b84510cc111664b784850c5d0906a2295d7143a269c1208461141a0c6c4dc826708c20104aeb8a1708b212f4209839f2042473c831446188c248ec27b8259063626e4aeb8a1d13fa262450b84590b9e49cc409955288c3286c4e889a72bae0c6c4dc8823143911669ea89ec888b0c644ef4433843a1a5c0f3917a885f390415c44298cbe118c15c441f8eaa30e21f9cb4500822d2a1dbc4eb07260f3427583930bc6455c7ae80eb295e137c0d98d2e87571a8433c84d912e90e8e7718e77032e3b5a1b4c3b70756171a1aac0d307ae0d521b3c1751f2e0d2eab38c5284c7246413140938a2600ea02bc34b00ae00ec289833709d611ac1b480930d9e2b1c2da83672a524ce21b3c6cf06ce2b1a1b4c31924d61b3c1f9888f244206221a5c0570076144c19b84eb08d60d2c0ba86cf06cf07a42da434b82ea49ac4608ac7012748ec3ca40578076144c02b8319066e137c275846b08b6136c242834b01260da460684b91586199440e40938632024c563434baa1a0ca498c8e0f10d61aa42b883d081270c642bf8da71445015e01d851f0a260cdc26f84eb09b605d424283670746024c1a5923b1566015a1a5cadb132e2a9454a866506161764ab386b6812749ac1a0831f24760d2c039809287470c6c563817506d349ac4604367897249ac372831f181a1b948a485c906ce35e40578ac30cca46821b3c17511810d6e93581d08127031c060802701260da20e8c1d111810d2e1c792e8866f137401d42c18d9e122429e4209885a082215dc5d90ba631c2153d2ef056d09ae3478700848301ac50f422796062c3a01dc4ed0075082627c852e83c70c1c5a3408ba682213201dc03b0116064c153820903c614548a386510c8610dc21686032bd610f491d86cb063647741208341250a04ec0118029005641cc240834b0bbe089c2e34241932a263c4c08987130a260c4bf897b0d86) (ReplayFast.packedGroup 6 0x9fc1908325021a00ec31d896f0a6109b605595d70de217b419085d70de600c401f801b002e0c6c18c832504ca201c17883f304ca175c15186cb04da56e43e1802d004a171c27f810d1a5e0e72151d5d7100e13dc08283f30ae225f44c689790546264a178c62901550a1614586c7156e2b4c5278a6f0d360b44334938506023d046dc902b0f321234320426b9d4e0b0c7434237846e2b12055c03f002e006c145831b158202ac562823724fe0bc211bc30b061225e2104c4f320cd02ae19283190de60a12018c31b0062320c018831b064217b400b801b007e02ac12c8319064a082411b863b2bae201c13591a7084a2472135c28b070d08de19285ed041200c418d8321002e006c01f80ab0c1e0c64132815f07560aac135842f04ca265414582f122ce20d41ed821d0f361d8452585db046e072c15a8930885f25e4184899487e70a2c1789167106a0f6c4298ad315aa5a3452743db94ca299cb468a4087570a2c365923b21760fec32186530dba0ae43ac880705e2459c41a83ab10a629949388a6687572b4c9388ad4806317b41928031075608260868208875700c42f6848506360c8400b801b007e02ac145832507560aac120803106360c842f68017003600fc0558325051612141d582ab04b2361a1d5c42b21760e3c3218b250dba0e1e6598acd149a0cde332853e8063096409c803f1582096402083250bda00c418d8321002e006c01f80ab0c1e0c6455a8abb158646e425e8285206e413c1618807083e401a055c2590516099434e806b0cee175c45b804115ae2944531830910a62b4429f85730cd62b3a01fc0170bda0c8419286e5007e1a740358f2b0cee42bc90885d7116e3d8c0208ccb07e60c2405542478a7e2b9201fc325007e0c649d085ab050900fe18d824704b200fc00d801704ca0a2c5ce8c97043a49e41c38766848f00fc00b801b05160c6c123860f066e2e746538ccf2bbe0eac34d954b21de1e643c2894b07b633141a69395092232d21edc28b24ea252c0f08cc50d4615ba1d5c01b066e00fc00b828b0f9e0e1e843954b22150cde19282470632183c142c6cb270227740ba8897048109ae365938113ba11ac0ba8d990481091e123926b06320c940ba864c848f17b418c832504d613fc01d853102ea091c277918b0481091e18c8175064a0c6c01f801b002e0994aa58285173a0a2c10e824722150a16273864c84d70c9418c831b04d60c6c85c8325111e44dc2f680c906323182135d0b90a1213fc0ba834124d64fb459242478f361e643b5878524f2323c64f8bcd025609aa086c4df09b6121201fc017007e0c2440f403f86360c64192810d04b242e47db8eb5032e00fa086c31b064a3edc0558d271f1206547a480e50dc20302055cfb72a3a3e2489b8b8a807f05d47c4401b802e0c8418d8265003600fc5b38c17160e087433283090bb6542c8f6859d175a20a40e590a1056e0a146ed40a7901e463201fc01b002e17b4190831b064a00fc0538c15181e043419b854a814f0a0413f85810156029c7dd8baf2a162da201fc69d0036005c2f6832106360c9401f82470bae3052123c69d04ca010494486bf0cc620141c3403f8a121a7400d80170bda0c8418d8319064a096485c8247182a0f6c21784d727d600fc075889707560c2458343aba0963ad48178fb71f1210340a68ecc807f0c9418d8321002e006c34e850904b20c642f68247182a0f6c26b84d9007d091e12c90b9050209fc2c083ab26363eec4028246885f0c6c12c90b90642142434e801b002e0c9430b83db09ae4cac9f58a7d171625c41848b0487b7099494486bf0cc64fb41c38a7f16d230049558bae870f469c18292ff0be62d72123c6cf2722091c1c38309234d0e1e575950b15c1091e53f8b09070e30745d786f91d41006e1ed85ed064a091c60c86030035091e19283db085e091c60c43db87b610be0358c1887b70f6ca228c188063096427c803087b7303c60a801706360c94132842f0b42166c2cf85cb08e609642aa8b6d1506301461180b524f21db41ed4555a14a3042239cc15064a0c6c00b842f0b96010423990a50aaa30846018b6b1502302485c80b5238111ce60a83250636005c21785d1161510be60a8265085e11cc60c855584b201048528c211502302425e8fbf034e0902239cc1508e642946018b6b150217fc05a840d178d11ce60a8b6d15063014611821d0be649e4884861e885f305c60a8b6704ca17cc30e880d10121f343b28a7d04ca169410e9279180e09645ff40178632005c5f542478dba190c12391468157160405541c18d7e198c97f40318082032200dc6dd2b12190c239401786420c6c18c80170062006c21781c08a972014298442f885e42e42a581079e56041a2a5ca8f16f22c6c5de9577187910be12c8c4d020f1a7408341c1802e01acb34410d89aa0102083c0412c65006e00b928900620c6400d929f0082313200dc01706424a24018831b042a1524a6d86cb021a0c6419281070572006c142857318963cac0208a8f16f207046214107a5123cac083436da47618244464107808211bc5478c55188611ac1e4812b13c630c40d3885a81574a247c6815f12e9029e272803b100a24ca018c5ed002e0c8434e85d6802f17b418d8319064a02ac00b81071896029c0184333a50a3a42053d23b014e0aac4ef40a78d46))) (q (q (ReplayFast.packedGroup 6 0x18c28c96dd0d560b643c687291dce39e40c2c46b1d810526031801f27c9030e1bd81510e09010e0ad80e9036e13ac760400181863eac0a48f3f079a000402190e51ef20c8c8098143204e038c0228db72272345cb77936306b2406477c90211ca2407c684837b24aa3b1c7e989268087409c81280c31f56052479f81851df204fca8683cd24c605d4021901d04b603c4a7096f329da568c72890211d56404c47080cd06ea0cdc0eb8fda84b7030c7d58175203e096c18b93c484b7010c80e837301863eac0a48f3f030a3be409f950d079a498c0ba80451b6e0e6c191949916520bec80988e1203211840f68a43058a3fd20c2c043203a030c7d581491e7e2804458847508d6407c80d902118520eac6f64043a04a030c7d581491e7e0f34a4c8b2924c65434243849b0952129480c832320420e1c80981ed028a3be47fa8ec7053a0b0c6dd8f308003406481383cd01863eac0c28ef91e42394402190251a2e038c0ad91d7030e3de423b84630922408480f837b1d56032c93181491e7e051402281752a2a0c5c42f86f10fd607b428190131fea3b1c1e982c30001010e1e680c31f56061477c8f211ca2345c0718eab01021244810815b23ae407c1bd803302923cfc0a2898b0a66010c812825b05623b1c0de84d70e3a1c44a3c84752035096e0618fab079a056c93188fe830b030c7d583cd092240840a48f3f20320614728818f1316096c14e83232025096e08a897d19ca470c25e8992830b030c7d583cd1556404c80c829d01d2045412d82b512fa471c0c28f7884b7030c7d583cd1556404c0a48f3f0922406426c82c31fea36dc15f87550c1a15ac18b831b04b61afc6bc8185204a3de43ff947e89b303e40968d230e69135e040944d11c6407411e81f48923030c7d583cd02c640940db80e91ca211ac77c8491031e4062248c0c31f56052479f8163079a44e47ce81b701d239440718eab23ae407c2489013203214cc14e8bdf135638247fa88851321124606183231f550f6e6a094288203040490440c387b6030c4c443db89220f6c728449189223de40c0901887eb15941fa933689230f7477c818b203112366a0931688e7121c7cd44698e521d2c7ec442f82824bca1edc18d20310d661f6885682930f340a4901f01e223ea0a4d4b91ef24a1477c8155034a0f3480c87eb2026052444187270f6204cc96f8029090e409c255849f203a4084024837524c606dc89c80cb01c60f6c92a835929123b1a1edc3d31852409c08884ab2a490f368128469079a3cfc02684b907b600ea1e6d025079a407c28a9026879b10bc810837b08e63aac1e68fab01864094284803b00a24074245877715f110be217902488e70f34812804b085e00ea234d021085f144c81343f380f607dc1b2832b1eb50f6e28b9026879b409c28b902487570e7c1d2947f1ca10e1e4a6960e86d7267c4da40c3834a030c76a90db06d64d8c458899886d740940d280c321b60f6c06181a51daa436c4588ef90756069406190db1daa3cfc81394ed203e023c1c3836b01f24c84394874b03621424285902102ca1af45778467203a51c480d43ab8186069486d83f3079a404c0d280c31daa436c1f98f3f204e53b480f83ab011e0e1c025804506d6142c810902508d63be4921901917be1cb4993914f1fb64f5c76343f380660f6e9b18e50879b030c79f9027034a436c76a808f070e0dac80994ed203e0eac0228e851fb646447e98ec687570dec1b983772042407480d839d87ee126c88940c3a04e030c0d292090651030e1ce9021034a008c07b81010212228c7bc81971d560e1c06183ed07ee407c80e850b00920eac9d681391df2408403880c104be3b1ca2343aba0420dec0808ef901ee0eaa061c1091ef2065c75581a50202228c77c80f700460e7481080c300e2039c80f850b06f604e41d5c48728690e764399026870f032c06e80c307da407a1b5c141028e3cfc9428ef8866f03e4993829f2c190bc610b893c858b0a740fe90ac854711a422d85a2850b30d4784426daa9a1b7211bc60b224e171c1058850815706d40d9807c806318b4298401b803600c421b81c901561a8435a823704da141c29742378bc61814469891a815708dc26e8451015508de275823684db00c40d980e90b161634b5e42378bc610dc2bb84dd0a4e2044461843709ba149c00d8506815700c40e486772c6a219c9de403f809a3a42018c43709d60f348ba8017086e13ac26e85270bc6552401888950a0d00c626e87f11a5d006e30195ff002f00fc00d80170bda0c8418d8319064a099401880ab247642c411b82a304da3cac8a185ab27420a12151d23b04ca53ecaeb8285900e0fca136d23b04ca320c3f6813906d609b4466944501920a14403804110a6298a136c7ed190648ec9f582a30d3a01ac33b86bf100e010431982c4846f02ac91d803f0036005c190831b04da3cac8a185ab254a099411b83f284db09b4055923b006200fc00d80170bda0c6c1928265066e511417880c8866f48ec1328c830fda4fac151806b25120bc60208a6315a2294435c8ad6854748ec2748b25159629845268823159109b6055923b007e006c00b831b06320994a7d95d707e610bc0a58a9e815700fc00b801b051617b419083250de202ac2eb95d704da13dc1558979132a0cdc4c9426d84da02ac2f6803109fe) (ReplayFast.packedGroup 6 0x17bc0d48683214a4f5415386e7107e1f746389389195d0a9e11d8317074201ba11dc1a900de575c6608c15042b1e1c96941a9858a085485282a70d9219f422886a70cc21bdcaeb944500d60c641af953908f63bbc11d81a906c6140a1afd0a52bae01ac95742c5854e1bdc85295d7288a01ac90a82c506510a9e85293d52bae511403783192a2a0d7c14683171c6a14d428082a706fa0ac4337847e86fb0adc194926303b10a9e1468321054d0d7e18b93d5214a5454a2293a10b5616cc1be9529063216c4aeb806b0b96130c328850106be10147d9933f22fe57e2202d3d5031224d403284051649172e85294452bae01ac162437da7aa575ca22806b0b320c5c17f8653052a4f441be84c310964f4c49a44c3a7a248541c184c3065114d614682b92b4e383a23fc06b168e2d0c1d08b4488a712f459d43a1a7d220fc3f786890a6a172c9bc937f279651149ea8e8b08260e845c9907d1681098e23f845308f902f62eb8431017a330c8618262822f05d408b46b1907e4fa225ac67709fe11442688f2b0aee21bc25a86791bcd1a66535892514d11a5e2f987e28c9f015c29844598af21804327807308b11976183809f0cba397a348c65b12311a3e8b188be8ceb0c6451146738482288a334c6690d12566a073c5bb0b66039c3ef461d8502175a20ac4dd0d3e15f430e9634874f0e7c20983a709e658aa001c00308290436001810c8127000c04940c980060322055c00301550e6e001839a895f000c25741938006064a2dec0030b791166001845880af000c02b403b800600ea331c0032209196e0018dd88bd3000c2f44655800646a2327c00324d9044e001811285f3000c17c42e580060b9221ac00308691936001896084ef000c13b464980062aa2323c00323691906001914a8c77000c72246398006378a319c003164d18a600187f08c43000c487461d80062e3a306c00311a117de00186b28bdb000c48845e1800652322eec003109d06ee00181ba8baf000c4ba45a5800625ca2d1c00312dd1686001896a8b3f000c4b4459d8006524201ec0030079166e001895e8b33000c4ad455f8006454a2aec00312b109d600182748aab000c4ab44e58006254a25bc00309c9121600184848933000c4a1408b800612da03ec00321b900be001802e80c7000c03e40618006218a026c00308ea048c71e404b9ea63cbc2858f50807f140c258401f811647fa001c87f1252000a00ec1170a01000e0318061000606dc01f40038932000c28b801f003a012c02681731149000e00e801f02e6000a2a5c51b0a4241ba29fc6a910d514ce30185c68a5f41b48709060888f111c373444987a61122289c23f000113663038262801f1ccc385800f0261135e81a83d72061127681e85028007012c02680031eb2066c7cb4499925200fe025803e892326dcb3b44658bce54ba226caeb06122ec220ac51701250f36258864908a2575491443c5829a036c3c04117a70213c4aeb806b022e09040328a1f143a288c9f4883f0fba4e244f64117878a0f340358117196d0f161e6806b078a4e042788117034e1054226834b18a611945c38b2e88cb224c5a5444d8bde5904288883b0826421c1139095185510561e6806b2bae045c0d143cd80d604141e295d7270213c408b84fb04fa57cc0d383cd089a05ac1628f66879b4e04aeb84f109f6110420743c5abae4e04278811713120f3427d8441078a103e7c7904b265e06049708fbc879b01ac2ae8ac68757038c68b411786320f3414683ab09e201acaeb806f020a019432d9641107e1f749c489f51396045c4de43cd8cfa4b221d5c67d297e221c33e86c90ca60a4c9ea921b07564a1424e84511c4d0eae33e86db0bc2221c28184510c7e44c408284b900de0c5cabf8ba700ca26e441f87dd075627544e286b119910eae2f29389134106a64e196e680cb01ac1208a2b035201ac9ea89ef135217741208a2b1966575c85289d3144e2894032849913810e8e7a381951f690e6e36485e1106d0b661a092850745096e7b28f870316063476b8e2d250a096a13ec27d029257cc9dd82c5a272498c2cc427d82920c640ba88972be64eec9ea865c84b74d8c1a04149863204140ba8c60814f029c251926a815b1344020409d851a3a32033c4610a01019603587e7196501461578464809f0554021d28502660a4415c4021871a01c43e2862115423a0c1f585c68023190c9154003913e000c75780111d3e382c75a818d0642000411788488023000c1918eae800700840018e79009a3a1c033804f04d63cc40a18ea703fa36ea001c09d00ce013c026826b1d4e07f4743814300a23ae4030801d0fb202b4032839f02921cec3d6813100060044382833d00863adc74f949b1f4d0526010804f009a09ac75381fd1d0e050ca1b409d8042013c026826b1d4e07f474380511d721f64705803300ca58dc42a809d111101961b883751d6e11bc75e40218042019414c825b05320522033c063003e019c14c93e300ce0a640108065053e096e0eb8ea480cf013474380511d723b0c2458ebd090e013c753806300ce096c13e879105b21aac27485131d8109f60288eb91d760dcc027804d04d621147438ec309163af475381fd02861f64456914f1d3e146c47c840f08361054476890304fa23a212dc04f009a3a1c0288eb91d86122c75e84871d4e)) (q (ReplayFast.packedGroup 6 0xb7403e91371f6e03ec2848873234e414c6eb8f89032e3ad416d832885bb109c4c440fb90e6109c22a409ba05e080404d407d9f6e111c2138487093e12ac8279045029e01241ba92851e0600d425180fb1cbe01f48c9870881370b747f3407da09e0dd40248dd70a12469c829809b05b6247475a839f076a529482087130f4a01f204dcfb7209e469c8178f03029e000404d820312aa53b439693151f1103ee251902f250a3c0c01a849f209e12ac822837500923edc0a78447084e03ec28491a72802414c75a83bd29c23e240cb8e7f123a406207dcf03209e0dd4243943501ee03ec9678f888947127c2138fb70946469c9058f891312065c9048eb500465252251c427093e1156829803b142d11268d396db20a5111e06e80d5019e412c72f94011d69109e942884d1f324ce220bc6ab053204121d3c37b03f24c4c825409b9d6a3edc8178001082e065c5c590551f12026c7ff823f021250ec82780331d6a1f641018fb7029a036c8bb8faf00f201c48228375074e47c43fc8509234e185c224409b821250ec8278fb70002020404d80330406036c8bb8faf208a241c1d387130a12469ca5280a1073e235c67795e121b1105e040809b0002053406d81ab016e1d2c11e823f0e223ffc050875511ad0e8606e80cf20a6412ca0e8eb485cb1264ab242dda05e07f466b8ffe857f01243ec942320890acea378eb484171534b3941f986ea0de482283312081043e2b581bd057e082c6eb80f7021e203c7c48f4903f211543308c6d263252142ab882d209e41141d08161032a3eda0fccdd70ad61154159413d974a4c52054c2df28160ada03ec32d06e20cf2010c3930d020d2489f807d0042195c240838f015255cc212858116a64d8c09e95e5216a126c16e40a980fa1a041a480210cae12041c786cb0b6e179c9e7913f0726165ca1784e3084e018cab880e10a021002010c021015201e403885e70d020d249e784170b2e0b9403e84e303f1105eab9924110d90086054807100f201f420b85e70d020d249e7913f211e0e4c6c8853903be21b401286130b2e42d42719571263e0084223950d0bee3192223c9890ca201c403c8e970bee0742054c07d0bce1a041a493cf227e423c213957126c602a46c883430a72130c4368025216a1b8ca1794810a020ff2054c3490bce1a049e784272ae24d8c03e913f211e0e4c0ea844701520e0c2d383fd07fe183c28040a98692179c34093cf084e55c403e913f00c602a42f486bd0279109e1c6842700c5111e2f3868106924f3c89f9571088e44e46aa444780fa105c223838f08524c7a223c3490bce55c434093cf2d7e0ca209ec5e72ae24d8c1c98465267e3fcc5a9407d8bce1a041a493cf00fa160cab9844705f25afc44d407d882e11ac27885e70d020d249e7908f073e128c1c68427077a01f4031813d024a054c0ad853927ae13443668d3b0c4e0b046e78d631b7a365c6e38d5119ea07f41bc884689a3423c1c685e70d020d249e7842700c604940ad807d072627e4309880489870e4c365860f13f1128e1a4908f0bce1a049e79571088e23fc89f82b1094603ac07482b10651128e9b196bd246e44e4194444780e204948b290b4882f179c3408349279e0e4c1e791551f5a03b485a838d2d7a00942cb84e32ac6049423e43d98946209a1e2c39f1a490ea60ad8062874f01241ba83c4868b00b41a243a1a62e1cf42458fce86fb1d3c69041c386620f9c9a994850ada070c2d785c685b7269492c94ff07da0eec33d429fa4c644e40aa949f24ad02660bd809884131a84228863f10d64f82032c7cb23d90156261805514421bb4032410185b63902032c209144501561048a2300aa137433b8065073e185c1be829f0c7e48a435084dd1e5640cc0808eca86fb130c4fe80650b9e0df45098b7123910df64fe80650742283202ac20913fa17c4032805506fa12e426883a70752283c8e4924b107d0ea6223863123a50e9e2e7894714550df602a8209098627f4032837d07520d341d38a150d423b2c94785cf073e271c9f0936d04c6105c41843a9872217c42e783d90f7e1ef43dc86fb10120ea436b861f045e26d21d3c353146e0e9c418929d0ae628c21d3c5f11c210df602a89fd00ca0df41d0d1c9119620fa1bec37d141e14d41d0437d80aa19dc22889fd09860e442e78a17074e0df43dd9075106222e202ac4c3041228fc02a89d90a6a44d2131c4f308f908262b380ad00ca0e7c30b8209274e233431c8323007508262b380ad13fa173c10484f72aa6203487d82628413130c032839f0c2e110410442638d3a19dcb1986cb073e000c50688192c460bac50d89e10ae6098a2b3ca1f13fa01942b385f12755159e51084c3848201ac2618a1e853f0a7c0019068898727f42f880651c22130a29ac83f0fba4e22261c83f27ce288a205d2290ace3b2a14fc4410c220d7a032c40b13f901560328a28801727741f58eb0800f0114100829f1a52001c02a872d001627ea23fce251c16066471c4405941a287c33286d51052428420289d324f626a2202c82f0f9a19948ad43a1a26a273a1bec4130b9e17bc404861a86bf148c01d42c58036364caff42a788aa0a54330423ba0aa3c3c0c78e72835306a4035806f0d064f54a22823b0bde0a9c373883f0fba32cc9c48bfb190a1e1c18b8b88854f01ac03794450476) (q (ReplayFast.packedGroup 6 0x12622a802d807a3d2400c8f0301f200b428480491f6e0314036942d005a012400c91ff00064152036c02d00923edc0628509007a3d2400c8f03027e00d40228b8b032a0acc7c48d27000201b48c880491f6e00f47a481951f12036c825905517160dcc1bb9045073a4102036c1fb03fe3ffc7e98fe680930124016c02d20a901a61618252805b00b4825803d1e92006478180f9027e00d402282bf05ba01a40b193c52dd63ad40699053287a05d4a86926301de06a400084f308ce0e7c820837703da3ffc0fd92f10e0604bc46b94bd067d01a616e82bf005a412c01e8f4900323c0c07c813f006a3edc0348b8b0f8e47dc159800107ee0464822872d115a07ec0ff8f7a80d300b482582dd003201a403691ff26c63ad403e817505461402034c02d20963edc06e806885bb00b4825803d1e9200647818f8905ba3edc06e8fa085bb3e2415f802d20960064781816305ba2624b7590d485bb00f47a480191e0603e409f804503363ad4a1292db064a0c8c72f90d507ee000481780d9208a080cb5542bf807a3d2415f816305ba2ca47c4819b05e10b7616e898885e35b6475a42dd857e006478182dd1f124b5486a80e91a250b7615f8163005a412c0db80e305ba01f475a42bf805a412c01e8f4900323c0c7db80dd1f423e2415f8eb5171601f416ec175063a140215fc03d1e9200647818fb701ba08f407c813f008a0acc08c872d0e521dd43a581b104aa097c0008fff03f6580420c8270856700640aed36300d904be01a9427229e0414396948e80fb00f47a480191e0603e409f8487093604bc822873906e60d52016c02d2de23eda016c02d1f12414cb6d8e5f00fa00f47a480191e0603e409f8195023233e4393839f0e3640b40ae407d9f120064781807d25a900b6b78802c849f093c72f402d805a121c01e8f4900323c0c07c813f01b604bc39987491f6e093cb488e5e849f5384829415d87163f2c2208ef71cbe0f4c15940db807a2e2ca769054805b00640ae802d049e036c82a424f871601ac998415dade2007a06dd4ed007a3d2400c8f0301f204fc7db8b8b088e017a016d05529da00f4b798fb7171600b48294069807a3d2400c8f0301f204fc02fc469023100b600c8f0329c213cc72f839f121a3ea200cc019005a412c078815d20a500b602f80db1f12093c065801901de00040718eb501d2397c0199265209e0dec15f83d300ea0f5c8228365005a00f47a4819b00e601a4706944b047a07b47ff40698032093c0748e5f00be036c7c480cb01de00040718eb500664994827837b057e0f4c1eb9045222641041d2807506ca0cac38f87a500d10afe01e8f49033603fca24871f0e6e53cc98b81fb208a094e8618ffe849f414c00c815d9a02415206dd0530032017ca4c905480bf006406d926500be583c3429229102e00640ad805f01b64994b0786852452043ca588451036e038c82a8175070e0c640d484a90a0613cc44c9570821f148c8eb405fa0aa00640878f89049e411482984a9094a00f47a480ff01b64104932904f06f2121c00c815b1bae0e5c0ae86851336017c3da8fe70e720ab481793270196345a127cf8901b64104196803d1e9203fc932904f06f2121c00c815d00be2be439a87390e1a1ea403488f1073e0f4c204904b02f303c4acc415d803200f47a4819b1a2e038c75a410f8a2e414a00cc01924ca413a00cc0192082036e23a9052803312e47db9055088e006401e8f4902820de406d901901d605e4087902f02ba0bc42ee9045234e122c1968cf70f563e241cf9310821f00640758dd7040207f47f38fff037a094c48290d881b73edc06d81790406043c8174179897200641279055089200f47a4803907662aec822949d1715043e0ff81fb1fce3ffc158810f23f5006682a803d1e923edc0a08e5f01aa414c2358475209e41041bc82bf234e05e47c4889701fe065416e83a1003212348224019800253d400c81fb0ada3ffa00cc03d00323d221d0d05308d60afc8d3904f049e415401e8f490742122c82283e527d90e8616e8179112e283216ece5f02f23e247db803d1e92065444b80d5028211ca0bcd05308d60afc8d384752082413c72f824f20aa00f44588eb517160b7427f817913110b7601e8f4907ca52cc16e4179857e00f482a905311622e2c75a810308d6469c23a904108ee118c72f824f1bae121c16e83a1208a1ed470a8f2b020a0aac14684412a8e05e41dd83e701290e8601e834d1d9638c41c686a10556163c232844085bb0f4c1f2946f0e4a411215fc24f007a0afc1278897142d0afe4588b8b1575093e82a809320a504460548062818b0374062904a81f703541d08e5e818b035406780c51cbe3ad42119220818b375c06d80d5019e406472f8eb5244203141d783bf049d00f601e905481ef43547c4407dadb64352024c52120a500f6439807d007a012472f80d7064a406201ec03d1cbe012603e82dd20a500f6213902f209e054424f83bd1f1201f40aa803d208a12ac1d3811127b600ac07b8f032626412c09e83a520820afc04d9426807b109c817904f02a20dd40198049007a453c396849f1f124c549428f02807b127c7c48083077a109c817807d02aa080c04d901901f600f4825449fa97201f2213c32300f90ef603e92851e063e2496a90d505bb03a447b40fb8e32410203ec07d275a) (ReplayFast.packedGroup 6 0x319450b4119824a187207dc0fb0231033603580cc84a7145416d411789ee045a127c8ab18bd01a6034921c849724e44b142438d4a0db2113c45f13e5088622f89c283ff000c27941f981c63402073c5c301cd07d636682a6839f065421741c38a3e0d7a0dec5812599044e17e811283071264306416184d63aba0aec805164904fe2c08f8c827b1384271806282630c94140827f006204bc9184031896e00ec018412f86423caa08dc12f0d9e046c1878305160104be5858bef06022ec2093ca8314ee0c24522411b889a2eaa08cc9c913b20c244ce40fb81f60c2cb2640fb96020c4c5f740f7865e3e5a06cd241078d033685281ce817f192c6d740bb8582002a049ca3b19165b0203ed33314a901b65a1830706263162034c06906160c1c5ac406996360c4c62d405f8d9e201c005405984d22b1201ed3631f2a006600c8e2a804f0fbc47980e707c5006619c83231cae01a403680e302b6017c94283251a2e0c8c96d8bcb062e0c6c13080270046088409382990d0a19fc00c851b00b1006600c8143007a0166737818720a100f601e85c90696142428384871e5648a499187171da601648c0919f04d2295202cc7db00b101a607183230672056c72b92850032345c03e8093007a033428e84f509f20fdc0348375091602ec15b80bf062e17aa05fc31f042202fc2af94ab1cca31a205dc0e31a2e14240ad8127004602ec060816b062e3102066c0e30672056c01e928500320c8c68b85270c660fa425880690916084415b938115e6414204dd5e71899024e071815b00be01f446f86430dbe345c28d832309b602ac10882b7024e008c06083170912414203ec0e300be4a1400c83251a2e0c8c32586530cbe27a472491d110d6266c2d0831f06963b4c12e8261017e171c03e846f0a361494a558e650cde089a03ec5c90b3e0a64329865f10d6192c36f8509007a45c403483750916514405d918104d101b6071815b1a2e097c96d80c1004a008c09396750ca60a348e8831e80d3410c0c38e6280bf33fc0c38dd280931354259403d9cd6061c826401980323882016c38f048500660c38f448017006400580fb1f6d002e00c8dd7005a3ad406980cd01a2412c72f901920aa147482989dd0c4a002a016d3630032397c06c904b1bae41541f6851d2272215a00cc02d209e012402f904b20aa0dec284803d1e92006478180f9027e01140368487091612f4822807d0232046c14c8105013640bc04980691785026e024802d00be0c8c8d34093805a006416681fd235e16b44108ffe80fb00b4827803d1e9201b42459045090e017c825905506f60064781813f006a01146eb872d229e01f4817833703fa080c7f38fff203206f42b681f507ea082c867824b0b8d01f601e8f49008a00647818035027e00b4827805f20960dec396914f00da122c82284870092469c193800103f6094a036c02d209e012402f904b20aa0dec8d38509007a3d2400c8f0301f204fc022812f00da1c9c39887330f6e3cc426482d325b901b601e8f49008a0064781813f01f200b482780490a12017c825837b20aa04bc8d3811902360a6408286ab09921f4c3998f31059e4b7202fd05500fa00f47a480191e0603e409f806d1f6e2e2c00f805e80db0124284809b012641141bf802d209e00f47a480191e0603e409f80451bae03c47b48443073e01b424384bb22260d94a7a83f120820cac30083f3067a018c3d181610e62046c14c89f9235d01b6049904506fe026c024850901e2110c1cf807d1d6a00f47a480191e0603e409f806d1ed604640cd872d1f121c54a52824e80db01242848093208a3da4078802d209e00f47a480191e0603e409f804500da04bcad1902f040618b480c4093813601f40248509005a413c01e8f4900323c0c07c813f008a0dd42459055025e03dc0788093208204c40bc839f08064a8438682990faa041435584c8826300f47a480191e0603e409f9357073e566207bc0191e0600f47a48b8b003e3daa04dc07d007a00b48278f490136411424583d31d6a006478180f710062e2c07890550092142407c813f008a04bc049904111e21ecc3d887290fa6046408d8417099104be01a92bf0d5604ba07bc02d209e0dd4822809b87ca415203ec07d20a9024e1c2809a80fb0124284802d209e375c03e836f06f60d64825407d809200b4049904b234e01f459493c480fb038c7c493631cbe01f41c4807d00323c0c01e8f49013603e409f80450306509a04dc1f70136058403140938a12375c1c6835880fb00f47a480191e0604fc82083a502790126016904f003200f47a4804900fa415424590450126057400c8f03293a254407b4093809201f4243803d20aa024c75a8f49003204c40cd8f8929320312098c019009241540498abb01b7000c96a80c5a9624ae2049c019007a2e2c8ff8093157501f6024802d209e00f47a480191e0603e4036807d15f203141918b8a818b0064159936320aa038c95c85172b4501f6024806d005a413c01e8f4900323c0c09f8035008a1c24817802d209e00f47a480191e0604fc26287d30faa1ccc3948f31059e5402036c02d209e00f47a480191e0603e409f837b06f20dd40fc904b2082411400f865b205e01b409887350e5201f48d78ee680fb513c1dc83b5257101b601e8f491bae0b0c0e18ffe8093414c0248817142d))))) (q (q (q (ReplayFast.packedGroup 6 0x11120cfc31d033e27420b5c01b143a269c0808a1f0bde4f540b585ef0d121b9c41f87dd062e17944dc416b9442091c4d34101803628744d3815d0382288c0b5813d0202274450e9135144507069ea8a21003628744d3815d0d3a02b4b1980ad0d3a1b2c18d928905d626e44df8859061e11f43af8349143105ae4fe85f127aa28840b58a17082a137450d89d10f3e277c0e087791419070633b86a10412102a0b5d3d5144219dc2e8816b14325a0c0e08a1b06120c3c34f89df137e19e411094bc838301ac510866b0be24ee434a89d082d715ccafa8a1a820328644d3806b144219ac2f7883f10761bec46a91b28037006c0808a228037064400d410180360574461834d02020d8c50d912922361c1a080c01b076e1b940ae85012a55006e0ae801b2b12288200dc9a70bb627f40b58a230bf6057400d89bf061e423441490752392283408094ad143d040622886770c7e1a8479581c910cd006e0b589fd0bc605740808a1f00360b8c2bb8f2b143614ec50684fd105504064fe816b144617ec4d381010bb61a240e08a0d239252b441e830913be0c5c4dc89d10ac2286c2b886671431070651181c1048f277c3cf89d083830c5c37b89b913a21e1c50d416b934e0904510801903810576278815d1442288c4d3816b0383287c33289d10632067e91a89de8323005c48d416b89e228840ae8a2309d61a744d38a17063600644dc8a1d0be6099c05681c1000219e419394db250226fa0aec9d10d2a06440b5815d13be269c0cf88250dce0c3c41f89bf0fba0c5c4dc805f0bca28720cfc6cd0bde17f42fa85fb143a26e450d89fd0bc643320c8c9d1134e05ac0c889b9225e20ec37d929b0cca287a0c8c15d062e277a0b5c4f1144105762788a2113a2057418489a682bb0a2c34a863c827b15cc0104131899a14aa097c1b3036a0be2063d5130add029606386050fbd017e1718031065224ac3148019047a0c7c470828d02b60bfc8eb891880b300c41c0401980d60c6c2c08319025e0694314857700be006402c89df063215dc035831b0b0204bc0d2862900be006402c8c51073e4b8458a8313013e13cc72d405980b202944dc816b06161e5c5708b4321d24a62052c0a51b5627440b392350cd628b2052cfbb168619ac916899d02ce26b202cc0a5027a01640988b0a827b27640b38a34826301644498c1e814b26e45d1889315cd01660b38cc4803315dc18c831b00d6029400c8a8314ce2b5402c88fc803329f4052812f13120c2c314805f073e15dc18d95950b1a0c8c34e8319006201acb198a5f157e05d4279859d11fa0064b2340a580be262418c8581063601ac5bb8c5114ee2a342ec813d0cd61fd437d814b0da5017e09786290c060c6434e803100d602946288131150e178c31780f12dde19e402f4131825e0c64052858d06461a74301803102ba2fa42f181310c5d057618c806b014a314418d8b770b0215dc09e8c4b0fea1fec3fe85f903ce1bec8b586ff02ba0644617866b2cf62c3a0c8c31900d60294628831b16ee04bc314869d0c061604018891b0bc618bc20380f12dde19e40c88c3b058246ca0c8c0b521e1057622280a5825e0c8c34e86030062057405241678516087412340a582ce0a2c0c880a5043a16040358577033e27c4123c5f903ce22fc47e87890ffa066caf7419f851608740b588fd190e5b1c63e4167832202942c0806b02ce2ff45fb866b0ba648b44e54191814a087409786290c06160434e803100d606445418a79150219ac2f185d30c5e03c4b7789890cf259941448a688323029410e858100d60a2c0b38aa3153a19ac2e996651311059e09783230d3a180c018815d8bc618bc2c68131a15e10d2052c31b14be0c6c5c08131051604bc3148323034a1a7430183190b020c6c018806b0c2e178c31785770b1a162caca80f112ca5bbc4dc867902d626ec1798f3b0f3a1cfc3a28191033e035c04093912362133c052877104e104c618d8b66825f04bc0988581063231245f5806b18a20c6c5bb9115027b15dc929412f863200c4035812f07020b02098c31900620e0403582c0825f0c640358131025e059c653412f826204bc18c858106360aec0b38c0719422e44145866b2b6104c6098815d048e0a2c31b831b025e04c409e85d90da620a45b390a105ea2742123c131025e1a742c0831b02ba0aec12e8b950cd6091a12ec21d1bb6545c3cc866b091e30420aec31b00d62e7460c806b086615dc662413d97ea2e04219857718e504c609783190b020c6c035813114fa2a2c145813d154629740ae8a9c82cf1a748a381c909f613dc25a415d8cd656ba09ec06b158a0c6c2c08319026229f4545828b027a19ac55e413d8bb2545c10e8a5e82630c64018806b0702201a097c0310c06178c317843b0b160466030832880bf0c6402f4031802e09fc13d812f027a15dc08c832505020c8401881c900d614041fd80c7026209740ae825f0c3a059c89b8af71f6a3acc0cb8f8684bf49ac57b83c282bb0d6c0ae425d80d6164482a8eff131105de07c817682630974140827b039204f4097832504fe0c84018850107f6031c08c813100d64f6c12f8abb02ba057c30e425f878611ac5928af684bb09eca6d413d82620c94140827f00623d8208cc27b29b609fc190811911c207240978325050200c428081310c46277409e8175164a) (ReplayFast.packedGroup 6 0x574279403f860e002a01cc005007e014401c891901da0b843e44051800a00fc0cf8319051a00e4039891905fe45d49dd807b00a2180437b85790c5e48c403185e32a5207fc07a805902220af202cc005051a1a1436684630cc215a4b2b811e80a3001401f819f00b20a3401c891905fe4eec34286cd0b2a01d41c4838300a201742319285238e198448f86a903fe12c202ec28d00ba0af203dc03f051a001401c891905fe45d42ef82f90c5e226c44891f701ea022403d82b9057a07542a8808b1ca624b203dc28d000a00e448c83dd05fd01ce03d807301ce33aa01fc059000a00e41468685071e00fc0af845f01ce01cc05490b725d102a61468005007200fc48c82ff02064564054411f862e47da054c039007e11ac837828d000a246417f86cd11be1a1424a80a881cf018c0dd89768153141c88e935124c100fe01c838f00b20a34002891905fe45d434286cd057233ac0b2920b00c600fc99f8495092e595c18b91f703ba49447e2403f851a001401c891905fe1a14366803f015214b422d911d26a21982054c28d000a00e4675803f099a0e3c15e83f5037a0176a8a83d0807f0c5c84c80050072246418c84cd051a33ac1c782b902ca018c02c82ff007e000c02e86510a0e18142b78dde80bb0a3467582bd0d0a14fc2418459068a4c8a01fc31722ea14b4b2b84eb23ee31aa00fcb25003d00e601f8125064200fc942828d056e024414083172776001401c82ff242605fc0cf805d02ba01740ff81dc80bb5a2c50b4051a45248c201fc28d06420ae201cc663037d007e4478aba802b06347e240058d0a1b7418c8015007e0014212801e800b0c5c8ee801506320034273828d000a00e4078832311c20adc1c68211075100e60058fc51f2e06040ee4005807e005418c86850dba0a34028800505c210d400f4005807e005418c800d0d0a1b7400288e107ba5b949188329033a00e2028d263015100fe00a8319001a0014146843d0b7a032415b82110155003600685008073032489940158632001400a828d05fe00e421f843108764eec02891770a0613cc1e6403980a20a3400a82ff22ee001401c82df0152238450091d7021e10b41e6403980a20a3400a82ff22ee00142d1806306fe10ac01f401580a20a3411180150072198c0ec805c802b0a34028838d002a03c4191897700c500561468051002a02a42d14015851a014434284e5071a1a9c00a807301cd00561468223071a1a1436e8225002a001421a832928aa047c15e86211be9047e15881119a4a098a073c28d02220146028821f01ce001417e82e111c2054c0ad8329024221c2028c28d05fe1b3417088e102b60ca4028883281db0a3417f920b02a62382028c2e111c2047c04b4015802a0b9c470815b00b1007e2799230802b175c0788058800b0a34002909307160a3400282b902ca0af4107806301e200542d186850d9a13a424a83d9003e0772002c38b051a1a14366815f02d60144235821300c6168c07880ed2dbe11bc091849507b2125c9df827f05fe0c5c5f88e6f20a23f040c6800484ff171411282230c81084e1469369015105ae01c85ec80a34da402c4039842624fa01ac033006a00e470c934500a200d401b80391dda34949a2405187823c3201cc033007205ac028827f1cc211d450b8325240d09fe151816b00a200dc01c827f1fd254ec1e08fee84ff1a1407594e5055e4904a9d800b05fe476458b416b806e00e413f82b11fd20ac40b5427f84fe43149f0832315764d8c748427f806e00cc72382b10072398423a8a17064643147154051806600e41528e6104fe01445d042a580a20a8e55d93631e424f841ee8e9084ff014401980371c8e4f8479a8abb1e424d8c7cf81991d4905ae23a8fee80a309fc01980391cc20ca40b58051251e4a5c49d93db21061dea028c033007239840b5815b006e391c1578d0507121544108859500a2048c2b494a9009e1dec49d427f9e420ca2138c217058909a61da80be84bb0c5c0f64005a012408c73790510e1e07ec75f87af1eaa39bc82c8fc120ca0504002424b8d9614ca048c12101220c941b0817f82be0e3c2424121812204841928360824309fc192803102fe0aac04885310b46189421b94f70c56048471589390f4d05fe837809182fe0244192803104be06220bfc3250062097ca7281e901230244192846b00762aec018825f164a0c94018825f04965b6c7398f9702fe3f12125c93901220c94235803b157611ac08183250062097c592862b0c4a00ec125883304ba0eb4a8a82a5073613ca125c2fd04950246192803104be09ec1408091250a0742048c09104c30c9499d419d8bc6543449c810308ea4c3c24c883307950246192803104be02441a09285064a2132086c25b033a0b62048c10d04f60a04a1280c1217200940118091073624dc322410d864a043401d425f80060aaa12ecb251f2620ca124d2770629091e4708221853a26fa0e0c1c108fa082628d906e838311f493191390bc24ae2030c629033e10fc21e8060833f00ec298416b88d639c206fc0df01ae39a2080c3490bce47a41e7838d2679006e00d8a2102d619ca063d3d7018d006e0cf801b041226e200dc9a7003628740808a1f02d6288c0e0826720e108260b58a23063a0404124419f803628740808a1f0cca05ac51189a70be6067c4dc41c18612)) (q (ReplayFast.packedGroup 6 0x466314803102da10f421f811882df10b450f816d85ea18a435a819e826b099c583401393a2277c18d89b90026098c2e68487026a0c0c50f413593be098c3329235134d004e1318013063626e2009c135143a27444c48017067a277c0c8816f02da21844328a1f0cca0b84009927b134d004e095869b05161b1c3cc879d0f0a113c3a29275058e079411f82d500260df40d041919312087417b87430f321e142899274826b26244ef8509090e04d40ba8a1d067a10141828191037e0cfc83788a107ee212c82f4305860a139c4df433f837e229209ac13513be14242438a05067a101418482a6826b262405a83d30a1208f4243817509fe3b0c09a92db11810c0e29e8302867b1a7417a4337abda459c41a8843236644bc2c08a30865f087c12d8aad04890bd617a8262865b006410f82450d2a277c4dc805f137e0b044a742f585ea283400e82e31e550bd600c82f50b0228c42e989df065626e400e82e3248e00642bb8a370c0e121c018883122c6206485780bd14150cae02f8303aa1626fa17ac9df05ea0c0441d86fb248e160460843018d261baa17ad16f1076421c37d927b0b022d0c94e80ec80c3137403042f3825634d48ae411f83fa047a178c14102090b9e34280a685c3005c0004295aa6655e2094c12925b600ea113c65f052a0e54017420980724322062c00b018a06720fbc03f20dd03be02f9648815b02b49444075841201d40ad80ef036a13a2077c46b041203a4078846f079211c407782e1044e39946ff89410016235c4d08b0f061607da170c4dd08d61a74918419b9f2e3d640cd8ec285bf08bc041912a8413344c10496ee82974be48d5405b80b60a7488084c1103502a681d8e7301523d6203ec14b00f905961c7816500c50b769de81be81770e8c7c3401d803a02ea16dc01d0ee50b6600e96c28127007404940fb803a03ea08dc01d0235049e00e812680db0074036407d803a01f2167c01d1475064e00e81928583007416041db803a076a127c01d049d0b1600e8c32857f007449b42bd803a22aa15dc01d15e10ace00e8af28563007458b4069803a01a2157c01d15ed07fe00e81fe854f007449742a5803a4672151c01d16c50a5e00e8c3e84fb0074541426f803a2b62136c01d1969098e00e8a2084b700744d94245803a2762120c01d146908e600e8a08846f00744fb4225803a28e2111c01d18a1087e00e8a3e842700745b6420f803a309a0fdc01d199507de00e8b2c83e3007457341e3803a2d220eec01d145d06fe00e84f2837738dc71181951c59035e06b9196835f598c48c41a9803a2b120a2c30b001504a68ee92db0a6100f601e81288283007427a81930a1205040a3851d0a3605147cc9285257105160a394b70fb254340ba8f5720d63b04833814501a652c424392b91ce2583c01986f7064a4bd400081f703f607c4805419d966e480a0a3d1ff07ba481a0a0c01d02d6051c0c98f57033a0074243816b0326051c7ab8f9501fe00f476085091f86033ca028141035d06767ca80ff090e142428e851b20ce41ac1bd8af882d700740a3819302bb00f445241499c4a066c7174147803a064c94292d48157161c055412187261b342f3802111d608da063c681018d02a60a180a8823f01140a19028803b511400e4117874a31a2088d0eb048903b600d89a0804f009c14b409587d60252063d08f0686031a066c62f268e0d7a055c5890155027ea5c932b019101ee1c680f100c501be146932480d751ec970802524ce217202ec37b29e501660b286bd20ed01460a383da807f014400ec1a9003a4f540358059007d0076037807b035203b401f801d0d320174168806b020a00fc1cf86e500d6295c04f903b269a39ca02eca7d003b03b400e805d007e01ec960883b210e01bca848bac80bb01bc0d4801d17da0e7c076806b020a069c580809f00b900760d480ed007e1b9403d8925019a2ee4168806f17e600740ba8f810646096a066c1a900f600fc49287e510821bf4088839f03520332088c03f00f601bc0d39173012234b45af8c3681db06a401f806b27aa03b4088805900f600fc492811f00dd0446076803f248a01ea076cc4727764f54066c07b007e1b9403581a31856104c35885cf122a00fa037c07b007e06a4733403f807e03b401f806f003a000c9c0401d82ea007201fc24100de03345f5803f160d039e209840e819b0444066923b0a8601ac136858e819b0334073938109da0444037806b020a045c9dd827d02420c6c2a1839f0cba2b92090c5d500f604845a288b31581048620985f30472114c3f140cd81ce4e0427681110baa01bc03d806b0636311c5bb80cd020a045c9dd8c41189a12f42098696819b19f491d80cc822301bc08882410a6e57cc01f8c4882230904a2280e700de01ac0a4811117d6047e53e8893160d0446852944500d60524073806f18922af44598b4281cf01bc08880e727aa0904615811f214a2f24181800a823f57cc9c18537185e00fc120411180de047c6298c2b0a8601ac9c18111048213bc090411f81ce4f5408f4121820a48ec2c7411f8482002c1838b22822309049dd806b09de041413640ed80de0d9a073d3d518f502a606b822f04dd022e0f18c4e80f706a403d806b189d01ee03d806b168d01ee035803f143d01767e292e11ce501564f68055143901668968c7680a3) (q (ReplayFast.packedGroup 6 0x5444b884d001601b40758091002e099492080b1211e007c18b82ff01260a346b6407d864a005444b8087109a0244005817b062e0ccc03e406d864a005444b8087109a024400583211e564f6c74882db00da05ec18b807c80db049415b81a10c8d007e16c806901164de40364015802a002c192801f0326067200fc015064a032477d8260802b0c9499d8d27002e0c9404a850100160674942846b003e538400a8e72812b05d41928321002e349c1ee80970016480c23581030d9a4a1404a8f5f29ae12c204ac1ff02e6140c1dd8094812f002c901846b020605d436682fb250a007c04b81ff08ea11dc28192870f6a0ffa0c0c00b06420c947d881b71dfa40e40c0818d1f06396494294e108d607045e2819f157506de4c48321036e39641928fb1010e3abc0cb8f8306420c940e081b71f3239620dbc3211b860c947d88017036e14244c481c1207621cc5e2903904a63abc0cb8f830a060f841f581cd05fa45dc4198e830b8d07361928321178a40ec00b85091f6240e46e182531d5e065c7c1850307d60704326862b1d0645da0dbc321064a06dc4c481c19e863ec4b3381951a4e3e0a0dbc32100160c947d880d5038206c43a58711036e08cc7f0820d0e921c6c00b9285149207344709103246600a49ae820b013e285a105c13b1b86129c256854f0cc107360e0831f202e56dc11e8eaf2616529439083d3073e3e0c81d810922ee3ebcafb84d6838311b49428fe4836f50840508f830102349c757417b841a15220b3ca531dc9058e1b483de826b04d400040f782ce3a7a071d3630176366404dc8b126c603da04cc023018101d61d89542808301d42a583250646058c020801311c226fc04c81b724c6262407180e924d60c5c4dc809b04ba075c15088d70fae434a04dc0130d9a0094149935d039a1fda04cc54b109501060bd854b109602647a7926b02c606dc074926300ea0c8c28081750032010418d8e13013630540e08f1b244e47f43fb845b094107060348f1305863dba0bdc0990a96525a04cc54b109619dc0b181b701d2038c8eb8075041602640bd869f0c1607d42008949072606fc5c6417b82c6475c0db80e307fa212c33b913900ea0e6419a8e99037d026603a809908b611740e040998416152c4258163036e038c03a91d701d2086ca35809905f61b343fb40998a962e3423381bf02f6026417f8293044d086e2a58163036e03a403a911d22c1082e0ba854b02c606dc074807522c1078e18381e283cb30ac18582c4822f3d1c824903f1cba04ac08b41ad836615ea0a7c14f035a2d3c3a741138632086c0f28323034a044c795800b057a4b4415782b30d26441c42086fd0a1e082c25c85ac8437002c08280f68227166418c926322721c8c4b28ef329b2086c08982ff04d244ea10dc35d0a024582105c2ff0b664d74931832522721b3448c859b0cee044c330869f2cda164a0f2c6cd02aa19dc45a41dd864623820d4c1a914962624189800a83b745d48f4827083430e3c2d64191841618ba0b7c8e1137d037606e81ab0e961c4404080b902db1024a5241679d7a142c75d411983fa453206fc2a5124a046a009c0131419024e0488282810b021405b405f802628340498a2300262834350805f253e277c06f8119160e086c1228c150b9a17bc37441198026283494f86a100be03ec06fca1713be1f9406f883f00d21f7408c830904c504669c480ec81bf1f94ada883a8127277c17192890636262400589b91956090c07d816703b5017e07782f48027277c0c880df06124b9c08c816d00be024c00991c91399037e08c809300260daa02fc9a700be04641db842d0322007414c861702da1a4c4ef8dad061226e413d816f0002249433291ed105e1f3435686af097212fc0cf904725c2037a0c8c1190126004c167411984c6269c50e816d13be1a4c2f783091049024e08c805f8026288c0c8809300be277c0ee8309034219944678cc883bb004c167819184c6017c00989df012606440d0821b061247b441490a121e6276a0d0c30923da20a483a963d222e27520c8c0930026277c0d08263061219ac0c841a193be024c10d805f0026068410f82250bde077450b80130342087c02f822513be024c0f282c12b8609120f2d117107a1f4441f87dd0c6218d40f284930ae609041a9823900424e2411b41e58532445c41f91630a8618d435586710e96079424585730e0e09020f2d11710821bf441e87d10a1e1434463841b1f49077684f82448343277c049805f061205b4ae588cf13a905b60098a228127017c50b801304b626bc4da85ef0b9a445c076883f08264ea202fc16d00be024c12d89b10cd616045a1409380be05b4009848713be068416c809301f60b0417a80310fca0b8c00083810ca61a7c117909303b6013c03a91e31e420d343bd41a18026277c0d08581032219ac10f95cb048906864eb95cb1479064651895cb1821017e0b6801313be06844dc805f03ba0cbc0c885db065628f20eec9b900be004c4ef809306120cb202fc16d0026277c12d8b0713620cdc02f82c0834305b400981a104b62c1c4d889b50d2a16047dd8eda834309ec00989df03420b6404980fb061216048b7800103ba20fc118822b0fde151a0d0c9df043605b40098191043e28f44ed858105163f5a0c8d5cb048a0c043b791ec82db004c4ef91251445) (ReplayFast.packedGroup 6 0x1d340d5819902ce05fca6d80f680df00d4007800b002e0994036cb07061e09f4109820f03324aa410c811080a30a0401b81810016349c02882d70532440c9ae811a80a31e2c39981cf1ab2029201ac00f00620c940c0910f006e08341908d7500da00d4072828300a201bc2ef80a480df039419291cd21b24bbc14c8fa3004a06e479982d680a307f403790d91f4500d61928037030200d40fe87551f4500d61928e3913d6536c7de8e9f0102011401b80150302002c0bb8ee5006a0dec1bb8fbf08de3ee201ac0330e0650e4388829928f22e847dc400f80620c940c0910f006e00540058321047a09e413d831704ae0934128825513d6014403a80351ade35cc0368e391f463a7c60a811b160e00cc0fe829904520b5c08f878b0f1a1c6c0078711261652941a78838806b27ac88780351c16058475380330236049c0fe8299111e0b5c8a6811f0f161424385800f217e07ac1a88eb880eb27ac3ec910f1e5e3a1c7128d4b1e7200cc04081fd016e223c03a807d0a1214640d88f530e9a1d3c48392fd1e9a3d2c0b183310aa501f61b78d4b217e112c7a6836906e23d2a03ac0330e0646443fc87110a120f4ca52839f08810146192803104aa27ac3ec825104f208f40c0910f006e083400a832100a23cbc7438e251e723d4401981fd00ba1c0c8c887f90e2205b202ec36f06f60ddc0318f531e96057c2a8858480a30c94018825513d6094418b827b047a06048878037002a002c190805100da03ea028c7d9006a382c0b08ea71d7600cc60a811b03fa0a64a1c8419229900d60cc8127016e0b0c0408e4c80630c940c0910f002a0c840758097006208f412b824d04a2095403e8161006a01441618199010a53947b940518fb20c948878f391ea207f40488d4b019e06ac05b874f00fe528c03a8f4a806b443c01a8d4b0fe62574988807f1d2202da01ac2c30332369405b807f12b900c604b8037002a0604005832102f6021c05880510eaa0584a6d80cf00620c9405982c3033240147d2874b0e9a1ca45ef8ef102fe067c803850b006a32cc169805c81671f64192910f1e7207f4059804b02fe3b3ca72829d1e3e3a440be40b39ea244442a88f4a80a300dc0bd808701621f6404b83250302443c00a800b00a23a1c06794db1ea215c40f78f3903fa02cc8a6911105323d2c1a4915e81670c94025817f1d9e539414e872f26b5014601b8097002a060405894e502f60c9474894db1f4e242c059805102fe3b62059cfa712163e3c0bd8617064a02cc14c8f9118c6457c1cf814e81673e9c2b8890b03de3dcc6318118816303ac46492ee812f0c940c0910f006e0c84797806d00fa05ec0438e9f29ca3d9c74880ff025a1cec3c98097239a436414c8fa303fa0b5a04bc181025a1ce401b832500de1544a6d8fb912023ef203ec00b062e03ea037c1fd1f4615c40f7406d9d5a244a01bc06d06420c9401b82b5056e0a3cadc806f250a244a037c32100da0adc14680fb001501b60c08325006e3e7c005829b002a26fa01bc0150302002c036829b137e0c8415b828d002e01f418f8321056e0a3415a806f00da00540c0800b064a095404b8275250a05c41b7803680fb0c8409282b4806f1f641008037029a4544381807d08fd025e12a801506420c9415a928510e1025614682b680df03540378255010e1fa4a7f8e7280df01bc049c015131101be19289eb1f4e033c0c0806d00160a6c00a8017011601bc048d4e51d2101be190806f137d022e68c831f04ae259a03ec7510e220a6c11990c7014101b603e80150302002c00b8321064a099404888ef1f9a024c13d825501163a9404a80971e6a01e40a9806d021244dc7f884ad1f5e134c8b690f8812702447e6818111de01f400a800b002e0c9418f808b01620a0401c80b31d4a024c79a82c3033209f41878a6881270c9401c8181002a002c942809280db01b475240b38c2e011c6c78d272172021c4d280c11eda0f4c7238feb0046236c0198f3525f646347f640b184ca320c04b8ea501ca349c0608f6d0046236c0998f34812f02cc04a8f35250a45dc036cf6d032e01b204ac2c3033209f460a8a851e46176c344887c812301f46c48d8d0302053400a800b04ca078410382511cda00a404a935d1a4e3a9404885490506320c72380f30266020411a82291fd63cd40cc80b9016e17fc1ea912281230944736809526ba349c7528325011600a4190841f03c201f400a81810016005c018809117b20a741878eed04de4a140cc8f348123099404881991e6a4a148c68eed1fda0a743168feb0a16206a048c5bf01220b44187827c81232964b1c85fd01210256128801e8123086487a407d802e01f4177809104a20c7a045c0cf0116021c75240919f9a06044778b0705863cd403e82ef002a0604005801706424a1415a8eed01be440203ec015030201f47e68b0705863cd40a6800b250a3bb414e82ed0f421cac08e407d8642081c1288c3903c2363c0c0814d002a002c00b8325160e39b40f981c5012a3bb404b80b126ba349c048807c81634e6c576409786421a7c46f9632812b0a741248adf15fe03e407e912f0d2a0b2a049c2211dd902469428f350332262203ec00b1d4a0a6c18a87a10ea601f43f081b92b723a9a045cf9f01aa391a03ec29b0402074a036cf6d1d4a48fc776401f802e0c7a00ac07d064a)))) (q (q (ReplayFast.packedGroup 6 0x7ec0ef86cd006a002a008c031006e00ac847821106921a041cf83432a26004402185970aae011427e906120ba0d5c9ed90e70a5d01163518609018d010e847821100563b7a008d08f042200ac01b80311dbe13ac84782110692165c021801102be23fa021c4eb211e08440eb80250692031c2108f77087242d201bc02b006e4b4400d4037968a00ac5eb81fb0bb600dc84782110056075c01493d70ae600c40219337063213f466081fb0cda176c846900d20c220c4414855b0ab2458c83a93b9008a32b2021c1fb0cda15cc015803100861fd441d91fb119a01146378cac808b07ec0228c9d045a326a022c8192392337a021c66d250500de2b9802b006207ec01a803718962ef46218b1b187a20643368064806f15cc08a802b0062423c0e581fb006e2f5c2ed8115211e072c33682890db100de0fd8afb16aa2cd459e866d05120aa43bf8818806b4a8c72a402b803e423c0ea80310692179c366802b0ae604f499b80350d3a1ad497b849904fe171c18b8614806b423c0ea802b0ae600c409e93370d0207d431d8349093221ac2f3859901120f3c17284eb007e10a4231865b09fe0622015c6cd0062179c01a8575005615a486b856510d6166c2e3402b80620d2434080370056008c0fa812325ee19246d884eb00b100de2f3908f069200c40ea8035051a1b3424c827f0c7615742e382ff0c12158c044886b079e0b942838463038600fc214865b031100d6146908f03aa08441a485971dd20e341c180348063423c10883490bce1a0400f86cd00620a340ea86f708c200842cb8ee91c7e0e3401ad2f704fe18ec172808905fd00c600f86cd08a20d2434080310d4250bc2b9885910ce45b2018c01f08a2423c10883490d0200c424080350d4e3b7c2cb403586921144340803109024f8436691f503ea19847658079052611942b2818280631b34228908f04221a0477486a72466198200fc0690015005e039807a802b238418f400f8126003c01b80170642005422b8025202e4a144709102802b00dc007832100860c940058181002a003c01880170642007c942831f048e3b9200fc00b030200c400f8115053a005400b832102de0c7a00fc00f006a007c9428f08806b060400780371d5a07f49428ef0803f00d40cb80cf030205341928015001e00dc3ec804500620c840238ed91e1e007c470917700a2012c0d8405180e201e417e82851e1a1f144198c8280971d3c97e8ba11e09011e942800e808b35d40cb89391ab100c601a87d9006e003c75680150302002c1908325250a010c26380311aea36946998df9019e07f4023404382b24634021961e806300dc1068321001e4a1413d8035064a00c477281971db2012c7874031864a003c9428181006a09ec12b8045006e08341908a49062e3ab400a80311f7e065c7c8906d009745dc89b84ab095a01e4269916d0b2d00c6005829d250a131c3ec8031008e07f48dd900d226e12b42a6854f1151011e14e805b215900c62638fa303fa15440188fb8808b033c06989eb12ce3ef201ac037001e3ab410680150302002c00b8321064a3a7c68c8ea7029a07f40228317250a292473c829d008e3af401a89eb01163e9a023c681014d01160c08037001e3ab475381fd064a3a7c0a6820d002a002c00b8321008a4a1418f8a491cf2238414e9103006a00a48c68ebc808b536c7d340358fb2154475b803186f242b2007c037041a003c01a8d4b00a2060401a80451e7207f402383251e5e00c471280d50066003c88780151d0e014c38191910e225294a6d804b19da3d2c2338f5680a7003c00b831f064a06a444780351e5e00c471280d5001e06048878037041a005419080630e221d2c0d894db12e2017420c828100a5018e0d480351d0e00c4712800f006e083400a8321294a018c02e94db1ea1018e192888f01e60a044b8841100a709cc7ab405181ca0a0c06080a5004a4432022c00f0eaa00da01ac00f006e1d540c0804503fa014c01a800f006200dc00a83251c9a536c80280511e2a3a9c7d280810e961c44a3c80a3078a4002028c181008a07f40078da5006e0834072828329e2188c3ef4045806a00c41928181221e00dc1908063239a436468580510586393402281951e2a349c7b9404581aa00cc6d18d9f008a00dc106801500160c841928fa524721d243a5836f0e361c440368ea70102238ca3794a5014248f42ff8391045216a437f857e80db04946164051806e018c8e68299006a00c41928181221e005416b878b0f1e1ccc3a681cf00a23e9487189eb1a4e38ba028c3250302443c01b8063239a0a6416b879325de00941908d0b006a01140078031041a00540cc806d050603040bf805113d611fc75e862b0066030c4b8406d864a032c07280f300fa4532031c035008a003c01883250302443c01b820d002a002c00b826500c6320c3f68283185a032c079806f02ee01b40cc897102ce01d40d8807d830a03da03ad10f0e9e528c2a88eb680db3e943a6878f00da0b5a037c045221e0b0c3aa8e4d200a3c5475380dd222215448004063806a01140078031064a06048878037041a005400582810bbe014416187551c9a00cc06a806f1f4a48e43a5836f0e52018c5ef8ef102be401c1bd94db200901be6d280a51e29014601a800f00620c940c0910f002a002c0bb805113d601bc16b914d0f1e) (ReplayFast.packedGroup 6 0x3c02a826300f626fc33689b900ee098a03dc6cd0d420a34413405580aa0c64345826280ab277c02a84cb1445015612c801b00a90096298838f004a037463540638a3a000c14a94ed00064a1428e88a703510046007805701f2007436682fd00c605040068003223a54a418b81092af206d49e28011016101de40a8134804f05d40134037816600dc03d406d82ea008a02bc319035201b43658175003a004c011868500061bc42a0815c807f0c9c06340319c3e061c7b88f7d05863c62011c02700624a14192832324ae008ca3d88688063002c0d4819b004e0c8c81d8027064a00040188151004e23747cb8203007e00cc0418187045e0b7c06b823d06f60dd496d920d20d100fe9b18e728063009c01f854b20d9009e701803f019206a40138341007e13349354027804e4a1408840278062009c01f81c3026100c6013803f099a12ba013d363007e06a401381bb0176038c0078205045e096c02b8076804f009c01f926b095d009e013801d006200fc0e180770351009e01f80df014e14a49b18e1700260a34963802680630c5c01840a781be1a140d480a700ed037e0d488c1007e0b9c01d403f807e044c06f928503d100fe01f81130216037c942906f0026285c00e8685037e114424083b51649042e01f801d0d0a044c70180a6807f0c6418b810b01be044c0d480312462043401f410b8226380c94281152412055c08586c50232383c17386f708f24bda08cc5990921045601080df82264a149318325227205544b28d55022a07749ae81d70266042c19182ff010a037c71989be822b044c00e8323009d044e0d481130682038c01f80768227003c0d4832303364d8c1d58868822323040d44109a18a583c1944101aaf24f8450340e5801606a40ce933926c6223c00180e505b9017e02f801c81ff003c4dc80ff0002099c4d140ff801e03fc4df828d000a00e4042832305fe0ae44d1800b00020f741178e7281ff26e450582392a1e268a07ec0fd06220c340f840fd95be0c4c151409ba6c6026c99c40f98a06050428340f78cee11ea067c0130d42033a079cb51000103be04e80ebaa2a59ca072c4950a0101be007804700dd007e30b801e81bf185c0894011835a004206ec1db002103660c8801081ab082400840d381de0042067c2f5002103360d780108197033400840c78d220042030c0610021001600280108187092c00840c185f2004201cc039002102f612f8010801b003400840558c2e015200cc019002102e60978010816f04fc00840b3817a0042058d2610021029626c801081470afc00840a19406004204ccddf0021025e0de8010812718640084091ab6e0042045c2ab002102264ff8010810f2d5c008408592320042040cb53002101fe06c801080fb45d4008407b84ee004203cc61729b101d6ac9801080e718a4008407192560042037d5ff002101b6af5801080d356f40084065a2920042031c86d0021017630b871680b7246c008405983920042029d0df0021014630b85968097181c00840478c0a0042022c5e30021010e2ef8010806f162c0084035885a0042018c139027601c404c402b8646010435f40298a3a05e2012c21702c9001e0a18006802307ec5dd802b002233240fd8ccd0346009418b95871731007e1c4807325210046560801f002201a200fc011189a00c466681fb2116305401481fa8023007c1668c15006233340088cb12c6a1a7c10a8cc0803f30540188ccd003e328c095869b006a3304894883d0f0a0b240f392d2806b004465884dd003e07ec34f80350afa58d417585550c9e0ba431940358d3e30540188ccd003e00446588ca302561a6c649928b107a1e1416382871c922f5a018c0111962137400f8ca3182a23349c982cd192600c4626831d173204a420e4031802232c446682cd003e328c60a812b0d3607ec14582c70f06421c014d299143900460fd803100222f5c93e8a1c8023007c6518031002214240148501182a04ac2738f58805307ec18c80288063142433b801f1946305441788290f0a41d485087410fca3334365869d0a820c6418d8c4d001e2e648a2828b24ea43bc000894b09fe1bcc17981e11cfa4b8c660401f803e0c640fd803117ae28741888c15199a1f943b780108063007c22881fb10d61a1c35286a1199a33243758665249900ae18c801e802307ec8d992bd1972004463a4029989a0c2c50e402583f64a3450e4021801e0ca2008c011005600c48478211069200842758db108fa137426f8ee90b4a1082010c0310056008401a85b90b82423c10881d7004a364400883490bce00a423e838f006e51ec50e950d09fe393a01bc1d707923bcc50e950d1c2d00a6014803f0ffe4b443d384ff1e0100d601a908f042200ac0eb8029004a008400880310692179c3408101007e543427f80370b0e010c9b1947b216a01c409b83411581010e1e58ef318c900de2f384650dc60e343ad4035804200c401586810686544c847821103ae00a474a801106920e7c0fd85570ae6011466484fd1c06418482e8357006a16e42b181010cc200fc22d852f2a1a4ed40f44035873e0d2402284fd0d020d0ca8990610aae41741ab868d1e1e423c1088d91018e0cec7298db11ce612e401f818f241d00861c9802b211e0844010860b00690046008813d0022423c10880430b2e182c1c9802b006b)) (q (ReplayFast.packedGroup 6 0x1400780090002015c00380a10671004601180090016429c002801125c251ec022808d01860056002831f00d201d4281400b8002007400b884c801316ec2e180050012259c0664009912e0024000800b002e0072005c00b000a01ca005c00524c600fc05b4009800200140078009002a002c0828085018e03c415c82b50b0a1544b7780be80170024005800122c100560048005001e16ec2d9805300450026002800f0b76170c2d98001002a032c0048084802b00140458022801703a49204001801600040c980228003002c0118463000a000405e80190a06002c002801526c6028a00cc00500b21a7423586772c66198415685b4802b06a49428e910003008c0d4800b000a056c000801d002a0064235928f0a0a011c01b831e802b06a40009139001611ac931815b021e0c9401181f9250a00140428015014206fa00ac00500fa0c7c02580a500ca026404b875d113201247658504801747540058f21000a015c00591d500460504970806f0a0d002e0d4928500790016002800b0006006c8ff801507ba001400d800b0006481a00dc015035200040ba4015800a002c0b581a88017005400581a900da008c88e950d020600bc0478001111d0056942800b80da001400b81a900460c5c04f888f03a2038499c400992ce385a002c00b000a0c6400481e3044500260028319015d001e0df814a800b06a4004800100da06a40048001000e00140d4817502b9001e0d48001003a1a149319139009e259496f829f095621bc6c580f8800b06a4004800102ea001400580152272001c03c80e703c9001e0d48009000205d400380f903520024000801d06460ae414782910932196415a831f0016005493181a50c260b640358f8d0bde14442f384070065001e002800b035200240008015064a498c89c92851e420eac68b846b01e20c7c191932f0826103402881e5003e15b440080068013001400d802b020a1a1401881a9034e00d46ba801102ea07fc146850101f20e7c243800908a21ed41e98f0b08ea039201ac31902ea0042019c349079500c60028015063200ac01082cd062e32cc00d800f03fe03cc28080f9024223d4657402b8352008c00580212416026c447401b828e4712002c02b004200ac00d82e327c24314002402b8646041c0d48001064605d401a8022803f08f40058ec7038e400c15880fb083200c413581510ff2052200dc1a900360004191801d05721a143298f2b0055006e0198319003e0beca5e86cd0cee1184280801b03123b243fb82dc806700740ba80ad003d006eabc93630035007e01191c51b324c24280401b835204047cc8a06802f00040d4401584da05146234011909a4a140024007801a0a9c1898307052d001600687c103510006007831706460014008809500020054a5c93c52962583c3378ec3207639cc7ac823b1e1e3fc40688006802b00140114011800a0044011950d036a06cc00a80c12ce50056191800f062e1d54763800b00020014008802329724f1473d801b29620bec00681b50a9606cc761900d207639cc7ac823b20da034411f8143006608bc084946700ba005c82b93f0802300440ad8f21000a003c01192632a1a04248eb81d920de06fc2f3804c80230c5c1918319002a001401192632a1a075a002c01b003e52c4a5c8323062e0c64002801111c20254500815b0eaa0104931913900a90106006854b036a000c0a0946700ba0f24732905f18d10046006960f01b60412002c00d0036007c1918005012a00440824005801a007c00d800f00820414002950d01260362020c0b901d5007e006801f02824b7c020401f801a0c5c00f875500360c8c0078319020a498c89c828d11c20bfc0ad91d7010a015624e805080931a9c2b490fc803f006c1918095003e0c8c04a801b25be003408280418326057200fc2f10019006e00d802306460c6400f80359e56140200fc01b06460c5c18c81b30a9606d4a6285ad001a008c07c82ff0caa000c28e8141117a420c07b401b8036007c05580ef001a000cb0780c4803f006c0da81b30caa003403980ab062e4f14a5c8169034a003c18c8049223a5434a58967329020274b07801f03860ff400588e50a8a093c1598747160d007e062800c80370bec00d86cd08c1006e00d809d2c1e0034a4b94b10475006e931951506460c5c18c801b002a075a00dc3172a2a498c0f693c529720bec3558323001e0c64366960f02065b94790815b053201c403d8041252e007cb3982e500ce006c01a90ab000100d60548000803741247fe811716c9004e006942523ee55e402d81be801b098c006805f0dca006c28081f6801b015400d805f0352004c18b89b923f217f4375883d0f0a003401c8021137e0b3403089a70cd2329495b89d6801b017c00d801300aa1b948fc83171372003c0d481a5001a008c0b493c5296a03fc01a8086801b01544d381b500be1b9400d80132a2a003c3668507001a011c06c807f11ad009600780250041006e4e8805f00aa1f9441f807713be020c4df80d3062e26e400d86f7014e1a3c51940a787f2460402f408380be1f9441d86fb211a269a03bc05f00aa0bbc49280cf143d017e02a8a2300ae285c33a80cf13be004c12c831b035226e44fe8a1f13a22c44332923501d9015602a8013062e26e4007800104ce269a02ac05500be0c5c02a805f0cea) (q (ReplayFast.packedGroup 3 0x42418b95bf2416484c0044007800e0014000803905f624e40d480030042003c08483172416019c004c00507860d1c07e818b03123a7404080b50575001e00280010072000c6938109062e004a001c0070006009c01d800500724c6401040078002001c081800b00125892005c00700020014005817100da0c7c0488063014a03d40cf815f0059002e00380098002001406a815f0192018c0cf4007800e0004002800f065200e4abc80611de9001e000806d00c655e4002800126c60092000c0010022366401180090016429c002800f06460ae415a8659051e001c00a831f0096036428e802924c602240218f8c800f) (ReplayFast.packedGroup 1 0x3400080050632000a002c017000305d40004003800a000401c81a90006001c0828021001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32458 : (runProg 6 (evenMask 217) (s32458,get4 s32458 0) p32458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h94 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R (R Z7611 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R Z4853 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2027,(R Z5457 u91 91),Z2027,Z2027⟩,⟨(R u117 Z2833 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4104 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),(R (R Z4960 u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2186 106),Z5697,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6911,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4354 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1505,(R (R Z5088 u86 86) u91 91),Z1505,Z1505⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6018 u47 47),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3341,(R (R Z7134 u47 47) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z655,(R (R Z4737 u78 78) u79 79),Z655,Z655⟩,⟨(R u68 Z1853 68),(R (R Z5250 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2703 116),Z6374,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3570,(R Z7350 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z7681 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2056,(R Z5496 u91 91),Z2056,Z2056⟩,⟨(R u116 Z2891 116),(R Z6760 u46 46),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z249,(R Z4178 u86 86),Z249,Z249⟩,⟨Z1305,(R Z4998 u79 79),Z1305,Z1305⟩,⟨Z2223,(R (R Z5790 u45 45) u109 109),Z2223,Z2223⟩,⟨(R u121 Z3028 121),(R Z6949 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4414,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5114 u86 86),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2493,Z6122,Z2493,Z2493⟩,⟨Z3386,Z7190,Z3386,Z3386⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R (R Z4756 u78 78) u86 86),(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨Z1925,Z5294,Z1925,Z1925⟩,⟨(R u53 Z2725 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3601,(R Z7420 u47 47),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R (R Z4904 u79 79) u86 86),Z1141,Z1141⟩,⟨Z2077,(R (R Z5551 u45 45) u109 109),Z2077,Z2077⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4238,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1343,(R (R (R Z5032 u45 45) u79 79) u109 109),Z1343,Z1343⟩,⟨Z2259,(R (R Z5828 u45 45) u109 109),Z2259,Z2259⟩,⟨Z3105,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4626 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u106 Z1743 106),(R (R (R Z5165 u45 45) u86 86) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,(R Z7238 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z845 65),(R Z4792 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,Z5339,Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z6510,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3683,(R (R Z7483 u46 46) u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u95 Z1175 95),(R Z4930 u79 79),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u106 Z2167 106),Z5657,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2945 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4306,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1432 96),(R (R Z5058 u86 86) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2282 106),Z5871,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7077,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4682,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1805,(R (R Z5200 u45 45) u109 109),Z1805,Z1805⟩,⟨Z2639,(R Z6310 u94 94),Z2639,Z2639⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩,⟨⟨Z917,(R Z4819 u78 78),Z917,Z917⟩,⟨Z2005,Z5401,Z2005,Z2005⟩,⟨(R u117 Z2781 117),(R Z6638 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3758,(R (R Z7521 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R (R Z7627 u46 46) u47 47),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4857 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,(R Z5475 u91 91),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6725,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4132 u86 86) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R Z4968 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z5704,Z2191,Z2191⟩,⟨(R u57 Z3000 57),Z6920,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,(R (R Z5095 u86 86) u91 91),Z1509,Z1509⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3355,(R (R Z7166 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z663,(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),Z663,Z663⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5255,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2707 116),(R (R Z6397 u64 64) u128 128),(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3579,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7689 u94 94),(R u65 Z31 65)⟩,⟨Z1084,(R Z4887 u78 78),Z1084,Z1084⟩,⟨Z2061,Z5521,Z2061,Z2061⟩,⟨(R u116 Z2898 116),(R Z6769 u94 94),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z258,(R Z4194 u91 91),Z258,Z258⟩,⟨Z1313,(R Z5005 u79 79),Z1313,Z1313⟩,⟨Z2232,(R (R Z5795 u45 45) u109 109),Z2232,Z2232⟩,⟨(R Z3050 u91 91),Z6976,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z493,Z4494,Z493,Z493⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5134 u86 86),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2502,Z6146,Z2502,Z2502⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩,⟨⟨Z771,(R (R Z4761 u78 78) u86 86),Z771,Z771⟩,⟨(R Z1948 u46 46),Z5305,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),(R Z6454 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R Z7431 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3980 u78 78) u86 86),(R (R Z7756 u47 47) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1155 u31 31),(R (R Z4909 u79 79) u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2081,(R (R Z5560 u45 45) u109 109),Z2081,Z2081⟩,⟨(R u121 Z2933 121),Z6806,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4254 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1366 u31 31),(R Z5037 u79 79),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2266 u42 42),(R (R Z5832 u45 45) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7042,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4634 u45 45) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u106 Z1755 106),(R (R (R Z5170 u45 45) u86 86) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2585,(R (R Z6230 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3469,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z859,(R (R Z4799 u78 78) u91 91),Z859,Z859⟩,⟨Z1972,Z5357,Z1972,Z1972⟩,⟨Z2753,(R Z6542 u94 94),Z2753,Z2753⟩,⟨Z3691,Z7495,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4026 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1189,(R (R Z4937 u79 79) u91 91),Z1189,Z1189⟩,⟨(R u106 Z2174 106),(R (R Z5672 u45 45) u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2950 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4324 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1438 96),(R Z5072 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2293,Z5970,Z2293,Z2293⟩,⟨(R (R Z3233 u31 31) u64 64),Z7084,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨Z1815,(R Z5215 u91 91),Z1815,Z1815⟩,⟨(R u116 Z2647 116),Z6330,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3539,Z7309,Z3539,Z3539⟩⟩,⟨⟨Z938,(R Z4825 u78 78),Z938,Z938⟩,⟨Z2010,(R Z5419 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2787 117),Z6654,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3775,(R (R Z7545 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7639 u46 46),(R u1 Z16 1)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4873 u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2042,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2042,Z2042⟩,⟨(R u117 Z2847 117),Z6736,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4143 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R Z4976 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u47 47),(R (R Z5725 u45 45) u109 109),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3010 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4390 u45 45) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1519,(R Z5104 u86 86),Z1519,Z1519⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6062 u94 94),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4747 u78 78) u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u53 Z1874 53),(R (R Z5277 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2714 116),Z6402,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3585,(R (R Z7391 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R (R Z7717 u64 64) u128 128),Z35⟩,⟨Z1091,(R Z4893 u78 78),Z1091,Z1091⟩,⟨Z2066,Z5528,Z2066,Z2066⟩,⟨(R u57 Z2914 57),(R Z6783 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4206,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1328,(R Z5010 u79 79),Z1328,Z1328⟩,⟨Z2237,(R (R Z5819 u45 45) u109 109),Z2237,Z2237⟩,⟨(R Z3075 u64 64),(R (R Z6997 u46 46) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z517,Z4510,Z517,Z517⟩,⟨(R u65 Z1689 65),(R (R (R Z5140 u45 45) u86 86) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3420,Z7204,Z3420,Z3420⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4765 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1957,(R Z5325 u91 91),Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R Z6478 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,(R (R Z7443 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3988 u78 78),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u95 Z1160 95),(R (R Z4917 u79 79) u86 86),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5564 u45 45) u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2937 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4281 u45 45) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1398,(R Z5047 u79 79),Z1398,Z1398⟩,⟨(R u106 Z2271 106),(R (R Z5836 u45 45) u109 109),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7057,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4641 u45 45) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1773,(R Z5177 u86 86),Z1773,Z1773⟩,⟨(R u116 Z2602 116),(R Z6256 u94 94),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3489,(R (R Z7282 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z882,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z882,Z882⟩,⟨Z1976,(R (R Z5390 u45 45) u109 109),Z1976,Z1976⟩,⟨(R u53 Z2757 53),(R (R Z6554 u46 46) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3719,(R Z7502 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4044 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),(R Z4949 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2178 106),(R (R Z5681 u45 45) u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2972 u42 42),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4334 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1469 u31 31),(R Z5077 u86 86),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u106 Z2391 106),Z5986,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u95 Z3256 95),(R (R Z7106 u64 64) u128 128),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4714,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),Z5223,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2693 116),(R (R Z6346 u64 64) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3546,Z7327,Z3546,Z3546⟩⟩,⟨⟨(R Z967 u91 91),(R Z4844 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2014,(R Z5430 u91 91),Z2014,Z2014⟩,⟨(R u53 Z2809 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3783,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4877 u45 45) u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2047,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2047,Z2047⟩,⟨Z2875,(R (R Z6747 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨Z225,(R Z4166 u86 86),Z225,Z225⟩,⟨Z1288,(R (R (R Z4994 u45 45) u79 79) u109 109),Z1288,Z1288⟩,⟨Z2219,(R (R Z5731 u45 45) u109 109),Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z6940,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4400,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5109 u86 86),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2485,(R (R Z6100 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3380,Z7183,Z3380,Z3380⟩⟩,⟨⟨Z710,(R (R Z4751 u78 78) u86 86),Z710,Z710⟩,⟨(R u117 Z1909 117),(R (R Z5288 u45 45) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2718 116),Z6422,(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3593,Z7399,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z4899 u78 78),Z1100,Z1100⟩,⟨Z2071,Z5535,Z2071,Z2071⟩,⟨(R u57 Z2920 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z303,(R (R Z4222 u45 45) u109 109),Z303,Z303⟩,⟨(R Z1337 u94 94),(R Z5027 u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R (R Z5824 u45 45) u109 109),Z2242,Z2242⟩,⟨(R u116 Z3092 116),(R (R Z7021 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4590 u45 45) u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1706,(R Z5147 u86 86),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6182,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R (R Z7226 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R (R Z4776 u45 45) u78 78) u109 109),Z811,Z811⟩,⟨Z1963,Z5333,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R Z6493 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3672,(R (R Z7467 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3996 u78 78),(R (R Z7812 u46 46) u47 47),(R u4 Z156 4)⟩,⟨Z1165,(R Z4921 u79 79),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z5575,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4294,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1418,(R Z5054 u79 79),Z1418,Z1418⟩,⟨Z2278,Z5856,Z2278,Z2278⟩,⟨(R Z3183 u46 46),(R (R Z7067 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z581 68),Z4650,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1790,(R Z5188 u86 86),Z1790,Z1790⟩,⟨Z2632,(R (R Z6292 u64 64) u128 128),Z2632,Z2632⟩,⟨Z3501,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4811 u78 78) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1998 u47 47),(R (R Z5394 u45 45) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2761 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3729,(R Z7508 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4064 u79 79) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),(R (R Z4954 u79 79) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2182 106),(R (R Z5685 u45 45) u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2976 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4344 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1484 95),(R Z5082 u86 86),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2435,Z6006,Z2435,Z2435⟩,⟨Z3323,(R (R Z7117 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4733 u78 78) u79 79) u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1833 4),Z5231,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2698 116),Z6354,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3563,(R (R Z7342 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z973 4),(R Z4848 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2023,(R Z5450 u91 91),Z2023,Z2023⟩,⟨(R u53 Z2819 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3789,(R (R Z7587 u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7620 u47 47),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4854 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2028,(R Z5458 u91 91),Z2028,Z2028⟩,⟨(R u117 Z2834 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4122 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1231 u86 86),(R (R Z4964 u79 79) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2187 106),Z5698,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2981 121),(R Z6913 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4356 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1506,(R (R Z5090 u86 86) u91 91),Z1506,Z1506⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6026 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3351,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z657,(R (R Z4739 u78 78) u79 79),Z657,Z657⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5251,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2704 116),Z6378,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3574,(R (R Z7352 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7682 u46 46) u47 47),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2058,(R Z5504 u91 91),Z2058,Z2058⟩,⟨(R u116 Z2892 116),(R Z6761 u47 47),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z250,(R Z4182 u86 86),Z250,Z250⟩,⟨Z1310,(R Z5000 u79 79),Z1310,Z1310⟩,⟨Z2225,(R (R Z5792 u45 45) u109 109),Z2225,Z2225⟩,⟨(R u121 Z3036 121),Z6954,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4418,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2495,Z6126,Z2495,Z2495⟩,⟨Z3388,Z7191,Z3388,Z3388⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R (R Z4757 u78 78) u86 86),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨Z1931,Z5296,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R (R Z6447 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3613,(R (R Z7422 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R (R Z7750 u46 46) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z4905 u79 79) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2078,Z5555,Z2078,Z2078⟩,⟨(R u121 Z2930 121),Z6799,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4242,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1349,(R (R (R Z5033 u45 45) u79 79) u109 109),Z1349,Z1349⟩,⟨(R Z2263 u42 42),(R (R Z5829 u45 45) u109 109),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4628 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1744,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1744,Z1744⟩,⟨Z2560,(R Z6218 u46 46),Z2560,Z2560⟩,⟨Z3462,(R (R Z7247 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z849 65),(R Z4793 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,Z5352,Z1969,Z1969⟩,⟨(R u117 Z2750 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3684,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7836 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1178,(R Z4933 u79 79),Z1178,Z1178⟩,⟨(R u106 Z2169 106),Z5658,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2946,(R Z6865 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),Z4310,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1433 96),(R Z5061 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2284 106),Z5954,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3209 u94 94),(R Z7079 u47 47),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1808,Z5206,Z1808,Z1808⟩,⟨(R u116 Z2644 116),(R Z6312 u94 94),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3534,(R Z7303 u46 46),Z3534,Z3534⟩⟩,⟨⟨Z922,(R Z4822 u78 78),Z922,Z922⟩,⟨Z2007,Z5406,Z2007,Z2007⟩,⟨(R u117 Z2782 117),(R Z6642 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3761,(R (R Z7527 u46 46) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4858 u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2033,(R Z5476 u91 91),Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4134 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z4971 u45 45) u79 79) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5705,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z6924,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1510,(R (R Z5100 u86 86) u91 91),Z1510,Z1510⟩,⟨Z2472,Z6042,Z2472,Z2472⟩,⟨Z3357,(R (R Z7167 u46 46) u47 47),Z3357,Z3357⟩⟩,⟨⟨Z664,(R (R Z4744 u78 78) u79 79),Z664,Z664⟩,⟨(R u68 Z1862 68),Z5257,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2709 116),(R (R Z6398 u64 64) u128 128),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3581,(R (R Z7376 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7690 u94 94),(R u65 Z32 65)⟩,⟨Z1087,(R Z4888 u78 78),Z1087,Z1087⟩,⟨Z2062,(R (R Z5524 u45 45) u109 109),Z2062,Z2062⟩,⟨Z2901,(R Z6775 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4196 u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1316,(R Z5007 u79 79),Z1316,Z1316⟩,⟨Z2233,Z5807,Z2233,Z2233⟩,⟨Z3052,(R (R Z6981 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨Z1659,(R Z5135 u86 86),Z1659,Z1659⟩,⟨(R Z2503 u128 128),Z6150,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3415,(R Z7198 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4762 u78 78) u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1951,(R Z5313 u91 91),Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z6466,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R (R Z7433 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u78 78),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),Z1156,Z1156⟩,⟨Z2082,(R (R Z5561 u45 45) u109 109),Z2082,Z2082⟩,⟨(R u121 Z2934 121),Z6813,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨(R Z1367 u31 31),(R Z5038 u79 79),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2268 u42 42),(R (R Z5833 u45 45) u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7048,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4635 u45 45) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1761,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1761,Z1761⟩,⟨(R u116 Z2598 116),(R (R Z6232 u64 64) u128 128),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3470,(R (R Z7271 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R Z4801 u78 78) u91 91),Z864,Z864⟩,⟨Z1973,Z5366,Z1973,Z1973⟩,⟨(R u53 Z2754 53),(R Z6546 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3692,Z7496,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4032 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1195,(R Z4938 u79 79),Z1195,Z1195⟩,⟨(R u106 Z2175 106),Z5674,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2951 57),(R Z6874 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4326 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1439 96),(R (R Z5073 u86 86) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2385 106),Z5974,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7087,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z602,Z4702,Z602,Z602⟩,⟨Z1816,(R Z5216 u91 91),Z1816,Z1816⟩,⟨(R u116 Z2648 116),(R Z6334 u46 46),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3540,Z7315,Z3540,Z3540⟩⟩,⟨⟨Z942,(R Z4838 u78 78),Z942,Z942⟩,⟨Z2011,(R (R (R Z5423 u45 45) u91 91) u109 109),Z2011,Z2011⟩,⟨(R Z2805 u86 86),(R Z6658 u46 46),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3776,(R (R Z7556 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R (R Z7642 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4874 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2044,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2044,Z2044⟩,⟨(R u117 Z2848 117),Z6737,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4157 u45 45) u86 86) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R Z4977 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u47 47),(R (R Z5728 u45 45) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z6933,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,(R (R Z4392 u45 45) u109 109),Z436,Z436⟩,⟨Z1520,(R Z5106 u86 86),Z1520,Z1520⟩,⟨Z2481,Z6078,Z2481,Z2481⟩,⟨Z3375,(R Z7178 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4748 u78 78) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1900 117),(R (R Z5285 u45 45) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2715 116),Z6406,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3586,(R (R Z7392 u46 46) u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7720 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z4895 u78 78),Z1093,Z1093⟩,⟨Z2067,Z5530,Z2067,Z2067⟩,⟨(R u57 Z2916 57),Z6787,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,Z4218,Z281,Z281⟩,⟨Z1329,(R Z5011 u79 79),Z1329,Z1329⟩,⟨Z2238,(R (R Z5820 u45 45) u109 109),Z2238,Z2238⟩,⟨(R Z3076 u52 52),(R (R Z6998 u47 47) u94 94),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4520,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1698 65),(R Z5141 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R (R Z6168 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3422,(R Z7205 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4766 u78 78) u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1959,(R Z5326 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,(R (R Z7449 u46 46) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3990 u78 78) u91 91),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u4 Z153 4)⟩,⟨Z1162,(R (R Z4918 u79 79) u86 86),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5565 u45 45) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2938 121),(R Z6829 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4282 u45 45) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1403,(R Z5048 u79 79),Z1403,Z1403⟩,⟨(R u106 Z2272 106),(R (R Z5837 u45 45) u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3180 u64 64),(R Z7058 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4642 u45 45) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,(R Z5181 u86 86),Z1782,Z1782⟩,⟨Z2605,Z6270,Z2605,Z2605⟩,⟨Z3491,(R (R Z7286 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z885,(R (R Z4806 u78 78) u91 91),Z885,Z885⟩,⟨Z1977,(R (R Z5391 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2758 53),(R (R Z6556 u46 46) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3725,Z7504,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4050 u79 79) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),(R Z4950 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2179 106),(R (R Z5682 u45 45) u109 109),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2973 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4337 u45 45) u91 91) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1470 u31 31),(R Z5079 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5990 u94 94),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u95 Z3257 95),Z7107,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4718,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1825 4),Z5224,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2694 116),(R (R Z6347 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3547,(R (R Z7331 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R Z968 u91 91),(R Z4845 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2018,(R Z5443 u91 91),Z2018,Z2018⟩,⟨(R u53 Z2810 53),(R Z6674 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3784,(R Z7568 u94 94),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R (R Z7666 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2050,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2050,Z2050⟩,⟨(R (R Z2880 u52 52) u64 64),Z6749,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z228,(R Z4170 u86 86),Z228,Z228⟩,⟨Z1299,(R Z4995 u79 79),Z1299,Z1299⟩,⟨Z2220,Z5743,Z2220,Z2220⟩,⟨(R u57 Z3015 57),(R Z6942 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4402,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5111 u86 86),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2487,Z6106,Z2487,Z2487⟩,⟨Z3382,(R Z7184 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z716,(R (R Z4752 u78 78) u86 86),Z716,Z716⟩,⟨(R u117 Z1913 117),(R (R Z5289 u45 45) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),Z6426,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,Z7400,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z4901 u78 78),Z1101,Z1101⟩,⟨Z2072,Z5536,Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z6793,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z304,Z4226,Z304,Z304⟩,⟨Z1338,(R (R (R Z5029 u45 45) u79 79) u109 109),Z1338,Z1338⟩,⟨Z2247,(R (R Z5825 u45 45) u109 109),Z2247,Z2247⟩,⟨(R u116 Z3093 116),(R (R Z7026 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4593,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1712,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6184,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7228 u94 94),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R Z4782 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1964,Z5334,Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R Z6494 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,(R (R Z7473 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4004 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u95 Z1166 95),(R Z4923 u79 79),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R u106 Z2163 106),Z5582,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2942 121),(R (R Z6844 u46 46) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4297,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1419 u32 32),(R Z5055 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2279 106),Z5861,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3205 u128 128),Z7069,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4658,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1796,(R Z5192 u86 86),Z1796,Z1796⟩,⟨Z2633,Z6294,Z2633,Z2633⟩,⟨Z3503,Z7295,Z3503,Z3503⟩⟩,⟨⟨Z914,(R (R Z4812 u78 78) u91 91),Z914,Z914⟩,⟨(R Z2001 u47 47),(R (R Z5395 u45 45) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2762 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3730,(R (R Z7511 u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4068 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R (R Z4955 u79 79) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2183 106),(R (R Z5686 u45 45) u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2977 121),Z6904,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4346 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1485 95),(R Z5084 u86 86),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2444,Z6010,Z2444,Z2444⟩,⟨Z3331,(R Z7118 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4734 u78 78) u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1836 4),Z5232,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2699 116),Z6358,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3564,(R Z7343 u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z976 4),(R Z4850 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2024,(R Z5451 u91 91),Z2024,Z2024⟩,⟨(R u53 Z2820 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3791,(R (R Z7593 u46 46) u94 94),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3809,(R (R Z7622 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z4855 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,(R Z5462 u91 91),Z2029,Z2029⟩,⟨(R u117 Z2835 117),Z6716,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4126 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R (R Z4965 u79 79) u91 91),Z1235,Z1235⟩,⟨(R u106 Z2188 106),Z5699,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6914 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4358 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1507,(R (R Z5091 u86 86) u91 91),Z1507,Z1507⟩,⟨(R Z2452 u79 79),(R (R Z6028 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3352,(R (R Z7151 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z658,(R (R Z4740 u78 78) u79 79),Z658,Z658⟩,⟨(R u68 Z1857 68),Z5252,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2705 116),Z6382,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3575,(R (R Z7358 u46 46) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z4883 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2059,(R Z5506 u91 91),Z2059,Z2059⟩,⟨Z2895,(R (R Z6763 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z251,(R Z4186 u86 86),Z251,Z251⟩,⟨Z1311,(R Z5001 u79 79),Z1311,Z1311⟩,⟨Z2226,(R (R Z5793 u45 45) u109 109),Z2226,Z2226⟩,⟨(R u121 Z3037 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4483 u45 45) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5131 u86 86),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2498,(R Z6130 u94 94),Z2498,Z2498⟩,⟨Z3390,Z7194,Z3390,Z3390⟩⟩,⟨⟨Z758,(R (R Z4759 u78 78) u86 86),Z758,Z758⟩,⟨Z1937,Z5297,Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3914 u91 91),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1153 u31 31),(R (R (R Z4906 u79 79) u86 86) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2079,Z5557,Z2079,Z2079⟩,⟨(R u121 Z2931 121),Z6801,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z330,Z4248,Z330,Z330⟩,⟨(R Z1363 u31 31),(R (R (R Z5034 u45 45) u79 79) u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2264 u42 42),(R (R Z5830 u45 45) u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7038,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4629 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u106 Z1746 106),(R (R (R Z5168 u45 45) u86 86) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2581 u52 52),(R Z6222 u47 47),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3465,(R (R Z7253 u46 46) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z851 65),(R Z4795 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1970,(R (R Z5355 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2751 117),(R Z6538 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3686,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4019 u45 45) u78 78) u109 109),(R (R Z7837 u46 46) u47 47),(R u68 Z162 68)⟩,⟨Z1182,(R Z4934 u79 79),Z1182,Z1182⟩,⟨(R u106 Z2171 106),Z5659,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2947 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4314 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1435,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1435,Z1435⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨Z3211,(R (R Z7081 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),Z4688,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1813,(R Z5210 u91 91),Z1813,Z1813⟩,⟨(R u116 Z2645 116),Z6322,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3536,(R Z7304 u47 47),Z3536,Z3536⟩⟩,⟨⟨Z928,(R Z4823 u78 78),Z928,Z928⟩,⟨Z2008,Z5413,Z2008,Z2008⟩,⟨(R u117 Z2784 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3762,(R (R Z7528 u47 47) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z5478 u91 91),Z2038,Z2038⟩,⟨(R u117 Z2845 117),Z6732,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4141 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R Z4973 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨(R u57 Z3002 57),Z6926,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1517,(R (R Z5101 u86 86) u91 91),Z1517,Z1517⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6050,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z666,(R (R Z4745 u78 78) u79 79),Z666,Z666⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5261,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2710 116),(R (R Z6399 u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3582,(R Z7384 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R (R Z7693 u46 46) u94 94),(R u65 Z33 65)⟩,⟨Z1088,(R Z4889 u78 78),Z1088,Z1088⟩,⟨Z2064,Z5525,Z2064,Z2064⟩,⟨(R u116 Z2904 116),(R Z6776 u47 47),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z277 u86 86),Z4198,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1317,(R Z5008 u79 79),Z1317,Z1317⟩,⟨Z2234,Z5813,Z2234,Z2234⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6982 u94 94),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z514,Z4502,Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z5136 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),(R Z6154 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3417,(R Z7199 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z780,(R (R Z4763 u78 78) u86 86),Z780,Z780⟩,⟨Z1952,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1952,Z1952⟩,⟨(R u117 Z2738 117),Z6470,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3639,(R Z7434 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3984 u78 78),(R (R Z7759 u46 46) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u95 Z1157 95),(R (R Z4914 u79 79) u86 86),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2083,(R (R Z5562 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4265,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R Z5040 u79 79),Z1394,Z1394⟩,⟨(R u106 Z2269 106),(R (R Z5834 u45 45) u109 109),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7050 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4637 u45 45) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,(R Z5174 u86 86),Z1765,Z1765⟩,⟨(R u116 Z2599 116),Z6234,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3471,(R (R Z7277 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z869,(R (R Z4802 u78 78) u91 91),Z869,Z869⟩,⟨Z1974,Z5371,Z1974,Z1974⟩,⟨(R u53 Z2755 53),(R Z6550 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3696,(R (R Z7500 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4038 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1198,(R (R (R Z4944 u45 45) u79 79) u109 109),Z1198,Z1198⟩,⟨(R u106 Z2176 106),Z5676,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2953 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4328 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1444 u91 91),(R Z5074 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2386 106),Z5978,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7094 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z611,Z4704,Z611,Z611⟩,⟨Z1817,(R Z5220 u91 91),Z1817,Z1817⟩,⟨(R u116 Z2649 116),(R Z6338 u47 47),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3542,(R (R Z7319 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2012,(R Z5424 u91 91),Z2012,Z2012⟩,⟨(R u53 Z2807 53),(R Z6662 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3778,(R (R Z7560 u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R (R Z7648 u46 46) u94 94),(R u65 Z20 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4875 u78 78),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2045,(R (R (R Z5484 u45 45) u91 91) u109 109),Z2045,Z2045⟩,⟨Z2857,(R Z6738 u94 94),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z4978 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R (R Z5729 u45 45) u109 109),Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z6934,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,Z4394,Z440,Z440⟩,⟨(R Z1521 u32 32),(R (R (R Z5107 u45 45) u86 86) u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2482,(R Z6086 u46 46),Z2482,Z2482⟩,⟨Z3376,Z7180,Z3376,Z3376⟩⟩,⟨⟨Z706,(R (R Z4749 u78 78) u79 79),Z706,Z706⟩,⟨(R u117 Z1903 117),(R (R Z5286 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2716 116),(R Z6410 u94 94),(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3589,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1096,(R Z4896 u78 78),Z1096,Z1096⟩,⟨Z2068,Z5531,Z2068,Z2068⟩,⟨(R u57 Z2917 57),(R Z6789 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z301,Z4220,Z301,Z301⟩,⟨(R Z1335 u94 94),(R (R (R Z5021 u45 45) u79 79) u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2239,(R (R Z5821 u45 45) u109 109),Z2239,Z2239⟩,⟨(R u116 Z3086 116),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4521 u45 45) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5144 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6170,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R (R Z7214 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4767 u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1961,Z5329,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3647,(R (R Z7450 u47 47) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3992 u78 78) u91 91),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u4 Z154 4)⟩,⟨(R u95 Z1163 95),(R (R Z4919 u79 79) u86 86),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5568,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2939 121),Z6834,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4286,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1404,(R Z5049 u79 79),Z1404,Z1404⟩,⟨Z2274,Z5843,Z2274,Z2274⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7064 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4645 u45 45) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1787,(R Z5183 u86 86),Z1787,Z1787⟩,⟨Z2611,(R Z6278 u46 46),Z2611,Z2611⟩,⟨Z3495,(R (R Z7287 u46 46) u47 47),Z3495,Z3495⟩⟩,⟨⟨Z899,(R (R Z4809 u78 78) u91 91),Z899,Z899⟩,⟨Z1981,(R (R Z5392 u45 45) u109 109),Z1981,Z1981⟩,⟨(R u53 Z2759 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3726,Z7506,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4052 u79 79) u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1213 96),(R Z4951 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2180 106),(R (R Z5683 u45 45) u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2974 121),Z6888,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z384,(R (R (R Z4338 u45 45) u91 91) u109 109),Z384,Z384⟩,⟨(R Z1471 u31 31),(R (R (R Z5080 u45 45) u86 86) u109 109),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2432,(R Z5992 u94 94),Z2432,Z2432⟩,⟨(R Z3258 u128 128),(R Z7108 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4722,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1827 4),Z5226,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2695 116),(R (R Z6348 u64 64) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3548,(R Z7339 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R Z969 u91 91),(R Z4846 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2020,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2020,Z2020⟩,⟨(R u53 Z2817 53),(R Z6678 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3786,(R (R Z7577 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R (R Z7672 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2052,(R Z5488 u91 91),Z2052,Z2052⟩,⟨(R (R Z2881 u52 52) u64 64),Z6750,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z242,(R Z4172 u86 86),Z242,Z242⟩,⟨Z1300,(R Z4996 u79 79),Z1300,Z1300⟩,⟨Z2221,Z5749,Z2221,Z2221⟩,⟨(R u121 Z3026 121),(R Z6943 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4406,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u95 Z1594 95),(R Z5112 u86 86),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2489,Z6110,Z2489,Z2489⟩,⟨Z3384,(R Z7185 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R Z1919 u109 109),(R (R Z5290 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2722 53),Z6430,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3595,(R Z7401 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R Z7743 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z4902 u78 78),Z1129,Z1129⟩,⟨Z2073,Z5538,Z2073,Z2073⟩,⟨(R u57 Z2926 57),Z6794,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z317,Z4230,Z317,Z317⟩,⟨(R Z1339 u94 94),(R (R (R Z5030 u45 45) u79 79) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2248,(R (R Z5826 u45 45) u109 109),Z2248,Z2248⟩,⟨(R u116 Z3098 116),(R (R Z7030 u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z546,(R (R Z4622 u45 45) u109 109),Z546,Z546⟩,⟨(R Z1734 u42 42),(R Z5161 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7235 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R Z4787 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,Z5336,Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6496 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3680,(R (R Z7478 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u95 Z1169 95),(R Z4925 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u106 Z2164 106),Z5584,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2943 121),(R (R Z6845 u47 47) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4298,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1420 u32 32),(R Z5056 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2280 106),Z5864,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7071,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1802,(R Z5193 u91 91),Z1802,Z1802⟩,⟨(R Z2634 u52 52),Z6298,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3527,(R Z7297 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R Z915 u86 86),(R Z4815 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2003 u47 47),(R (R Z5396 u45 45) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),Z6630,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3732,(R Z7512 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4090 u45 45) u79 79) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1218,(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),Z1218,Z1218⟩,⟨(R u106 Z2184 106),Z5693,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6905,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4350 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 Z1487 95),(R Z5086 u86 86),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2448 u109 109),(R Z6014 u46 46),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3337,(R (R Z7127 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z653,(R (R Z4735 u78 78) u79 79),Z653,Z653⟩,⟨(R u68 Z1848 68),Z5233,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2700 116),(R Z6362 u94 94),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3566,Z7348,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2025,(R Z5452 u91 91),Z2025,Z2025⟩,⟨(R u53 Z2821 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3792,(R (R Z7594 u47 47) u94 94),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R (R Z7626 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z4856 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6718,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4130 u86 86) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R Z4967 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨Z2999,(R (R Z6916 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z422 65),(R Z4362 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1508,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1508,Z1508⟩,⟨(R (R Z2453 u79 79) u109 109),Z6034,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3353,(R (R Z7162 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z660,(R (R Z4742 u78 78) u79 79),Z660,Z660⟩,⟨(R u68 Z1859 68),Z5254,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2706 116),(R Z6390 u47 47),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3577,(R (R Z7359 u47 47) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z4885 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2060,(R Z5508 u91 91),Z2060,Z2060⟩,⟨(R u116 Z2897 116),Z6768,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z253,Z4190,Z253,Z253⟩,⟨Z1312,(R (R (R Z5004 u45 45) u79 79) u109 109),Z1312,Z1312⟩,⟨Z2228,(R (R Z5794 u45 45) u109 109),Z2228,Z2228⟩,⟨(R u121 Z3039 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4486,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1649 96),(R Z5133 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2501 u128 128),Z6142,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩,⟨⟨Z762,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),Z762,Z762⟩,⟨(R Z1945 u46 46),Z5303,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),Z6450,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,Z7428,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3978 u78 78) u86 86),(R (R Z7755 u46 46) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1154 u31 31),(R (R Z4907 u79 79) u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2080,(R (R Z5559 u45 45) u109 109),Z2080,Z2080⟩,⟨(R u121 Z2932 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4250,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1364 u31 31),(R (R (R Z5035 u45 45) u79 79) u109 109),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2265 u42 42),(R (R Z5831 u45 45) u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7040,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4633 u45 45) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u106 Z1749 106),(R (R (R Z5169 u45 45) u86 86) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2582 u52 52),(R (R Z6229 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3467,(R (R Z7254 u47 47) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z854 65),(R Z4798 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,Z5356,Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z6540 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3689,(R Z7491 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4024 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1186,(R Z4935 u79 79),Z1186,Z1186⟩,⟨(R u106 Z2173 106),Z5662,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),(R Z6870 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4316 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1436,(R Z5071 u86 86),Z1436,Z1436⟩,⟨Z2287,Z5966,Z2287,Z2287⟩,⟨(R (R Z3232 u47 47) u64 64),Z7083,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z595,Z4690,Z595,Z595⟩,⟨Z1814,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1814,Z1814⟩,⟨(R u116 Z2646 116),Z6326,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3538,(R (R Z7306 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z935,(R Z4824 u78 78),Z935,Z935⟩,⟨Z2009,Z5417,Z2009,Z2009⟩,⟨(R u117 Z2785 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3763,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R Z7633 u94 94),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4869 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2039,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2039,Z2039⟩,⟨(R u117 Z2846 117),Z6734,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4142 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R Z4975 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),Z5723,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),(R Z6928 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4389 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1518,(R Z5103 u86 86),Z1518,Z1518⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6054,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3372,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z669,(R (R Z4746 u78 78) u79 79),Z669,Z669⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5267,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2713 116),(R (R Z6400 u64 64) u128 128),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3583,(R (R Z7387 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z34 65)⟩,⟨Z1090,(R Z4892 u78 78),Z1090,Z1090⟩,⟨Z2065,Z5526,Z2065,Z2065⟩,⟨(R Z2909 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4200,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1322,(R Z5009 u79 79),Z1322,Z1322⟩,⟨Z2236,(R (R Z5817 u45 45) u109 109),Z2236,Z2236⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z515,Z4506,Z515,Z515⟩,⟨(R u1 Z1668 1),(R Z5137 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2505 u128 128),(R Z6158 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3418,(R (R Z7201 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4764 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1954,(R Z5320 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2739 117),Z6474,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3641,(R Z7441 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3986 u78 78),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R (R Z4916 u79 79) u86 86),Z1158,Z1158⟩,⟨(R u57 Z2097 57),(R (R Z5563 u45 45) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2936 121),(R Z6825 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4277,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1396,(R Z5043 u79 79),Z1396,Z1396⟩,⟨(R u106 Z2270 106),(R (R Z5835 u45 45) u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3158,(R (R Z7052 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4638 u45 45) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1770,(R Z5176 u86 86),Z1770,Z1770⟩,⟨(R u116 Z2601 116),(R Z6254 u94 94),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3472,(R Z7280 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z877,(R (R Z4804 u78 78) u91 91),Z877,Z877⟩,⟨Z1975,Z5388,Z1975,Z1975⟩,⟨(R u53 Z2756 53),(R Z6552 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3718,Z7501,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4042 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1203 u32 32),(R Z4947 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2177 106),(R (R Z5680 u45 45) u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2955 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4333 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,(R Z5076 u86 86),Z1447,Z1447⟩,⟨Z2388,Z5982,Z2388,Z2388⟩,⟨(R (R Z3237 u31 31) u47 47),Z7096,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z613,Z4706,Z613,Z613⟩,⟨Z1818,(R Z5221 u91 91),Z1818,Z1818⟩,⟨Z2665,(R (R Z6345 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3543,(R Z7322 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z966,(R Z4842 u78 78),Z966,Z966⟩,⟨Z2013,(R Z5429 u91 91),Z2013,Z2013⟩,⟨(R u53 Z2808 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3780,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R (R Z7649 u47 47) u94 94),(R u65 Z21 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2046,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2046,Z2046⟩,⟨Z2859,(R Z6744 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z219 65),(R Z4162 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),(R Z4991 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,(R (R Z5730 u45 45) u109 109),Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z6938,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z461,Z4398,Z461,Z461⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5108 u86 86),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2484,(R (R Z6098 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3378,Z7182,Z3378,Z3378⟩⟩,⟨⟨Z707,(R (R Z4750 u78 78) u79 79),Z707,Z707⟩,⟨(R u117 Z1907 117),(R (R Z5287 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2717 116),(R Z6412 u94 94),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3591,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R Z4897 u78 78),Z1098,Z1098⟩,⟨Z2070,(R (R Z5534 u45 45) u109 109),Z2070,Z2070⟩,⟨(R u57 Z2918 57),(R Z6790 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z302,(R (R Z4221 u45 45) u109 109),Z302,Z302⟩,⟨(R Z1336 u94 94),(R Z5024 u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2240,(R (R Z5822 u45 45) u109 109),Z2240,Z2240⟩,⟨(R u116 Z3087 116),(R (R Z7015 u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4589 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1703 65),(R Z5146 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6174,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4773 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1962,(R (R Z5332 u45 45) u109 109),Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3994 u78 78),Z7797,(R u4 Z155 4)⟩,⟨(R u95 Z1164 95),(R (R Z4920 u79 79) u86 86),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u121 Z2123 121),Z5570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z6835 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4290,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1415 u32 32),(R Z5052 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2276,Z5849,Z2276,Z2276⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7065 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4646 u45 45) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1789,(R Z5186 u86 86),Z1789,Z1789⟩,⟨Z2613,(R (R Z6290 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3498,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4810 u78 78) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1984,(R (R Z5393 u45 45) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3727,Z7507,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4056 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1215,(R (R Z4952 u79 79) u91 91),Z1215,Z1215⟩,⟨(R u106 Z2181 106),(R (R Z5684 u45 45) u109 109),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6898 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z387,(R (R (R Z4340 u45 45) u91 91) u109 109),Z387,Z387⟩,⟨(R Z1473 u31 31),(R Z5081 u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2433,Z6002,Z2433,Z2433⟩,⟨Z3317,(R Z7114 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4730,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1831 4),(R (R Z5227 u45 45) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2697 116),Z6350,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3550,(R Z7340 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z970,(R Z4847 u78 78),Z970,Z970⟩,⟨Z2021,(R Z5448 u91 91),Z2021,Z2021⟩,⟨(R u53 Z2818 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3787,(R Z7578 u94 94),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R (R Z7677 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2055,(R Z5492 u91 91),Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z6759,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z248,(R Z4174 u86 86),Z248,Z248⟩,⟨Z1302,(R Z4997 u79 79),Z1302,Z1302⟩,⟨Z2222,Z5750,Z2222,Z2222⟩,⟨(R u121 Z3027 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z469,Z4410,Z469,Z469⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z5113 u86 86),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2491,Z6114,Z2491,Z2491⟩,⟨Z3385,(R (R Z7187 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4754 u78 78) u86 86),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1924,(R (R Z5291 u45 45) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R (R Z6445 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R (R Z7410 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R (R Z7745 u47 47) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R Z4903 u78 78),Z1135,Z1135⟩,⟨Z2076,Z5540,Z2076,Z2076⟩,⟨(R u57 Z2927 57),(R Z6796 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z323,Z4234,Z323,Z323⟩,⟨(R Z1340 u94 94),(R (R (R Z5031 u45 45) u79 79) u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2252,(R (R Z5827 u45 45) u109 109),Z2252,Z2252⟩,⟨(R Z3101 u128 128),(R (R Z7031 u46 46) u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4625 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1738 u42 42),(R Z5163 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6210,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R (R Z7237 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,Z5338,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6502,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3682,(R (R Z7482 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4016 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u95 Z1172 95),(R (R (R Z4929 u45 45) u79 79) u109 109),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u106 Z2166 106),Z5586,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2944 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4302,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1431 96),(R Z5057 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2281 106),Z5865,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7072 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4678,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1803,Z5194,Z1803,Z1803⟩,⟨(R Z2635 u52 52),Z6302,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3530,Z7299,Z3530,Z3530⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z4818 u45 45) u78 78) u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2004,Z5399,Z2004,Z2004⟩,⟨(R u117 Z2780 117),Z6634,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3756,(R Z7518 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4092 u45 45) u79 79) u109 109),Z175,Z175⟩,⟨(R u96 Z1226 96),(R (R Z4959 u79 79) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2185 106),Z5694,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2979 121),Z6909,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4353 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u94 94),(R Z5087 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6016 u46 46),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3339,(R (R Z7133 u46 46) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z654,(R (R (R Z4736 u78 78) u79 79) u91 91),Z654,Z654⟩,⟨(R u68 Z1851 68),Z5247,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2701 116),Z6370,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3568,(R Z7349 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z982 4),(R Z4852 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2026,(R (R (R Z5456 u45 45) u91 91) u109 109),Z2026,Z2026⟩,⟨(R u53 Z2822 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3801,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32458 ok32458)
