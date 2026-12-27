import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 7674638245168773726220) (lf 90117)) (node (lf 55528894341157) (lf 116554944118812) (lf 7231952435987167510576) (lf 55528894341157)) (node (lf 6107553867) (lf 981883680853508148) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 9372026973210245202010) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384601) (lf 94566926450732) (lf 7231979438893234110478) (lf 1384601)) (node (lf 97318390292621) (lf 963857187447685150) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1135019264605519926) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1022418280415428628) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 8926462030) (lf 747680004065935382) (lf 14027202705)) (node (lf 1098977826827436180) (lf 94566053429292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 8855419042361449857082) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 124809335013408) (lf 3326229) (lf 3326229))) (node (node (lf 32437539397643) (lf 94563234840604) (lf 6789140497428692369440) (lf 32437539397643)) (node (lf 1564833) (lf 963869282075574318) (lf 1564833) (lf 1564833)) (node (lf 7584145481) (lf 8053882958) (lf 7584145481) (lf 7584145481)) (node (lf 3293511) (lf 1022425980218163268) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597573) (lf 9060073500) (lf 990899679556829196) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1135026961187029020) (lf 990910677089189936) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 9371864822732938641460) (lf 121510062301387) (lf 121510062301387)) (node (lf 958563) (lf 1144040757646000230) (lf 958563) (lf 958563))) (node (node (lf 42333143965709) (lf 138547391594542) (lf 792714901499101204) (lf 42333143965709)) (node (lf 34637770743823) (lf 9371783745845017919518) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510599237829) (lf 116556286296118) (lf 121510599237829) (lf 121510599237829)) (node (lf 14020088513050675347516) (lf 1022413882503069718) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 119855693889626) (lf 7674593214670058078230) (lf 83418980732527781374738436)) (node (lf 11511308765289616048152) (lf 954857684640120876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1135028616763703500) (lf 1144016568390189114) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3162407) (lf 91266109374502) (lf 3162407) (lf 3162407))) (node (node (lf 18144022454287) (lf 138546786975772) (lf 990893083829141536) (lf 18144022454287)) (node (lf 55530505183301) (lf 954865381221548078) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 963886876543598676) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 5903597691702104670220) (lf 3342681) (lf 3342681)))) (node (node (node (lf 565253) (lf 131950455947292) (lf 675618013457858574) (lf 565253)) (node (lf 3825606697) (lf 1144052852273938460) (lf 936857579513495612) (lf 3825606697)) (node (lf 5436465223) (lf 8855401024664405458996) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 124803965485068) (lf 2023651) (lf 2023651))) (node (node (lf 43433863553039) (lf 8926298166) (lf 738671706776043540) (lf 43433863553039)) (node (lf 1466419) (lf 7896161313535881281566) (lf 1466419) (lf 1466419)) (node (lf 5973401671) (lf 126451891093558) (lf 5973401671) (lf 5973401671)) (node (lf 17047716080) (lf 124805710135322) (lf 17047716080) (lf 17047716080))) (node (node (lf 87421443301523) (lf 126452763656294) (lf 828750296124751898) (lf 87421443301523)) (node (lf 33539064504365) (lf 918828890037256236) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523571231) (lf 9371927886321861476428) (lf 8523571231) (lf 8523571231)) (node (lf 3391797) (lf 1022431476434206768) (lf 3391797) (lf 3391797))) (node (node (lf 2080563215) (lf 126450682740764) (lf 6789194542823244169252) (lf 2080563215)) (node (lf 98530627489893313900199942) (lf 139646433083438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 9298239993616737894484) (lf 1958059) (lf 1958059)) (node (lf 3178857) (lf 990873291277369356) (lf 3178857) (lf 3178857)))) (node (node (node (lf 204817) (lf 1080950781048127518) (lf 990879888481452046) (lf 204817)) (node (lf 12550774955) (lf 86868129857566) (lf 12550774955) (lf 12550774955)) (node (lf 131955422757064) (lf 9372026952319524274228) (lf 131955422757064) (lf 131955422757064)) (node (lf 8389566549) (lf 78071969841166) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 1135009369605242938) (lf 7674674278363839266836) (lf 5435957263)) (node (lf 33538661720085) (lf 9371927861033094037534) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 981886979388588090) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1022408385615937568) (lf 3293449) (lf 3293449))) (node (node (lf 5972893717) (lf 86864505847836) (lf 101159096746010) (lf 5972893717)) (node (lf 34638576082975) (lf 9298140892434703007788) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 1144030862041055310) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 124807320944700) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 112156897542172) (lf 990906278237306916) (lf 2214830097)) (node (lf 5436416069) (lf 131948912345134) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 9298194958719975735382) (lf 8389500973) (lf 8389500973)) (node (lf 3391859) (lf 720652910220017676) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 7010591487311040937996) (lf 155655)) (node (lf 88255274414894044227608580) (lf 1144030862041055260) (lf 882802288551755824) (lf 88255274414894044227608580)) (node (lf 13758980235) (lf 98964100005940) (lf 13758980235) (lf 13758980235)) (node (lf 139654084813030) (lf 126451891093604) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1138699) (lf 98964972404782) (lf 990896381156114446) (lf 1138699)) (node (lf 130303739076749) (lf 1080950779504148510) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 119852807864374) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 1022425976996937748) (lf 8120901689) (lf 8120901689))) (node (node (lf 1812127763) (lf 139647037456462) (lf 936831191234068502) (lf 1812127763)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241098) (lf 1035930175722520634) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277079) (lf 1022418281489170468) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1080958476085461020) (lf 747685503100567584) (lf 18143888236565)) (node (lf 1450145) (lf 102258474139694) (lf 1450145) (lf 1450145)) (node (lf 8121098341) (lf 126451891093582) (lf 8121098341) (lf 8121098341)) (node (lf 3490125) (lf 124809335308356) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 9060139036) (lf 6124985643284297842702) (lf 1597575)) (node (lf 1035920284480454790) (lf 8053882908) (lf 120958627577912) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1035926877187457076) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 9372081028500401651824) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 98964972617780) (lf 882786895388688404) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 918821193455861790) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 117655797940278) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549853) (lf 1022421579084578838) (lf 16980549853) (lf 16980549853))) (node (node (lf 117110136316053) (lf 126452763508836) (lf 828744798835245078) (lf 117110136316053)) (node (lf 1531963) (lf 1035922479140749356) (lf 1531963) (lf 1531963)) (node (lf 1040475) (lf 112156897558604) (lf 1040475) (lf 1040475)) (node (lf 3309863) (lf 1022425978204897318) (lf 3309863) (lf 3309863))) (node (node (lf 34636831121431) (lf 98962757812252) (lf 936836688792485920) (lf 34636831121431)) (node (lf 97926681115941660810297348) (lf 102262634922030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811083) (lf 981901275053113428) (lf 811083) (lf 811083)) (node (lf 3490139) (lf 639588116927201292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1613957) (lf 139646432673799) (lf 720654007852548110) (lf 1613957)) (node (lf 11879653543) (lf 774706002561171486) (lf 120960775290940) (lf 11879653543)) (node (lf 5302181903) (lf 8855419039062914973748) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 1022425976460066828) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723237347941498886) (lf 138547525812278) (lf 990882087907393556) (lf 81605370723237347941498886)) (node (lf 3557187603) (lf 954849990474891294) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1144046255204073526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 15234203674) (lf 3260675) (lf 3260675))) (node (node (lf 711652314142883974) (lf 131950321795184) (lf 972865486348091418) (lf 711652314142883974)) (node (lf 68723570860077) (lf 1080958476085739564) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913288354633530064926) (lf 1144026463994675276) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3473719) (lf 138003474677808) (lf 3473719) (lf 3473719))) (node (node (lf 105014166282391) (lf 139646432886812) (lf 990888686051000356) (lf 105014166282391)) (node (lf 118210990497987) (lf 116556286296110) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056363) (lf 9372081013107238862932) (lf 2056363) (lf 2056363)) (node (lf 3359083) (lf 675616913946230796) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605869320014184452) (lf 1144001175697211422) (lf 7305658328797149446158) (lf 79791760605869320014184452)) (node (lf 837764100167843978) (lf 1144001175226794014) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131955422724240) (lf 954865381221548086) (lf 131955422724240) (lf 131955422724240)) (node (lf 7852433461) (lf 1022425976594284558) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 1080976069681348684) (lf 936830091722719252) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1134993975838277662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901717) (lf 102262635085882) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 87967574491168) (lf 3260685) (lf 3260685))) (node (node (lf 10268893333) (lf 86866653331484) (lf 114354578489370) (lf 10268893333)) (node (lf 69823216672815) (lf 94566053871660) (lf 69823216672815) (lf 69823216672815)) (node (lf 6912794663) (lf 1080981565829988430) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 124807857881148) (lf 3350935) (lf 3350935))) (node (node (lf 88521290481808) (lf 1135019264605519900) (lf 990888686185218086) (lf 88521290481808)) (node (lf 663625) (lf 1080990361923141678) (lf 663625) (lf 663625)) (node (lf 16980484301) (lf 1135024762164019286) (lf 16980484301) (lf 16980484301)) (node (lf 3539315) (lf 6789140486433576091660) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 855760899175579660) (lf 286731)) (node (lf 99517413531813) (lf 1080981565829988380) (lf 120958090706992) (lf 99517413531813)) (node (lf 44535388921869) (lf 7896044232040197341236) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510795824) (lf 1135039055815114852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 8926117934) (lf 990906276760911886) (lf 9597722763)) (node (lf 1062946280693907596) (lf 7527109338470707314718) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544182333624451366932) (lf 8053702710) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007707) (lf 1022435872601735188) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 981902375571374166) (lf 6493974572352735019030) (lf 12013723795)) (node (lf 1515577) (lf 8486313016404165951532) (lf 1515577) (lf 1515577)) (node (lf 137453652033738) (lf 1144016568390025274) (lf 137453652033738) (lf 137453652033738)) (node (lf 3178785) (lf 1022424878559035428) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025429) (lf 3624255516) (lf 6789194540624220913696) (lf 33537051025429)) (node (lf 13624713411) (lf 119852807667758) (lf 13624713411) (lf 13624713411)) (node (lf 8120999977) (lf 1135039055815114830) (lf 8120999977) (lf 8120999977)) (node (lf 3342673) (lf 124809335324742) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 116553869918215) (lf 7010429358823966933006) (lf 1335443)) (node (lf 1384489) (lf 126451891093532) (lf 7969930289725995352120) (lf 1384489)) (node (lf 121509793800333) (lf 1144013269854961716) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 1022398488668962828) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 1035926879268028468) (lf 6493974571253223391252) (lf 112711552868493)) (node (lf 11216124826914795094032) (lf 963857187447881758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007206549) (lf 1135026961187029046) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884496544902529086) (lf 1130517865746268182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954862087049461892) (lf 138547391594596) (lf 891795194289553430) (lf 954862087049461892)) (node (lf 94905178124558541550600218) (lf 7527109346167288709164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 712735) (lf 1144026463994495052) (lf 712735) (lf 712735)) (node (lf 3522861) (lf 1022418282294476848) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 1135006070465789980) (lf 7969849211738563002400) (lf 4228128799)) (node (lf 117111747289283) (lf 1080976068271767598) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958125) (lf 1080980466318475348) (lf 1958125) (lf 1958125)) (node (lf 3408225) (lf 990869992742436876) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 810734803405406238) (lf 78069352316942) (lf 319495)) (node (lf 12416589993) (lf 9371720695450234617886) (lf 990906279982137406) (lf 12416589993)) (node (lf 62127843434573) (lf 1080962874132430900) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 1022398488803180558) (lf 1728691) (lf 1728691))) (node (node (lf 711647915559436422) (lf 954865384510095418) (lf 990883187419037716) (lf 711647915559436422)) (node (lf 12148170899) (lf 8486466131094915432478) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 918836583800078394) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 124807723647002) (lf 3449251) (lf 3449251))) (node (node (lf 963857191810515078) (lf 1144046255808168048) (lf 91263491948570) (lf 963857191810515078)) (node (lf 68723570810909) (lf 8043735273822407524396) (lf 68723570810909) (lf 68723570810909)) (node (lf 5973352481) (lf 9372026965513663807564) (lf 5973352481) (lf 5973352481)) (node (lf 3211577) (lf 882806688678707256) (lf 3211577) (lf 3211577))) (node (node (lf 87971601760398) (lf 102261292744732) (lf 7674674287159932289060) (lf 87971601760398)) (node (lf 1035937878814244998) (lf 1144031961552699438) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194661) (lf 9371927891819419615318) (lf 7584194661) (lf 7584194661)) (node (lf 3539307) (lf 720652908340920332) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1646727) (lf 94566925910060) (lf 792711603769704462) (lf 1646727)) (node (lf 33538393350157) (lf 8855247890182446678046) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 102262634922038) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 124809334865934) (lf 2023543) (lf 2023543))) (node (node (lf 10805715087) (lf 117656804573262) (lf 7674701299961603538964) (lf 10805715087)) (node (lf 99517816152213) (lf 1080950780041494558) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764553) (lf 8043735281518988918842) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260687) (lf 1022424878290599968) (lf 3260687) (lf 3260687))) (node (node (lf 10805780629) (lf 1035914782559158300) (lf 972881979022753818) (lf 10805780629)) (node (lf 17114325179) (lf 9371981911925203976236) (lf 17114325179) (lf 17114325179)) (node (lf 1071983720075411622) (lf 119853479051342) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227973) (lf 124809065988156) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 6711525404) (lf 855775192826740774) (lf 11208532131)) (node (lf 14564270279) (lf 1144046255204073518) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1080983764853358682) (lf 8523751535) (lf 8523751535)) (node (lf 3424633) (lf 7969732107153134878732) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8925855751) (lf 7674701295563557027852) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 119853479051292) (lf 7674728336952530599984) (lf 810742502000967812)) (node (lf 12248998395249496195084) (lf 9297996781644673400884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177905) (lf 1144052852273938532) (lf 16175177905) (lf 16175177905))) (node (node (lf 13624270987) (lf 9060515886) (lf 675621311992741908) (lf 13624270987)) (node (lf 26941189349391) (lf 837756398820868126) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237843) (lf 981901273039798326) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056411) (lf 124804636295190) (lf 2056411) (lf 2056411))) (node (node (lf 46731190509587) (lf 1080981567373705302) (lf 7674566193072293806102) (lf 46731190509587)) (node (lf 66524279136281) (lf 9371756731943835041836) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717709) (lf 1080966173204283450) (lf 139103053717709) (lf 139103053717709)) (node (lf 3178789) (lf 1022435873675477028) (lf 3178789) (lf 3178789))) (node (node (lf 33537319477261) (lf 119852807602204) (lf 7969786161343779700768) (lf 33537319477261)) (node (lf 8338874188302428700867) (lf 8053506094) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196221107966115880) (lf 1144052852273938510) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3490133) (lf 124809335406672) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 6711115783) (lf 675618011176157198) (lf 1089541)) (node (lf 335911) (lf 1135039055815114780) (lf 936853181466918972) (lf 335911)) (node (lf 8707800064226900869260) (lf 8855392017465150701620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007267) (lf 1022407284762116108) (lf 2007267) (lf 2007267))) (node (node (lf 918828891447050372) (lf 1144013270325116980) (lf 7674566191972782178324) (lf 918828891447050372)) (node (lf 16174686381) (lf 1080950779504345118) (lf 16174686381) (lf 16174686381)) (node (lf 9002984002601856041108) (lf 8053882934) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678910) (lf 138003474464790) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84023517438318590189256710) (lf 139647037456484) (lf 7674701301061115166742) (lf 84023517438318590189256710)) (node (lf 137451705688242) (lf 837764096744439852) (lf 137451705688242) (lf 137451705688242)) (node (lf 6107619407) (lf 8486466156383682871372) (lf 6107619407) (lf 6107619407)) (node (lf 3211569) (lf 1022421580829409328) (lf 3211569) (lf 3211569))) (node (node (lf 34636696870927) (lf 5234933788) (lf 7674737335355692335136) (lf 34636696870927)) (node (lf 954873085387358340) (lf 126450682937390) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941675) (lf 8855473099850629562452) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 666609714691473420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 86870478929950) (lf 6789122473134578204686) (lf 1368199)) (node (lf 3959791659) (lf 86866653462558) (lf 990906280519008326) (lf 3959791659)) (node (lf 7583965201) (lf 1035926878395613236) (lf 7583965201) (lf 7583965201)) (node (lf 8121131109) (lf 1022407284896333838) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 102263507681338) (lf 7674638249566820237332) (lf 1187857)) (node (lf 1482805) (lf 8486484145493424947230) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 918836586618650682) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 124809065988122) (lf 3178761) (lf 3178761))) (node (node (lf 3825410071) (lf 139646903238776) (lf 96761050169370) (lf 3825410071)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 981901273039798350) (lf 811075) (lf 811075)) (node (lf 3326265) (lf 1022435875017654328) (lf 3326265) (lf 3326265))) (node (node (lf 1318945) (lf 1144016568389681180) (lf 972867685371576356) (lf 1318945)) (node (lf 4899528773) (lf 119854821228590) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 1135024762163855446) (lf 8389501029) (lf 8389501029)) (node (lf 3457393) (lf 972854491231764492) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1646725) (lf 954857687928700972) (lf 828740400788733966) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 837756396002263070) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698586323) (lf 963882476215304246) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130491477332590612) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 131948912164869) (lf 7674737328758622568468) (lf 11879456909)) (node (lf 828761849185206420) (lf 1144001175227400222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311374647448) (lf 8043744288718243676218) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195157) (lf 1022431475360464928) (lf 3195157) (lf 3195157))) (node (node (lf 14563942553) (lf 1144001175226662940) (lf 972891874627551258) (lf 14563942553)) (node (lf 12819308721) (lf 9372080991117006307372) (lf 12819308721) (lf 12819308721)) (node (lf 8121016421) (lf 1135026961187029070) (lf 8121016421) (lf 8121016421)) (node (lf 3162439) (lf 1022424880303865918) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 138546787237916) (lf 7674701309857208188966) (lf 12013854883)) (node (lf 972891882211819716) (lf 837768490630168628) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927759) (lf 9298194960918998990938) (lf 7449927759) (lf 7449927759)) (node (lf 3187075) (lf 7674593209172499939340) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 7969786150348663422988) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1080980466318344220) (lf 7674674293757002055728) (lf 88253503491431971867082756)) (node (lf 5302214667) (lf 98962757828660) (lf 5302214667) (lf 5302214667)) (node (lf 16175194343) (lf 1135026961187274842) (lf 16175194343) (lf 16175194343))) (node (node (lf 1646745) (lf 1135001673023848492) (lf 7305766415188206534670) (lf 1646745)) (node (lf 95119232770189) (lf 981871586225602590) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1144026463994478646) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 81370504724500) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 9060679758) (lf 792716001010728982) (lf 1204243)) (node (lf 1098979476296204436) (lf 1144008871808188460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6107521051) (lf 981886981401952314) (lf 6107521051) (lf 6107521051)) (node (lf 3162391) (lf 138003474546720) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 963864884028997660) (lf 738678303845810208) (lf 50031738724379)) (node (lf 12416589985) (lf 981883680853491758) (lf 12416589985) (lf 12416589985)) (node (lf 7584145449) (lf 138546787418190) (lf 7584145449) (lf 7584145449)) (node (lf 3342663) (lf 1022431477776384068) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138823) (lf 98964972404764) (lf 990906276626694156) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1144034160575987740) (lf 855785088431390776) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 963869282075787316) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 9372081023002843512934) (lf 958547) (lf 958547))) (node (node (lf 42334217805837) (lf 139646903238702) (lf 828743699054936084) (lf 42334217805837)) (node (lf 34637770711055) (lf 918821190637289502) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007239381) (lf 1144030862041055286) (lf 134705007239381) (lf 134705007239381)) (node (lf 1711436586065756220) (lf 1022418280549646358) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 83418980840614172431630340) (lf 1144034160575987717) (lf 990883187553255446) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 963864884029079596) (lf 12416622761) (lf 12416622761)) (node (lf 138553297895628) (lf 9372080998813587701818) (lf 138553297895628) (lf 138553297895628)) (node (lf 3211559) (lf 124805710315558) (lf 3211559) (lf 3211559))) (node (node (lf 34636831121435) (lf 139646432821276) (lf 855771894291857440) (lf 34636831121435)) (node (lf 55531042086981) (lf 102261292744750) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 9371909876321398472788) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 6051171644292049518604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155205) (lf 8926461980) (lf 7010438366023221690382) (lf 1155205)) (node (lf 401449) (lf 6641602572536254922782) (lf 972886377069330492) (lf 401449)) (node (lf 44535523106831) (lf 963869284357554228) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 137998105018380) (lf 2023635) (lf 2023635))) (node (node (lf 43433863667727) (lf 131950321729590) (lf 7010501419716539875348) (lf 43433863667727)) (node (lf 3691421747) (lf 8043735266125826129950) (lf 3691421747) (lf 3691421747)) (node (lf 5973401623) (lf 1135033558256894006) (lf 5973401623) (lf 5973401623)) (node (lf 3162371) (lf 124806381305882) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 1135033558861054054) (lf 87964957016090) (lf 118207768879251)) (node (lf 33539064504349) (lf 9298077842039919706156) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523538511) (lf 1035940071327170636) (lf 8523538511) (lf 8523538511)) (node (lf 3424565) (lf 936845487771353136) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 131948911968284) (lf 792723698397610020) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 981901273039798318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 9372026969911710318676) (lf 1859787) (lf 1859787)) (node (lf 3228009) (lf 675616911664529420) (lf 3228009) (lf 3228009)))) (node (node (node (lf 335889) (lf 86870479274014) (lf 738668408241160206) (lf 335889)) (node (lf 11611234443) (lf 1035914782559289374) (lf 11611234443) (lf 11611234443)) (node (lf 114912656949392) (lf 1144013269855305780) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566517) (lf 124804099702798) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 1135009369739460666) (lf 990893083023835156) (lf 2214731789)) (node (lf 64324987297813) (lf 1035914782559731742) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 102261292908602) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 1022413883174158368) (lf 3326217) (lf 3326217))) (node (node (lf 3825475609) (lf 810734797835190300) (lf 855785088431357978) (lf 3825475609)) (node (lf 69823216705583) (lf 9371927868729675431980) (lf 69823216705583) (lf 69823216705583)) (node (lf 6778560549) (lf 981902372551442510) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 107758783856700) (lf 3506491) (lf 3506491))) (node (node (lf 10625473221738958618640) (lf 1035940071326973980) (lf 6789194543922755797030) (lf 10625473221738958618640)) (node (lf 5973286981) (lf 8053882926) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 1080981566367072342) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 7674566187574735667212) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286727) (lf 3359103) (lf 7231952416195958210572) (lf 286727)) (node (lf 95119098552483) (lf 981902372551442460) (lf 891809487940714544) (lf 95119098552483)) (node (lf 14698504387) (lf 1135006070465806388) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 1135033558256894052) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 8925921326) (lf 7305793436785970806798) (lf 1006739467)) (node (lf 792728653582860428) (lf 86869472100382) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 6711525430) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496543863466033208) (lf 936830092997951508) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10134659219) (lf 116557158842452) (lf 120956345597974) (lf 10134659219)) (node (lf 34638307581975) (lf 810742496161595436) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453719216338) (lf 1080966172667314234) (lf 137453719216338) (lf 137453719216338)) (node (lf 3293463) (lf 90166597746724) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 94566053412892) (lf 7010510433512864399392) (lf 18143888236557)) (node (lf 104465954111648) (lf 112155286749230) (lf 104465954111648) (lf 104465954111648)) (node (lf 7584129097) (lf 1135033558256894030) (lf 7584129097) (lf 7584129097)) (node (lf 3457359) (lf 1022431477910601798) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204363) (lf 102263507337244) (lf 6493920524759159963662) (lf 1204363)) (node (lf 1035920284480454790) (lf 138546787418140) (lf 7674701319752812838968) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 1080962874132250676) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1144052852273938552) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098436) (lf 954862085975212084) (lf 936830091722440724) (lf 81000834017453136398098436)) (node (lf 62125695688749) (lf 9298077834343338311710) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 1144031961552699446) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980484317) (lf 1022424877619511318) (lf 16980484317) (lf 16980484317))) (node (node (lf 810731505810817156) (lf 126452897726564) (lf 7674674279463350894614) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1080958476085542956) (lf 34638710399003) (lf 34638710399003)) (node (lf 745503) (lf 1080976068271784012) (lf 745503) (lf 745503)) (node (lf 3375405) (lf 936839988602601510) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 1035926877187244060) (lf 972865486348320800) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 1135009369000722478) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 9298140914424935563348) (lf 811051) (lf 811051)) (node (lf 3539291) (lf 7010402336126691033100) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 139647037456412) (lf 747675606019424270) (lf 1105927)) (node (lf 12416524455) (lf 774706004037566494) (lf 7674728344649111994430) (lf 12416524455)) (node (lf 100949364581849158054887438) (lf 981883682867068980) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056371) (lf 1022431474018287628) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590043142) (lf 139646903238710) (lf 6494001592850987663380) (lf 81605370723245044590043142)) (node (lf 3959873587) (lf 9298113863140357341214) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 138546787582006) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 16844816410) (lf 3293443) (lf 3293443))) (node (node (lf 7895918115861830975622) (lf 131950456012912) (lf 120957016735770) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 94566053691436) (lf 68723570860061) (lf 68723570860061)) (node (lf 729169) (lf 1035940072535146572) (lf 729169) (lf 729169)) (node (lf 3506487) (lf 101161714024504) (lf 3506487) (lf 3506487))) (node (node (lf 105014166282383) (lf 918836583665713180) (lf 828752495416639524) (lf 105014166282383)) (node (lf 127008023060679) (lf 1144030862041055278) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 8486484176279750525014) (lf 1663147) (lf 1663147)) (node (lf 3391851) (lf 7010438364923710062604) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1187975) (lf 1144001175831429150) (lf 7674593210272011567118) (lf 1187975)) (node (lf 1417261) (lf 810734797969588254) (lf 1417261) (lf 1417261)) (node (lf 1080978823225868432) (lf 981886979388424246) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980549845) (lf 936826794463068174) (lf 16980549845) (lf 16980549845))) (node (node (lf 5436088337) (lf 112159112495180) (lf 972858889278554132) (lf 5436088337)) (node (lf 93091568025198314593222676) (lf 1144001175227236382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385241) (lf 1135009369000886330) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 124805307662368) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 963857187447488540) (lf 118753161871386) (lf 10805780631)) (node (lf 69823216672799) (lf 1144008871808630828) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563297027211302) (lf 117655797940302) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 114355853721660) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1144026463994478620) (lf 828753594928267302) (lf 2617548835)) (node (lf 729161) (lf 126451891093550) (lf 729161) (lf 729161)) (node (lf 16980484269) (lf 1144031961552978006) (lf 16980484269) (lf 16980484269)) (node (lf 3252619) (lf 738667308729532428) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 936825693676208140) (lf 548875)) (node (lf 6641602578041397330052) (lf 117655797940252) (lf 7674701315354766327856) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 8043618184630142189620) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194321) (lf 1144046255204073572) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476770955) (lf 116557158711342) (lf 990910674807488526) (lf 11476770955)) (node (lf 1062944631225090188) (lf 837756397344473118) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 138546787237942) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007675) (lf 120956211978260) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 117654455762951) (lf 6789122477532624715798) (lf 14161207443)) (node (lf 31339772813337) (lf 8855247897879028072492) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733455565) (lf 8855473085556978401338) (lf 121510733455565) (lf 121510733455565)) (node (lf 3211553) (lf 936838889090973732) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025421) (lf 102258474074140) (lf 792721499374354464) (lf 33537051025421)) (node (lf 14161584323) (lf 6711328814) (lf 14161584323) (lf 14161584323)) (node (lf 8121098313) (lf 1144046255204073550) (lf 8121098313) (lf 8121098313)) (node (lf 3375445) (lf 972891875365814352) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 117656804573212) (lf 7231790287708884205582) (lf 1597587)) (node (lf 2751782949) (lf 1135033558256893980) (lf 990906279579484216) (lf 2751782949)) (node (lf 130306960629901) (lf 7896161325630509187124) (lf 130306960629901) (lf 130306960629901)) (node (lf 111830139851395718072385586) (lf 1022399588180606988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 1080962875541815348) (lf 6789122476433113088020) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 981871586225799198) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406084) (lf 1144034160575987766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783983) (lf 1022435872735952918) (lf 17114783983) (lf 17114783983))) (node (node (lf 954862087250813060) (lf 139646433263621) (lf 936831191234347030) (lf 954862087250813060)) (node (lf 94905178115550791936065562) (lf 837764093925867564) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1040463) (lf 954875277900152908) (lf 1040463) (lf 1040463)) (node (lf 3457327) (lf 96763667513392) (lf 3457327) (lf 3457327))) (node (node (lf 17044242358287) (lf 1144013269854748700) (lf 990896382364074016) (lf 17044242358287)) (node (lf 117111747322053) (lf 1144026463994478638) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941731) (lf 116556286427220) (lf 1941731) (lf 1941731)) (node (lf 3440993) (lf 666609712409772044) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 86870344515614) (lf 855761998686928910) (lf 581639)) (node (lf 828759099802173604) (lf 810734797835321374) (lf 990910678028714046) (lf 828759099802173604)) (node (lf 7583965263) (lf 98964100382772) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056518695862450) (lf 1022399588314824718) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79174434898054) (lf 963872583899070522) (lf 6789194534027151147028) (lf 79174434898054)) (node (lf 12550824099) (lf 8855401012569777553438) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7896125300132025040954) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 124807857881114) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 138547391594616) (lf 855775192826560538) (lf 1253401)) (node (lf 68723570745373) (lf 954857685714108460) (lf 68723570745373) (lf 68723570745373)) (node (lf 193519952724000) (lf 1144026463994839116) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227961) (lf 1022424879901212728) (lf 3227961) (lf 3227961))) (node (node (lf 104464343359638) (lf 1080966172666970140) (lf 990893084097576996) (lf 104464343359638)) (node (lf 8486466154191170060422) (lf 119853479051310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1035945568885309526) (lf 8389533805) (lf 8389533805)) (node (lf 3285391) (lf 828739301008424972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187973) (lf 837764097616855084) (lf 7305703364793423233038) (lf 1187973)) (node (lf 33538124849165) (lf 810734802398773278) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933443) (lf 1135009369000722486) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 1022399588717477908) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 8926298190) (lf 7969849205141493235732) (lf 11879456911)) (node (lf 101716973625493) (lf 9298239963929923944478) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764505) (lf 954865382295502906) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293455) (lf 1130511269347491872) (lf 3293455) (lf 3293455))) (node (node (lf 12416393365) (lf 1080950779503951900) (lf 120959030247450) (lf 12416393365)) (node (lf 17114325151) (lf 9372026947921477763116) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 1035947767908483150) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260741) (lf 14764761148) (lf 3260741) (lf 3260741))) (node (node (lf 11476967587) (lf 126450682937372) (lf 936839987327369254) (lf 11476967587)) (node (lf 14027399365) (lf 138546787581998) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 119854821310554) (lf 7584211023) (lf 7584211023)) (node (lf 3449251) (lf 990882087370522636) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 86870478536732) (lf 7969849200743446724620) (lf 1138821)) (node (lf 810742502202318980) (lf 1035947767908483100) (lf 7674737344151785357360) (lf 810742502202318980)) (node (lf 12249124497688531386380) (lf 9371783757939645825076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16174948529) (lf 9298240003512342544486) (lf 16174948529) (lf 16174948529))) (node (node (lf 909820592747806859) (lf 126452763508782) (lf 7010438369321756573716) (lf 909820592747806859)) (node (lf 34637904994343) (lf 8855274911780210950174) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530437) (lf 116554944118838) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 1022405086409916438) (lf 2056379) (lf 2056379))) (node (node (lf 29139004497941) (lf 117655797940229) (lf 990879889018322966) (lf 29139004497941)) (node (lf 11511025036863824265240) (lf 837764092583657516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510666338508) (lf 9298239979323086733370) (lf 121510666338508) (lf 121510666338508)) (node (lf 3195173) (lf 124809335046180) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 126450682675228) (lf 828750296393383968) (lf 33537050976269)) (node (lf 1613893) (lf 138546787041326) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 963886875201421396) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 138003474939984) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 9060515868) (lf 5903633721598635327502) (lf 106501)) (node (lf 3288670245) (lf 1144046255204073500) (lf 972881979022753852) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 9371900851529957670964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007251) (lf 1022408384273760268) (lf 2007251) (lf 2007251))) (node (node (lf 918828891648401540) (lf 1144013270459334708) (lf 7969714097152671875092) (lf 918828891648401540)) (node (lf 16174686377) (lf 86869472296990) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 138546787418166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089213) (lf 124805307432986) (lf 2089213) (lf 2089213))) (node (node (lf 84023517546404981246148614) (lf 1080990361923141637) (lf 990896381692985366) (lf 84023517546404981246148614)) (node (lf 137451705688234) (lf 9297996777246626889772) (lf 137451705688234) (lf 137451705688234)) (node (lf 6107619359) (lf 8855401037858544992332) (lf 6107619359) (lf 6107619359)) (node (lf 3244337) (lf 1022424879364341808) (lf 3244337) (lf 3244337))) (node (node (lf 2080595983) (lf 117653515976732) (lf 7969930276531855818784) (lf 2080595983)) (node (lf 954875284410613892) (lf 131948912164910) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958115) (lf 1035944470581657684) (lf 1958115) (lf 1958115)) (node (lf 3424613) (lf 7231790286609372577804) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 963857190736281630) (lf 720654009731645454) (lf 1630343)) (node (lf 3959808043) (lf 954849988058660894) (lf 990910679236673616) (lf 3959808043)) (node (lf 101553901283135817486237712) (lf 9371981916323250487348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131093) (lf 1022408384407977998) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973581) (lf 102261292744711) (lf 990888684977258516) (lf 1140973581)) (node (lf 33538930286629) (lf 8855419026968287068190) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 9371864826031473524794) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 15235514394) (lf 3211529) (lf 3211529))) (node (node (lf 5972893719) (lf 139646433427463) (lf 855780690384781338) (lf 5972893719)) (node (lf 34638576148527) (lf 963864886311043116) (lf 34638576148527) (lf 34638576148527)) (node (lf 811043) (lf 116554944118862) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 124809335210040) (lf 3359035) (lf 3359035))) (node (node (lf 2214846493) (lf 112155421147164) (lf 120957285400612) (lf 2214846493)) (node (lf 5436416071) (lf 1135026961187029038) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 1144031961552814166) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 120955674509324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253521) (lf 981879285692973100) (lf 855761998687207438) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 918821190502891550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 112156897542198) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1022407285298987028) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 131950321729614) (lf 990906277163565076) (lf 14026940557)) (node (lf 1098979476296319140) (lf 9372080983420424912926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 977398781112287384) (lf 8855401027962940342330) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227925) (lf 1130517866417356832) (lf 3227925) (lf 3227925))) (node (node (lf 14564139161) (lf 810742494416699420) (lf 120960238354458) (lf 14564139161)) (node (lf 12819308705) (lf 98959670804526) (lf 12819308705) (lf 12819308705)) (node (lf 6913040457) (lf 1144034160575987790) (lf 6913040457) (lf 6913040457)) (node (lf 3211591) (lf 1022435875420307518) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 139646433083420) (lf 990896382766727206) (lf 12013887651)) (node (lf 1663051) (lf 918833285130797108) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 9371981937213971415130) (lf 7449927727) (lf 7449927727)) (node (lf 3219847) (lf 6789194529629104635916) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 990888684440387596) (lf 548869)) (node (lf 88255274414891845003001860) (lf 116556286296092) (lf 990893084902883376) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1035926877187260468) (lf 13758980291) (lf 13758980291)) (node (lf 17114734831) (lf 1144034160576233562) (lf 17114734831) (lf 17114734831))) (node (node (lf 1646761) (lf 1144008872278605868) (lf 7674701296663068655630) (lf 1646761)) (node (lf 97318390243469) (lf 86868129923102) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 116553870327862) (lf 14698569923) (lf 14698569923)) (node (lf 17114783959) (lf 124804502355988) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 138547391594574) (lf 82467398828054) (lf 1543675923)) (node (lf 34638441930791) (lf 810742494550982700) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696388194831515674) (lf 9298140900131284402234) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 1022408385884373028) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 981879282806915100) (lf 990882088712699936) (lf 50031738740763)) (node (lf 1515697) (lf 1135006070465789998) (lf 1515697) (lf 1515697)) (node (lf 8121016393) (lf 139646433263694) (lf 8121016393) (lf 8121016393)) (node (lf 3440973) (lf 1130517868833275972) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204359) (lf 98959536390151) (lf 990910674673270796) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 126450683117596) (lf 936849882932019256) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 981883680853704756) (lf 121509793849541) (lf 121509793849541)) (node (lf 958515) (lf 1135039055815180400) (lf 958515) (lf 958515))) (node (node (lf 80999653353768227677749252) (lf 98964972421172) (lf 81367887200276) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 7822338308443889827870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237781) (lf 1035945568885194806) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436586065690684) (lf 82470016352278) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83418980840616371656237060) (lf 1144034160575987719) (lf 792716001816215574) (lf 83418980840616371656237060)) (node (lf 12416622745) (lf 981879282806997036) (lf 12416622745) (lf 12416622745)) (node (lf 745559) (lf 954875276826361932) (lf 745559) (lf 745559)) (node (lf 3227943) (lf 1022421580158320678) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 837768490630152220) (lf 882793492458733600) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 1035930175722176558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 981901273710936148) (lf 909387) (lf 909387)) (node (lf 3440987) (lf 6124958620587021942796) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 9060679708) (lf 7674521152677973508110) (lf 1220741)) (node (lf 466985) (lf 774706000950558750) (lf 972891874627551292) (lf 466985)) (node (lf 5436465167) (lf 9371909858729212428340) (lf 5436465167) (lf 5436465167)) (node (lf 2023603) (lf 1022421578413490188) (lf 2023603) (lf 2023603))) (node (node (lf 81604190059559036492267526) (lf 8926462006) (lf 7231862348601457147924) (lf 81604190059559036492267526)) (node (lf 3959857203) (lf 954849989132714014) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1144040757645852726) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 124806918242330) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 1144040757645852677) (lf 855771894291628058) (lf 118208171548823)) (node (lf 68723570860085) (lf 9371864818334892130348) (lf 68723570860085) (lf 68723570860085)) (node (lf 5839118367) (lf 1080976068271964236) (lf 5839118367) (lf 5839118367)) (node (lf 3522869) (lf 1022435874480783408) (lf 3522869) (lf 3522869))) (node (node (lf 4228112399) (lf 8053506076) (lf 7674638258362913259556) (lf 4228112399)) (node (lf 98531217821732469624815622) (lf 116554944118830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 1135023662652391508) (lf 1859755) (lf 1859755)) (node (lf 3309929) (lf 5903633720499123699724) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598033) (lf 1134993976442454046) (lf 7674584203072756809742) (lf 598033)) (node (lf 12550758563) (lf 86869472034846) (lf 12550758563) (lf 12550758563)) (node (lf 1080978823225868432) (lf 9372080995515052818484) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564565) (lf 1022421578547707918) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 1144016568860000314) (lf 855765297222090772) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1080950779504525342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 1035930175722340410) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 1130500274231050272) (lf 3195149) (lf 3195149))) (node (node (lf 5972959257) (lf 86865042718748) (lf 120958627545114) (lf 5972959257)) (node (lf 69823216705567) (lf 1035922479141126188) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 117654455763022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 124807723647036) (lf 3522875) (lf 3522875))) (node (node (lf 10805829785) (lf 1080976068271767580) (lf 792724797909237798) (lf 10805829785)) (node (lf 598085) (lf 138546787418158) (lf 598085) (lf 598085)) (node (lf 16175177933) (lf 9298239994716249522262) (lf 16175177933) (lf 16175177933)) (node (lf 3473779) (lf 7969714092754625363980) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 7674674273965792755724) (lf 548871)) (node (lf 99517145063587) (lf 117654455762972) (lf 936845484885508144) (lf 99517145063587)) (node (lf 14698504331) (lf 1144013269854765108) (lf 14698504331) (lf 14698504331)) (node (lf 62129722499121) (lf 1144040757645852772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812045835) (lf 102263507337262) (lf 7674728318260832927758) (lf 1812045835)) (node (lf 1062946280693907620) (lf 1134993975837900830) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 126450682937398) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 1022431474555158548) (lf 1024123) (lf 1024123))) (node (node (lf 12013707411) (lf 116557293060180) (lf 6051252714582900473878) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 7896017206044386557996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 137453719216330) (lf 102262635266106) (lf 137453719216330) (lf 137453719216330)) (node (lf 3326231) (lf 124805576097828) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477275) (lf 1135001672419213340) (lf 7674593220167616217120) (lf 33537319477275)) (node (lf 4765294659) (lf 5234933806) (lf 4765294659) (lf 4765294659)) (node (lf 7584129065) (lf 1144040757645852750) (lf 7584129065) (lf 7584129065)) (node (lf 3244369) (lf 1130517868967493702) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 102263641554972) (lf 6789068429939049660430) (lf 1335435)) (node (lf 126455112851590) (lf 139646433263644) (lf 7969849224932702535736) (lf 126455112851590)) (node (lf 121510062301325) (lf 98964100202548) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 16845135932) (lf 811091) (lf 811091))) (node (node (lf 95117487743115) (lf 981883683739484212) (lf 120956211380244) (lf 95117487743115)) (node (lf 62125695688721) (lf 9371864810638310735902) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 1080983764853276726) (lf 134705007206597) (lf 134705007206597)) (node (lf 1139548161054703836) (lf 1022425977131155478) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 954846693886673028) (lf 131950321729636) (lf 990893083158052886) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 1135001672419295276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 712783) (lf 112158239735884) (lf 712783) (lf 712783)) (node (lf 3440941) (lf 1022435873809694758) (lf 3440941) (lf 3440941))) (node (node (lf 34636831121423) (lf 1080962874132037660) (lf 120957016965152) (lf 34636831121423)) (node (lf 112713432342723) (lf 1144016568389681198) (lf 112713432342723) (lf 112713432342723)) (node (lf 614443) (lf 9371927890719907987540) (lf 614443) (lf 614443)) (node (lf 3244383) (lf 7305550241306580729868) (lf 3244383) (lf 3244383)))) (node (node (node (lf 122887) (lf 774706006386376734) (lf 792711602964217870) (lf 122887)) (node (lf 11879653541) (lf 774706005379743774) (lf 7674737351848366751806) (lf 11879653541)) (node (lf 1712209) (lf 9371927873127721943092) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1022435872064864268) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044522893318) (lf 918836587491065914) (lf 7010510426915794632724) (lf 81605370723245044522893318)) (node (lf 12550840499) (lf 9371900839435329765406) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 139646433427510) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326211) (lf 124807320944666) (lf 3326211) (lf 3326211))) (node (node (lf 963853893275631750) (lf 1135039056419192944) (lf 90163980304410) (lf 963853893275631750)) (node (lf 33538661785629) (lf 1135001672419491884) (lf 33538661785629) (lf 33538661785629)) (node (lf 729121) (lf 9371981929517390020684) (lf 729121) (lf 729121)) (node (lf 3522871) (lf 124806918275128) (lf 3522871) (lf 3522871))) (node (node (lf 105014031999119) (lf 102259816349724) (lf 7010591500505180471332) (lf 105014031999119)) (node (lf 127008023044291) (lf 1080981565829988398) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 8855419057754612645974) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457387) (lf 7674521151578461880332) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1253511) (lf 94566925844524) (lf 7969741115451901263886) (lf 1253511)) (node (lf 33538393350181) (lf 6862999530218191224862) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 102261292744758) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1022431474152505358) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436219409) (lf 1144026464464650316) (lf 120956211658772) (lf 5436219409)) (node (lf 101716973740197) (lf 1035914783767707678) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901657) (lf 1144016568389845050) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 137999447195680) (lf 3211535) (lf 3211535))) (node (node (lf 12416393367) (lf 981871586225405980) (lf 14764441626) (lf 12416393367)) (node (lf 69823216607263) (lf 8855473077860397006892) (lf 69823216607263) (lf 69823216607263)) (node (lf 1108016365720846534) (lf 1135024762163740750) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178821) (lf 124808529051708) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 117653516173340) (lf 7674674288259443916838) (lf 2885984291)) (node (lf 13490512069) (lf 1144040757645852718) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 9372081014206750490710) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 7231862344203410636812) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 972854491232043020) (lf 286739)) (node (lf 774711505958748292) (lf 1135024762163740700) (lf 7969849220534656024624) (lf 774711505958748292)) (node (lf 44535388872717) (lf 8855274923874838855732) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194289) (lf 138546787582052) (lf 16175194289) (lf 16175194289))) (node (node (lf 13624254603) (lf 119855693643822) (lf 5903633724897170210836) (lf 13624254603)) (node (lf 1062946280693858444) (lf 7896044219945569435678) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 139646433083446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072827) (lf 124809334915092) (lf 2072827) (lf 2072827))) (node (node (lf 945853788350218387) (lf 1035945568885194759) (lf 720658407778156566) (lf 945853788350218387)) (node (lf 66524279136309) (lf 810742498980167724) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 1035930176930496570) (lf 139103053766869) (lf 139103053766869)) (node (lf 3277089) (lf 936838890701586468) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 5234868252) (lf 7231916398394055458848) (lf 18143888187405)) (node (lf 13624729795) (lf 126450682740782) (lf 13624729795) (lf 13624729795)) (node (lf 8121098281) (lf 138546787582030) (lf 8121098281) (lf 8121098281)) (node (lf 3391829) (lf 1022435876628267088) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 119855827861532) (lf 7674512145478718750734) (lf 1597603)) (node (lf 3288670247) (lf 1144040757645852700) (lf 882809985133166652) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 8043735278220454035508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023669) (lf 124803965206540) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 98964972961844) (lf 720657308266528788) (lf 918813498284261508)) (node (lf 11879686313) (lf 86868130119710) (lf 11879686313) (lf 11879686313)) (node (lf 8117540287063797563540) (lf 126450683117622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783935) (lf 120956346195990) (lf 17114783935) (lf 17114783935))) (node (node (lf 1237015) (lf 139646903238756) (lf 972859988790181910) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 8043618180232095678508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 647199) (lf 8855392030659290234956) (lf 647199) (lf 647199)) (node (lf 3522863) (lf 124806381404208) (lf 3522863) (lf 3522863))) (node (node (lf 34636696870935) (lf 102258474139676) (lf 7674728328156437577760) (lf 34636696870935)) (node (lf 7822338331541218279556) (lf 119852807864366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056429) (lf 1135023662652227668) (lf 2056429) (lf 2056429)) (node (lf 3473761) (lf 5903624713299868942348) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1171591) (lf 86870478733342) (lf 120955808727054) (lf 1171591)) (node (lf 1400875) (lf 86865042849822) (lf 7674737355146901635140) (lf 1400875)) (node (lf 7583965261) (lf 1144013269855141940) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 124804099424270) (lf 2007157) (lf 2007157))) (node (node (lf 86871083442310) (lf 981886982274367546) (lf 792714902304587796) (lf 86871083442310)) (node (lf 12550824083) (lf 963857189729648670) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 918836585276473402) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 124808529051674) (lf 3547567) (lf 3547567))) (node (node (lf 1677910037) (lf 138547525812344) (lf 120957419438106) (lf 1677910037)) (node (lf 11658617006051033448476) (lf 9371900847131911159852) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 827491) (lf 9372081008709192351820) (lf 827491) (lf 827491)) (node (lf 3277113) (lf 1022425979412856888) (lf 3277113) (lf 3277113))) (node (node (lf 104464343359630) (lf 102262634922012) (lf 855774093315112996) (lf 104464343359630)) (node (lf 1035945575462789254) (lf 1035947767908483118) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194637) (lf 1080981565830103126) (lf 7584194637) (lf 7584194637)) (node (lf 3375473) (lf 76969840689164) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1253509) (lf 918828890909671468) (lf 7674638246268285353998) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 9297969747952281223198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933395) (lf 1144016568389681206) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 124804502077460) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940559) (lf 126450682937349) (lf 990896381558767636) (lf 14026940559)) (node (lf 134702591025317) (lf 9372026940224896368670) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374647496) (lf 8855392020763685584954) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326223) (lf 1022425977802244128) (lf 3326223) (lf 3326223))) (node (node (lf 14563877013) (lf 86869471903772) (lf 120959432949786) (lf 14563877013)) (node (lf 140200551866527) (lf 1135001672419835948) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 1080983764853276750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293509) (lf 15235514428) (lf 3293509) (lf 3293509))) (node (node (lf 12013838499) (lf 131948912164892) (lf 972868784883204134) (lf 12013838499)) (node (lf 14564270277) (lf 139646433427502) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 1144034160576069722) (lf 7584210991) (lf 7584210991)) (node (lf 3473785) (lf 747674507984289804) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 94566925828124) (lf 990896381021896716) (lf 1204357)) (node (lf 1368103) (lf 1080983764853276700) (lf 7969930285327948841008) (lf 1368103)) (node (lf 12249124496039062568972) (lf 918833285265195060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367919390896) (lf 9372026979807314968678) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1155085) (lf 131950321729582) (lf 7674521155976508391444) (lf 1155085)) (node (lf 26941189316623) (lf 837756400163045406) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307530389) (lf 1035944469373550646) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072701) (lf 1130491477466808342) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 117656804851798) (lf 747680005542428694) (lf 46732801187861)) (node (lf 94300641405253634983526424) (lf 918828887084285996) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138553297944788) (lf 9372026955618059157562) (lf 138553297944788) (lf 138553297944788)) (node (lf 3260709) (lf 1022413883576811558) (lf 3260709) (lf 3260709))) (node (node (lf 1302559) (lf 131948911902748) (lf 7674674284960909033504) (lf 1302559)) (node (lf 55530505150531) (lf 139646432886830) (lf 55530505150531) (lf 55530505150531)) (node (lf 893027) (lf 8486466160781729382484) (lf 893027) (lf 893027)) (node (lf 3211609) (lf 120960775381080) (lf 3211609) (lf 3211609)))) (node (node (node (lf 172037) (lf 126452897726492) (lf 6124994650483552600078) (lf 172037)) (node (lf 3825541157) (lf 138546787581980) (lf 120959030247484) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 8043744285419708792884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 1022413881831981068) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 102263507337270) (lf 990879888884105236) (lf 1171471)) (node (lf 16174686353) (lf 1134993975838097438) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 139646433263670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089201) (lf 137999446966298) (lf 2089201) (lf 2089201))) (node (node (lf 84023517546408279848181766) (lf 1080990363332509798) (lf 990906277297782806) (lf 84023517546408279848181766)) (node (lf 137451504287914) (lf 9371783753541599313964) (lf 137451504287914) (lf 137451504287914)) (node (lf 8523571279) (lf 963882478497087564) (lf 8523571279) (lf 8523571279)) (node (lf 3309873) (lf 1022425978875985968) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 119852807667740) (lf 990906277968871456) (lf 4228112411)) (node (lf 954875284611965060) (lf 8053702702) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2056431) (lf 9371981933915436531796) (lf 2056431) (lf 2056431)) (node (lf 3457381) (lf 7674512144379207122956) (lf 3457381) (lf 3457381)))) (node (node (node (lf 139271) (lf 1035914784774340638) (lf 7010483402019495477262) (lf 139271)) (node (lf 3959775243) (lf 963857187447619614) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579145) (lf 1080962874669400116) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131061) (lf 1022413881966198798) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 1080966174076698682) (lf 828743699323617300) (lf 2214731791)) (node (lf 33538930286613) (lf 981871588239163422) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270018969750) (lf 954865381221711930) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 16846127130) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 1144052852743716988) (lf 936845484885409818) (lf 2214797333)) (node (lf 34638576148511) (lf 9371909854331165917228) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892579) (lf 1080980466318344270) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 138003474743352) (lf 3391803) (lf 3391803))) (node (node (lf 2214846481) (lf 963882476215304220) (lf 7674701308757696561188) (lf 2214846481)) (node (lf 5973286983) (lf 1144034160575987758) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 8855473100950141190230) (lf 7315693613) (lf 7315693613)) (node (lf 3539313) (lf 6493974566855176880140) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1384593) (lf 94566926286892) (lf 936826793187835918) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 86866653528094) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 1080976068271767606) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 1022408384810631188) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 131948912164871) (lf 990910675210141716) (lf 11879587985)) (node (lf 1098979476296319124) (lf 94561624244268) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311374549144) (lf 963872582892437562) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277077) (lf 1022435873407041568) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 94561624227868) (lf 120960775290906) (lf 32437673631771)) (node (lf 1564857) (lf 837768490630152238) (lf 1564857) (lf 1564857)) (node (lf 6913040425) (lf 126450683117646) (lf 6913040425) (lf 6913040425)) (node (lf 3227975) (lf 124809335259198) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 963886874261880860) (lf 990906278371524646) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 98961281433652) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1080983765390327898) (lf 8523735119) (lf 8523735119)) (node (lf 3375485) (lf 792710504258076684) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 828739301277106188) (lf 90119)) (node (lf 88255274414894044026257412) (lf 1135023662652096540) (lf 855780690384879664) (lf 88255274414894044026257412)) (node (lf 14698520779) (lf 1080962874132054068) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 9372081016405773746266) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454317793767374980) (lf 1144008872412823596) (lf 7969849201842958352398) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1035914782559354910) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 117653516173366) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 1022424877485293588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 138547525812302) (lf 855766396733440022) (lf 1812111379)) (node (lf 34638441930775) (lf 6862999537914772619308) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 9371927876426256826426) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 1022413883442593828) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667420) (lf 6789149504627947126816) (lf 85232590831888008332066826)) (node (lf 1515681) (lf 1144013269854748718) (lf 1515681) (lf 1515681)) (node (lf 8121016361) (lf 1080990361923141710) (lf 8121016361) (lf 8121016361)) (node (lf 3457357) (lf 1022435875822960708) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 98965106622492) (lf 6051198666989325418510) (lf 1335431)) (node (lf 92370185240710) (lf 131948912345116) (lf 972878680487854136) (lf 92370185240710)) (node (lf 121509793849485) (lf 98962758025268) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 1144046255204139120) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 918833288956182580) (lf 855765297221812244) (lf 81000833945388945089052676)) (node (lf 91277957943849737030778894) (lf 7896125284738862252062) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771141) (lf 1080981565829988406) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675347516) (lf 124804636573718) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117110136283283) (lf 126450683117573) (lf 7674638250666331865110) (lf 117110136283283)) (node (lf 101716906541208) (lf 94564711317548) (lf 101716906541208) (lf 101716906541208)) (node (lf 745551) (lf 963882476215320652) (lf 745551) (lf 745551)) (node (lf 3260711) (lf 1022424878693253158) (lf 3260711) (lf 3260711))) (node (node (lf 18144022421519) (lf 98961281417244) (lf 891800691847692320) (lf 18144022421519)) (node (lf 97926681079912863791333380) (lf 1080966172666970158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 8855419056655101018196) (lf 909355) (lf 909355)) (node (lf 3473755) (lf 6493893502061884063756) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 138547391594524) (lf 990874390923231246) (lf 1351813)) (node (lf 11342766245) (lf 6862963501421172195358) (lf 120960238354492) (lf 11342766245)) (node (lf 43435743043599) (lf 8486484157588052852788) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056419) (lf 1022424876948422668) (lf 2056419) (lf 2056419))) (node (node (lf 81605370651179753903570950) (lf 138547391594550) (lf 7674584206371291693076) (lf 81605370651179753903570950)) (node (lf 3557187619) (lf 8855392005370522796062) (lf 3557187619) (lf 3557187619)) (node (lf 5839052823) (lf 131949449314358) (lf 5839052823) (lf 5839052823)) (node (lf 3227907) (lf 6644269082) (lf 3227907) (lf 3227907))) (node (node (lf 118208171532435) (lf 1144040757645852679) (lf 936836688792256538) (lf 118208171532435)) (node (lf 33539064438813) (lf 94564711514156) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523472927) (lf 112158239916108) (lf 8523472927) (lf 8523472927)) (node (lf 3424567) (lf 124809335144496) (lf 3424567) (lf 3424567))) (node (node (lf 88521357582479) (lf 138546787041308) (lf 7969786163542802956324) (lf 88521357582479)) (node (lf 98531217821735768226848774) (lf 1080980466318344238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056395) (lf 1144030862041350228) (lf 2056395) (lf 2056395)) (node (lf 3342697) (lf 6124994649384040972300) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598041) (lf 1134993976576671774) (lf 747675607495917582) (lf 598041)) (node (lf 12550758539) (lf 1134993975837835294) (lf 12550758539) (lf 12550758539)) (node (lf 131955422757008) (lf 102259816349750) (lf 131955422757008) (lf 131955422757008)) (node (lf 7852564533) (lf 1022424877082640398) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 112159112331340) (lf 882786895388966932) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 86869472477214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901719) (lf 1080966172667134010) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 1022418281220735008) (lf 3244301) (lf 3244301))) (node (node (lf 5973155865) (lf 837756396002066460) (lf 104457765879834) (lf 5973155865)) (node (lf 34638307647519) (lf 1080958476085919788) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 1035945568885194830) (lf 1892455) (lf 1892455)) (node (lf 3195197) (lf 108858295500860) (lf 3195197) (lf 3195197))) (node (node (lf 10805829777) (lf 112158239719452) (lf 7674638259462424887334) (lf 10805829777)) (node (lf 5973352521) (lf 139646433263662) (lf 5973352521) (lf 5973352521)) (node (lf 16175177901) (lf 9372026971011221946454) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 990879888347234316) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 990893082486964236) (lf 155659)) (node (lf 99517413499043) (lf 1035945568885194780) (lf 972874282441343024) (lf 99517413499043)) (node (lf 1679437) (lf 837768491972378676) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 131949449314404) (lf 7583965233) (lf 7583965233))) (node (node (lf 1812062219) (lf 112159112134702) (lf 990900779202691086) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1144001175226859550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623812) (lf 131948912164918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1040507) (lf 1130517865612050452) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 116557159006292) (lf 6125039690877872898070) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 8043591158634331406380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820241098) (lf 1135009369001066554) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244315) (lf 1022421580024102948) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 1144008871808172060) (lf 7969741125347505913888) (lf 15944730714125)) (node (lf 13356277955) (lf 116553870131246) (lf 13356277955) (lf 13356277955)) (node (lf 8121000009) (lf 131949449314382) (lf 8121000009) (lf 8121000009)) (node (lf 3260753) (lf 1022435875957178438) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597579) (lf 9060335644) (lf 666610814203101198) (lf 1597579)) (node (lf 126455045701766) (lf 1080990361923141660) (lf 990896383974686776) (lf 126455045701766)) (node (lf 130306155323533) (lf 1135006070466002996) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 1022395190134030348) (lf 811059) (lf 811059))) (node (node (lf 112711552835723) (lf 98964972798004) (lf 6051252713483388846100) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 954849988058923038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 119854821228598) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 1022431474689376278) (lf 2089087) (lf 2089087))) (node (node (lf 7822230218758660702340) (lf 8926462052) (lf 855766396733718550) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 1144008871808253996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1040471) (lf 1135019264605536332) (lf 1040471) (lf 1040471)) (node (lf 3457325) (lf 124809335062566) (lf 3457325) (lf 3457325))) (node (node (lf 2214846479) (lf 98964099989532) (lf 7674701306558673305632) (lf 2214846479)) (node (lf 117111478853827) (lf 112155421147182) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133264657432618) (lf 1035944469373681748) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3318163) (lf 7674485122781442850828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 810734803271188510) (lf 828740400520052750) (lf 188423)) (node (lf 12416524453) (lf 9297933719155262193694) (lf 7969930293024530235454) (lf 12416524453)) (node (lf 5436465229) (lf 1035926877187637300) (lf 5436465229) (lf 5436465229)) (node (lf 1859763) (lf 124809334849548) (lf 1859763) (lf 1859763))) (node (node (lf 711647915559436422) (lf 102263507501114) (lf 7674593213570546450452) (lf 711647915559436422)) (node (lf 12148170915) (lf 8043744273325080887326) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1144052852273938486) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 138001460477978) (lf 3416479) (lf 3416479))) (node (node (lf 963857191877664902) (lf 1144046255673950320) (lf 792724797103849498) (lf 963857191877664902)) (node (lf 68723570810925) (lf 1144008871808450604) (lf 68723570810925) (lf 68723570810925)) (node (lf 663585) (lf 1080976068808933452) (lf 663585) (lf 663585)) (node (lf 3178809) (lf 1022421581366280248) (lf 3178809) (lf 3178809))) (node (node (lf 855771900802154638) (lf 963872580610506780) (lf 7231952429390097743908) (lf 855771900802154638)) (node (lf 963880284776317062) (lf 117655797940270) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 981902374564741206) (lf 1941613) (lf 1941613)) (node (lf 3506539) (lf 990874390789013516) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1384583) (lf 810742499852582956) (lf 990883187016384526) (lf 1384583)) (node (lf 26941055082509) (lf 810734799580200990) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1080966172666970166) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 1022435872199081998) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731956877) (lf 1144026464598868044) (lf 7231979442191768993812) (lf 9731956877)) (node (lf 101716973740181) (lf 9298194927933650157598) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048106303450790821912) (lf 7896161328929044070458) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244303) (lf 1130507970812559392) (lf 3244303) (lf 3244303))) (node (node (lf 14563877015) (lf 86868129726492) (lf 936853181466918938) (lf 14563877015)) (node (lf 12819325087) (lf 1035922480349102124) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846502) (lf 1144031961552699470) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195205) (lf 118753900298300) (lf 3195205) (lf 3195205))) (node (node (lf 87650737709102135901454371) (lf 119852807864348) (lf 990893084231794726) (lf 87650737709102135901454371)) (node (lf 14027399367) (lf 131949449314350) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1035947767908565082) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 7674584201973245181964) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 120955674787852) (lf 548899)) (node (lf 810740302977712260) (lf 1144031961552699420) (lf 990896383437815856) (lf 810740302977712260)) (node (lf 12249124497688531386436) (lf 837768494790950964) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177937) (lf 139646433427556) (lf 16175177937) (lf 16175177937))) (node (node (lf 11476787339) (lf 8926298158) (lf 6789077440436839301140) (lf 11476787339)) (node (lf 26941189349415) (lf 8043618172535514284062) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308436063486509076) (lf 963886874261880886) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089211) (lf 138003474448404) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 1035945571099918422) (lf 7010483406417541988374) (lf 1220629)) (node (lf 66524279136297) (lf 9297969755648862617644) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766861) (lf 9371981919621785370682) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522851) (lf 972867686110003236) (lf 3522851) (lf 3522851))) (node (node (lf 33537319477269) (lf 117653515911196) (lf 7674638256163890004000) (lf 33537319477269)) (node (lf 14161600707) (lf 131948911968302) (lf 14161600707) (lf 14161600707)) (node (lf 13282160192310947151912) (lf 139646433427534) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3424597) (lf 1130522267685158992) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 6711115781) (lf 990873291411587086) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 131949449314332) (lf 891817184522125372) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 954862083760619572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056437) (lf 1022405085738827788) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 1135006071070359604) (lf 7010483405318030360596) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 1035914782559551518) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 131948912345142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718399) (lf 124809334931478) (lf 17114718399) (lf 17114718399))) (node (node (lf 84022336846697872777953286) (lf 139646433263623) (lf 120956345876502) (lf 84022336846697872777953286)) (node (lf 1126004372998078634) (lf 8855274919476792344620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040415) (lf 9371900864724097204300) (lf 1040415) (lf 1040415)) (node (lf 3178801) (lf 138000520937520) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 112155286749212) (lf 990899680899006496) (lf 2080595991)) (node (lf 918844288368394372) (lf 6711525422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 1144030862041186388) (lf 1941707) (lf 1941707)) (node (lf 3490145) (lf 6051198665889813790732) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 837756401169678366) (lf 6493974567954688507918) (lf 1237127)) (node (lf 3154485291) (lf 837756396002197534) (lf 7969930296323065118788) (lf 3154485291)) (node (lf 5436448785) (lf 8855473082258443518004) (lf 5436448785) (lf 5436448785)) (node (lf 8389599349) (lf 1022405085873045518) (lf 8389599349) (lf 8389599349))) (node (node (lf 86871016292486) (lf 102261292744709) (lf 7010555462912068419604) (lf 86871016292486)) (node (lf 837768498751226002) (lf 9371909846634584522782) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972895731106496662) (lf 8855355991966666555450) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 138002668584986) (lf 3383707) (lf 3383707))) (node (node (lf 2214797335) (lf 139646433427461) (lf 828759092217905178) (lf 2214797335)) (node (lf 11658900734477227950124) (lf 8043744281021662281772) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843875) (lf 963886874261880910) (lf 843875) (lf 843875)) (node (lf 3309881) (lf 1022431476971077688) (lf 3309881) (lf 3309881))) (node (node (lf 104464276177038) (lf 1135009369000722460) (lf 936838887815741476) (lf 104464276177038)) (node (lf 1646665) (lf 1080983764853276718) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 117655798054998) (lf 7584194605) (lf 7584194605)) (node (lf 3408241) (lf 936825693675929612) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384581) (lf 94566926106668) (lf 990888684574605326) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 9371756724247253647390) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 112155421147190) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 1022405086275698708) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 126452897726542) (lf 7674728321559367811092) (lf 10805715085)) (node (lf 134702591025301) (lf 1134993975838441502) (lf 134702591025301) (lf 134702591025301)) (node (lf 977398781112287384) (lf 954865383637680186) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178773) (lf 1130512368859136032) (lf 3178773) (lf 3178773))) (node (node (lf 12416458905) (lf 1134993975837704220) (lf 120959567183898) (lf 12416458905)) (node (lf 139650796044446) (lf 1144008871808794668) (lf 139650796044446) (lf 139650796044446)) (node (lf 7584145509) (lf 119854821228622) (lf 7584145509) (lf 7584145509)) (node (lf 3342661) (lf 16846127164) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 8053702684) (lf 120957419618342) (lf 11476983971)) (node (lf 14564335817) (lf 1144052852273938478) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1035947769116541018) (lf 8523735143) (lf 8523735143)) (node (lf 3506553) (lf 7010510422517748121612) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 8925855772) (lf 7674728317161321299980) (lf 1335429)) (node (lf 56628540203047) (lf 119854821228572) (lf 990906279042613296) (lf 56628540203047)) (node (lf 12249124497688531337228) (lf 8855355988668131672116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974965) (lf 1135033558257041510) (lf 974965) (lf 974965))) (node (node (lf 42334217674763) (lf 8926461998) (lf 720657306387431444) (lf 42334217674763)) (node (lf 34637904994319) (lf 9297996769550045495326) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785941) (lf 1080980466318344246) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711436586065756268) (lf 1022408384944848918) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83417800140907063963435012) (lf 1144031962157006934) (lf 7305658333195195957270) (lf 83417800140907063963435012)) (node (lf 11511308765289750265880) (lf 94563234922540) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553297944780) (lf 1135009369001230394) (lf 138553297944780) (lf 138553297944780)) (node (lf 3309861) (lf 1022418281623388198) (lf 3309861) (lf 3309861))) (node (node (lf 18144022454295) (lf 8053440540) (lf 7969822190140798730272) (lf 18144022454295)) (node (lf 46734412161093) (lf 102259816349742) (lf 46734412161093) (lf 46734412161093)) (node (lf 893003) (lf 8855401042256591503444) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 124809335472216) (lf 3277145) (lf 3277145)))) (node (node (node (lf 303109) (lf 131950321729564) (lf 6789077437138304417806) (lf 303109)) (node (lf 335909) (lf 139646433427484) (lf 936856480001851452) (lf 335909)) (node (lf 8707854109071898083468) (lf 8486466143189543338036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 76972458213388) (lf 2056439) (lf 2056439))) (node (node (lf 43432789811215) (lf 8926117942) (lf 6493992585651732906004) (lf 43432789811215)) (node (lf 1080961228892078224) (lf 1144001175227056158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 1080990361923141686) (lf 1761367) (lf 1761367)) (node (lf 2072817) (lf 124805575901210) (lf 2072817) (lf 2072817))) (node (node (lf 84023517546408279781031942) (lf 126451891093509) (lf 792721498568917018) (lf 84023517546408279781031942)) (node (lf 1126004372998078634) (lf 918828887218683948) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6107553823) (lf 9371909871923351961676) (lf 6107553823) (lf 6107553823)) (node (lf 3326257) (lf 936845486160740400) (lf 3326257) (lf 3326257))) (node (node (lf 34636696838159) (lf 6711328796) (lf 990910676015448096) (lf 34636696838159)) (node (lf 1630279) (lf 138546787237934) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 1080980466855444564) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 7969660049559096819724) (lf 3457383) (lf 3457383)))) (node (node (node (lf 204807) (lf 1080950780913909790) (lf 7674566188674247294990) (lf 204807)) (node (lf 11611234467) (lf 981871586225537054) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579089) (lf 9298239976024551850036) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566565) (lf 1022418280012775438) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 102263507845178) (lf 7010591491709087449108) (lf 3288473615)) (node (lf 31339638464533) (lf 9298140884738121613342) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 963872580610670650) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 1022407286104293408) (lf 3260681) (lf 3260681))) (node (node (lf 3825410069) (lf 1144052852877934716) (lf 120958090608666) (lf 3825410069)) (node (lf 69823216705591) (lf 8855419034664868462636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 116556286296142) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 104460248924220) (lf 3440955) (lf 3440955))) (node (node (lf 2214830105) (lf 981896874993221660) (lf 7969849213937586257956) (lf 2214830105)) (node (lf 598087) (lf 126450683117614) (lf 598087) (lf 598087)) (node (lf 8389501005) (lf 1035945570093285462) (lf 8389501005) (lf 8389501005)) (node (lf 3359091) (lf 6789122472035066576908) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1646737) (lf 1080958477495304236) (lf 120955809005582) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 954849988058726430) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698602707) (lf 112158239719478) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 1022413882368851988) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 131950455947342) (lf 720658405899059222) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 837764092583591980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311240331416) (lf 9371909862027747311674) (lf 119311240331416) (lf 119311240331416)) (node (lf 3293461) (lf 1130522264463933472) (lf 3293461) (lf 3293461))) (node (node (lf 50029859676187) (lf 837764092583575580) (lf 6125057710773940551712) (lf 50029859676187)) (node (lf 1564849) (lf 98961281417262) (lf 1564849) (lf 1564849)) (node (lf 8121098343) (lf 131948912345166) (lf 8121098343) (lf 8121098343)) (node (lf 3260743) (lf 138003474792510) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 981901273039798300) (lf 828759092486406192) (lf 1351717)) (node (lf 6107537483) (lf 963869282075590708) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 9298239996915272777818) (lf 8523735087) (lf 8523735087)) (node (lf 3391869) (lf 7010555458514021908492) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p31866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35e02a80d68aeb15742ba414b80ae052a0a6c0570299054602b8150829f015c0a740d580aa0352068c05501a102de02180b68177010c05d412f808a04ba0a4c05702914d7602281328ae715742b945718aba15c22b7c55d0add15b62ae856c8427011c109421b808e086a10bc047042d08660238218876f01241db43b580920ed21ddc04907750ee602483b8877b01241de43378d360cda19cc69b06710cee34d833a867b1a6c19e52758d1a49d2356c6950d594d3602a934ca4c31a649304027808e009a97bc69925ed08a602c8228a55b012495646c38d860062067c0cf012e4d6e04c85cca6b30f4c2af83970ca54d5e329811526a14d562e2826704ca194c9a9c481090600da9a8c5c50b86026c96d534fa3ca47fc1849124a69b03d49a4534b872a0f429a4c09901a109de2ee820104ed46de299852f1ad946168db856323094d1e23b84b8a68b14cc2948d78a6870fc41fa8398804f01bc0138216a683452c88d81b320c14a463469290a67f0d8c1ad88caa583197c12d87ff86c64b023d8c5530f621ffa99ec2b905294b062ff875b8d1a4b0236bc6d70eb54cee32f85d90d431a34350533985720984147472f8fb61cba99bc18f1d751a8e34686a2a4df096c9375335843a0aa415252c18d4218ae960862a8f171f6c3c553338ac648d27f0d3311fc2063c8a15331831206547ea5291a5221d6a997c2d70ca54cb6349825b06b60cb2995c7330ec14c7e98f8068a65301a498f80aaa64f180c2b747bd8fb61ef236ec7eb0dba01a23c6c78d00d14c1e034930704054c963dd87f310051c0e3fc87028fc320043f08632a6471e7437cc7fb0df14c8658c834516794c7e37286da8de70ac4062873d0f5e1bca98ec10502714c6634b93192637149429385291add4c6634c8697262f358c6e8852d1af5358e29785331ac54c560b781488ea71d4c39d531386d22eaa985cc732616333a3a3c7f30e8d1f8e3f987e30c651d0640087408dd71fe4375531186b6333a372c7fb0dc94c3e0bc80fd010d4c361af930b86c62e6a984c0ff010d1e4e3c98492a60f1c6c36d478d8dba1fac3c65305926a24e4043530381ea021a980c17b010d12f615e82bb010d12d625a863b09794bee34c850d0a1616fc97d52ff85aa0b4c96f479b8fe61e6a965c101010d4a3e3498183251d1d963b587648f7f1f6c3df52c98b5e4b2c3b0480b8d260d7c96446b18d260b2c1ae832c8c57202c3ad868f0d6218ac19652fda5161ff297dc6430d711ec640087b0a5f303cc06852f78b86193428752f58bc6028c94452f386a648f2930c40708f2144c28747578d361d5c19e926124bf0b4c16a92e08e2b1c5436fc6df00d11d5e34d85cb04ca099c92f47538fd61d4a395c7af0ead1b5e36b872a8f9b1f342d746cf8d9e1ffa978c4510c214bbe31e8651096d1e8e40687a2a50f1a6c20692870d36099c19e527b80fe020c0f447b78d3649ea369c6d30f6d4bb635786c089f319ac25b44f589ea020c27c52eb88f611f401b52e98d360dd435c433f8d360cfa26ec69b24d1135e26e864309ad4b9e2ff868f0cfa0da4358469f8d1e1a7c39a92e58d1e19ec2fb86b08ad7155c2b542298aba158411447c98dae1f242d746a78d4e4b8e2d787fd101a1f223d4c6d30f514b86206840b006d4b7e2048405006d4b762f5828ca5b7157c2b08036867f0dbc19f47878fb61e1a96cc5d708a20ff4051841aa5af1ffc40087d6a5ab49943ea52a38bda4a8a969c5f125a31a3c35852cf83f208ba966c2ab0c211cd6960880a8dab1b5439a47cb8f9616ba965c7db0f994b26165832ca58f096c1658334a58b174c961c68d0d3d142623c8508a58320343fe47338fb61cca113c059044d1b7e3e986dea57f0e3c1e84303808e091c0f8821685f30be431e8302a57b01641248226a57711fc285410f821e043432952b9859a0cda95bc6450ca2135295ac243048a4642959c04502e6021a958c1f104294aae02d92aaa55f016412f8228a55b157c1db52ab872a0f3a954c3e907ca46d2953c3ed07de10d2952c243047e46441429180a5471a6c13085cca2ff08d411d917ea54301641258086a53f090418d529d87de11a294dc55d0d2e1a0c3295299816602d42f6828c8167010c059471b8ff61c6a94ac24725294a5e1bd8383240d4a5602c81f104554a4e02c8249045900060098007000201a41e086d90ef31fe43bc52918dae1ff4353528f866618c428246d184020d3436847cf8f9e1a9c3fe86d70eb61f7c19685ab0c651f3e2ce85a10c660cb43f187f30ebd1cb61b792828da30e8c33280a30aaa15943dd86d10e5a1e1493885ad08391e263c485af0da61f3a946c47f0d32144420583d0a51720343ad526ba4d63872233c68f059619f419a92730d611186230807f08cd4a2622783fd08354a1e3288510a4bb49742885285a46a404420a9238a5071a6c130833aa4e3178c93852818bd60a42936c5550cce1774936527f859a0c0293ec09d03fe0a4a93dc339067618f42dc86aca4f31a64203850ea4ef1a542f484070d5a18ec28752758cc617841a786a0a4e7203c3aec8010eb949c6051827ca4df0b14196526d84021592935c5331b0d49a623f8510a4cf16bc40787cb90021f2a932c80d1015498e33586aca4c3143c328833ca4bf143c92ec485090e00da284c5150a112c0612d82591601) (ReplayFast.packedGroup 6 0x511e09b8015044151162d885bf0875510e3b48700a88305e427e543f810a01f4234543d87be1b72a1dc5b70b960a32a1cc323071550de2f5842f8cda1ab2211c423085e1732a1ac161020a131409d431d80c2018c344831c894f126c2538652a86710a423147218e42088aa18c42b08c550be01983cea85b0414090542b83ea085aa14c4cd09f9509e266814ca84b041c0c78120a8471c7c37f54218dca1bb2a0fc07b08c5507608f93db0271506e252812ca83311a4387c07b09f9061e084818702721c1c3875417894e0ee2a0ac09101de0342a09c6270c5e50469689273a4e60cb2a07c09301f602d2a06c24d042d502e1278214a813069c0ab93fb02121bbc3838138a80f11fc26c540589c636caa01d2450a9e46aaa00c59b25a14ffe0848136a7fb037c06e9196a7f7023c06353f981d6038482b50c5807a010401f90c4a06700f40209032a7ef3e3c2b48f2ca6cf4d9c35153f5a6a613629f9c6450ca213623fcc3ed0ff14fc60f58202a7df0a1410a53ed8d5219ac1dc8434a7d701240218438a7d30d4c2f086a4a7cf05d49ae53e585aa0cf29f1c4e3023a11bc24953e181ee02ea9efc16b029d4f7607880d4a7b71be438253d9836641729ebc11d05cd4f562278d3aa7a7195c351533d86a6198499e53d18bb615929e7c6e90df94f2e36f93caa79b030c84253cb8f3e13ba9e4c4e709c636fa9e3cce7089e335a9e2c66f0ca54f0e03d812ca7830d143ec53bf8cc21a8a9dec20105c915961d18564983f307c2278c2aa6ab0b349aa92b8a7771a1c32953b9812200da9dbc5e125854ed62ff8be8a76705a40a453b1859a0cf29d7c6870add4eb616683388ff718043fd53ab84ce0cea9d4c3510cc61a8a9d3c7bb0d154e9637087fc8e2b1c540f153a3810a020427f53a1871e12e29cfc65726394e762e58290a73705bc0a74d1b81ee10e262fd39b18be0d0c68d539b86a20d2c60a5399849608b29cbc07d010207a23a9c31b0ea60aca9cac07b08d54e4e0be832ea7230b3417e538f8d0a1ae29c6c37f0d714e2e0b5814895132a2429a8c8ea71301ec27f538786e24df29c2c261066d4e0e16686528f1b1e3422d53818bb2197c961537f812e035a9bec26125714dee132826725d54de604980b2a6ef083c146439387260ed29bac80f0d9e4b0a39ac7350d414dce1c783cea58f05f496353718c0e1a0c1f8856ca6df181c341856ca6db11dc259536b8cc24c729b4c3a50ed201a29b3c6cf0fdd1a9e1fe86a6a6cb05b40a4473d8e7a1b6a9b1c10f02554d8636d873d05614cf62f086a0a6731b14376533182764ca638186cca63b177c96152c784b60d2c35092a5a5fa0cc294cc0f501a94a3e07f81e88d4f1a3412d834b0d4d4a3628c83b8856b0adc15a8086a4df178434f525d8db61cf4159480d88fe143a400c0f301a91fee12b87cc8ff30e3c1e947f38d861b32379c0df0de51fc601d93288f9f1a343e740cf80aa033a3f5c3ff251d1fa634c925c8fcf010c94c47e5848a4a923efc05b2519119e1af84668fb7065c99847d98d2649ba3e9c04f26391f462f3933c8f87179c99c47b986b64b1a099c04302650cc63498330823f00f408f4207807e081a102c03f0409080e01f8202874f01041d343a580820e921d4c041075102a601d80a8814b00ec05240a78076029a055c03b015504ee027813a8273013c09c413f809e04fa09ec04f027904de0278136824700f409140c5809a0312064c04d0191031e02680c6819b013406640cb809a032a111c051044508960288224844301441104125807a04921d5c0410755082601f8208824300f409043c380a60f0a1e2c05307890f0602983c0878f014c1e3479590021e52370c80d0dc11b263e986c88ee71f4c3b947278fa61c9a38ec7d30e391ba63e986e88de31f4c378478f8fa61e3a3bfc7d30efd1b1e3f586c68efb1fac3e147718fd61dc2392c7eb0e491c1e3f587068df71fac37d476b8fd61df20f7c76b03dd1d363b5874c8e8b1dac3a247318ed61cc23ccc7b90f311f363ed87cc8f8f1f6c3ec47bb8fe61fc23a1c7f30e851e5e3f987968eef1fcc3dd47698ed21dda3e2c7690f8d1e863b487a08f231da43c847838ed21e0a3d7c7af0f891cf63d7873c8e531ebc394471f8f5e1c7a362c7fb0d891dbe3fd876e8ecf1fec3b346c38ff21b0a390c7f90e4118ce3f486328e2f1f9c31946e38fca18ca370c7df0c6516be3e885ae83df1c5c0f740698dc601a236dc6e100d11b6636d80688d9b1b6403440198d9a0062364c6c900311b2e36580188d8f1b1c00c46c58d8a006220ec3a30bb6199420e809d052607fc2b2432d8d260cb219ac69306690cbe349832e86671a4c19946a58d1a1a92282c6910a0915962aa85648da3178c368534b80b64d2a9a4c05526914d0e2af9342a62b015c98a52f980aa4be2993c55d264d4b3e02c92cea6bf091c11352638d2a498a95fc05b257d4b7613092dca4d31a6493452bb8d324aea95cc69b25714ac612392b084570164115422f80b208ba1e9c05b07a50f4602d83d0879f016c1e743d580b60f5235cc6970d7108b602c822c842b011c10a450d8d321432285c6990a15144634c85108a1f1a6428745098d32142293bc51724ed02e602180b8816b010c05a41fd8ac207f21ccc55f073104c60228130825b0114096412b808a04aa069c05501a5)) (q (ReplayFast.packedGroup 6 0x3a4261cd52d18723d647ca8e911e5a3d147bd83e901da057c0288ea9860a536261cd5171ea63cc47408f57091a183c61c4ea38bd6171414880f700860a3474486390d5a15742b0826b0d3a5514aa681712a3a519c0f482d9004a00ac081822b033a021c05a83d7085a3aa4a8a8ea30d123acaa8ac5c52a5e193c19b95150d123d347988f1f1e9e3b1414d830b2a970cac5c45515809e3d647ca8f871e5a3d140ac80ed00820c24a6c4ea9aa5e3aa43a78f951f0e3cb47a28eb301da183c020805102b24972754cf311e3e3d3c751829b06162e623a7c16706421d3c3a887030ece0d5c09b830706123c921abcea71d323aa41958356a9ef157435f8e890ac23b9c77e8ef10d125454aa594fd29ee39dcaa2954d0456331aaa6c169021604b2aa5ce890aba18e435f8ef11dce3bf43449515048a0f8c0b3864d0ac2122425c954b05b20844094812706421d643d084ef097e08ac0a68cc6aa97535c1818cc79dc215747738e9b061232e46608577198d546677395178aba1a24a8c4c59aa2e3162aa4d5491d0a0b6c73d554985ba0b7c78655479e460b7473e55159dd63b9c32786391dbe0bec16d9514aa8b0204108935caa8710b405a55418aba26a64d489aeaa7f08fc11c8f04aa7b0fa41f28f82a60f07ac983553baa76065c0c68e74aa773a140c48ec89d130e1c35f8e88aa6354c436c553981c603ac72555318df204924f1c55d1dd638dc73b8ef91de2066c20a89e713c615e44f04e898bd617147448385051954ae257843107755406a808da09d1317ac31c86ad1d1254ac2168460aa5b00f40208e86aa5717141c282909d130e1474454e7a9ce39040ca8e84a9cf065ca984e89a9c60bcc12794e70aba1584135822b0aba3a2477c8ef51dc23b8c2b4860f0d7649aa744d52f0aba54b4a9580512a723a2473f856907b628dc307893b03be5412a9cc05101d600f40ae8a3707d2065c79a95358c1e4972011c02300d602d2a73c5eb0c721ab4a739534aa070bcca7154e780b617142ae855f07de0f4ca2582930522011c127810129ce540c043552b9e4654ac73e553780a2013472d55358aba157c1e883f12a5154ce04880d2aa630664718552f848608e478e552d9eda3a34a95c197146d54a6a938efd0a963be2a93c54f0a9a3e52a92c7090271548e77881891da139ce74484c51ce554862ae8dd31bbe16246ee4a378aba28daa8fca051b52060c67b551d82e24d72a7ec55d1b7e36ee6d985771b7528de51b94fd2a3715fc2c48a24aa33316462995178aee317262bc57918ad54562b18c52a9af05a4a6b55138dd60312a71c56129c554467ad86891f3d543e21a950d805602d2a85c29d0de526a64d58579135154262b18ef0aa0f055c09c550581d24972a81c16d29fd54062ae8d9d0af2366aa7fc6410c9a15742af83d109b553f62ae8a2f945e15e451340ad810e02b496d54fb9f3215447cf54f98b5a1412a7bcef1091a3bf2413c55f09420ee2411c823104e021aa7ac42907e60edaa79c3091d3528de2ae8a31945228dc2bb8a30a8330fdca0c54f180d21da41d554ef87e603ec215846aa9db3c04a75ce4f03163b6aa25c0fb289553a639e82aea9cf05ec0438251049e0a3aa72c0fb08c5538e1278216a9c33b9c76f82df1ced537e25293e6a9bb040423454db8be219cc9684cf98a5e33e2a6cc6db0e564a7a3cfc3dd071a12341e284ef0efe1e7aa13c16f284d535e085812aa9ab0e3c1dc54d389a2134c32954d1849608aaa67c10b02d20532a66c1f10425532e07c80b2a9930a8c8f242d385a6099419b514d82e204aa5d7c45508a62eba860d14d1fd6063c8604d1b81fe346aa63c61b07155316299853714b1530e02b805503ad530692f94bca97f52ec19e54bda9760cda92fc65124bd52ee2e5826504ce1fa2a5cc67d25a120864109497a92e268aa5bc031042d52be2ae868713354f1625c8431096d266e23b93c49043208435e899c933305ac0a548219042190ca4b89a306e21c844cbc99b0afe267a410c821133252bc2928996a95f267ca5794b58afe266aa57d49713461a14a5754b38062089aa58c683295f0dc439054ad82da053a410c8210a22172c19e4821903e208492fd25f0a2152ae23f84d4a95313742e58336a94f146493154a58a2a498aa51c765102e4b42a50c40724d1527e37380a4a93b1d043f7549ba5a2169c196448b8e861eec3f182e709161a2a371c7cd0dc5526612c832ca92f14cc4ca42b7851a0a4c15b80b4a92b101c20583b6a9270ec41cc54918c8a0beaa47c5d30d495236166927f05f605cc096548ba4ca4b423eec7310fb9522614a8291041e098c01b548786961a92a42c663068a1a825d0cba129070d7c5c753558d364d52a40c661258551fe018802b02864fd2a3ec10f28cd51ee0a6947982260444329547787821bd63c186f4a8eb1294a335473891a51c60828122887f16c42df8438886f10fc2db8436a8df10cc21385cca8db0b4c132833ca8d70c6c39586fea8d30f641c6812128860e92a33c1710259519638f8774a8c70674a0a546182da092c193545f861615a4112545d8076039c366545b81c600ec02781050db21be4a2cc1950241515e083818902415156179812ea8a71e0c3865451891a0e341d247218c0e1ae238cc7210e31513e04084fca89b0404235544b885a11aaa24c0fb08d1) (ReplayFast.packedGroup 6 0x63c7fe80f72b0710c405a557faafe3ff2ac0c025003a0fcc984557f881e55f607b80b4aaf703c4068557981ee02caabbc0d120e155d61c39192aae706940f15571881e1054ab7c0b51ff955b60d09158aad7122424683b5241155a61c783ed0769559e1fa84f6aacb039c20a80a6aac71a24aaf5561811a029aaafc38723fd55760ac8245026e0c7caadc72b0e1555661f883ceaaaf024407780b4aaab131c1e05553821607340a5555182160532435c4790a1521a64358869010d553e1fb84fca87b014ca1e554b803a0094043554783ea0b5a17ac10f02590bb617a82ed0ca55516027819f0e2955061fb80ff08c554de21884a1076954b6029838d26d10bde1768216825f04bc17782f70ca554660d59506a8af0574a2b5515812602542e654cd848e5332a85c443018d02b601e80aca9fb071ca0a54f7871a15a41e140a981161054054496d92d225b429e8978a9c303bc05954d988ee137aa32c04301ee021aa28c3f708d5506e1ec838d07820e94a06c76f0ef550161eb807f0eda514420780b4a7e3131409c47e5820e0b7c08f427f846e1f9213ac2750b4209fa18dc6db0e560c6a9b9c02f01a54ab60ba941aa51b08cc0f582049f6711a42318f958bca10f27bdc09701a53d5e1f693729e9f01041f186de9e630fcc21484af07693b3604780c48fb71f6c7d9818d1f713a467668199031a38d2746c5c51d193a06aa48f091e9a0b847404e6d81ba39b2746c2930e9e0a42744c60f1df139f6252954c9a9715fc6d747e5860a0c6a3acc5771a951bce2ae8c4f18a615fc628435785c24fc2056c6df00471bf409040039d12000c1ab8f311d1a1f942f585c5051a157c31c86ad0eb209aca9d8e7d1d220844011954d1e9e06347b28ea7015a0f94027944b0c161bca7a7ced11d323b0c1f2804f0de6182c307944b1da902b679a8ea71eda54f4307804f0de5008e2f585c51d46529c0948127004602b2748c5610bd6085c03e80812a8a3a440954e8d9e62193c2e2833d0abe17ac31c86ad06ae1d640018e890b860a1417d87e52a7639f474694df1d923c347b28f710ac61a2468681831be6145493494051bad3cc60018e890bd618e435685c505221f947468ecd9d92062c7204ea3808e010c149435787ae0214041807f00063a242f586390d5a17142b0826b0fca54ec73e81631d460a441468357042e0b64766818d1d863b4412280e900823cc405a802b012204b472a84a5009a3aa476c4f318a3210b4aa68ed51e623a62766c16307ae01fc03c80711e6a3d9412280e900823b3405a92db085a042c7b68ea71e63183c027925c9d9b09141eb8083005602440968e63094a01347b88ea98dbe1a243aa83209d47000c3f2953b010601fc74485eb0c721ab43278e8d1d92062c720828505f604ac9ae8e918056529c05a4e8d9cfa54ec327855f0c7206640c68e35050a54ac17d8ebf1da2537c16d85631db21a246294e7d9e9a06347624cc781c630e604680a48fcb1afc51b46f38de6090479a818d1d851bce0b187e5031a3cd43798f648fcb058c7618ed10de70104a8240039d1217ac31c80030d5a1bcc3f289e3071230e23a7c56128191bce2af85eb0c721ab4001874f0fca278ca96864f1d120bf42e2856104d60a441468217060601f4040823109fe529c05a8089012254dc61c81e9033a1afc1c086f3289654f451b8cc702be39f479a8f6d174a54d273ec15f2a6e0b740c88ec31d823b345d28ea8998f54dc7468e7d1cfe3944307950a9873193c31c82fd1dce3bac75d8e7703220b74aa049e382ea129427f47e58abe17ac31c86ad00061d3c74485c50c9e158403f8083010a1f944f18291051a02d410b802b28360bf24f1c3f707e20f5c042856104d60e247738eeb1de23be477a824500a630e49f789e31c6e129407384152a9a3a6c0ac8ebb03261fc261cceeb1dce193c31c82fb1dbe537c16d8ebb1cee0644aa047e580060fdc1f883d7010a157c2f586390d5a1d3c74485c30b8a193c2b0840f087230e417e8217051a0e247788ef529c23b7c1c6826b0fca158c1049465074d30e62f586390d5a000c28c84f507e21904326954d09bd2e9607680df1cd91d3e1fa87588007157c2f586390d5a000c3ac80851d120d5c2ae856104561d3c1c48ee68eb34a341db474f8bd618e43568e8900060d5c2e2864f0ac21d3c1498759049a0bf410b4759895e553435f8389198e1a2477e474f8c9e17ac31c86ad1d12000c1ab855f050a54ac17d95490d7e0e24a8c8efc86af171432785610abe18e4148828d086254ac95682fd010a085a001ce890bd618e432685c50aba1584135869d0d7e53dc1c4838105220a3402180f718721224a5384b9004602d40b8802b011202440f4812b033a0b64108822b010e54bc1eb86f300060d5c7a240038d12000a1abc64f0b8a0cdc7b88f2d1ef63b6414d83052a95000e0b3953706421d443aa87590ece1e8427784bf029a1d3c1ab800302121b7c76180df1ca91bcea9b952f0c9e171419b855d1e9a3cc478f8f4f1d8a397c14d832b0de62e942bf8ba89873193c2e283370bd60a341488e890c721ab42b0826b1d460bf410b8303010a08c4a258c391d223e547a68f531e623a047ab848d146e183c1a18cf49f2b54b40b3954700a23e547468e7f07d203b4a9a4f9585ba3d94344848d29f93a467ac8f7105ba))) (q (q (ReplayFast.packedGroup 6 0x560ca1a41dda69e482c06c80bf0002483c1f595b921aa040c012801d03ba021cad1816d23fe1a24260932283bb02fc0ee934f241602fc000920f07d64354015803107e648241c695751ffa50143bc95b52b7f1e741e255b58002483c9a795878982482aabac0d901c6036c8c99563a0e251ce0e380d083bb483407580e701c207748c9534f81b202fc015934f0286051caa583ef241a0344ada5435a8e63ff29a7c001241e00cc9a7958923254d3e05f80d902d6552c1f7920d01ce03840eecffd29fa41c205fc001241e0facadc90d52b1a040c892804f017e4d3c904848d015a130c09086f70e060fac99187d30d120774aba91fea69f02fc8928001241e56e486a8103286a4d3c8c995630242154437b920d0e0656fc3e95563aac60fccacb5563a42200ccab584292b2d50d601984bf098a482c1f683cea69f00ac9a78ffd01ee57229a7d34f24160fb405f9125009e000490783eb2b72435401e958d020600cca1a91ff02ee552c06c80f10db202b483886e52ac550d690583ed07d6040c0198689264612241dc532382424c8c277534f817e44940278001241e0facadc90d52b1a040c01580332b0e4d3ca1a87050e061be409092112b063ff4a2e920d07e610a4ab555c38f0601a2ad9c02b2b8d4d3e0188227224a47949a7830b252d561e1f5803d2b1a040c019807f01b203dc078943d015a3ff483886e72ac755ac045831d881e029a05fd125009e000490783eb2b72435401e958d00620c7490584c52b86464c05f92092b66036407880ff0d9a41c4906877908860f1c3cec5692b0d02fe000920f098a0facadc90d5091a0e3405f91c30ac60ea43b7879d2ac613baad9c0332b6648341f995cda42210a41db55c7885602d2ad9c001241e56e486a802b2b8e56ccae5cffd2b93560c90855b38002483c02783eb2b725634081803128ba1c0c09d82272b65571e02783eb2b1a00ac90895831ffa5174381870d0fa5570eae1920e863b0004907831d07de50be2a5920ca7eb0eac16c8563042e470a386c19d03d10c76892804f0002483c1f595b921aa00f4ac6802b004a0074018942f097e570c8c993f50d0e08acae3870b0e121c3439586df0f42036404381772b6647fc18e8689023a13baae3d5b921aa571c3e955c38056570cacb55c7836e4562ae2cffd2b2602d2adac0e120e156b636687030157562c09c400181564834000854f232502ae01580ab2adb03d406940ab800202ac90595b9232641c406e956d009a00cc01590d52b860fc4ac692112b6a0f9490484a12b5956d601e8714a8c711249fd40ab8002464c05580d901c60374ada8ffc815700048c980ab241a56fc01590d52b86518aadfc19d2b7d570e0ca8ffd2422570607d9542ab7f00acab6907101ea0342055c0ab00a656341ef95b921aa00f4000919301d61b7c37e95bf224a051c8ac9457091213d2adfc19d00a60f7c86a803d2b725634000919301d61b3438184c70fa5518e029958d07be56e486a803d00021c548c940ab80a656341ef95b921aa00f4000919301d61b7c37e943d0dce040c0199463010601ec0bd91ff2b824824ae180ad01561224adf55c3832a570a055c001232603acadc90d5020600c4019811f05b20b7c8e1821304d602acae1cffd2a6e4842ae0d0d5007a014c1ef958d2b7203ac36c876f00565702a31d0d5007a014c1ef958d2b7200048c980eb0db21dbc01594632a960fd490495c1871a55c41d380532b1a0f7cadc90d5007a03ac36f86fd0d9a1de408180310ac6470c10b82d9023e06547fe941520e2110c11394f723c9518e03f80532b1a0f7cadc90d50002464c075810328c64494ad195b70159518e029958d07be56e486a803d0002464c07586cd0e06040c26395188003570c90595c1224a013cacc920d07d205e4adc90d5007a5634263844100020fd4904838d07821de43c186cd28ba1c340708ffd0fa6518c83840018882131c027958d004a0074a3280871ffa0364078945d000241c437581c12a15570eae09125009e566490683e902f256e4ac68025003a0fc4a3280871ffa0364078945d20e21bac04581c1088a031aae0c1792b8256ec90555c1a2b2566490683e902f256e486a803d2b1a040c012801d0066014cade920907ea568ca3280871ffa0364046943d015a1b9c24480a72b7f103c1da55bd80a645641f4803d2b1a56f47fe818f011a039c98f9564ab7b45640bc803d2b1a03dc22081e929fa067483880e1287a1bbc9fd559987ee5662addc3f1285156e686a815f23fe0574aba55b7891213faadad53320e156ce0b58177269d56c61e7920aab5f51fc1e755ad88520ed2ad5cffd031e4562ad4c17909fd569e07d842d281e1f9aad2c48d2ad610c4904429583124562145c28b0b720a52ad1c02522b206240c791931ffa05aca3255a1807a56340159159031e3ff4a7e80b520e2103c070952cab3f1544907559da41e566e26683cea8b3022c0ca80650dca1be4053839f28b156660bc80ff2a95565e2a8920cab2b01ec193547381ce483205fc155007a00c41c69473098a013cac6810300561bdc37e87790e061b7c1e093f101b202fc0ce9576ab2710b49085473a8e60b6410b558d80625632ac8cffd08624842ac7c17b064d50361e2940d0751563611882392b0d562e25f83ceab13154490683ef079d561e11391e4ab0b) (ReplayFast.packedGroup 6 0x1425f8001010a00cc26295b0803b022c09f4005800a464c00e80ab23fd007600e920f02b600148c980010206077409c819d272d0776385872b003a483c0ad8005232604d4000808100fa56340ee907103d2072c90383070d120c7a0eec0bd000201f404081e902270e040eb401d822647fc0ac800523260004040807d010a040c0f4819d0272456438286f909fe122400e81dd21a9007600e800100fa00aca1295c4830f550c7fe413f81b6029a089c005232602ae94b80010496479412791c303d60214ac68033061602ac3858729044a517c2b383d1241502ae081813f036a456200ec00523260004081920d003a019c0aa815902b643548ff920f049645648f280ab252e06d4185813e8157000412791c30496479403e8085005600cc38587050e3e1dbc05592090ac655c41d5928d09120b64a8e40ab89520ee200ec04f000201f4ac68103005645641f480ab022604e43848703003a5174ae592088227000403e802b022502fe14185cc8157038483880e71ffa000403e9532800b4564002920d0156038c05f8ffc8283108c05a40bf800201f4042959308c502ae002920d009e055c081819f2a0e1c2438286f92b1a02ac904804107ca1b7a055d2110002021401984291e620ed486a848928ad001602781570206067ca838709000a1c143728001010a563401980eb0aa2483c908801d241254dc2508ffd0ee60ed200ec04107c21b7a002c00100fa5634015818b1ffa4844ae480b5241210b4020920d01d60fa436f4001ab1a040c019800102164564892804f017e464c0cf8157000a48343ce907101ba02ac907801d01f63ff401d81872416131ca8387090dbe0f640a09208830f02fc8c9800122b2001490680ab241e007407d8ffd031620c43ce907102164494019958b011e03740ab819f2812149c0c340ab906202fc8c9879d20e20374002920d0002042c892815722b2067c027958d020600cc3b5920b24223cc49048f4f0e1202aa3b5c0bf23261e7483880dd0002042c892815722b2067c027958d02064fc43848f4f0ed64822418c0bf23261e7483880dd000a4834000810b224a055c8ac819f009e563408183ef07ee0fcc905920f24124fc47a787088f3b001490680f50f3a3ff4ac995568f3b0004002920d003a483c3b592090216449405f919302ae45640cf804f2b1a040c01980e31e9e1c2409c93f1097e5624905401d804a00740ba83f7010d1dae002920d000200cc0a0cf312421001605f91930002042c89291592b1a00ac1f481411ffa20c40209209000a03bcae440059062001400083e9017e464c075810b224a45640cf803120e24fd4905831d08861bbc3b5879d07854fd641880412412000401983ed27ea0ed42579210a7eb20c402092092b1a00048ac810b224a02fc8c983e902825642418c03300020fa405f919301d6042c892815722b2067c027958d02061b343818139097e20c490583cf07e2567a9a7c3f1010d20c6000810b224a040c05f919302ae45640cf8703098e04e218ec08f2a1505060c5803b01d6055caa240bf800200940b880bf241a0504aa594651ffa0fa48ac810b224a03c483881b3011a00ec06c804f2b1a0c74905950b0dde484436e815b13c6483a18ed159021644940d9803b009e5634081803303ba483c0ad95ac83bb278c90841418282483c1f8920b0002042c89280310f3a07740ac955e83bb050490783f124160fd4904838d07ae01fc0008171021644940f48103033a131c1e294530271050605f942e822706740d99576817f00040b8810b224a040c012801d0062566407f9581241e021c904815b07ae0fbc90584c5071a07a40ce93f10e121dfcadf4001ab1a040c0158025003a435401e95b90002483c1f580bf22b20774089816b0282483407f9581010e48241f7848d2416014ca9680ad081e063cab74141817e044c0b58001241e43540a0848d24120c74029804d241641c41f680f12a950c7601590d522b2044c000920f0282123490492112b0a07741f595b9007a563401986d90dca0c7403f80f72ad63ff43b9c40f2ac10c7686a8103005602fc8ac81130002483c0a0848d24124844ac295b907d656340ee803d0dbe1bf408f82d90db21b9436686eb02d6009400e8031010e560c1f68ffd24160234052826b0426470c16f91ff252e558c0a1c1b92a15050608981dd017e4564000920f07d656e486a803d2b1a040c01580310282568c0c7807f1ffa4844abe94fd2b06103c8389209009a1b7c36c86fd0ede4fd40914141817e044c0b581dd0002483c1f595b921aa5634081802b004a0074056812100a60134003800d0dfa482c83886e90ee603c404383ed24125594abf83a48227000490791932b2e435405f9159232606240ee8001241e0facadc803d2b1a040c01981411ffa023408983f302861b6405686e5063a55aa0a1c025003a00cc029804d241641c407a83cf0286021a089c1dd017e044c000920f07d656e486a958d0206009400e8033241212340568053009a20c4905907109720fbc07a86352b5e021a0a0d0d5017e45648c9818903ba000490783eb2b725634081802b004a007407d934f241212340568053009a482c83883ef010e0504068534f81f656ca0eec0bf0002483c86a803303ba12349049211269e464c07580e3241a3ff41f995a4a69f0364015816b2b02)) (q (ReplayFast.packedGroup 6 0x4b23eec7dd0c2156ce3af85050b521f8aad8c13509bd56be399959b05491b2e38f86caaa5b0b3ca9655ad8c0e1a0c2b755a789ca124aad2c6930f4a1eac3f187650b560cd2245c65b0915568e23884010a0954b612f952cab4316dc2e58292ab3f011c021828aab3b05f40c28a20ab3708742b7441188221842accc687264d09ee05185e304f502de07c80b6ab2f435c8ad818f1ffd564e8769017032a46b2ac8d13f036e4442ac6c5e30f99562e82d81c1222941060d581af208140fe81f91130382416281fc1ab035e40faac4c1912281561e13093b0a5e317cc97854bba976497c19e4e1b9c2215e470d55858b12387aac1c3370b82172c35c86430a21560686d915f031e4012abfc3ff0a0955dea8a80b4aaeb03e405d55718b6216fc21a439187220ed28accffd03164562ab7d0e322ca063c807556b80b60f3401b55658b7e1442ab1c16f0295557e2bf8e0caaab11c428247eba56e4c5426f47a780660ee22d7c3ff0b5e1f343b287a70fd51d2612d82cb043e0c3415287330e914cd6301861d266a4c9aa48c63529214dde12f9376aaa7035c04b833caa8b042c0a554ada95a053c0b482fc8a1b101c28652e18ca20b449708510aa87142c2868487081a00daa9bc4850816143aa99c407254554b610781fc8d631a8497e86b0aa27179c130828c9a6b176c2e88d34856f00b412f82b68e63028c1a68fea84ef0d3c12b82ab24ea09dc39888088e6b1cd49685485a90a4bf49e05499858a0d04a4c550b8b12352a933c68f24cd50b62e9942ca8b30574a2c54f787b254b2097c173025d4fb62f493eca6b3016c9ac54358cfa50d20a1c0e1028533e62948cf88f3f05843cf547f80ea51faa2dc15728b54ece08593b2a827168ca09542f859650baa5cc5f1297150161ee94049e9f015c7a747e582be1f9218ec0e1063953861f294f6a7e3056c9f840a981c202a21abc23306ad07be2ad81eea82f05bca0b54d582f2553a0eec40903b90bde12782f6a8ab05a4aa94e8d8b663a32663c18b198d4ff60b99454a7df09349f753f981c24ff24c9c0ed27f11f4e0aa87d28f731a4c3dc413382e204ca39bc0df0562544c39b48219042264aa5ec09129c1529e1f694d4a94703bca99482787ea209a390c6830e41518e2f494a6a8bf0fbc9a552bf87da4afa958c047256150d61af94a3101550be12c835f0659499e2ab926725c950b69ba94b8a4130b4490454298eca2024351459b8b361684a08530184a24c02a12c24d0425505e267814ca81303ec05d5405898211041e045738d0e15ca9fac0850106089c9c1c03102994d6e07980d31ef64d6a064c01301914d7e2f3861ca64701043b886dd074b00341d253098b62170414652d788521284ab4529781fe11aa905c0fb2b8d48261678036a3cb07c49af512581ea118a7a7c16b26113cde34d938295af0ff420b483189d21a2c314848e8f434b5c30847738abe1574326864109aa1dae1f783d08a8b2b5c55f853915c114ee29d8d6f0a7e374229dc5450a7635ea387c07f0e1d0336066843489df157c1dc4467871218721e3c65129790776057809b84c6026a0c3c11d21d504fe12d8466819b17b405984368157180c2b6401787c20e342209554800b0554a164001800202140408005097e07740029587000a12fc09f4005800a4824066920f00020214019854b2b9a4832002c4ef000a44941e38147019a483c08590d5091a005c9058187015645640008103049e47fc344876a89df001489280cd241e042c86a80012386158c277824b23fe0be434482df18a51dae99181890ee513be00082532386158c0029125078e051c08590d522b213bc1c39193031225ba277d159034a06f494b9192878f00cc0008085002e56c2066c017019a482a1d5c0332b35061e00291250002021401983eb2b3903360029125000202040429428802f00148928001010202140198f351e6e005c1ee83d9241e4824a0b84fd099e51e200bc0ab000a449408590d522b2000403e802b019a479412380170312063c8c992111ffa5614ad39209241a568424695bd241d005e00291250216435400080cd23ca092c8ff824723860b7c02980ab007a45640888081010a56340198f351e6e1f9437b86fd0e021de438e86df0f421dac1e383c1002e0e3410292090af20eac1dc90710912061c277814f241e133c253476b80a6000403e802b08921daa3cec57906410336029800100fa00ac066876ba0e203440c3c0ab000a449408590d522b2000404080852b1a040c0a381c7232606249088187015a12242a684f7241d061e8c9800100fa00ac07580e3030e4832066c005224a4564047879d033a20c406e91930392481c22482a30ed6033400b947690630674002912522b2014c055810b21aa00f4ac686dd0dde518a3cec449000a449402980ab0216435401e958d0ed6005c1e087790d9a03743b9d193272e00023b5c76b0ad20f1a1d5c00100fa00ac07080db07551dae002912522b2023c02980ab0216435401e800100fa5634081802b0ef61de436286cd071a038406d920907574834ae38ffc81570014892810b21aa4564000808100fa0214015806700c205840af920f23fe092cadd91e5241615a427e84bf028e034483881bb011e112406386f5078d00160028001010a12fc04080ab03bb13f4907413f800200cc04283ce8157) (ReplayFast.packedGroup 6 0x20e25accdb514020d2cb20490d8692590241cc6930bfe096c3e6456589d2159434542b7841e0ada41bc6bf1b4d07b60f68839106d23f629989ee9073162429485331ae120de35f852903da14cc6ba41ed83da142628a92630b6e14220f6d27706be20dc0f686bf0cf20b2cb2c88fd0cda20e42738589121a242c6cd857f2c3636ba41cd4db102a1b4c407875d10261e1c2c48d3310722d6247ed6590cf20b2c47e858906862d663708bc491fb162461b4837a4ee07b435f8db103da1afc69a86590aaa19e41658693178e17fc12d962d102620443e687e307f61dde236851083db1afc0f687770b1220da41cc5d508aa23f42a985ad2c0120de299853715691dde3bb866d282213a432d8679106e20443dd868b0a6634acaff8d7e906f0d7c96885fd2cad1ddeb2a94132ca507b641c866d282207b441b877691fb11542a98199083520de1af94db102a1b4c407875d0b1213a447c88370a6627c247cc45308aa34a241bc5530a6606343dc8bb68eef0b2c2c486790dc2169e2998bb683db20e441b86bf0b4e19b4a08964705b213a432d835f0cf20b2c34985331a5635fc47e88f907461c5c2378777102207b43cb8191092d1dde35792e524d5169e33694110cb60d7c33c82cb2bce57a4a4c877708de09542d385ad25a2204c3c38b590d5614ccb2895c51a552d66a1b92bb16b1278622a8c1c90731afc299964c906f1afca17866d282209640ce84e90cb60d7c33c964b0be2536c2c485d7286a204c4088815068e1f1c3dd86d313c220dc41c868b08aa0c6418b85930c22154c0748714ac970964a4c83472c8f14cc4fa54998cb60d7c3578679059650d4af485f70bfa11bc935d26b11f635a447f961aa85f096413586bf06be50bc2f89499286a14ccb25542f84d6591ca1756599406162450056578a6e2ae2b2ad653068614dc4b956538a6e29c2b28cb490b122d1ab26d64d28260d0c4fa964f8b1227c2b26cc2b0b12309ab25c9a7068e2c2ab24c129010d2c4e1cd84ba9313591c58983431311591e1a083471359591695f84b8ac8319e432b880a8e3307ac38c8204aaff060cabf542fa8260d7c33c9641101e1d74a17853316155906a6d92d10bfa30aaa7cc65b059653e2b1ec5ff2c81202e165835f0b361a84405963cac87401c8cd818b22c12e161a18b84ab2b01f4aca5601831a0cd2365c6870796135212ed2690b6e172ca1d8291041e555cb0041ed8aaa196c4098811101e1ef43f1875d27a211d423983350b2207b4101825d0d9559062fe8bbe8ae3180c2b8563f8d0e180c1e5856c8e2f15541d18716ab9f528c0e84029804200a4ae7413f8bfe04fa6bcc5471af14a961a5960b02fa4a92b1ec59b0e6958ce23885a290171ff42d3928b1015586e34c92e1277556ce32d9632a77715749dd55a5901e1b3c9c054f9862a04741a182e6830b0b2c34881852b4a56cca7c548b82220542948d2910659168eb0d859d0b46522c961559b8c0e1a0cacd53eb8bca4faaad3c65b2b4d58ee2d89445087a0fcc23456398b821ae2aaac33b06721704af845a98b521e8caaa563780f60afa208c5d50556104413c563588ba0eb421a53a58aaa4e949c05633862a0b0c1a893d6ac6305dc0f4562f818641ea979c36925e558b61b495eaab7b0fec2885499a932536a9ddc47f2775504e18a835f059619cc34995e7282656f2b15c259286958a60a281e503a5589ea3c8150ac4b49a495d84070a45584e1a596132c15588e1a78734a85b17c4a16562181be4972b0fc25b0f9153e6a7c8334ac3b04c4ac6c2d5067120362038517101952a61fe958ca4bf497ca54561b8d1a1f843f1880f10065002ad2c35d05960614ad2561986c21f62af6c36d25a150462f495ec8f2719dc27246e186c617fc12d941089cb196c23784e50dc21e4ab0bd38f0b7e2032a4cc80f0eba52623e4c60107fa1f22adfc4012b7d58562e08290a803500496156138ffa4994945949aac23179c14845f98aae17e2b07c5f70ad51ffe1a482590bc21ffab06d2a50d45582e1a586a2ac13196c23784e50cee581e7b787e2a8530d14a1445d18ba21f32b02c3612909580e0fa8652ac0357f40a381d0abff176c2b255fd8b96102c2068ea3006d57ee05c80950a1d57e63428652abab575493455f7831243aaafac047008a0c022b2c3110746196c3bb87970aca07fc34482f9022e125aaa2c1692a89499e2fb9266abe717fc39a55f18c8a1ae2af7c5df290957b628b86acabd31a3caf455eb8bfe4b42a45d48b0ff9579e3af95e6abd3504c31987e30eca579e408949aa82716aca095429a8521f62af2c3f509fd578e31d84deabc3136426b848107a1560e1ba9582a7d701e4024804300e63ecc9f555df83363f42ab5d56b0ad91e263c48ad6abbb1a1426a55db81e2033aad3c46f2b4d1d163a28808abb3016c9a994d30229575ea8a80b8abab4b84ae9c5c30ca54b8616792e0aba3482432955cf805e00d420587e8ab9b158c1d355cb831e3f9aae4c3a315ad571e1fe87ccab8b10746bf46a78bbe180435355bf8c021f32ad1c1832b452ca63908b288aeb016402d85748e4f172c147422184421c9c38455bd8cf20b0c2454495807a010424a532f806600d49974799881a102c9048037041e0bea38bc48f0f321c5aaddd2b105f117e62fc87c8ab7317cc6c243318a0a16b419855b58056)))) (q (q (q (ReplayFast.packedGroup 6 0x22c0624e1b8322455a6ecc40727d5331e015807b025531462a59224941b1854a8a4913a63e331a056c10501591f8e1ff87cc8e3308cc38c47ab880a58d23d2c6612c151e6e1f295cc8287023c0a1477780da51fa32dc699277516ae33293d08b3b19ecb0742f783ea0bda2cbc5eb24c513262bc8e12892b0d0c1a38b1888db096c964926a88b30d74534433387ee118a0c2c47103090c5e3d287ab0fc61d942d5833282fb0d045bc411998a21a7408c846d091205f42858523080e1ddc08c417d89d205f424484f518a21a7408c846f08e21474505834b249106060fb822e823306040be865b091219e4165869318a21a749d2811909ea13a497884590aae16742ac855b1f3a4b0c2918803081e1e5c3dd848f0d160f9418b83a70eea1c7c1028f17092a0d2c7b744959bb226aa22cc65b0d261f8c401960b2586174c35e89ac8233196c33c8693059631449d2869d030205f424482d909ea13a470d85ab0aae16742ac855b1f3a4b0c29188030ffa201c20787970f361eec94586d3092a124c247868b07ca0c6418b83a70eea1db43b7871f0f5e08142cb8f17023213246ec86d9144a078422c85528233283448981189c37196c34993a50fc6200cb0592c30ba6360e35e8a2698a3060435e818102fa314435d85311c36360ca008ae89c3716246c1940115e5314635d8c510d7a37926ecc6070d06366e8f2856e9b07386c2bf85891c1531462c48dd889cb15fc2bc8c50830305f432d81ed1b0611bc50b81812c160d2c3fe928b24d62f420c0cd8308de366c27241198696046419981810d85366e0be81ed0d7e37b26c1c17d0cb612240f6867905961a4c6c18d9b09ea3e4cb05834b2c12200a7c9c65b274a28b26cdcd9b1b0607b46f3c52d1b31366e35f84e49b0713a4272817d0cb612240f6867905961a4c50b84f50d7e37b4b05834b2c0e200a272c4e508de379a6b8c5170f6717a421744e58cb607b433c82cb0d261ecc3f184e51006360a3d9c48909d205f427a87b30aaa07b46a48e1308aa11847c947b389d205f424484f50d823e7428b85551bce07b49b344e583da139471485891c311396274865b0cf21a4c16587e30f66379c272817d091213d40f68d711b3635245168e1308aa154c0c4819722d535c6165865b0d2619e43f08de709d2196c33c87ef0d160c540f68d710cda5044996858926cf14946fa532d83da14947004de782fa07b46f385891bb5360e961960b0ba628ea264c053009e132269ac35d066916a657485351b0505f62d48d3502f916a635d85a8a5fb028c5a74d7f874625da2d4c17d0b5234d6244962497cb0ae430e94e5052116a635f85a90d812b5e03f938892732bac29a8d848b5316a456b81ed09d2526469a817d15ae07b43368be50afe24e2630c0b9081a49a249cc939126a586c7064be58b122b5a572c35b17e12b5e0f68ad71c251e261fe878895af07b40be85a909d25264630866d2822354432d86790746176c2b287851b2625de2278ad68b5307b451d8589145905f6a1686bd0b52196c2448ae51afe14744bb8be517b62b7c1ad81db02fa452c1c0917292ef35fc57285a9285a196ca0092fd12ee0d6c5ea49778cb60b2c5ea825b0afe25dc6fc4bd58afe2f5297ecdff17ae3ad61a5960b1d274bf49354d7f8d7650b25f2c34b2c161ff4945939324d6297a572c5a9143a16a450cc589143125de1a585d3252116a6a1686bd08e250b432d8679059606144bb85a90d764cb49b349778cf2196c238818509d250b425f848905961a4c35d851d12ee4bc46bf8ae50aae3e744b8937109fe054c0ba816f1d262f9475a49778cf250b432d8471030a1aec9968976a85b07b4a168a230cb6527435f8e070696582c3fe928b24d62f729c9c2cb06ba4e4aa4ec1ed285a38040f6942d0b1237d2a4cc65b0cf20c54a7c949d0d1550b632d81ed0cf20b2ca1685a9282550b6a1681ed0d7e4b32a17c35b170d50b60f68daf0b1250762938d92a827149c4fd45a9830611c4349960b10061ff42d487e2a8030dcc3904ae5a74a1f8c40192c30ba62b926bfc65b0cf211c434982cb274a0dcc3908d7f0aae149c6be4d7f88e24e943f188030a4e4b0c2e98d7ea6cf149c55e532d86e61c842938e1b0b12360a978c679062a0d149b3868a830b0d740c252cd8a4e3662935c2cb265936be2938d849b37196c2c487171aa135c66308d358b1231525f2c10528390cb612d832c94571754978438f871e0eda486c4532599168e229861084bb11542ea861083db07b412e934504ba07b41af86790b461a4c16588111456196433c85550fc611b44868b59880e1442515c90d080e20443cb825d03da19e41658a2b17ca1b8409f819124c22d6493495a71bb12436408867905961a4c69a85550cb21f8c236890c9a6b09740f68d2a921b07b412e890d03da0974695853310262efcade88389a5714cc6c1490d8a6634ba2d1d63d25a10976b20890d06960974299898084bb59041a2834b0cae0d7c33c82cb1a5634d46cd96470572179c6b885a30a6614dc29785cb081a0a444f6882f12d255f412e4d9b85960d7c33c86571a6a101c2d1c7770b4535c629989a69a6b59041a58d338a5223f23f6c7ef0fda1b3c93294008acb1eec2b24d2b8cae0d7ca164d298c161b0261bc66f096612dc1d99648983b195ca164bb78bbe571a41cc5550bb6) (ReplayFast.packedGroup 6 0x150464d938119871ff49328a7d25ce296264dc66d15792b7e66e866d193635e456f4c9b99ba0d54339818519862a0c64d8b909987061466e8cc31962297a661c54719862ed266ec35519ba07b42948533191133763158c858a6614a46704a7fa4ca4b9a315c36f0c55289e2998537030a19b4337863d190a289c2b5866f19b9289e51387fd24ca296c9738a7e990b14cc1aa81ed0cde3212661c185196356949734c9bab4a17fcaf64c979a0a2f4e0f68cb0978b07b46614b5383da325a593cceb03da324a56ec36d06d22592565c63b0c6a1352562c34716592ad60f689c6944f4e045654a258a6635aa1aac3550a5e14a4299866d0cde35dcb128d6a940314cc29b8aba927314cc4fb44018a52287a1aac3550802236e70285271b2d10061aa84011aa62266203863b0a21100633783551b8e061420085d926d620143c38d7f1b2d202e1a4880a8fdb484483f829d23ed1f365cc835f17511e261d185db0f110d5635e835488030d5433684010d7a38aa3d2d33323a91e262278788880319b42004753861e0efcad8435586aa1abc59345a98aee2bb220bd2e7195110062998d9486ab100420b87530b52363c0c285d906aa19541ac837119d22ef496389f68803105c2008aba882f1d4c20b85a9080214d4578852715ba06142ec9381100a1f1c2bb8aed0c0e114c2f986110ffa4a2c31c8a6505562934a998a9d12ea0d2c9358a8a8ecf29349c38a9c882f105c3a9c4010cda3654336853515ed105e200866f082e2b2433785351abd105e3a981850bb21004a4088050f7a1e1c3e38417155214d46964417830a0e8c22a85ab1afe107c20b81ff013a169430882a904de0a2c5a54753830a17643a988050f0e353c0c28d7f1b1d1d4e9c081848b53100457c85a78a6a365a2d0c68d0aaa56fc40293808803061433684011c5638941b987210aee387a200c4010b4206142d385a90d63149c6c745a986e6149c0c283558e420d522d3c3731bfa15dc3908df68b431004702866f1b8e06149c088050b4234843fe87a31b2e568c51f45a1830a176434685550c7a0dbc19b8bf504aa56fc6cb4401964e18ec31a86b086ab15dc6c4418586aa32e41aa8be306aa169c6f981850cfa19fc70b8e0928022b9c29f8d80830b0d542d08d0d04b60d6c2d4866f1b66169c6f9847105961a3432a9633030a385c57383730d7a360470786010802174c37185570e4238222d3c3550b42343416585a90caa169c70b867d06be584c51445a786aa2f8c1aa863b0c6a169c57386b186e6173eab286b88b4f0d542d08d0d04b60d6c2d48655254a28a22d0c3550b5218f45f1856b15ce0d9c2d38e1706e216846c095532c5d169e1aa863d0ad62b9c2a38d808b434df45b483531451111e33e880a86ab0d543378c9b178a16a432a84471b6e07b49738cf3101e1b3c2d38ac506de4df42d045a78cde0d542238db70a8e356a2d0d3b716a5111e31a8dc506aa19bc35e8db1088e2b141b983550cde1c846a544478cde0d545e28cf304b6326c35e8db10b52174c32a86b1069628021aac3550b4e1f321aac5a90f9a17fc339889925a2203c36794810ba6173c2d093bf0caa4edc40a86d310221e5c409873309d21fb43458245088e0b6431a835502321e945139335264e113410e8553054a058c074875286ab1954684824505b218d446d9335264e113410e8553054a0a9c0b180e90566013439c925d0ece0f941aa8197092d236e5b395871a1522663e6836d06c60da43e685330c7a2ad42b58c6c8f9b22643e688db153214d467148db91321f3408c8bd311af14d464547cd888e50043e648998f9a52c422347cd8f9a36fc1b789388f9b36fc315c63d0671161e2ff825b06c60d2c31587a4888f34ac44c85a9088e28942238d2b113216a432a8d850c1613a42c38dbf0b5217ec33a8c6d06c64b4440786cf0f4a26fa2c3c5fb0cea046410f8dbf11ae236c1b492e70fda161c2c2869f10261a2c2d085e10e661f326c2cd2b164f19b436047cd86320a9cb1082a4888f34ac33686c10c7a15ac22387cd0a6e2b8a3e6c4e90b52182c31e856b1132111c2ff86730caa1f341ac92d10fda1a7c40988110d1616842f087330f2e161c2c28b27043e0c6415382a5009a037c92e8d09807a010424b4b278a6e2a123e6c5a90caa4df43e68a85164e0db493747cd86d21a7c2f085371495111e31e84470ad70dbc19c44479a5622642d48a2d15d632f41b38e0d088e561c5b54447843e17ec33a85570d1a178412b933d100a1ccc3df87cd054e15ac2238d84944b383468486730bfe0d8c968880f0d9e1e945124d2ba5e234ac1948db4a5e334ac08c8e158afe32d2695cd2b0afe38446724d2b9a56384631a8dc586e258e495c4d2b8d7a342a5e9ca9902322a1244ccd2b17ce14a45e98899112e18f45c98119297e2e8a695cbdf0afe34aa6dac6bd1a16046465b4d2b8d7a2f8265dc3f729b916a633685a90cda34ac70c8e150cde36d465d87211c161af42bf8e1099770dd465d4d2b8cda34aa65dccbb0232343a6dfccbd023234426dccdb11b7e15e46dc4dbbaa1636ea6e0cdc11b8a16246da52c98afe15dc70a4d1787e20f4a68ac2b92c21344e35f846099cb344c68b853319c9344e35e8d128fc30b0c33487e09a27344c68a85891a113e7612481f7044d3e4e11993068e0f1c1c39294469e2f)) (q (ReplayFast.packedGroup 6 0xeaca134cf39ff24034649c24b044d2f96166856a8e671ccc5f28c929963015c02d84de9927324c6588533157132c629b8c9395ea14d46c947eb8c8a1faa5f2cc930e6632c41b78be49963324c65894c32982338e29988fa99630dbc6494c9ba672031a649c733192634723a9c67b043e4b9c1b4881310221efc3a387530b391cce64d83730e660dc464dcc9b1961338693d95a899bb152c8d74cb195e232c429a852d15a532c655c85311ad1326e62e8af119f614b46734c5dab06191432885ce97cb34744a8894f29812bbe05a80bb0bce54524a5c05b269d2526078959507151ac6358836b06d22992358cb9906da2a2a2fdc6b117ca346457785fa8d632f9468c86b11bfa252c4a494c097df17ac3564be597ca389c2998d8e8e2f199438b4be58d6237f44a589490d7638945f28de30eb652845788c5d1a9e0d64af78bee97cb14b46c74af1a4d216fc9c74aef8a6a363a2fdc36f15e1032603486dd0f061bbc06483c2854b17ec1524aab869209641b185ff0c3d2a962f0962294ff17841a986a094f74eac0684a278bd65292501c11d21f924962ea85f505561f7413d492387de0f4a476c17f0d32170c20695d08f9f1a64ae985108eb705fc34c847f0d0a57522e8c5550ba11a962aa85d925c64cea2cfc7fd0d49107e31686210c4e18bc3e74419883e167c20c462594fe1ff230fc75b0c3e1894939461fa5a2187c3ad489986be52e2418c5d30d41201e33e949a854b0d6c935821f26560a923fdc5d329091e2610a82fa8df719a408e82e88d8f4f94098466f89d2138c6f5449382fe011c02282fe86ab4ac42b741858a9e493a02fc6fb0d8e017c08f417f892605fc1aa81850c6a15e433781190f123714a008ce48f130d540c284930cde162408c817f0c6a371435e8733953614d4673466f8cde06141aa817f0d7a1624544466f830a0d540bf86bd0af2500457746558aaa1e2231bc119151116465eb8527177514fe0288f928927124c2c8817f0cde1af464f44938b22124c0bf866f0c6e14fc0c285d90caa0b2c399825b06b619b42c8817f0cde1af450147338b2205fc33786bd178d19b61a592908c6f1af467a4591830a16241aa4541ab4210e229fc66d0cde05fc35e8dc0892738440bf448f8d26587a0f7c1f304d105fe1aa81850b1215040bf848f03de35443378dc30bb24dac40287871afe364a0bfc1ef030a123c2ec83550af21504337817f1a9a36f4a4088050f0e35fc6c64475823232ca239c119192905fe31a81ef02fe4c9c0c2848f0bb215041aa866d0cde11cc9cf88050f0e358422789770ac611d42f386172562148c8f044758cda0d5424781ef02fe19bc2a0939f0ffa18d4301856d294e4c9c0c285d90d1a15542918a0908ea2d5495880a3092640842b18ff2892718e431b95d688eb180c15c935f07de35845f282550f922f2a239c48f03de05fc1aa81850bb2520440186550f760e8c3cb95ff106107be0c2848f0bb20d542bc85410cda19bc31a889903de14fc2f284731b5a37ec30193270ada529c2749481100e1b4c2a9844d0c3a0e2415c92b10a3a4612239c53f14f623b20f7c899030a0d542c4854103de100ea0e8e0083df0d5451386790bca076444c8185091e176434685910af2163c2a085550cde195431c86370c6a29ec4928dad124637ec27481190c064c9ca408d07043a201440188090e661e5c3dd8bdd23ca1a2c188816305f2045c6bd8493092e1804318847308ea158c5528b630ff6095c1fd840303de17343618f9d0d9a0e2c06e8359054d2a9615c943b254529ee2a0866f14f6149c6b04a7b86aa19e40c2848f0bb215e42a086550c6a13a423881192902200c3cb87bb09261a2c29381170622363467693272b0e56ea513c8990a8232cc476c5410b43149c64a453f91320d540c285890a8219bc6e18e010b422dcc66481191a3a4df41b78d930a7e2bd22d0c54106aa06142c48bf104ae15041aa81850b122fc444c8e01091e17642d08d928f0b332408c8d1c8c53285c2b2c52d13f5123e1aa866f0a8219b46e484e9030a15e4711863b11da381c6cc848f16b205fa247c66f0a8219b46e48355030a19542ed83a31afe1e143cb848f0c521592477cd230232333a476c5410cda4b32315c38505f1148629a8d7a82ff1504290866f1a6e0d540bf8cdb0232320a290c66f0c561484a008aa48a4318ac0c2817f06aa23b408c85890a4123b6a008a7a8c5719bc31585351a4918ae29a817f06aa334408c8c768a431af466b417f8cda05fc31a85411aaa181c9748aab0a6a34ba0bfc541296223b4ac38b450c562ab4337866d1a8227ac290835302fe45b2476c541296223b447794ba8a8314dc5138540991307b46434aef8b1232fa513c35515de289c64481ed0a6626e42c38b8c991318f40c28aef0ad64e043fe926519124b9c2998c66992714cc6734c898c7a15ac5e2c533173d2bbe31e856b0cda2bbc2998cea95df0d5433681ed0a66324a429cbc519c915061aa854103da14cc53e454199122bbc2a08635298a0d641b4885314f24a1c95c958d05a61704ab58a810a8629f2533c36314cd32263368533157a0d5451385330ce606142ec94810ffa499496885ff14b12ac6297853315612bbe3368c9b19122bba64dc18519122a1c6588a6299130d542bc818495bf32240f68ce08a8333740c28adf0a7a) (ReplayFast.packedGroup 6 0xe1c778815d06f23de4375829d1cce0154388804301de024401b857b01a11c461c391851e4e08cc79d823500a254f401e8e4704a2244a375cf830c1e54f49b04379846a014414d860f26c109462b0826b04de502c788423386f2094473387111c8e022c09d871b230a3c9c1bd80512a7a3e0c372803d02ba1bac0ca8f11003a08cc36e86ef12b606b468b495b889e031a388c56127de3c4409d86f91eca0b8476881070322047c0ae837884a304ec38d91851e4e0dec37c805504a23c441c18ef102ba1c44021809125b6040c7b282e1032e047a388d1851e4e04ec38d837b04a23c4472387111ec90946128813b0dca158410a93ef04d6391c7b2819b18723b42388c27306ad0dee7c1856101da03840738f3b1cce391c9f787111eca3c4413583568277461409d437987063bc209dcf2712b63aac0aa8239007a01443828d8d0db23314082815502760c2c7bc837906f63cea6c6c55d0abe0f5c1ef83d11f010dee074837b1de1345e1bc8f7892b73c9c1c28f3b046a014401e895b1b1a1b640748d169b1b057468bc3871de1331625f855d0abe130c2638f871a2e3e025f6c05104721b625c3c10116e3186c234495b87ae493c1ef894787a63e02499c64f0c720bf43a747118122532a375ce271eca09ac0cc80a4899303740748e5c892715e42bb85fa86271584264871104323314189855d045e1bac782893306520d6c2498ff28dd715842648711043233141898b71060a3c24375855d198a0c4c1ac85c50c9e0cdc95249338aba158411784c90e220864662831306b217143278f05066e3fcc4a3820116791c462648cc506260d645b8864f0aba15849c2822f1fe6256c5d692871e3e0c1c74f89330e223c1416d8f2292b70c4c662835b0aba2fb41898cc506b2193c9c292c7128f34441ad8be68dd7124c5c344c98aba158411785c506260d6495c8cc509920c141838e9f0dd61c44499895b1e4524ce78e8cc506260d645b8835b06ce0a7c5508e5b038e0e2a388ccc50626157471382b912660d6c6728d110aee3472264c55d0ac208bc5b88f1f0b8a0c4c1ac92b9198a4a9426489471e991bae31c8b710c9e0bea189c313198919b63368ee68b1f023c39b458584b24a422bdc1cd0229124e5f3820116050c4e2bd858f1b1a3d8432c8b711e9a1614320864d0c9e18e47088ea70626124c17e93b3021606740e481cd25b63b243e78eeb1cc602240b180dd018a2eb45ee86eb03061c440f1431386262e1a708cb711e9a15742b083091c210c4e2ae8561062638461178f2286272dc47a6831305b215841848ea71cca38440408169042e5522732c2d916e23d342ae85610abe042caa48217010a15a41e88f689c2305240ce81c9039a3b247758e6301ba3b34375871103c604aca9d458580ae01642c24e0d9c1a0d441a18d229c1b29041a289d882fb3844691817d18c936362bd895b92b6268c6c683471605363632785c5067a2eb25f8ce9f0ad23ab24adc64f0b8a000c19e894692af3b0474c83091d89251e5fb8bad0696268a499c2b917e119b6a798ee08b1f15ec2ae8bec8af715ec2c786591cca344232cc5c50c9e0cf22c7c57b0aba1714327833d19c9161675383091e45132635f84c88af715742b0822f16e213246c686bf0cb23c7c792824506fe0e0478e8ee11e4603a40b1858f0b0a255c70b895b1c5615ec33645858af2161449989370cda38622c7cd8d0aba25144a38e0d1c42388c2c7866d8692497232cc25b0596157410f926f1c1a388c32c85d90cda352a5b8d18506fa331495192cd06b62dc479252cd8aba2fb45f392c78af22fd2951c64f0b8a0df419b855d1e7334446728e658af234825b8ccc50c9e17141be83370aba4a8c9528f6109920df42ae83850b8a193c19b92a3198a4a9479c829d1cca087c94385b30d7e388c1a48b7129460a42662c55d197a33142bc8ccca54b0d6c94352a38aba2fb45f3857924dd4a1e672821f1759372675f898e91df23bc6e44bf18aba2fb45f8857717cd49be7108ccd043e2fd270ed26f1de913266c6855d0bf6132470e52738abe53d2937c5691dc1493e1f283eb1f0d46be788928d1e4d46162ae856129a140862ae855f07a1403678c848d1cf53fe62b18f189b6336c47a24ff3a85e306a7cecccf181a0d1463a4dbf9b7e36da7c9cc831a6e354c08c8cda9edb3afc5bc898f06962cf275fcebf1a460d4c4ec4ebf86920d1c5204e899be606540c58e749c4f15846c24e259dc609b47754e11a6420d3c1a48c1a9c1f39047b284151ed937f671b8ee304de3b7a6fdc291042937de75f8ec304de38d26f9d3371ced378e12482289b833d1c78d826f1c9d36f621583b687a715742af84cd07a536d62548d8e9b67542476f4db19cfe123479d4d8d8aba36326c7c3f509dd36366c685890aee38826c6c55d2abe385a6c2c24d042935fe7448ee29af33c6c2b18f889ab7170c32685b30abe18e41f983f5087612dc1dd49139de2391c76880e302ba244a6aac2dd05be476a6a7c3f708d1316e6318c550af2316a6a5ca3f145a15e451a4d2b82fe57d49aa4d2581c605740ca81e29a330fdc27f4d0b87ee4c0a423c847069a22da684c34f06a6208a682c4e90d1513e623b84f899631a1423f8cb099eb01c403684fc8aeb181c3418574906354dcaa1474586a220c2174c35127521d1417443ab87e2))) (q (q (ReplayFast.packedGroup 6 0x21410a43b381e20154024864f0aba158431c83b311a636d41fa8389010e0e1c17e86f3045e094a469c3b301e207a432085c30c9a157428781cb038e13643fc8d1b070e193c2e283372a22284c6e78cfd03063b6a416c9bb03da273a3c4ca131b9e32a467e818312ad119e68b820902761e2493984668f130e1c1c486390092171432785b30ac2157c41684af2a5613bca8e8291010a1e22416c64f0c720bf4379870d9d020d5a379c5c50b66158410b8219272e1e3414843578aba1bcc1ab870c8413345c104813b105a39c441392731cde39442dd864f0b6618e41c483871cc60bf430e8e5f05ba545a416ce710abe49cca958e2f1caa20b40c98e628f1b15842af8055012200dc326864f038e0452386c55d18b21bca104c13b04121e34469813b0e1a13bc1f9882c8e1b157409d92bf0e1a251a416c467146d20a6416884503da20a2386c13b122219349398639096e1c341f981790aba4afc32084df09f917762ee834925811cde04587368e1b0fcc07f8dbd24e6015c05e804926a251040a3870c922304ec6de80bd0092244402b810b26a127c62248e48922304ec6da855d257e49cc68d85c30c9a143c32084db0a4e282a469c55d257e112477a478d841215744f989f10af227da056c15501591c361d981e88cb33e7c2628eb687bb303c617834916150eee326855f0c720eec1db83f5096d082609d82091d7608a4780855f2a5639dc0c88eea84533aec71b81931dd5082609d820904520f7425784ef2a9a02f4089927a87bb04ec62b83dd0cb206440c78e408cb338c40c98e8487bb38d406d803b027608a49398ed5009a3b4c22183dd1cea066c76443dd9da649cc76a88271db20f9c320864d0aba157c25783bb2a9a103c26d8e9902b613146b2878d1acd08a605e80490aba4afc1ee807107ea356c9a88103021602141c482292a5e234c76d44678b7616cc23343dd876619342e1850f017a01242d9855f076e10ec07f83dd1b6a11a40f486bd0cb23d3c6b146598c82193432786470c7201bc9a89357028e53521eec5b30b86157c1db843b01fe13bc1d9855d257e193402680bd009218e425b865900de08c49a881030216234c76c8e351da63a641ee803b01b6056c36687030e1a4fc2469c04d1f22393c7cf8eb70076036c1ee81b302b64ca49f846598c9a16cc2e1855f076e10ec07f83b30aba4afc28780491e9e021ca7f8edb1f223e7c75b84c50cb224440c188d287670124326855f01060204036807b02f213bc1db8c370c9a18e41d984b702e2552c0954209827636f42af82091b6a54ac7cc854b1f3d08261048edb1d2a06447ba42098c9e18e4320864d0f9e04ec07b8431041136f62af83f31b7936361c086b89ac70c4c320864d0aba4afc26f931b1ac5346e68d84c109863ab268dcf8f098e3aca68bc13b1a2e3c0441395289a2f49cc7804cc582f207a262bc3ed204130e607b81e88f1b15dc2be878c930708ac7974947888a11247c54923a84202921e9c3f107a5244e320864d00ae016c26d482580aa4ee23cec61b28991c7614f87368e2305d4aa746ff82164b6a375d5b5016515ee252851c86f710b4a0441778c721ab209dcf8902ee1904326864f0c721f3c09d8e4701f610b4104c0bb0006147a09dc17702763a1c119809d1da205dc09d8e870c8219342e285b31f0e15341bd8ef1041213641c48f651e760a440c9827113050dee25f84c11f0209462ae855f124508ce1fb89e282ef3e0c09d8e870c82193432786390a9e152c7788f870f9e05da104c171008a015c0859351038e03c40f441778b8616cc25294750a3a146c01580030872346c059413b841205dca91855d0ac208bc1198f3b02763d4c1c08f7904a2045c32786391e4e0a6c18282fd16f50de62ae8561045d08ce1c482092a4605da104c13b1ea6045c120823d1e7624cc788417782ee3e0c09d8f5302be0824755810504a2047c37e82330e3a0de2119c04f02763d4c0af803d0dfa54f436f420984121bf409d8f5302be3b440838233023d08260bb8f830e3a08241bcc0ed06f63cec6f18f26841300f40bb8f83041204ec7a9815f0dbe0144793813b1ea60de41818f1105be20921bcc1170c9e157431c929505fd08261eb83e707b6251c7c34177827605dc768810702763d4c0af8251023e1be438982091de20de479d80e92ae50de609d811712663b440838f5302be094408f86ff0e561bf438e82450aba0c846f191af0c360d5e2c48c5684130e241bc8f111da2041c09d8f5302be094408f86fd0dd23cec1048e4704de0d5a104c209281210b47c4420986f23c44768810702763d4c0af8251023e1bfc39586fd0e3a09142ae826b041226ac09d8f5302be1e721bcced1020e04ec7a9815f04a2047c37f872b022e24cc1818f3b1e4e4a7c18283811ef10d5e04680e50149094609d8f5304670b747b24177822e193c31c82fc827708cc778813b0dca3b440bb8e47031e09441c18f3a84a303941288c3884673b440ae823282ef3b441bc83831e7605dc119cf65020e04ec37c8191023e0b6417094e31e2105de0bb823301f6010c09d871b02c205547c38eab07ee4a847a78f27049e3c447b2826d06ad0de6768810702761be4778952302ba047c16c94e31e220b847b2423382761c6c08b803d0c9a193c2b0855f1f0654f48c28f2700a20dec1198f3b046a) (ReplayFast.packedGroup 6 0x10b49f095571ca6037c75082b908c105de2d9817681833adc02ec16901820174a04842d297a07ac1bc405d80ba0eec06094d50afa190432684de8cb30c24aae43bb8e460eec060805d02d200741cd864d0c9e158431c84b3041209447cf8f910cb21ca49f782fb2a3a1daca8047298e4605a4a5183788e47000c0b480c10cdb10b4277c64f0c72190432687cf0a3d0eee1c3805c86f33d1c06f8e70818303040f5c38900b90306060805d02d2010c0f5878d282903060b4805d018203641bc802b016605c40f48389000619042dd85b303d6072c30e86b90d810de60b8864f0ac218e41bc812b03d64fbc17d40c180ba05a40608379070607ae5d28e5d01c23d02060d50300ba05a406c85c500560e0c3f3405d82d201941dd80651d7604240b484ef00ca3aec0b4856106f2395c06f808f1dc64fbc76f8de30afa00740328ef5071a017403180411dc238740f580190d8a1e0c39194e10182088a277c02b2b823c021ddcef901c2528c72b4379808615842af882482d305a407284ef0e520824128866d1e7a3a840728f45098a00741c680db1cba019477180d90c8216ec3cd81711d8607a4084819d03960eec1bc479b81ca00741cd864d0c7212e473f8db113fa063c761466d8e5213bc104825102d2019400e839b0aba19b46f183831d363bf470e8ef5098a374c6d995031d12283a336c72909de082412880651bc619b41c48ee70aba3bf470e8689198119b66f183890cd90826320864d0412136a3b5c01d201a12342748e730ac6375a394c72902d113be0b484ef0e53039c0328ef901ca0e247a044ef87ee13bc2be86410c9a137ca2044ef87ee05a4072806501b22dc4771420987de53fa0b4c1691c92019471b857d0411119e0b881e882d338cc320864d077e05a4718810509be119c263801d071a1904326864f0c7238d43e781b706f2149c5674467898e00741c683bf00ca38dc32085bb033a0de44f88e2f03960eee35c8533062505a6719816900ca38dc23382099c9603b41c48e3c82d305a472580ed1c7a01941c48e3682d305a471780df1c7a38bc1df86410c9a157422484df1aca359c2bb861b1ad105a60328e3702e200741c68e3301b219042dd8e35021205a41bc853303d20c4c0e586b882d306dc71a406580ca00740718209077654e46f18e3b0afa39241c6856902d238cc71a8109033e119c1e294532a0d119e2be84c71c9105a61dd80e3041203747178de31c7654e42be8e490ad2015400e86410c9a1714327855d1c6a119c02281691c820cf4672832b1c8a0734a2a84d51a1606941268ae30ac638e2233c0e30776082406e8e2f2a72036471a8e310312378c71d85c50c9e18e4720833d08ce00ac2778e45039a4d9449982fb1d0206944b144ef8aba0cac67285690afa3922233cde31c7601542ae84ef1c8a0cac0d1882b19ca259c96d8569028e094472443bb8776528c23343bb8412378c06e83bb0e5215f4734801d041215849f78e590ac6396c2b483851cde157472f86891c111ca606e83bb0afa39a400e82090ac24fbc72c8563008603642ae83f70e52394c6f18e5b0ad224ac9808e5f061232d2394c3f7003a03741dd857d1cd20e34104856127de39642b1804301b2015c0b79301010e397c1248e5b0ad208943ba879b081e5392112c1eb00ca018c394871f0f5e089494683150b310de6030806506f115f62ae855f0ed513be0e680d0877702441dd437986f204e2264c38d07810eee06c80d28443088409b43798e121dfc1e0420981d203ac2648d171e820244ae08f46827708c4121823f09dd00763f8813b003a209c6da83bb081e363c24482090afa393c0718edb28ae4f3c1bc47f18412153c09d801d1b7a209c7cc457d827600746da88271d2913be2e285b30ac237ec78343798316558200ec209027600749399526803b08246ad94eb1ac6356c2ae856106f201f4080822b00390de61bc857d1ab60076727952f0412356c68b891102ca157c09d8d6307e60edc207864d0c7213bc25b80490aba158401d8c3729fe1fe462c89570db21fc4372826b014e0074044808d10664b6c09382191bed20ce02a8e708afb24446ad855d1bc6273c02b805b122620f441d883317e213142be8c571c91273e6f1813b1ac60fcc277855f076e356c02489cf1c9e315e6f18209122205942af813b1ac60fcc1db840f0c9a18e427784b70aba00ec0718c3729fe1fe462c89570db21b94053808d1db530de10480e30076059409d80490dfe022405386e51e5e0fac5f649cf8c9a1584118953f186e085a488c64d0c7204ec6b183f309de12dc2af83b7081e356c726820901c6391c3728c570076273c62c93f71e5a24445f64e47814e023476c49119c9a17142d9855d1222540c1498f711e3209cc4c349cf9ac6356c7268c5718b23e3c029820901c600ec2af813b07e60edc207864d0c7213bc25b804900b2394473780f51bc63b647a2808d0486029c4e786e729ae391c61b4e5181c600ec2ae8561003a1b9c1158e478462092c488943c98af315c09d4e118572187237fc0570dfd358ea7d82089ab704ec1048dbd29f5345e07480e31c79273e4e786d90dca029c7274c5987be0fac7c749cf82ca055c759495780a6014479449478cb23e42488c16511a7058c7ac446781d639b21d9ccc10aee32e2104c13b1a2e082423383b28de7)) (q (ReplayFast.packedGroup 6 0x4dbc14b822b20d50a6622885d5003e01dc14c829d0f92089c79547c38cce00e43e1894e84eb17b413a47d98b9610e23e1c9590072162449a47498ba65812393c35b290919fe33f87488dc31b84427853511511b8601c88b9116a199c45994010afe22c233dc039114615e4ad6889a8ccf00e433386bd12b1199e02180470fa200e433386bd110a0e8401c895d069e01d4039804700ee01e44658327062a472c10093048ccf00e435e88b88c57089cad642a584b60a9230fc2e518ad16be33393bc87431aec1d04413823a13a487e43a1807224d44ac86bf0b12253a060c0c1211a110484542e58b1215e449e427d8d2216ba01cc0390742104c17288b50bd63a8c13088df04fa0d0c421427d84fa00e41d084130bd63a8c13088df06c6170412a959f05520b9445a85ff0bba1f64338867b0ec256bc4a043a18826220413e83a10c3e104c15585fa8c3f0b9420988b5082622041d08413125e01cc03b82bf008e08046fb91c288270b941d0827d00ea01cc021804700ee1b84193861f057e104c496887d115e0aac18a91ff238209cc7fd44138742104c2c4807700ea0c9c0218047116621fc1008315239609c47f4441380e60e8403b82bf00ea0c9c2c488b310fe0c54209461f8dc207b417280390bd63a8c130861f0c551b8637083a1118518ae33983a104fa237445985dd068620fa172c3a11ab60b9431588c30dc31624460462b874207b446e861f8b122362172cd5b05ca09f42ff8881118a237c6de962a807300e448245fd8bda10e222bc2e105be401a1d0c6bf007217f422b88b70742187c10089308c3f00e435f85fd08ae01d40238077064e20ec8e545fd80721afc1d08045008e254c2fe88b702fe49fc6d845fd80720b6442345dd858a1b8222bc27d0742095c2ff80391ab6231ca1a88e08827011c6da856323810e8601c8043008e1afc3e8888285cb0114023862b2b3d09f601c88a104fa1afc44e427d912e162444f42758e4e10e201cc0390c161a74976403999c617f42ee82e504fa2224436889724ea080440287bd24da0e84436888924ea20143978787069e20642ef8045008600e4023881f014649c47db82750b5a046c121841b08ae4d8213ec5dd0bfa09f443e886f1bf64cec3fe926525ce21c213ec5fd04fa22bc93a87fd24ca4b9c460427d80ea01cc03b80791a12095c2ff82e50d1e01d4039807700f24cec35288050f7a09f4051841324da208a13ed33b0ffa499497388050e5e0b9412b85df04fa080445245fd8bba356c2fe880b10d917f62ee82e51ab6177c2ff85fd10fa236412b83490c3d17f66ad88730cbe1ffc2fe8353105517f632f87ff26761ff493292e71179177602180470fa1122e23c851085cb122c021804705ca177444585fd111e229c43a881106c61f0a408c8e70bb2223c0218047290a1f0e3e188cc8bfb17f443c8877111a21ea2fec5fd112222344088363104a010c02387c29123010c023889306c61f0c46845fd8bfa176468b45fd8bfa22ac454853d115a22362898dd88bfb198c44693750bf92236339890e9117177417288e9116621fc2f6892d0bb2222c44e83691185222e44e948511ba098475145dd85ca21cc2ee487b8a7a21ea439c043008e1f4443988708bbb0b9443988c285cb122c2ee82e49023224429e88948c3f0d8c30f45dd9022356c2ee880b912e2234445865f101517762f086af0bfe095c2ee9261104a4cfc45fc3490c3d2096467853d11a9177647385dd11992046449890b0cbe356c3ff88d085cb122c45f8811121e209493a82c3062a0d3c40187fd0e86499417292e70402225a487c90f124223aa412c6af1156209445348118cae198c45a448b891622fa2fed5eb25a217f4448448b891622742fd81ed25ce23744088d5b0e8622ccad9883e891719f43478d05113e07b4446889f0cc201d40218047009201dc3e1886d1ab60c9c4449275069e0c54401848b274d356e022804702fe49fa682cd0525ce203c3678d5b0cc24edc4394d05a5ce203c3ae83690cfa4f0440786cf24ea010c0238d0511be1f0c4404d0590221eec33083151a0921ce0bf80450086011c71a81ed24fe21cc3e888dc9c6b010c02385fb0fa22202719c5b90871202e33e880a9c6349d4992926c815b013c05648bf8a6622fa717c17f2be9122e3a183150586122c173848d1ea137ee1a8881c9bef0d344214dbd868e210a6dac043008e01248e7900b04de48026d8c8e103da231a6c7c4b908f2147a6b2c31505860b926b1c04f2661356e29988a89a2f14cc4794c578afe24a2490c0730086012403c89010a7a248428984071f6610da482c5331209209693088248e630804398467789ce19dc3454c378d7a25325f8c1b720752e968c082e123352dc632884ba96b318d432184ba93e3194425c49cfa28a4f6488b496387ca516a491d0bd2b96452a488cfb9216a062c852485b8d0a501a42cc5d90bc221f241dc8c7116e0c544a945858bc21612419c08b01b6248c78b482787a2137a412c8b90a5222b23fcc85b0a8621621c7c3ed071d1fc604b85cc8f4f03d41f7937307a10abe14e82ae8f37183c1f493608ed706e47664729a7ce05fc17a4723810202143d3812c87772ad451e41eb8a4e27320b4c52316b21472060c449088a495202ec06500ba3a6c0608eaf01da0e2475040c180ca017474d81690182) (q (ReplayFast.packedGroup 6 0x882449c1750952559a065c445019522461f791248c630b2c0c18334865f18c419746678306199a447d51d27c23efa3f1c1e703ca021a348c6910fc522362028398911702e405d802b27850ba633182e8910b00ec020888488cb0fcc232488986de21c2442c4550831220e49f88831276162449348838d7a251429988f48f9706d40ac83070f96556c94f46ff845a08bc042803507a1006e00d86fe9103006c685478d80361e323adc01b0eb521fe00d88ec90fb006c4a54831803620c243dc01b2ad521e600d961a90ef006ca5d48758036497a439c01b2bb11e6600d879890e3006ca60486f80364b82436c01b1e9d219600d920890bf006c98043c780360f1a42cc01b2911213e00d937a908f006c9a9484380364d4215ac01b056920fe00d930e9077006c97f44bd803612f23abc01b0ead20ae00d92de904b006c97547e980361fa2411c01b254100de00d8036810f006c043481f8036179ca44481d84e2497240cc27104da3e8a408c27104da3fba405cb33169a0d2c4c047cd8f9a0da41b18c7090131934589801c8fff1a5cafc47eb8e1e51423f2c64d0c86192431d96268fab006c1fb92ca8f97056409b47c9810a10ac1de47c381e6252202fc03d00bd1eae3428dc4891f05e4247472982ea1ca23cec2cd1a551a9634686a48f1719443f5453f807e14fa2edc5db2b910a8632482a08e8b198c3a2401f82aa007a264c3d909910dd61ba8c5c8eff17943d5476582fe4e4239ec17f1e6d0c060bf830085fb05fc17e46f18572544a208c5ad08211b8e2df963a8dc305fca5646db8cd24f5a36bc66328511a862db95fc8cff1a44adf411f808253da053c17f2919007e082811e8027105499186e7014e001c009801e818f07040aa8105098e031ca92467b86a60d3c4d9466786965832312c6252639197e1a593928c6719a49f1462b8342411a157c2350e7a0aba311c8e3119207b44aa42ff82fe0bfa30fc1890fc9184630884e909c62b52308cac109ce2b22281c43d08760fcc07a8468892f0244abe44918a66149c570448fa4f613f2225c4710cfa17c41af86330dc61d9428183348783067c09c40c78de21dfc063801307810e861c683d907510c7e01d80e70db5093e12782f3296e4ff2186c3e1008203ac0b186d885f71a6c16694ae85cb195c3308da885c70fdc3ce42a182ea127439442998e8e19e418a959b061908de11b8309063e0a5eaad813c84f70a7c14e91fa84eb41dc837829b211101e616183150b5d01de0bf82fa80eb056c09c407398c64ec46904049892e188c24840478bd60116145829103e6085a021c37d270900e682c9187053a464200fc041082a0f849b4401b8036007c1608e2e803f010c01c8073003e232c2c486bd1185007e0238049008a0d2400f4045803e011c022804906960a6440e4073808e011402480430cbe176444f88c504b60d6c94883490532220200fc0470086012499d87fd251601cc03b801f044e49ac33d4073913e49ac462404784ea237c01c88e500ee007c11380430af256b467240458036011402382f8808709d446c801b007201d403980450086007c023807700f2225c13d93052b3e089c46082f90fa20aa41ad8311125a56b42fa867f125109ee43e827b00920d2444b88c124d61d9440486a10cae24ba13dc859009109d66ad801a818740ac86582a321ad030612b834704f61b5c9354049874200e44ae8c37074224c41d0803912ba007c03b82272b5a15dc4a1401b8cce1f0c00d85fb003e01dc496862b05c9006e060807300f2199c234801b0dc20e840218047009217cc0618953113e23ac33185d308a64b0c40287c7125e184413b82a904ea2202061c7c30cce007c03b862b0c3d030633380c08037199c00d80c191f624042c488f280371f0c00d801f00ee18aa00dc6670036227444d857f113d006e00d80c28043112490d401b889e01cc333807700420afc03c840f08ca006c06986e100860a5c155848f04de03047d742978bc6095c039866700ee008415f860107fa01e420784650dc20e8402280471e8643648e28f3f05c60b843e594a90fae201430886a11299030e0108667074221fc14b888281830114021801f008e3ef47f7900105be0a74679402181860a841ac844500e601e4333840f08ca1f0c00d80d300860084024872107a2030420a84411f590a86225866701860e844a685df0dc2521446e84450f86006c03980d306e2010c0249081082a3eaa061c66708961b840398079081e119400d80d3008a123c061903505c241f2061c44b091e199c1d0894d0bbe1b84331868d00e601e420784650186217c3c582a10faa1f243fe92c28fab1b840228e8b05c23daa3c5c667074225342ef807300f2103c23287c30dc2521446e8375107e0d4491c448f8cce0e844a685df0dc2198c346860100e601e420784650f86006c06980471e264194061885f263a20143fe8bb7091e0a8446e837523b9112e03980790cce103c23287c30036034c1d0804708a20a5c2258f131e2a419406188650f160dcc8ee478b8baa0a7c1508a2b0f921f52225c6e1008a010c023844b051643a41c282db21c1112e37082e105be489414cc043008e0e1414542978baa1b843468663258611442ea860107fa01cc03c8667081e11943e1801b01a6007c03b88050ffa1e2c3e386110532112c73583bf0f92) (ReplayFast.packedGroup 6 0x146422549018aaa17c4a5489f68ccb0d5430288e129b622644e2444b940a287c332844a880318140ff86bf08020d5247dc5291415100647a81ed145207b42fd8899102617ac47d89e71ae2100247dc7bd0b562814a52840091eb270c4df858913890d561aa86bb13910d561aa86bb147d0d5647a85eb0c8a1afc2d883550d7628b42498a3491eb181408c86bb14125294479d41314451816166860513ae23cc35f89d291e70b344ea858913a123ae1d880368c0b0b344e882cd11c226d430289d92b4a19f4af588208c0b0b3430289cd06e614d44b34605859a191439086b919ca18144e9857f13a92386166835911c226d447589d310420da44ec872113aa23b62bf8ce491d7238416686bd13b223a629989cc91c323841ac86bd0e4223a44e289c30afe2702474c35b132e2672473c9b90a5a26ea472c82b08712386470835f06b6268a471d557051523864e488df8a6626e21aec35d1391237646e836106ba264246ec96106b6259245fc259117d201e945926505960d7c40348d98bc22aaa440c47709e212e21e1c0551101031e06d80c6842707cc10941438886050c37a83c291ab03ec1f9943091a30414a8c48cfa8f22662466c17909ed232e54483150bf523260409636916b413489f81a7220522ce45a85cc8f6b00b445947ad8f5a1ed2463c1f9045523161ad89c8918704d49a0819f034e4152460d05f231a0a748cb48bd917a14a42978b56917b2d8c2928b5c91770d6c1b18c828f6b1ed459e48b981e6021a45bc363290522d60fd8269116700ac16b41f583ea086244dc811113522c6294852f187922be62685251889030615580c0889f115422789f4915b0da441048ab982a0d7c60348a984e6229e2b186c6914b002c5fc48a380fe021415f48a186d231ba44fd3c7113b11542298cd09137475c1379012903309bc80a45459032418c1378fa884fb0d1c13e453b8a8a14dc29d45458a8a14bc2948ace8f6b2bfc1b48b1a8f5b1eb43da4897808200fc01d8fec912b221c63a836d14f122265d68a5706d62e2222cc35f08b1221e1b1835b06c22a3a442c537156121fe98d93168fef14cc294853715651fd61ec82ae8bc7034c0e8427d84b2178c13e47dd98da087c5d147b5965e0d6c58147ad86c60d7c57e44478cc60d14223479586861772397d1d524460b7c87246d1859e0852363c6c716d614cc5a346c78d8e292c29a8b468d8f1af45b48b67280215fc5b2468b88fe1ffa334c0d701aa00b403e82268cb7102c43f4633a57e5772259c65309660e6c00e4549869a2cf2208c44f1b250e7e22a84531a610b9e130928084f3332422a8c8283bf4eac01b4073a44a48e418291f280870c5433c868a80731aec02180391b5e37d2021c0430d7600e446d40438b12010c35d86bf2839010e01c86bb0b121afc70040398a12077c35f807305b21aec13c82610bd61cb436386ad0c7a4e14021838106fe4b749408303282a0b9c01c811d206e42f486d90d103b60a7453440399b8e328c5668bcb062a076c01c42798d7e1aec13c8db71b8616246e342798d76077c35f807304f2221c3ab4279a4ee225413c82e7882228b213cc11d069a028c876888b202d077e28a86bb03be145c03986bf1b8e09e465183150e5a2b346518bcb06ce28240ed8d371b861154173837d070211848ce42e797962b3469b8dc308aa4eac6b080d708c24f3213ccd371b8611545048b55069a2f2c0f0c2571249077e28b86bb04f2352403985150cb6077c173811d0a2e0b6435d86bf0bf611540f086c7073e0d345bb872d15f2076c5fa83670a92118487845498702118485c439f88c243a20f0c25504c20782173c6bb199907865bb86d117e9077e32d827909d201cc28086bb0d7e1cbc7098679062a0b0c08e86690baa115434587f50fde1fdc3c387950e821b4c442863300920b9c2a9839f0332076c0f081df251215242ca87ad126e1b72397c6bb19791b461a689248cb71aec425887684f309e435d86bf082328ec2c48a3e84f3145c35d82791aa6162435f8d5084f301cc08e85170a2a0b6435d8329074609e4130872d0d8e1afc44b81db113a17ec22a846121ee42e493d83bc84f301cc36880a78d7e1aec44d40738a12196c35d872f08aa17542088c3b1796029c50485f500e607fc13c8b548e5f1afc2d2c3290e65104628486bb0cb611542ea841118c62fd451f80a70bea01cc0ff8b7704f3028c12b82ab0fba09e2208c6bb0b1228b4039865b0d761154274841111762c642d2855303b6222453b45a58f6a1e1c97a8c308823196c28486bb0b12115427486bf17ca029c0ff889b014610443da855303b62baa208c5d50f0e1cbc3e3841b0b4a10445f340738d7601ccac38c5480e71afc1948073113b1624399407384c21aec194807291372dac5b9858916ed225e5758af90b122bd244acd511a9216246a9465b8d7649dc610817f17ca0b3435f8aad1aa2354c2bf8d4d0cb614c469f40a7859a01dc053837d2b1920ce1be80768f3717a42f5879b28121aac923479b8d56405a0cac515286d017e0419394801b17dc2f893b480173fcc1af836916f90026006800b0012001c0ca805f293d0ed603b82cf044d0a0e21583b4828303ec141951502811c1e0dc8832844316dc2df84272a2a55f2062c03d02ba03a4366401184861e6a007c2350e0e1bbc062800f0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c0644c5796ea0d1459c46f7a1b2483490182dd0ded1c1e83a870720013156aa392cf04a5314e01b8825073131362c4857f1ba614946f7427788a636545a58bbd185a09dc6c04c3b82de13f40429383042d23065db8ab1118246748dc905f187602b48c6803d02be0f7c2b480c8987b528c0ea49c5938a42bc85982db216930de96293810cae314a5f8cc3717e243a416f91d69877417c22491b8986f2fc416e82db218d309e2298c270b1230b2610d2c92b0a382a5f8d1d121c20b849124bb780a601440269068974b25942c54acf807a010401d8fba932f085ca158ace8b07265c2c145958b2a42540ac90b2974707440d0858a93c3114c4f04b6f8b122dba5c4c231045a24ba4cbc0e9132d160e4cb80ed01ca3f8a009c4892552160c30791b51fc64464072801296e31ba45ae8b5716d715dc2c48cc08b074ad44cb858323212da645a860f14512d9e6d98dfd0d8d2b8e00e828b1c7a3cd44548f068c1b06ac89945a98c1a264a2c5c5a915c516062c585930b0238225b2c63910112d765ae8b5708a636042bf8d7c96af2d5c9159139061247e25aeccb50afe32e25abcb5722560c148904b57860e0c2c8f64b55860e0c2c8f74ae395ce15fc57141a1834606822d4c5890b51292e05690b9232e090c5254b4d8c7a2dc24b2c96520bd2d1e01e804121ed2d0e1fb9448961328a43fa460d8c1a22745d782ab08aa2d0cb028b08967f157c99748c99146232427e4a29834a28a2589c60f2221282e0278a0a95eb06bc81c4a29835644224e7c04f1451256607489588343273c0d09049037e43fa558cab1217102b6056895892bb0694881494982ba2572056c0ed1291004e95a8489015a004c0ac90b3094a4682009c489015a182c0098461217212948de41ad87d206b22c1cfdd232a44449548583232d07d60fa8219159f1584329465982121962560c303125d2ace13686c69563183c8584aab807e158c1f294f094974aa405691189453014c028911e94170144026903c8e9f1d3c1269603042d274602c8249010d27165d282dd05be460a4dfc38b06e650524b1c37d11f3479417c48b9815a22e40269044917300f4a9846e5848a1b92374c60b11f116560af815d02aa444a2c6c3e10751160e0ac8012824b16542c685831c1102960b181250dfa1ba40d480a501164234822824512c506a680f81a91f990e9602a88b8835b0f9490c41a9848a0e920d1c1a1034606b40d49038937711645ce499984220c8c17c4997932e038c0759000932f3f74073919692ab255482b80db1fb9264e22a84531545259e9018307242525960e0911892bb058c0ab909681df01540778086916b23d445a4959a7f2264c83a48f9924a162447c495581c603747d34953a1960a8c815494f88aa2cfa4a6d0b9213a069c81a494b8b960e62468d0e111a242724a4c0df20bd251634b814d0d6a51e249ec687252900260ae81250dfa00f407480ad0dbe44cc7e682710011078e0ae81e28ea301643a8493584de1b1a453c26f114d1d5606f80e51f410e5e7ab83cf072e12ea3a8c865006e07c418043a587ca02b2190c04106421d443aa876f074a1b7a468d0ab0e1243c2372c3eb1d51001e3728007014922c614d829f20511f4e07d846a8f9705bc0a6478fa89653bc1fb84b88e1304243e546f782be51ac09246f58d2a1a6449a86f71df61bd4781851d0a3e122425284a1081e39e477983e111623a74468878f0a56149c384478f91a224d437b8efb1e061bd434c86950a3a129473c88b11d3a128477983e10a3e103c244893d0a6e14cc384c7d328361c2477b878f00b60fc498c86970d2a13cc360860b097a116c0768ee4927b1a6434b869b0d2a288c6838e0706963bb2458c8b111a312fc98c48b1926a1bdc77d8f030dea1a6434a851d09423bcc28f840f0912234429388b091a324d437b8efb0dea1a6434b88d11ba2133477b84411af5234649a86f71df63c0c37a86990d2a14742508ef30a3e103c24485331163506c77b84cd26311bde34c86970d2a22c40ae854d0a9e24f47cb851d0a3e1224250840f1f0a3b5c0c4810728ae51a437b8f8d0e06250c4688eb1099a282c2948a16928714bc2928a2291631a6434a854d0a9e24f47cb857b1d1d22be45888ae928313f427f84bf09121f4c9ed8004927f05bc27e493d8a9e3e6a49dc5290a6624de56f8d7687070e0c03b93ef050a00b4abc493587121a5c2de85b50d2a187436045218a561482498c5b30b8610e237ac54b1dfd1326221831d0dea1322256cfe503264522178c17f05e2194a1dec4ad077902de14280b6847b08f4902823b23a508f611e8241239124be12182450472478a496c2dd05c24732494d44307410eee1dd89d6924f0b543c547db920206643ed49258bf6248622a84531a59244634384da921f14a401c490b88a631da47ec6bb11fa288a482c19103263ed2480cfe11221068e8839145034e414a0d0c1a10372068c0da903a8343273c0d0819f2085003e14e800e91eb06943fac7f503762fc23fad049038243fa11bc159046d1ece7fd90d3031e455a383d15d2426479c0c782a30e0d199687c90f70fea433a063c449018d10060f68a3a86ab181435f83550802270c0f685fa88031afc20088f48897149c4fb44018c0a0d540f68665102610044c585d704b21a4c1608a290aaa24044f387b31ae2) (ReplayFast.packedGroup 6 0xfd438684370a26086c9b88277038e0534a5980c917e22dfc29c8c2105560d4c00042778c161c3c6a7944107ea4dc421b85130406086c1168b5d04ee30841a884e484ef2cfc6268276824b1bdc1be86f7024a1c3c30587eb00121aec1b9837f06e24e6c06a85a903e60f7481f894d12ca183416e89b1134a0d244bd45a9932616a445a46f78406563c3058125001223241c543dd92d614b44b4412584061c3c30587eb001205e4a20848f070e0e041c4887d26e21aec09281c718761c6c11686e917e22edc588807311360f74010c02120e90496a2093710406122410d81250dd22fc4588889b12ce483438386f68fb7099c06944358b66170c21a443d8b66170c21e47b18da20bf23c7c82b11d6314a3a7c80916851c6eac6814c83bf0b4cac681de8e1b0ce441d8e3306751b4636882f88d6746f492381992045199638492108bfb0a8c8f445cf8322452a2cac86505f91606a6781d28a834a54463807689f72e0c17082dd2381003e184800e89c315747738ef51d363b8470e84c7061232921c8c3f507210e5616782fe85030a044b842f780fe01ec27d42879186442a004c00909e9052e9b8814b26dd0a065b487f4819b06ac4ae4015848a090c11f91c080130334101860b0946129424c80090f1e00541408387070a35fca9d8a3685031904327869705fa265c3864015850e17b4066849909461a5c00a85c10d66194c140838505ee0a32140c0cd00120a1c2138499094200543038b8b07321acca5186970946194c35b80af05024c241c481d527362e8a140c203050a265c1c5886500e2510200ac0cd050e002421382030c16128c25284990f1e1284244826b0d2e51bc05f828104be005432286b50d060c04957958f0c16033410184a109460a1c28c8009084e02bc38784a509321e3c270838b03b205e4247887d2986034c62980c918422fc43d88c36819325240648c2106a2309a00ac203218a1ae41c0837d128a0dcc4df82272b5a282c49785811a2e165455889c5015a0052143c009019a1c3c05a809509321444143400980121c84066870f0942182c1ca85ed06fe33cc6a78438872b0334004872109321aec28f837f19e61442143c6bb0a3d07ce3ed8901120a577c84f4009819a1284252860b0e1e00241c2837f050e07cc17e86450d72353c21f41f3850e17b400480cd040612840f9805702de30ec3ea854083e703340f984a50cca00240668e8d050e17b4250860b03e6126425183952b4232ec21c44e5984213942fe43958bda1a5c3a786b3072a4d6c5864287819a00241bf83850d761264252851f050e0bf432285ce850f033435d851f09320a1cad085108bfb0d2c60b4287819a182c3f5800906fe07cc38784a518760e545c580d50dd2313c0d08ba50dfa25c2004c1f3019a1c3c35d84a10932128c2528697050e338c2fe8373128a00242f680cf161a19963ed89488013182c0668489094a126425086bb03e617f41be828b252a24bc101869709461ad44cb82d9050e25142ca83730e1e2b3c13587eb0b062e2c06a8581139e1b6437c871b0dd2031c62786650dfa002238dcab116262e922feccf3071605ec27e83f70bfa144428f46fd832e06647de41f3819a080c38786bb094a0e240bc94d5070e0e041458ce310fa1ae494a8645270a0bf410b8c3b005a07cc06982910bda1ba45ab8c4f176e239c36fc34306a231ca101c085289d005636f86d90dfa1c6c0918015020a080c8864b13a8e22c4a2c5c58b03b61fd269bc1991fb5342e8d68fe70326452a13dc27b04e91c1e86c819122b906b638390d8818f06b486c90752002486c0639126852716cc2e28292996b3f8c0c9914696b304aca6b802b0bc50e5e0bf947a829756b465a83ce819b03340ba95510952052c387871109fa4dc41cb848f070e0e045ac886b29461c441458437252a0ece62686e916ae0eca5acc1752aa2075a1cbcd2d01aa0e561b981d2850f16cc2e28290829703340ba955107121c3c27e937106fe074c06a8ba2819b182c3878d4f02960a1c9b8936f09fa0e5c7ab83cf010205fc0178035072a085c066828a850f052c305870f1a9e2d640bc816f050e34b25acc14b09fa0fd45ac8d0b2946338c35c8d090396123a685c4fd07ea2d645a6860b02961c3c6a78d0b091e0e1c1c082fd03ae1ae461d93089a17342c696c1d11a572c3468bcb690b15342e9cd837303a9052e0a5837f0e41102620480d282970e240a58287a94634220a5c60b07123424143837f02962e8a684c9231291033606680b49a0b43a40c4916892e325c44b7857912e9032649780010c1e0322679c5b72739338e2d89614996b00d411349239246564c0cc81971f8128c62c4857f1a8525263058a308b2b25242ca4c7784c6034a62ec60b089e114c4ed4a31aa3628c25c5c3f107a92d0e2538436928b05bc4a24b1582ea4d8a586c7f50b15052e387816f09fa2d0c1fa8b5929461ae40ea85bf2a1e052a585c1f3043114e65868b0f0a722c2a588c6c7162a15e45884b83a38647fc16f90d4970311545c54b7f97062dfc29c8b8092cf259c8934289a252488c18591ea817f0a2405f46658cca40d2627d0e9248244cc83e901307be031a59fd1d70ac648fa24dc49b167e0eda5dbcc090b12300a272c60b09ca162462740c9976e48e48f99225248243a483e829b02be0f7c2b48449007a)) (q (ReplayFast.packedGroup 6 0x256429989c4962714cc4f64b1187e60fbc1cc420d841a01da477c8ef1c552c1e1a98b06961b0d2441849a586920d3c4d249e593ae279451e4a67a4a649442a891b29343268454f836d175526861b28a668e2f26845c28baa88df11bc38b466f8cde368c584c4e709c6371a57acaf50a9a153c92d4af5a37e152c8de445d88be11740434acf8106507a560c25f006d26fe30989be8f0b1e146e14ab595f22a845478119159927164e28a3e94b7296c52a811914ad0cfe2e2864f067d2ac65fb93111a4510062fd89d30802270a525c0af0f1d28c687a9173031e40724f2cab51481113e22789e494531a1c055441188223542504ca090eb31d6414d829f1f491d663ac8faa941322c40c789ef93de0a6c14f904a93df414c14e9152916322c4866829d206122ee5d988bb19b527164e28a08939f0dbc0e949c593b204644e449bf8c2e17320dfc1b9037e442a4cbc3f70c39264e7018c971c0d25c61fb912492db0f9400e496b86c21b5a4b3c9670a5614d46ba496795b6149c55c49659a022f5c9358cac8e6f0a7c39b46db85861b6a4aecd0106be32b2413c56f104d256e2df85b1087610fc250851c8f43174c3d0948e88b306ec82e43db88b20da4444414387b6050a2dac5b50b8e10e24acc9fb13ee27340f689b892ab1034069494d871a0f641e248f58ef20f123fac8f50fea06ac57a4945ac4a14724a1d2690a3d24bea5e81d6920b1284af249018e2634921e0c109078123064608ebd037a3bba47dc2ab167923ae5c88529173922ce32588b291cf239c4b647358cae1cd2473c52b0a6e288a248c4910fee2afa464d0412b1518ae9cc862a88b30d6c22c40cb81c2032a1e0c157078105560aa9470893b03dc24e48c382e230e2141c3f3050508862e382208543190c150475b99621d6a06ec0dd12b521ce0188872855f0144157401181da004243dc68710f51e660bf879890f305fc43c48c1834a06c4767470d9d2e1c3478148b986da0d9444448b5834a06bc82a45218fee1482418c98b12fe07b44be482b818e111429c482981fe11a2404c6352bc51fae07a8d4e802b2b0400a47d98fb214cc2948bb48fb32f742938bc08f9b1f344fd852913dd1f36293853314451f2e183830522451d6614e8ff68eab09bc3d6474f8f9a1d3c690835b19991d3e3e68bf48e3720a442544ab946212aa386c1891db91bf6a6781d08def505c0e846d18da2250c50b46d1928623ea2e7c6d10b9e42f40c690ac8b9f1b440cb85ce8da343b48d6818922d90d5617c835505f91ace7bb818d1db918ae8f2822f059e01da0fdd54705ae07ec146460da1da438c16d90c88bfb295c22c8a548b5303fca28458bab1a4eb409545838f62086a29cd0371f62063c82a41f7805a07dc3f344fda5064de419d44fb89f606940d5910a89f7452c0db911a89cb3f440db8fc489571d646a3449daa1a519a1cbc39724b110de07f8d4e87bb147c2458522876715fc55b427b84f625521cbc44921210336066959085030a045c1428790ca0c02140c4fb21a60b6c85f427b81d21d5213bc19b1fad09d60c78191202d06a636881dd10c9068e2f68290815b2564056400fa43e003c06f9090801f003c90f414b84821c52092c287118618ac9a040c984f609d42fe9216818f43ec811818f22f5003e89e923323fa42440ac800e802716e43ec400989ea182c00980090e1e5064059802f2ab200aca5e936f018e123cab18d2d161a162c1bf81a312e1031e063837302f205340eb40c78f960742009c0090192031c252820300261c841be87b080270324092860b2832004c06384a1273610fc101870f094a123c00487b106fa0e1435c86450602085401680d103e60a02063c0130296031c3418396829712a413b40c780260324004860b02fe1a5c38782030dc6353c35c874f06fa1b42009c01302ea13f49b8870f024a551430587eb091e002446480d51a55029668580a5202e062c8b640a5831a34da009c0c90012004c9b8820309fa05ec3d840139716182c3f58125091e032416c84890e1e052c1cb8499002605ec1c284fd07ae1aec28f939b03e631741ee80a526921442052c5831496031c4a6815d048622e2009c14b0c16080c3878b8b0fd6049424780c905b2122400482fd2736231c46480d50b060ecc62e83dd0026031c627903f129a06a413880a4876724bc1d98c4f0dfa23021d9c9930c1e22d21cbc125091e34220a5c70f0c161fac092848f09424e6c4918c5d07ba035458441258296049425484a504ef1c4421b414b824a05d4252860b0fd61c3c101887d26de052c1c389490dd21aca0a5c12506e61aec0ba84fd00e21c3c101887d26de129430587eb01920024aa8814b00ee0b3c46388310765052e0ba95510e1e080c43e936f252a1ba45ab88e718422dac3638b9318f60d4c0f0412581920024101812506e61ec40bd82770c8a052c180427786e61a5c35c81d30b760e5a0a5c2150062505c0e94125840600241c387b081930324a6b849d095605d4095810d253612a42528711086e0494015870f01a2123c586869717461ad458a94ed0dd228a44b84125819205d43878b59019205d4101860b0fd61274255812b021a4a6c01894d7070e0e041158b70819303240f9820302962522064c6bb024a0024a20838707020e249b889490c161c3c6a7848f040605e443e944100e2) (ReplayFast.packedGroup 6 0x104a352c44f08c24d7428b841289c71a3c27a839f0086138c35284530a2e121c2098d9e89c71a3c27a839f0086138c28b84870f6e104c6778b531b45138e347846109c614cc33744e3873e13d4922834309c61cb42998cfe89c7138c8bc46a588a64f52347c5090085188661a8c130232300212cc2590d2617e22c9c5271891138e0c98191031a223c8dd439f8a5a0e7a23cc6bf00850e7e02186bb09c60e7c930887e873f010c27186bf10fe289c28a84792bf614bc2308d311b262d3c1cf80a32045138e2c9862109c621fa310cc31185a188460744e380861a3c28b848709c613d450186a4890f04c424392788d4b14bc6b0468f8d1e010a271c4e3176d1a3e347852f1a611a3e35f846109ea1a946c993c90bf63574673868f06863dbc3c946a588aa14bc6768b09068649122c9c0430a5e00e2024c36f0086587427a82d30e5a4eac93b82190d7e02e423081f3070e0e245f88a5b04e6253c5a440438092010c2c99401187e310c2bf86bd1881164e29680430092164c35e8c2a8b275004162cc290afe30b2021c049058a010c1b986bd0e4237946f0857f1bd1010e02482c50d4a149c02140a18d7a17ea021c37300860dcc35e87211bba17ec2bc8dd48087010c6e7857f0e42372a021c721008615fc654837506a215fc67e87450ffa4a2c9358bce8087377c65283510be6114c2c9837519ca245444187a104861d143fe928b10061eec40287c70f0e198c021811924d613b46ce80a124c234e2352c3730d4a1af46b446a59ad61c842bf8d66858b14b402482c506e61af43908d911b16189e2bf8d94858b012433193a910061eec16286bd1af90b161b987212752200c3dd8663058a139c021857f19190b166c485771b01012602482c5184614cc62242c5809214b42978c308093357c0248d6d0a6637b2024cd5f1a160124299862719bd012667f8d6f058a149c6e886a524c24ea440187430f2e0d443378da3023a1bec02485631bb51a966b78cff1a7e0ff45e883510c02096c3528dda9abf14bc6f3852f1abd35f62fd84e70086323a6afc52d0cc64ea440187bb1b2e139c0218c9498330aac3d0490d8be62432608c35116b20d0c4768d1e97ff19740214bf3982204645ff4bab97e63402583c34b160d152635f8d1c892b12542a44b9b97362eaa3cac79519e11c5e38b835106962df258bcb3b162e306259dc34d06860d4459d4c6598ca19ec1a88b18898313042639134998f02e466380ba9ab7074ca6b81f29aa3195c9624c6598ca0d345bc4cd586a60d44587431799ae162466a427d87fe09f41a383168f2b1e545e14d4f868e58aa6a6c119191d2d065a081ed16392d2e5a581ed163d11d623a8e04991336a40f68c9897e707b4656462d8c5a55fa310c1ed17f90c5e310831697a74c345584b1786860d1c58b462f9c062f4c703416d82da51ea313cc891ad51416688857919c90c5e31686270c5e0c5c2824b9b973607b45f94d478ce657aa6a1c11917391e4e162879288e7365c2398d6097832f045de81ed1719107e1a5841e9a6f02f409a81d69a5b490c261913096a72d4c6d04c799a7a07b463c4a2b86be19f45154b27964e3652695c1ed191d28ae165834b0b3f201c2cf40a18ba60ff42288a2b25b2106c05094e88b3f166c2cf4793823a1e4a692c3510696303a198c3510696304a14cc2c305310cbe0c1832f0661213e95c884f0e79345e09381149a1721fc684c36f1977530c4384cb186de4df218bc693062d12ce32084b28a1705a428546a78aae1a9a20fc41f0d4d32ae21089be8f6f0dbc3db4c97aa763baa63dc64528f5313e3268641189d317e93080b5012a122a627c64f0f9d313606981d68f4b1e949034c3ba2ce43940c79010987341e48ff92250c1e06e232cd167244644bc32c91f0986f401c86e818f22c1309e34c85b70b7e101cabb4c21a28606dc88a4c1b850a45140e190fe982f416c0dd9142982b355c2748d6a926300741cd893085db160c176821a896718e4327864d09652ede6af84e71aad115e7dc84571fd506fe30d8464836b06d4844913b036645ca0dac1bf20aa06d48234bb5a1f648cc16e924694b7249427484e71b3e114c6ab493594b629923d2c7a523aa24d4808481d848220721c9c3f3072506e604781b90e392ece2db85bf0c392e967ab92ab1f292e8e8ee9239203222a4925489586ce22525c9c42d0dea51ba5c5cce326bd2e162dc85c10c390a160db81bd222d02de05b8285005a5092286c50d17073e7c2a68f0096e3098468a4b3f90de0bf259bc22f01912b7630c838a93fb138c509481993fa28120adc15b103127f627389fc884703ec21194089033059c889427384e6476440c920e93630a7c14d906c931b238417e4423a6f2108a359c6b31e051436286887e91bb275c4d883411319113e0418b7086d73174227436586d60d944da482191ba20824c4c989166e0d3460a47858f0a17ea416c82d142520864108add167d2dfe520867b131d2dc603d846896bb0d0c67546df9f3a1b7c5ae836316f52da67068c1b069631925aec6df17f12d6662f89ad14720d144e949bb873e1042139c9bb200609cc8e349bb84e209b47f84889937622225a1ccff1b4632ac08c8dea8dcb059c3724b3f92f20d9c4e4450d8eae143457a4a0d941a532a286c50d10d61a64567850b0c76190c17a85cf162b))) (q (q (ReplayFast.packedGroup 6 0x1204322929d09bd011e0f281e7070e0e04000951d0a36075c00886c107120c5c9d183c3120a011c2c182370bba16442c945dd84de2d2218bc04309ae4a7460a8317131208dc2c8859d88a62e8a24ad0f3032245c2204c40908710efe13b87ac862f4a04a53801284ef0d1c1a688a480030e040eb81e700021f6c19d400180221b041c081e70712075c0008c772501000600080110d820e04a3185a929be0e1c1c482370a2e164418b8c3a846f115c13b823709290c5e28b89bb0b22138c307895c84f3177428b423788ae0d3413b400180860e1c1c4838100221b040eb946308ee1aa40ce84d709b20efc44886450ce21a1c19c8c2f095e453401980310dd24a0412a822f000209e418b8237068745bc0c99018862f00349688813101e1efc3ae8317068616740f68631189516766048c030af2301218bcce50b3a124c3ee42798cb248ec3449222846f08dc79c834318b508de2a5923a800300c41178387071200440218381097e06743a7827900022d5c11b831716f60d8c5fc4317868631b45b58c6e8003000400588ab08aa2fea000c031045e00041a1831708aa228448a400180021cc418a82888e6323ac2a5829b23e909e60088043097e067413c8b57046e31d41a18c0c84f322ec13c845515ca3472374c04308ee136434384d700221b04a318891070e0e241c0821907a202141158731113e145c37485910f49227e1c08387008612fc0ce8b57046e227c2948c00846f44cc8f99245244a1a2411b46e98dd22576294895c8e6326ec5ab8cbd190630343988b2e985f010c23b84d90d0e591426b4c2986860d1c5874c258f5a30541a98b16963311142209072961f2c642948b0e9847468c8b3818921c9132625f819d03a20eac2a784c8890f121c2a89402983f138c504ca090fb1026e0eb8147013600da60ac4570a96304e8b59015031e43aa607cc0f216a05848d54c1180a201348334c0f82ca05748754c07abee45aa5fec74f001618842938bfc97e700dc423888c97bf28942c9c59317452346606853317f909de13b84568b27114c2c942778e0e23440c88276974730c42948c24969330dc61d845716920c1c84c9105031e3f2244dcba311361eb25e8c0110d812f1e7658eed0316390a492c0f52539227e1a1834d1635177649289bb0bba227a5dbc5cd0ca61a1c30445dd8ce60d0c2ee81ed175f2ebc5cb4b8f8d121d3a59ac34d092b0d0c24a852916690bb60c5901485bb0d0c17682dd171e0c54635852718cd2e3e851818d21650b760cb82dd2b1116461a1834d171d0bb62fd845319d109be1408c37218209bc17640c386861644496828123ca030c16e8e1a925b24b48f289ef032222c2496cbb7053e0b6e49690c305b6437a5dbcbb705ba0b6c8134bb7a09e06448164953853e419a3d9c34d06862e3c14591e50b222824acb87b305ba254a2c8c59108a62e7a5c7c98908a62cca52dd46306760ce400986450ca22414a5384da88af45a4874818f202509be22b826f218128965128a5a970306448584b4997fa114c6034b47968e32d40c681991fad2d1e8099169031646a2264d14320b6469426491a69557464c8bf91a51556460a0fbc1f103ed2c263cb922694b734148d44a25944a06340cb90aa944b451c0c890b880231af40084a039aaa43b22c9c593185527865d38bc702322e5a4a7c57f0b122f7a48acbe90af22f82447c37315e1216ea6b85ce8f4311dcb2295dc80230dcc00881d329ae30f40f94777a9ae537c26c46a5828a0eac4828c528c6740bc0c49050894f4d7409893e70eed126e2a6854b23510bb616f86c70ac6439a008c37300860044a008af1055d0b166928c2e855f0abc29382c518550abe6238c490afe312a08dc66b28c6126a008c38100861a1439086b90b8216fc35d838707121a9402b814729ae071c934833b1822004428e9229247a43b4908907f22da047414f951f062a2e3a008c0430e421a1435c85c1067630440f38697002248a4319843709e21f8c118811b176a48f4908907f22da249414f81b9062a2e0208dc5bb0b825114ab8811b094d004602184770d0a1ae42e0833b0b7e49a40f385bb0a3e004421b84a312b61ffc08dc7b52a8e1f9a008c0430d0a1ae42df92690a3e11dc39085c106763044aee92bf0dfe2e241578085287e0f4421f86fb005e0044abc924523e62d1c83e920d247e09ac0b383e302350abe0218721171211dcaee86850d72170419d8c110b761a5c3f183d707de1bec3d082ed04d6004492291f3168e41f490681670237037c15740118a9643ac91d91f5241e00f408d89b100a200423d0cbf10a961e5e87582df23b11bee8b08c3924451a961c380430d761a1435c85c10676079c02196290e421a1460886a52a3a1bec28e847f10b6137c3c9d3a310f91bee914923d226e43b4183811d193a32842bf8c9e8d4b1a14390847729b213641f883d1005e3132319c4770c6612d2347d4c920e1145e4f08c1e896f063c8764425896e109425c44e3ab564352022c5ed0089121e8d4854b235511e6628922688270a748c4404388f2010a1cfc5271b9901266e785271ad5010e02180490d7621fa024c0430d7601241cf8deb00920e7c5124049873e010c34780491866308c299803917e5012602186bb0d1e13d41cf804309c6355c6b4804919be30541a186a5248a11546938517090e) (ReplayFast.packedGroup 6 0x55b45d9415b80021afc021815b04bf11fc934816918be03ec5d9415b815a1cb400086bf0a3e10b400086bf002208dc24d815a815b07cc05680010d7e010ca5e825f03aa147428f836f094210b45128133099102b605681f284ef051c43d40ad808602b412fd4a118c102b6a5e80010d7e010c28e851f091211dc2f28431085a4f145c2861d015a18d431e8603144a0cf4099815b181e103ca5e81d509aa0df437f82af1822154455541f5961607d432089be846f2da429980c6843717945d98438818731949a2852919a90006000804301864aea098c533191d030e061813103f30dfc1c48d5a826304c4000804324d2528406180111a120e1c1c08cf303f2537c360851507224e8c2c1846104f2226c383845683f300040219269018604c467983811a12528423080110d821454a8e8317182904c6061813129be07ca098c0430002528423080c304be2d1a08dc00b11a1030e0008043018603dc08ad2690b86309a063cd2516ba0b12061c04300020044360880d2aae030ca6b81d08187000402180110d822034684846104f22892000c131000205c4095838103ce00aca6b8c4c808f120c16a81148003011c000813100221b041c08389070e079c02184370186031c23b84f128c6165c931866b017616e425d83b7071e00d4a6c82190c8a0cdc11b84952ade280c28b40c7818604c4023843700020044360838107120e1c0f381e5008613fc9d183f507e220243568bef0bd202ec10d87b7092a1772061c131008e10dc00080110d821a541c38043028e071c1d5941709961edc06184f10cd6046c25d40c384ee2ed402f81f8808f010c00080110d8213e406380430186011a063c04300020044360813103ce0d0c1c084b501860bb43568bef0b7217a405d833b018e119460a40c38086000400886c10262079c1a1838107120e1c0e387b704ee030c5da434388c24a742f48acb0d59030e061854b24910bb631a863b09b10b7680b84b722d9073691490e303224592098c0010022010c09882ed014a07349f382dd0d81073607d94d7253a113c095802b090602cc0e684da85db00042e741cd8c6a2fbc3604131800204c405285cf29ae0dfca5181ce8263000405280010022173c36082dd02624d7401980310056020c040807b016a073405942dda8c6165c66341cd97de085c0e6405f80be0e5a0e6d43b27d9017e2208445211d000600880430002073436086a900be010c0f994d729be074449284d680bf10b43e995c129de146c02f802b025622020fcc1f90a5224da0e6c1cd000207cc5a394df04bf121c2a7854b095907c61f49534839b00040e6837f187907365e8800104be07341be817b03aa555ca3193a3064d073612f800103e20e2cae794df000200440218145039a24145128bdf05ba132212fc0012b9e097c1be800103e20044a6b8a2517be0b7424342af8b06086403e802d0165097e0008c3c83f7152c8cc41f186de0e2caca84fc835b0fa41f583e524ad061e5c0913e80ff4afc204843900fe4d2a0adcc07235504ce58b8b3b160d026e0b2815a80e746ac176916a800300441c486c10d560004039842d0fa6503cae09409010a0a34016821680e700041c081e709fa0004021801107021b0435586a90136146c213843102661a541c4838703ce12fc0d68057028e071c157855d0ace1a1c1a180af03f6534c32988470996097c146827703e201cc0618707125a1f62039c3ad00e613a40c34073877e14a40fc807319450efe6d686730f290eb63a790e5247648d43cf9236868704ccabc802d0f6a194c10c84cb04ee2cd416bcbf10a961e5c23c42af80ae1a541578003015e07eca6986090b9a097c5f942afa6f255e40168219026618241578e810b9909de5d182770a4e188213bcc630a52312a129c5330a522b7a0fcc78508a607762398cec835b0e040eb801100861b0435586a90002026c0f3851b125e02bc069409b8d2a11dca31957d27c200b40158093012a4a0c00182d7176d011ea5384d6808b09dc3ec400187020e241c38043298600040a381f90a360114a36872d0676077c19c883b16161704133848110f64b3c12987e3075a2c44009404583f2146c00081c70702530c02181471086535c00886c10d521a541c4838703ca011ca0b93a32b52241426583ab07ee10fc32980450ada4b3c60f8989077e06b41a140478086000400881f90a36071c36086a90d560e041c48047084210a41e194c3028e210c34a928103ba097c0fd809b108e534c44643c38002071ca6b838107120e1c00883c313120efcacb8c290b220d344968afe8b232c3c1558b7c8787000400881c70702535c1c48c3b0f5a138c61d8c1f0fb2479413bc29f0a8906b63d9859c808f0e0400094d7002207e460a8047038e0e241c383bf04ee0a2c8f28bfd018606b20fcc001038e0e04a618043028e210ca6b80110d821aa4355869507120e1c23b94630786505c2d484a10756194c0fc833b1296077a0fcc2d72a8e07ec0fc8495183d0f0e00886c128c6010c23b800129ae1aa41c084b907860ce41c792b6892b11943838bf110222c3a232c5910a2d0f0e0f380110d82518c00094d70d52010c23b84b908ca071c1c08389182a0c5c135828b23ca09e40d6ca0903590c5e1df8047892a152c1a140018702530c00886c103ce079402180010a36011c0ef833914b6)) (q (ReplayFast.packedGroup 6 0x2b8c22b84730d8e0f9409d84ad0ac6182c71c8e7b0566057439c80072a09138e363855d131615e44c344db89c610fc001866d0b6616ec26d44e38b7617142d9828d06f6136e30e83ad146d132608083f710bd12ee0b880f727c2518c37544b788e612b62ae86c709262dbc5b64321803a047c1908f550d123e3a210c5c50b660a3400e839b084110fe3278561087e0862253c55d1b76129a21fc43f05f912ae0e393b2890f24c400e839b0aba383c24384ab1a89129e2ae8db889370d242c24495915e22f41a08cf8851f17142d9828f1b821b1a243c01d0ac63c32240c24504723c7a23cc5c50b660a3400e839b1eea3d1c78d8d79156511ce13682711c711196081814c8643007408f8c5906423d5222fcde312ad108676f8db31c4a1b1a149c2930842007222bc01d1c82229c786444f8a9a3dc2072c0651dc6039471b443f8ac2502a1dbc3b711a63bf221bc3f70511109e7cc854f1e01108676f8eeb115238da0ccc1991df90f0e9858bd326250efe297853311e10ede0b381651dcd066672681991ee10eb664b953b1d76064473b42299d2208a21cbc6bf0a450096012806d02590c9e55d832714f90e5607d842d15dd0e462b48916871f0d1c1a98a9e869b15143d64209aa9a13fc1044343a3ca0e54113433185761172193ca9303da2afa134c17f18f507be0f7839504d10c6e25284f4852f0a5c94f431787c20c6a18ac34d14e9062e18a8307060a3f1c880818b221d0c5618a83091fee462c0c59152808b0114b214315a22e3f2c0c5910686070c0c33c867d15f10c0e5458673151d0bb6a738df31c6d0b5e1a8835314850b160418085064d0ac6319905a855f232c538429586a20d2c5364289885a53920c3c289030e06340cb90a08513464c14a90d480e701cc2568199031a3f6213dd2a707a109e607b963084e724d455a836906c629e2061c0c30d1d09be43e84d884bf11d4683423d885655a200ac015051244bc18491f0846f11dc17693a109ad082e29985291aed07e647d8bac83eb0a7484241cd97822e7a04ac7ed0fb1010e0168226801702543bb40018002002c15c838906fe0754a5e81f8802b0a2418383052239002e00086bf002a010c95d800a83732e742998b8c82372d543e5912c816348a4908907f202e090439b401197362fda005c0150022010c05881e70702002c19d85c103ea046c0e3822c82370cec1338c4c801707340588381070e0054000860b033a086c00594d7038e28c4ac08539048206e438e808b1fb5002e00a80b1070e073410d838100020044005811b0416405c91e91e50fa21d548ed421ba45245940c9900e8417002c08d9137247a47dc18380ac82372da4294811a839b005410594d701620e1c0e681c7070200043058011001608dc10d91e5045b03243ec420b841602c2005d21700164842058c0150162216c0e940b1802a06b405885ce843741fc8b6923d047a06e20d6c3810149046e1988992813711fc26b84d90d0e1f7a04ac477094d011604a80451fbd02560c681991fa501160c99140802b000435f80450a3e010c00a81e7013649a45d98463010a58fc1164045812a000400a809b00861afc08d83030fa252840e394d7070200440d68613085207d409987a5008a138a0d6c5e5170a187419d895b02663052022c0450f59046e00a83870086000435f894501360c0c04a87d129420e040f381e5002206b4309842903ea04cc3d281d701a600ac095826f023507d6a36958d067608bc133887a835b17945c2861d04360cec4ad84af026630dc61d874f0f5a1a24139411383ce49a44aa81d681870a6c4a9409b8002010cacc80150d7e251423b809b0c26185c06181c70f4e135c26f863f0c8225c421087f12ad9030e04d804300021afc4a29599002a0e040f380c30a3e49a40eb954108c6517ca6b83f3110218d4a5540c38086025400a83810022528408994d7183e000435f801101861cb411b41138226005204dc04300021afc4a28015012a0e040088b8b17662e14934833b0a3e04cc10d84af0942309461d400b8e9e002c36f40958002010c35f8095013506068f8920702470a7483d400b862a002a04ad5c1085a02544a1409b8136010c00086bf128a11dc244801503ce0e0427e83870c1600445d992690a3e1794218861d0b7a16ec30194a304be2e2413c8635094613540d686ff046e304437d827b03ea060415886d926c2497437c89ef116209ac0838123055e0b5a158c16702be43aa13dd207171e483a13cc14700ae11dc9e28881282e1f8c62a865284bf0054105c381004d07d601e8041206643bc0dc90a88303037c076907c813700541c094d7004f528c0eb4015804e535c0e9837d004e535c10594df04be000435f836f026601cc04d8043128a12c42578477091200540c0851f24d209e40e8418180e60fac5e3860b081e179410d861308be108410481f5137e22cc329868703023dec44b827b14161b74555873b22b20acc1588545053a3fd40c5915084bf082c00086bf0086097c28f8cf324d1097e000802700861afc4a284af0416000410d845f29ae345413185e2841702c4013415b8936500a058d4d72b9d02b614d88ea804f07cc00086bf0086097c0ad80ad00021afc021851d0a3e13cc278842d084e02bc0588b8501a61f9c0138087041607440a386a482b7056c0f94279881a) (q (ReplayFast.packedGroup 6 0xc134443f800632aa0b6c00302d910f6001884e886b000c5c942f180060bc2213c0031419108e00184228843000c4df43d3800655da1e0c0032bad0ede001947a817f000c05f43ad8006233a1c8c0030d15050600181408443000c110438d80061ffa150c00305410e0e001872886f3000c439435d80064d6a1abc0030e790bd600182f4825f000c097433f8006266a190c00328f10c56001947c8627000ca3740cf8006033a087c003021d0c0600185cc85db17842ef8b4485af263c93a89b2841308242fd4293871a0f12148c6570cc2371a147c9b703da279a142c35f115909f60c1827c84f70d2c1a98b3884a3094418a8a4e84a3000416b422986a608a2119c9a512fe0d144bd42298696291a10ccd1f068e2dd2104cbab1c0106fe4298e22836335042288d7a835f1d44a9641a981a21fd20ccc1af056105de35788b882c330840d281ab2209017602e8c1b0356441a09dc1b11835047e4438a7881cb03940de81b1038a4122072c0e508b24512072c1a5035e414a056c35d13b10196a4586e080bb0694142404b820206fa012c19d112900761658d34803706a417e400b86de162a003c5e1117d000e001800b00e201b400384ff16ca33d425f805b12da015c02e805900960074020839b0aba3adc7978f9104720e342b4892b078a35e43bc95030d9a05647ad400b8016001c0bc80030b76170c32685b307123d1c00d89970c3a03fc1c380870d7a0e042878f5b08f2091c7be8f2f060a02b200dc01b000605da00dc00b0c8216ec176400780063e7c32384b300160074020839b0c9e006c21e80072a3a553416c805d1d6e013c372838308f2540c7ad4007800600741cd843d086a103c7cf86470966002c2e185b30aba157c74a8007091a058413d8f910c36047c1bc878d012255ea00dc0031f3e191c259800b003a0104012951d2a9a0b6402e8eb7009e1b9400d4025800600747cf86470966002c74a848d00ca393c1c39511004a2812032c0030c8e12cc7cf801d1d2a12340b0800707c6002c020955725ee39c402680650c360e1c7a383792a22090c6d485252795019600593e10b7616cc7084025831e3b6a00dc3871eb5002e0018f010036191c001800b004a12cc67a84bf00b625b402b805d00b2012c001801d00823adc7978f9102ae08e41c6856911ea1b32005c01b00da01c40018b6509fe002a00dc0e500060074020839b1e02019409d848916ca05d41f28199081e10d421e83f70e2203ec25f80871db608c400d8eb7009e055c99483c0803712fc001801d07a6006c7c8809128361124738419981ca06641fb82e329ca000c7278199003a039409d8b6507ca3c0403280411e8e0824a818f5b02c6086403e824728a23cbc3058051103a3dd210cc00316ca16cc2b0855f042e085409388588413000c00e839b1af20a3a09dc0031e02019407284f515ae4e8c25f813b010e0fdc0ccc003084d04ee00e800307ca01042ae856102a605d40bd816f1d2a3d6c75b8105048a358c1848982823f000c00e84a7023e186c1218f4681cb000c5c1400b9226016c02c8057000615747978f91128e0e42003c647000612cc00e8f9f1d2a1234253400381ca0e2410c80e5000e1904327813b0006389c119838506f60edc03b800b04a2378c22f896d0902389c1498065003a01041bf820903621c542a68198841300747228f0f11523d8209dc0e50c8216ec119861b02750396003856101ca000c114817104321084180928f070e1afc19f8291042a4ac404292970a3255341048251094e346c3c4952109d24fda148c0e50452001c18086bb062605c4947833f070e000c25d84210c82193c57180770522115a180c0e50006108410c85610d760c0410a80850abe1904326855d07a2135443f43018c9e171411480e50b66000c00384bb0b7618741c083370d760c4c1c384210c82121c03b829180161252114c0e50d7e0394001823306f6086400385610d760a4410a808500fa020423584210a32082411486d0852300741cd8b6715c612dc2274233aa52086600386410c9a0c6c4f183f11cfa137a072c0070c8216ec31c80e5043208cc62783810d720d5a10cc30109b5039618080070c8219342e2864f0c8e16cc2ae85610c720a441d69503042a4ac41c5808513c603941b986bd276613649ac84e1287e549a072c007075a540c2b085b3060217141488215010a278c1db821905b208c407285bb0d821874210851f0a3a103c2448320884318e462743218afa0c821d6c3010b8a16cc14880070c8216ec327842115c6115c23986c7087e1ae41be807729be0eb221fc3010b8a16cc1488ae308ae11cc36380070b761b0430e8233075b00742a68ff886af1dcc43f43018c8216ec2d9866d075a001c32786390c9a19043e7857b0cda54a2003c0070712001c256800306ae10fc571845708e6193c001843f0602138c00083870d763a04189853714850d5e2d980030b76193c2b0837b070e0bf410c8e810c3a0d5a256c0070b8a16cc2568291087e2b8c22b84730c9e10fc18085c509c604cc1c0833689b724c427744ad800e19042dd85b30cda0eb630e82ed9b1a1b02003c3ad05da001c327855d09b624cc17e84ac89b70e1400343ad800e15849f7864f060215741d68385095b3a044d4413ba71a1b02003c01d008217142d984db05220bb4072843f0842) (ReplayFast.packedGroup 6 0x429a258c47709b2137c27883d0821f11dc25893b3021e15a221ec68306e210f2336c66d0d1d12d66c784b48cdb19c434f866d0d2219c4a8d8a3d0baa149c50f845715e20dc41b989d50eb612dcb0285848cdb182c338852d0cd91a7e390853506e612da348c6bb0d1f1a2c33885890a6628b2345c939147d19c6b2789f68b5320b450b85a90d7a28422d4ca13105a285c2d4866b13d919b63358a11142616a61b987210b5119ae29a84b68cc30ec424a41f983f2347232dc3ef29c9008e36480228cb3149c5a7465383ae074c07880d28c9f00e43fb890f0ad60b3400088fc8b37000450e45918e6634022a2cba90a8a2e9c2bf8ce5173e14cc5d694010a6a295a2a2cbc50d7a2eb2239c0af0ae110662c88818874745140c890b686db15148cf854b23390d9e1d187bd0f0e16ac93e841885cb32641b38dad0ca636ac35e8da71786174c1728cf10b5e27fa1b3c47305cb27fc2cd8da917860b9435f8da719320d9c6d6836929b6204c3e38b510bae0aac2d18d5885cb0d9c6d68bc319320da46d48dab05ca351c2cd880f16a21b3c53f436786ce0dc49d6436786da0d9c01c8daa86cf30d41a8869d06da36b4000837115862f0c64c83670a3a48f21b6c00115862f0c1b685ff186a36a43298dab0c9e2d442cdcc990ca636ac2cd8c3513fe147400083511586196429b8dac8cb32b0c1b8923d06ce2f0a2cdd3870b3636b2329cda91b4a162441b459b9b5614744ff859b19e2326432985371585194e1b7800126fa2f0c9798b508b370d2c64c867d06be0b2c403859b0ffa521a327c65d0ce62a922dcc5c10b7203d406744b792d212dc2998978896f25bc4ba86bd0b1225ca02ac055096d125602a849483bf01540ef464d80aa2cfa264c05509910cc602a83308c8f01543f1443d80aa10f2320c0550ead18e602a8a4a8a1b0154286445d80aa11722cac0550b29006e02a801a850f0154143463580aa314a319c0550f1d18c602a87d48c5b015440f462780aa196a311c05510e1188602a88788c1f015443b45e980aa1a822f1c05510e9177602a87988b9b015443745c580aa21922e1c05510bd15d602a9464878f01541e3457380aa1e722b8c05510b112f602a8846856b015415a43bf80aa20fa1c8c055097907ee02a8824834301543f4418580aa4aca01bc055006d021e02a808680e3153c90e406f8a9a0612036c055095e049c472406ba4a2153c8d9405b82fe1a5c3428391067e147202cc6bb28020164313805900b6174c2bf8bbd192216bc674405b80020dd43d5805b0afe35aa02dc57f0a4a35da02cc0011b162ee464685d30b5e33941ba87ab1ae614946b3405783f6465a02ac0550d76016a02ac05700b215d402a85cd123a01542ba85cd0a5a240a02dc055077e247c296890880b301bc360405780aa01bc48c852d11fd0156035807100de015402b80590aea0744430805b10c5016603881a110c601b402c805b8afe217202cc05b00b215ca0d0c06b0bd101b603789510a6623fa035c06d00d617140f44071833a015402b87f500d601b40f4406f80de0e04036806b00de530c0f4406f8bd21af42ee85c300da01ac02a805700de01c42b881a106b21fd4434885510c64b9432b81ed101e1a7c42b86cf0bc24ea4426958710a106862f4805500ae068442a806d00de01ac03886bd10d2016c43181ed10ae1fe449385e3066e172c24587f68ae317a402d805900aa015c3fa857110b917a602b805503a1178e036805b00ae01c427f84d68bbb1afc35e85c30bba178c5f280008bc7257c4338547120d177635f86bd0c46257a2e6c5cd0afe245a2e6c52d0afe23da139c2730049170e2e6881b0b86212c2a3882e8b9b170c4258529106a342438d45c58702530a2e1c5c30d7a21022e1c8450aea15fc41e45a38be6168a2ddd2250a9e466a0fdc54f03f516ce74986a28b5f0d2c7499486854f0b2c1ad825b0daa1d341538d37061d16762ce85a98afe283a23cc35308f116762c985250b2f28742bf8a1a8b27287c2928a128b2313a44fe458b960a0d246054585935e00045398535185915f60de81b7225d05de0bb80248aef03c42334569a55a1362277c4ef099e4e6a2b3c6af1a51158e9d981490ac30b4417e412f821604bc0a64121925204822afc2f329991576a3b93fa89970c240ab93fe825f133c265812e8a4320c44c744918a4212422a2c54f0a9a48c210fca8b043e299228bca41142a150c4fc4233826608ca27cc9e10bf513be190931489c715fc54344ad849212b2270c57f0aee343226dc34f0b5d1306190815088db1a4c23644b788fe196c934446b896e11ac69f83730d7a1c8469d8d3d0afe34e225bcaa70a6a349a235c9dd0a6e2a9c0008be508d512ce1b4867d2be511ae63c8cd281af4dfc23580d688af525c25986bd06e6267c39084568967258429a8994841f0b3c107427ba44a45a490687092265086613d8218895b47941da44a7894e124c5f4858917d5129e5f1894f17c112561318ac0846708cc46e44878276268c46289d882770a144da8363132100964448887004a2a8202ec13b00b909ce0bb8272841f083c03b4481a99e0bf223cc5f5183111ce6448cf088d70264180428f851e272a22fcb41166111665e58d431759115ea5a899c88a3130469643958f721d843b186910f5218b2001c0030729113e00195da84d3))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c20a8e3f002e3a0c2c684890082103c00c8ea5020a013c2ad85592aae39840d38ad7016a022436286ed01b9005e00280611c5a15642aa817507ca0e9c1d4840f0912005c774801f1e9634647b5841501d638fc09693e70706222c018802b05b20bcc13580b505ee3c2c29f807d0d0e08ac790401f848a005c77485550ab200141f283a909120e9c207817500820064752804f0ab604b476381031a323dac20a830d1c7e1b14aab808f1cc1005e2aa8559000a0f941d48489074e103c24e8e3f082a55047b5400587ca0014774876d0e06006475280171ede012c00f8e8302ea014407480eb02a63ccc7b58f211d8e13242658f4a80a30064752804f00c21da402080690ede2fb411f8f2123ca3c2a00fc0051dd2005c7b7876f0e2601440028ee90ed21c043ba871f00323a9403180e901c603ac7998e3f1ed603e4264801f1e960b647b98167085a02dc785405182ba012e00c8ea5033e3b1a00bc091000b01040028489002e3dbc2468e832a3a0144763401787ca1dc437387690eda010400c8ea5009e01842ad855900963dac00b80d901fa03c407b80691e66398471f8239048208ec054808b1e423d2c785826b0d86157c0828e82802f012c7b5817907ca1db43bc804100323a9402980171ecd014e3b4877500323a9402780610aae15541f8887d046201a40768f3313a2170c1268f211e960894785404b82f200142448d18800b1da4380876d00820064752804f0ab615640258e83020a00140aa86c305b200047638e83031e023c71f94151cc1012e3b6870300820064752804f00c2156c2ac81710096040c3618ec7011e02347308e3f01e250540ce81cb027204dc7af84c7060e0c2c2618f671e963c847b7824b10f9012e0258f6f28ea3dca028c2d90eda1c0c3ba871f00323a9402780610ab615642aa81090d86023c0468e611c7e52f4a0a826b033a072c10381371ebe3c2c18382f31e95012e3b6870300323a94261817100323a94030854b1ed64a3c1c3819d07023d2c09e83071ebd0066716855b0ab215540258f6300a20064741810b299e019c7b3942709a613447b783e300a60ea43ba871f0a963dac1f7914d10da0b6417882310d21014e00c8e830216014c028406780a2006474194cf097e042c0258f630aae15544a6877b0ede0e84029c48928cd00660288ec702d6012c7b180410ab615640838053033a071c730804d011e1b0c362876d0dda058c7b7806709120064466815f07e23dac18e8f668033012c7b1855900820144763810700a6071c730804d0ab6023c361876d02c63dbc00c87830aae12fc266894d1ecd014e028816b00963d8c2ab93df097e014c3bd894d1ece13347b7854b251e3daa029c0511d8e041c0258f630082156c2ac85550ede058c7b784cd1ece014c1ec86c5074e023c046840f1cc2125c71f405180a23ba42a7854d1ed63dbc1fb893e80a3048474180511dd2012c7b185590aae155425f81470a9e15347b58f6f284e3d9c02983d905261dec3bc876f074e103c1718f3304860312090cee90a9a3dbc73e8f7280a33ba4028854d1edd01469d98e830a9e3dac07c804b1ec601842aa816f07ee4c549cd84cd02063d9cadb8120809701447b5804b0197153c774404b81964f7c9d98e83007a012c79980511ed603b412181570311032e0288f6b019606262a58f6e828712fc7ab40cb81963ba4028854f1ed5032e0ce80511ed6012c799855b0ab2155c0e481c71d8e3d7c7308143053e01340478f670196509c376810302161b1401e8e8280a301447b7816f120a3dca0b2d2d71ee5057607c81e280a30144048c54d1dd101461f9804b1e6601842ad855902d621b407f82311d8e02449ef938b276600ac08181111d0600f40ae8f4b10463c841f5805101a2398406f808f0fe5057601584bf07e638b42ac855707d605943e08779078a3d9c7b9837908520ef2048cec70462012c799855b0aae07240e38f5f1cc2037c14f876b0dde1c943be82231e42092c0b28f4a809702447b98429009503e60c48ec681233dac0488ee901f215447b7412f9eae3d9a07cc0911dd20e147a58f6b07ea05bc07580610ab6156412283e9025e3c2c1268087074a03e47308e3f009a00eca2e808b02ae1194361412f848a00fc0ab94cf1d8e3a0c0b394230c3d02461c28f4b0aae15540488f6f07ea0efc0ae8245049a3c84785812f2736533c0e481c71d063d7c73082df05461c62097c03f0aae15540978157044a1e02048c0fd02d60e147a58f6b00c20f9c10289d1010e3c84118824d00a23c2c0b2803f0f8a1ebc034831f01c238fc730809128e508162ac83ed1ece05943e087792809058e1f1816282cf156c2aa82df040905962ab85550d1209141f5859882c715642aa848d0751057e1fb84f682bb09241df4157899a3d9c0298061025e0f7cae1415381d603a47b58f33049218c2097c5590aae12fc2668f6707be0f12033c5590aaa0ea41d083d71ece1334a20406180c23ba40ab8ea502ba3a0c08581631e9605947b7806702a638b42ac85570aaa533c0979427097e12242548f67281a3d8a030c06100ce156476383871e96059c0af81591ede3a0c75293b3299e06740e384bf099a39847b384490ab91a461028f0a8d07426c0e090308ad344bc0e0907a87470e8c0dd81b720850e8e82981c1220d06361d1818d032e) (ReplayFast.packedGroup 6 0x1bd41c2837f027a01149d684ad01f102461c486bf02ee06140c682b905760af44a28129024e127c1c886cb0312147c19886f527660e141bf813d01224a4c19c804501f3056c0c580f8831304a41c886cb024e1afc15c82bd0712317c28880290b9a4ecc2e5840d006e4a4c26b81fd28be0bcc0ad836d06fe0ce40c580e8830b1afc0c28188831b129418d96250af5062630d8389057a06241bf81d503a65534257818d07ba16dc2df835c831b17942044189857204f20c2c6bf07120ae42e3864907ba05a42578129066216d4a5e837f03a905ee35e849082ef0e240bb837f01c905de0ce880080df01bc66e91b082cf059c6ba85251ad1059e296839e82cb0a3c4f5404180823dfa029c05322f9016e0b2926100b5058e47e8a2080b7287c02d86bd0f99007e2898163003e288c35e8513003e287c02dca191439007e02d816302ce007c2b28a1701430bec6a5405b82ce0ca400f86050a26146435e805b087a14942c9859d1421007e0b180a102ee05744c7867b0a32007c51f88030e8628b403c89c8814305dc0ae81650142149c33840a1814249d44018743069e05ec35e89c282f701e46c141778a32149c4fc41678a32059c51e851902ce058c52081770d7a500451c857f146505de29584b682cf07ac0b283490896115c32b85b30a4e26e20b2c5271301058e2898d3282bf0d7c165867d0b3d05764d3815d0a6626ca0aec6bd0b0a26b44d385350afe12dca0089aa82af27a43368a3882ab049425b4153890a0e620a5c3c3156103a607380e8828731945bf4141831a308a03fc7a700fd04f630c8426827300ec29c413780020942097c65d1ac904860ce81768237000414a4117880a524a084c5c90b71041e3258268820b00ec41541038c16124a03fd4a300fd03f60a0842281d703f434e80eb069e0d1458d40fd965a31cc1a08c0a81f70d3c4be40f9951a29e41a48a4481d7162c5fc40e9936a271c1a4897c81cf039c1a58ac481cf2c6c1a98c7281c715141a5801081c3177424540dd88ee13c41e5891080cf019c10c81ed0a6633ac1a98b3281b7372406cc53312b1032e0df8e1e804b0f6c01240638236018a062c63d13e102de19c82d5271502a616d872e813b15a4341819b1f5607047e540918ca21914137878a811f05fc34c83150c9902369d985612715022e012817713420f6c1a58a78811327945868dc880eb19b41474069871e293a033cebf167a0d2c5bc40618afa459c0e1910480a305240a7848302220e32020cedd00823d2201dd4a30075013e683804b8a4e33b2020ceb90e123d7201dc0a500ce010402581cb095645cc885803b060e018201dc07500ce0004025817101e2010425581cb00c2442c02782d91fb600ec0ac8069098e130c8bb917d00a221f4449917b046245d4073831680d3442c8b9819d00d101d6033800100960104255910b039645cc0ce84bf00c20c1c034c2d90622056409e870b0e564a7c13f915f095a4552033c04b0aee0292030c38722c901461f78925174a2242020c0a5070202941c3804b00c2029425582d90712086c02880410326199491e4063a3f6046c89d8309245d0186052804b000215da029d02503264922028cfcf032644da025c04b05ba09d40c98fc0809742b47ed8117013a066c16e40419f9e40147ed901d0e12403a019c9c1139225f42fb8006803f0b5c5204019899e0cfa00bc60b287d00167b98051002e012c77480ff000a3d8c1f99432802f0064752801f1d0604140198f6f008201d438285590ab60064752801f1d06041400b804f0d8a00147b1805107e6235471f808b1ee639842149124806701440198e61000a3d8c4b884291ee500ce00c8ea5002e007c7418105006638fc0308f6701b611240294061800a3d8c0b2805080a7013c04581c100a500ce0028f6300d200147b18051050600bc028800524163d8a00fc0051ec6007c25481751a32014200fc051000a3d8c7b7801f1ee63cc401994670121005e0028f63007a3a0c00b80051ec6014401e8e83007638fc0308f6f01f610ac2ab888307e60064752823d0f920e4c7b38185122213147a586891235018607d83f302ea12a43e4808680a33dac06580051ec6019c7b783f51ed605e476380511c7e00ec04680631cc203c4030808680c7006475281090366018a030c5590ab600647528ec70212014471f803b009e02343628f6b01ce018411883e90db101460028f6300ce3dbc7b984a108620142034c4a11ee5019e2a58f6a80c703840028f6300323a9402780610ab6156436280530e0a110c09c81431ecd014e2ad8559193501060028f6300323a9425f84c5025d007e0028f63002f12bc7b940058ab2155400280171ede0f8c0b183a707523a0c2078489003e3dac20a8e3f093a1544774401f800a005c7b785590aaa0f8c1d3840f075212247b98d130a45005e00285590aaa007c7b583f7002e3ba41f283a70752103c2449297072e3dca00bc04b002e3a0c00f8f6b01f20fdc00c8ea500823d2c0bd894080833dcc2ac8555000a018c71f8041081e0f941d3404181c6007c7b580191d4a005c74181050082014c1ec8f6711223984a2c890080c7007c21b8f6a80a703e400c8ea5009e01840a582e31e65007e2ac8555000a0f841d384151c7e16347b9840f0912007c774805181ee146c08a84f4803f15642aa800507c2)) (q (ReplayFast.packedGroup 6 0x104284893a810f34c42938d4080170104a3186bf070e07941aa800b00eb100403a81fc80831b041c38381007e07940f381d700820be417e86450ca2136426f91e507e2566427f9373096101061c0803f03ae0214061804108ee049c26c92ad010d036e167820c808305fc16c838707020e2428e80410629030e0f38389007e0e041c381d7010a030c04b865281871a1ca4886c10186135c06994a3005e00b4b0886f307a1030e0c6808780761f32042c381007e044a026c30702b20a5a01fc0db039200fc026808515e20892042c4871a121f32026c1c703920e24026803f00022f941c380850d7604543ec80df01860cac043408583920e1c0008be501b6071c1c4804d007e04ec35e872115e2048c2a280e7010a0d2c8b09151060a2e645cb857f1729048e39080df01860cac0914087810e0da4027413b80022f940e381c90712013406d803f02960e1c0a3874f0d82566409d80e327a620143c3814d0302589407081cd0f5a14cc97a88ba8303147c47591f7060a48a20a6d4a10fb104ee0008be50296030c064834b06a6251467287ad01c2021c1b485791a21045632685092a99037e4f7914f0546413206dc1e5029a036c00081c9007e563411c848681b707941c38106809b072402687210c56000411c404da3ca00fc1c481e7009a062c145930903ee324c06d86c10d2a17ac1e994632a9a0be400080de81b708bc8f2943b2612179c1468263034209dc43f404d807e07240e3838903ca079c8f280db0496208ca308227009a00d4016954d050d036e8f280db2a9a0be400087cd1976037e09d89c481b7479406f80db0769037e00081cb29ae1f3422b82811976317c14f834c81b72f9410285cd127608fc3ec835b009d019e32c8b62807f0e1c01f404da7324fd427884770d9500fe06d800103ca041c0e381c9071200fc06d800117ca013402a80670d7a1c8435d80df01ce060408a812399ca048c2938d030afe3402091c05919cd04560c1834b1c0637fc2bf8df881cf15140c18bd917aa2f5a06fd15b13de459c2a2834b010b2f6c2938bbe80cf000402a806722b627bc3ec406780022f9402a8067010a02fe05f8c851a0d02fe294804a810f31ac2948c74810b00045f2808503060d2c11f80871c0e1afc104825f05ca518c23081b123f207d4909408783da082a042c54503062e445ee81ed17b1019e83d920723e20a743ec404d838e07241c4803f01b600045f286850d0e0134016952d2af2019c05f8235010a021c35f84a6810f067436080e30c16459c2c7907a809b036c000864505fa55343428147007e07240e3838900ee08b406d80010c8a0bf4aa68685028e00fc0e481c70712013404380bfa40e456c0c98ffe810f01dc3ec808580ce27bc14e8759032641ea03bc0290916103401b4067a2a647c40c98ff6809b036c000864505fa5534269868729221a1431f8147038e07241c4803f17ca079c08a8221009a1afc28f863900ee08fc042806723e1021611f87d900ce048a03bd20700ce039a026c0db00020bf436084bb0c1202fa01fc0db000208f401f893d292100fe06d8001007e553447c403f847a072406d800123ca00fc266804d1cfa0be2026c0010c5615b439080ab0b6210bc360403f83ca079c11e80db0002479403b8085010e0b3c1c481c7039208ec5f2813503b208bc000823100ee0b0410e8721047e082c33c830f0e961b4c120922d2476485484391df0632013406f803f04da07c42a942418d12458c9118193245e40242a582892455082e10588da847f24ec2d08cb2810b11dc04284f10d96231a11ec0db00020794083423ba4d211fc11d862723ca524211dc1cb29ae47940544107820e120206dc1c904721f340e4838908ae08e40f38cbb0476317c284926109160fec679895913ca036c299860105da00144ec846d139108ee65d8b1484731af4390822519762bc42d4852d0471089635e8721044a149c11cc9f513e615fc4fb42258b2e287a111d173203a064c91e4207844632dc10386bd1979088e1038cbd1972235c54283730e423852103c533191505562a7854b217504b635e812d040e0e1c3b28d0b02a9081e35e812d040e531c1b7860f0a75081e1be93ac82ab03fc233412d8d7a0b3419e93ad070209841668265275a088c103807d02aa04b2103c26104ca0b341034223810a081e10a883282ab170434d826108462f9435f81090b96081c04383230eca4ecc09387232c4a14747ca8154825b2f941328267097a172c10380371622021c1918765025a088c24841558a3e06b40aa4223a4c2118a103c325040d086e1338036840f020416680770c2e184c34d80fd16e251b410a42058496091c03b417582ea143203ac075080107f633689ea815b0d9405641eb828e17a20f1c28b0b2a085a0e5c00102b9070e4c6815c838311142209082837f4bf469841b38746070c0e281bd2071069e82a81c12215067e4f7915a833735548e982e12451047608e82e8831709841c0833a830b0984b08818505ce1b020c4c949145e17ea0c2cce306e257c49c2410d821a0ce209ec5e5087103e612f82e481230e2415c80910c361bd409e80a4812303e4048838903e505de27984f1072103e615e82b926f255d430a843481231afc0bb80910712537c15c81370c36056a048c6bf030a063404895450c361afc0bb83890572) (ReplayFast.packedGroup 6 0x3760268af70ba60372061c04d15ee12dc0608af91516174c0618a9d01bb16bc53240c3809a2bdc061938706e237145268a650e421a1423c8aed0c5600242a5821f23e9030e1a9834b0ecd030602685668177353467340b9a032152c80d40b5a1e6152c87840a7836e06ec82340a380721b0203ec0390a3e007c28e406782b628940aa81970322152c8a4403980fa00e40008066807300e405186af014e14cc19340a78a6e00e203ec07d0147183c327407d80fa028c02686bf0e6623b401c807d014614bc299862119bd028e01c86bf0a66028c01c804d03da162410340a3809a34ac01c4087916e2e841b48c6880fb0134129803880eb20e410340678d7e00e4357868f2c8d00e601c86bb0d7e28ec35d80390d1d012e0d58fc280731afc02586bb007201d4051807d1a3a0d1c04386ab014e019c70081831fa9019e03e808700721aec03340a780721aec68e804b04d6103c34a83c10bde09f40338e00810f01d401c86bb00fa34741a3826b0096103c04394090822491a043c07500721aec03e8d1d068e012c051901680fb01d4135804b081e028c22a8087014e118481191e1017602e403e802d0429029e025840f08c21aac025845500ea021c13586bb081e00e434a80a7016a030405d80b9078201f401680c3042a4712061c5ef04d60aac0fc827d17b90306025845500ea028c13586bb0072030205ac0a70096115403a80a304d61aec20780390a2a02d4060d01320020d1c0fc40a78096115403a826b081e0e24aba8b46810f012c22a8075014609ac2078087014e030428a80b5018640041c48b468187012c207846081830304230902281835024aba921e814f021c025845500ea0aac13680a6816b4f84a04888b1449029e025807501461aec01c804d0f36529422c40878072012c35d8075009a16246fa8d112b7209f203ac075014e021c513804b0d7600e402685d50b1237d4688820717ce060c12d85f50729021e03a86bb007201342c48dbe80eb1aec5b986bb007217ac3c294a50805019e28a878480971aec02580751a91012ea3180670072336c02592771a0d012e01c804a80eb00e403a86bb0a92162402640758d7601d401c80871a8214247c9408780ea149c6984075a8c6019e93b80670072149c0ee406788ea0b92026c6bb009a1a2a027c5d714ca243455d404d8d76082c043807500ce013402785850d7e17ec35d80b51552030452685f106064b4c40987c704ba0aac53240c188aa0654564830325a6204c3c38ae70bb62aea05ac08700ea1afc2fd80670be2013c2c28be5016a17ac0ca80c10186115415b80dd18e2151467b92e70a5e204c67e87c70016097415494391a1a1384113836719ca17049d740dd8b0a0adc2fd80e70a5e037465440e78b0a030c22a826b0be219f444c8813102a205c3de87c70da60974154937701ba039c0ec852f0aa62f3c5a98dd707d60ab415384eb0a7e16aa073c1410716533c12788e3039d0376005926903d6074a061c52f08d6002c0e9954d028103060278585016a01d4033838106fa0dfc060852f08d649a408a95cf19e503060278585016a06545f280670d7e17ec22a80c118e2151467b92e710261e1c68685db19d1030635f85fb0baa013c2c280b5010e019c0608b990a5e096c65480c324ce188466040c387fa3242060c455032a17ac2f888990596204c40787bd0f0e1d7406180c1286a0cb412a85ad179210745f140c3859604fc19a8bc917c609541b340c190261e1c22a85d5032614bc299841b07f649a46b540b5809e16145f2808700ea1afc2fd80670be202d422a80c11602030c2998b4a818717c41a381e1286a2e62060c5f118e22ce42a2867d055657ac96a825c816b336463f8d4f08bd021e35d804f0b0a019c3588be50e9d02160f9842d144901d602785851ae2193c49d80678d76013c2c280671ae2236a033c6bb0072348402785850d7e17ec03381831c0a14246a98693199a0b2c70b81031c4218846e38deb0cde1a0423740678d76354c0338ccd1c0a0ffc01c8d210d261afc2fd807517ea096c3dc87610ba2385a03ac6bb0d7e17ec2f98d9680cf1aec01c8d21199a1afc2fd8d530d26013c2c28bf50bea096c0608b77032a371c70b86551b2d013635d804c809f0b6400086bb009a280457c404d8a6e169a020c9df0cda2872005c381001600040e58041009a1f342f1880d009d0136020800b00020e0402686bf00ea178c327404d8702002c020804d0002072c027c45712b2279424385330dae2762026c0010bc61f32020c381007e194c35e804108c21a1435d83810e42002c0e58001070e00fc0f2802f005a00ac258812b0a462ed41178c5d00c6270a020c00b0002115c1c0803f0ca61a141c0938f0d761c8435e803f0712079c017802d0962528428e86e329462cda005c387070200fc0f281e700161a5c3908685008212c40178652808305fc17a82fd0ca2137c3c984d8801702140058be51276077429380f880170104284864f0082002ca3186bf0d2a00fc1c481e70bd6013405a809307a60a34108860901ba191a026c5eb07124ddca1b817f070e4a04679828b04c60844323804d024e12bc2b883c90c69013644083af03c5002e0209463001614240f380bb0186021c03382d9070e0e0425f803f07120674051804d068e013a026d0111f92401c0268ffc8187))) (q (q (ReplayFast.packedGroup 6 0x42403481db0096064c2a59299228d0426a0a8cf3041e068c2f68109012e01b40d081ea8027505430782cd03d605d419e84af2532004a0cbc577282a02920bcc2470a6e04da08fc1f302ad0096012811f03c9001e1b185ff1062001c12a4117828a074a031c38700c6003c0ab8765071205e4a2084f50406123caa7836f07e205740ef958d05a600bc23d9343042e18cc5d9836b17e1003e0318389070e123c000800f288213d410183f507e2065c24c811705fa1ec416881f483cf0e1c326400f80c6123c0f38333001e510427a8203070e00041fa819702ea079c1c480a3170a317c68a87b0832f2d3417e400f8d7a123c01f800106e6079c199819d00c60e241c384f504060d0c007819701a60264245400f82ea00ec00741e5824217f207ac1e50d7a0704106858901e908d6293817a844b195c13b417b82f6089411d8abe844b05ec1368371046a2adc2bf8aba82f708940bd8ab8844b0a2c1478aaf157209bc112824f14de1af455f84b706a2498455185df14fa12cc52c424f88ee09b40bf82cd071a29f455f826f04da2964973880f0d9e093a147cab90d7a2afc661822504de09b49df824f009e29ba145cab90d7a221455f426f85160892136ca5914fa0894136826f0517195c55d426f952616cc112426d952609bc112424f844a4edcac38a48847729641128a7d06d2307455d42358c0e09fa102c16b020d023e047886b027e122a0fec17d03da03aa0abc1570b51069e0d39055037a42220d3c1c5037645ca053c0a7034d07e645a914b037641820fac5ed26ee11cc01b416382c6087a0abc1f502ae14bc51f41f582ae03242b281ed11bd055e13686bd0a5a27d41b989f70afe1c844f940c993aa273433588e913b21af447489d90192274a00ec01d068a273400e83450afe33940ab85330475055e34f89cc803b15fc30581f703fa07d41ac824f04760dcc25b820908ae046414c825b03f21d7c00e823524c2055a0fac57f03ee1c8412a416382c612dc2a381f482c70a2c0fe836f051e08142f181630a7a07d2147c54303e90a2e0f68208850f0124296805885070d3c1a0820a850314b4024421182fe13ba024ca13050e0a0c108828706ea0122108c21119fa0d2c5e782810ffa4a2c9358ca8850f2b5429a8d6a850708446f5828319fa0d2c0af8ca8850700041088283101e1b3c9f4958716b50a0e6f58417179d0a0610893811bad09fe35e82758e424e3c13a827684fb2b6c2928ad284ef01342fd427584ea2b442bf8ad284eb14b41d98ab884df0d2c25b40f981f217ea136c531096d09ae1b4854484d30b4468b42298452336c2998cd0845308a4548853519a108a635e8cd719b20326a0088ec80c71c3c031822900121af40648a108453535403182a107120c6c0518bb30a1e1b42064c52d13e9018e1c082291989003e007806301922eba114c4f5094a00ec0cbc03f03ad04460888529032d06fe29a8537037d01a6114806884cf12dc6628467182a193409941af83d64f140ba418d805a00c40d7403980720632065c0390195038e01c80e2826f00e409b426580723db2130c0390969022601c808881d300e407440eb807203aa0abc03902ad01a601c8068811700e4045425f80720f7212ec0390a2d095601c89e4843300e410c4233807208ca129c039164d050e01c814284a300e44c9424f80720eea126c0390e2d031e01c80c6802300e4008424b80722512124c0390c5d04ce01c8132848f00e463242458072142a0a5c0390295090e01c88ee848300e45ac423f8072315a11ec039101505a601c8168847700e4706417d807205f211cc0392c4908d601c959c846300e48db422f80723862116c03918e5089e01c8cea844b00e455e421f807228f210dc0391b29084601c8de8841b00e457b420b8072347a104c039138d081601c8a1483fb00e44eb41f98072281a0fbc039146507d601c89f883e300e451c41eb807214720f2c03915f5078e01c8a4083c300e466741d98072332a0e4c0391c55071e01c8d8a838300e457941b7807237820d8c0391a4506ae01c8de4834b00e46c8419f807236620cdc0391c51065e01c8b78832b00e46ff418b8072148a0c1c0391a5d060601c8c80822300e45b040f580722ba206ac0391a1d012e27281a5009502b601c8a41145a38c44c7402b81ca01740ce80ad005605fc028807b01a902b6072819d0f860352015c0e5033a505402e93b303e603d407992f914f600ac0568149262a020c5c3806e81eb03940ce941500ba4ecc0f988c107164d94015811101a20ce43e180f5015a05fc277806e82eb00e428f417182e205d20acc0391a5105560cd860c829b29dc1a78a50824b00ec092414182822cbc2998b1e82831af45958b1f028205342938b24829b2bf401c897d165a174c1ba8b1b290e1ff40a68b2124c22c741fe868d04b617e41b98b28829b00e4244852d1646149cb128b2482832c7c29a8a4480e3276c33689f480af015c2a68070810b02142e7413f8a0e189a09dc16f076d048e24a9378822b070484284492499044e169821b066d037e06f819e820735ac6ab8cdf0232321a07cc0dd1511039e018802b0341008658c802081bb2a6c08c8ac68187340408c82e481831a74694404f86a212da026c0c115f212dc54580dd153a0dc494184b70186013457b85850e8a20143e3804f1499) (ReplayFast.packedGroup 6 0x380433e807f16be178404482fb143a00345eb83530bf60da439a408980d6166a03fc05300d632c42cd407180a600dc03582e508ee1a141ab859a80db0dcc005802e80a701ac680805300820d2c50e405380d6014c3fe928b143a01ac680804106962592035c0a32576223c11c85a50d0a1a64087802915e2498423f846100da181c1c0837d00e2056c2dd84f100d6209c4b1866911920aba038c2411b360be2036d26108c200a43428af10d3212c43ad824100d60e040ad406b894613ba034ccad151200dc64f806924c2342402094010bf6195c02089c318fa31bc6478b970d4e32fa034c1311991014e020933b1be1010e2968bba806f010c01b8ca7006e01a40298cac806f01a402180a3006e17ec24481190e66373406187ab0b3501a601b80a306e61c842fd84e900821a3423885271b0e155c33a80691856323c3f087ef17fd01a605180370a02059c342852706e617ec2b980ba80a700dc44780a2808717ec0218119097e1ccc0b340438a5a323a01bc0a30bf600dc021852b0c6e164201bc329006d010e2fd8a890912010427480dd06e209d42e092b914e20abc5ff84b70fde0d443a086da808301040ca85270349010602081c10a6a0692020c1f10082010c34280550001010e0cd8533034901060d2852d035500de399896680672ec427c8bcd24c214945eb402f8e4201040e981d500a64e3c342814515e2528c2d8804308ee00cc67182b509e2135403f8175005d00ce021804100a64e3c2d886bd03aa528c5788037071603cc01982bf114611a40f98001014a036c0368174806f0104aaa81d50d7a014c02186970e422bc49c785b10b7e528c342806902fe0cfc17781f30f4201f43f5803680d300043e182c500fa11a401bc43b006d010e02081d32a9a0104029938f0b7e16c435e81d5294655540f980430a0600da029c04103aa555402994a3023d014e2c080418d7a00ac13f9555008200ac2df80f90916259a020c02b0d5e03d40298041062200ac0bd872104ee1abc07a88030f76195c33b857f15a22bc42938ad880a71abc01580f50ba60e2c154817b0b461f5c3678041844a1abc96280f4806f01c40ab96170a4e0102019c01f06fe1c840038188805f001c1c48af509aa040494e401f8146001e30d837f01221af400f8389000e062c01982b900d6074c1c2954d0386121c0aa82d31b09001e30d809106fe1af40198457003e0ae4017803700a605141c8877f03be032400389c480a700cc1bf838903a500de017801f049500be019837f01221af400f82b905760af41c4841902ae13d434d81df005e101419d856b17ca532c069813d042618f4322815d2c3a073c1cd816d015a02a4584825d050a03ea019c09106fe12dc1c4802a803f0dfc1c4801f012200ac25b401f86fe007c1c48033022e0e42019c05300660dfc1c482c515ba185401b869b06b900de1bf838900660b14a63801f0d7a05dc15c803680a70dfc1c481d4806f056c037806902fa07f413580ea803f00dc048815705720dfc19c805325de007c04440538122055c1bf83390c8a18f401b803305720b4ca1286bd0d360aec1c4958f0276014c4e7882081130dfc048815706720cec2e5803704be4bba01bc09102ae0dfc086809106fe00cc0ab82d3257a1af415c812b010605c403e84af275600dc20581530672191499383d4806702441bf8033275a055a019c03306fe4eb2019c09108ae05dc30a86bd0c360e1415c82bb06fe0aa4064808b014e0bf41a1898d04aa0224322856f0066057c1528a34814f024422b817706fe0e2409483912c7e12bc53383631a95022e064817f26da007caba8165090e0224942406980d20a0c2c24069847e1612029c0a905f20572021c1eb049605a41e38156805b002c0ab4021a4f64e5c016816b10da07a42ba80f107020084aa681a7096e04140bd402d870249ec1c48021005a4bec35e872119c2010c25b803b00a61c8434295e080a709dc308827d24a6424c910857f053e298a021d3dd036900b60108043005a4aec473404380420e1c1c48ce10146182c02188c301ee13f4139923d21ea06448b940438076029c1118053016218449f98339011500b60ab86230a75008612581eb0c1e055c0b4863b0c92190c18a80630316101c07380290712008407f80f7005a30540998387011d008612581eb0c1e055c0b4863b0c92190c18a83ad00c6062c20380e70052194493d83892c620bf40108289005a08cc60980610c2100b624a81a2804305a4328863b0c92190c18a963105fa092c1d681eb0316101c016860f00c6039c014939724f60e2401080690bda0342010c1570866048c1e78021046602cc02180d680430a348f280d7018e093408a802113620a6c14f854b20d5035e2288061002a2a02068c407005249ec1dc843880d358c430780d0805b183c32486430c760eb4328838901e250540169631253201a417e8ce301a308cc0308266805b183c324941501e24a64321863b075a4e5cb1885770ca217b4068802d042a0bfc1198267019f0e0403040698c92033a009d41502c207cc9d98577032e004c02e880101ae04dc9d6806880270dfc0cb80d702f2004c084417984660dc40bc40d7a82a33cc671825f0bda035a084c1970aee50549d9810902ea097c67985070c4e01a435a81bf009504262bb941506fa065c01c80732766)) (q (ReplayFast.packedGroup 6 0x2840ae405b8c5201440c5840709ba2712028d2bb0c82055a026c5310009012e0ac8047806e055c036804a8067058c0f140318afe071a016c013005a35dc0368280805b01b4292804880570184ab68097015900a6321808f0039006e0ce8013805201440f58175009600ac023802d003a00cc0098031276601340bf832126ca13040a4934701020ec400d40518096004c01993b3000a248ca0a81f8809700b400e817f0062004c0158321008e00cc9d98029000a012c57a929903f1012e0ab801d02fe05d40f5807d08ee12e419f85ed035e109421488e100ca01bc35b8376805700b400e817f006600143228643005601440fc804b0c86011c016801d02fe00cc00993b3005206bc0f94051802600ac0168033276650540f986430c8a00740bf804b82ae0e341bb402b806600ac0024047805a00740bf8013006213ba016c037005900ce0098033070202da019c029002605ac00e849102fe0142018c697005b00a4248401380260e249cb8021006200740198029000a0e041c381b301e215dc66282fd05f24bbc0628175076207d42c14013804200c400e803300520014016804706fe012c00287f5282a033400985ed19e6338c94c80648097012c00287f5005218fc32486970dea034426f853a809700a40218490802700143fa941500960584009827100b5019621c86610601011e0ba84fa80631a6c0188069000a13ec00287f50052004c03e403180620e040108005005a06cc0788577198a011c11b93f3022500c634d8029000a00c41bf80650fea5054009818500fa13ea032c3810063001401581b300f229ea010c029000a00840f584fa805300a43078030805300a4288847f0fc900c6014848b004200143fa851108fe1a640098156805300a434c80050c1e00c40ab806500261fd2032c0310c1e019400e40318c1e007403d875b02b2001c0594029810e01ec20680290d3200149cb8389004249ecabd860f10d6007409f82210b8a023404d875b295e134c9d98083006208ac0908377022a02e405a81cd12b2063c06f408d881a55ec9ef8005070206ca043c40d010e0234002870f091e06a2046c08d2576021c01c875b03ce01ec00287f502b2200405940878d32183c108801c80f74d3403d4083a76605440a493150472020c043808d8c1e0072043c40702fe5254130407b880e2b3c002928f01ca1fd41be860f0ac6007203cc0f1000a01ec0a781b280d3183c941836f006e1242030c0992ad900be1b9802e804f001c05d8025007e009a02ec74f09d2021c3374025803a00140128279282a023402e402580d200740038ce3015217242278061000a010c1c38381004a023404e4061800a15dc9d9805d80860e0401283a2805b01740e98004803b0184016800501620584a6b80c1003a01e4a0a81988183007403081f3005a0184a6b80b102c20012030c0b1005a001403081bb038a0e048b34061816200b4002806102d6033a030c0b100c24144078802d03d10186058801d005a00140de838100c241eca6b94fd187502c600e80c7005a028e29a800480f30074016800502c2305ca6b804da82a07ca00ec0c902ba00b400e804d000a25ac22b404d8086095200ec15d019200b4002804d00f2078c10f8457003a0d84b0c875f0afe07dc14c820880f300b4027c537000901360ae80c9005a00143a48456805b00b400081cb01920d140ab806d04a900b6026800106e600b4017404d8002095400080c9009a072c22388de809b072c3318001019227242d98456807b1d4c6724005809e00dc00280dd007a12dc08d8043009a354440180a300f21c841ac829914f21fec52a4079809a138c026858900f1028e06e803714d629b42d98a5280f303742e9803715321c9c530404f800a036c0278a8f01ba036c53b8a5124ea200c3a1814d15d601e457c404f81b62a3c0028a77009e037433180db096e0d4405180e71541028e0ac80a2809f001406d8a8f092207fc53b82c301ba198c05892c310061d0c06d8a8f000a29dc06e8af9009e04ba058c0dd0bbe2ab493084b7023a2b32002c0db018203ac550860f01ba036c06080eb154229a457084b72b0e29442f0835304ae4fa400288050cfe05ea006c00d000e0df405892b881d7037406d80c115f2195c54784b70696039e2d98a688183010c07380c1006e03742e9817b096e14b454a8a810b5e2972073c0c1006e03742e982350eb62a5c52f84b70b5e2a0a060c0c101bb03d406dc53302f50036096800c81af04f40064007800e0032001c0030019034e21f800c81a3182c49240c38c1620a2055c0ab001902ee5c5800c81672ecc00640b1970a0032056c421001902a668a800c814f117400640a594520032051c6f100190246316800c811758fc0064089a6be003203fc617001901c6309800c80d7180c00640698bce0032029c5e50019010e35e800c80831874006403d8cae198c2c2403786e25552012c121004900ce23e8268804700f4011400d801a028c0368032801b00342808966806700342808166801b00dc006815700860104019800d00d233ec2d78bcc808701040198069008614b42d78ce6806f1694029403380a6169401b80410bbe00342fd865700d208a40ab8eb5006500de01b926100a700346e6852d1ae900de01b800d1b3e14b46ae400d80d6259c029803700d60b94034804100e2) (q (ReplayFast.packedGroup 6 0xc00884350345001600085c7000a097c38640018012002c001800100260014008817501520104aab837d03a9000600785bf0016004c0008011000e05fc0018005034600d400f80af0862573ca51804b03d607541d5816f0c6a0df40a38106802300142e7400f800a173c0058003000e0c4c0d140078012001a005c003003a4ec40048043000a0044009800b001e005c01f8381070e075c17e8041017a192c09c817501a6006c60a40178026005c008c009000e004c001801d276200142e781f306f652f40218a2503aa07440338359026a00640b7837d03d605d408382fd05f2126421a84cf028e4ac4160806b002200840748265009e00f2010c005030e0ac42a78412803b000400940038006005600280090026010c0058387008221fa001c01300022f94001800503e652f404981d506fa07ba001c009000e17042e4800500d200542e781f30006022200ac01d1332172c0048263004a191c1c38381004e0bf42ca8651162100160098015070e0084000801505de05cc002800906460df40e9954d299e015419f8175014e1bd2010c001002a05cc00280390012190c0b484af000e0c8c010837d03a60754a6784d3001202cc1fc825f01de035a010c015001218fc1be802b03a9005600a80090016010c43f8015070200fc0008be50052122c2068652802f00fc00b401b84ca14cc0114017870224ba00ac01729460054002803900e61a2402240158012010c0008be5000a006c1258049002a14bc1214015802a00846508ccd0b0e31c2010c0210a5e3482010ceb514560a4200dc009008600045f281270042006c0168015802a1512016c0090086086c29981c8804300240218c910a66333200bc009008600045f281d103aa04d4aa6810b06b2004400b801b03b2333463888d90a5205040708cae8037006c0108d2125ce203c36793811a1900862d78a2b0bb2385a00dc1c9041617fc294825b286a09240708218802f1bf40e881352a9a042c0ea8359002200045f280090086005c00d802103da00b40288250805b0024000804317ca18840658579045d00860008be50012010c0d880210c42032c2bc80d4804300045f2800900860944293825280371bf40e8954d021607541ac800117ca002409a8011002e010c32b8eb50036189411494a1017d006e0008be50012004400b86571d6a010c05f804317ca188428240178012010c0008be5002e078463a865704b6199c6599261192a107c6414017801200040218be50ce657ac409880f0d9e005c116852904924984934818107f601d200bd381040d00460008be50012010c07180110a8a00549e988030ffa1d1c3d1928b065e06e432b867903da0b2c1878bdd0936087403b952d160500565fa8a2b1731001600a8005118600fc1c0803b03ad005600a94cf002600ec0e84015802a0014004801300024aec00b8127007607440ea800717ca0df4359801b0dee524457a807100fe03f200dc47702fe0cfc00d84d526da2bd4215865a80370b3c00484f1099a0294967801b127602fc04a94e50696017c0cf401b8c7202fc0278094802f553401040158012010a002c015276600140928381008d005601d8015035a075200ac00b0076533c0d681d6801300241c0802e80130564004802d002a2bc41434015801205640168af1009a0122004c02f006600bc0188389070e056401b801d05b20024102801509ce489c89a923b241e1c248b54015805e05640188387006e0074102801b000a0e2416c8015002e114c02c401784f648e200ac20501860fbc00b936f00a6150400a40538afe3292018c0530062028c296815900da1c842bf81b680630564390803080a705643908159006e0d2c47640518a4e067a017c013005e0562010c03b0041013e1a3834b0221007e2e7801f0109012e0ba81eb035e02bc0fd4035806a0632023c03b036900860e8802080330064009800b00c50066009801f0d32342401c80470316007462f85cd2b9e0064387404783e60032020c00d002619340004023801a08f41a98347044d007e00985130472011c011844d009e010400f80568083113401180470552013c0ad8d09001a0004289815900a60104035862b00b601bc1be8b8900a20564076800d081e0d4c15983e90e7e1e44025845a80b701740a5834b0a8a0a6c2a7918e80a308c4121404f8a2613d2023c0230a2600cc009800d00022f94023804b8a5a14cc5a1404783ba14bc081402980520912019c00b0025008e01994a1008600cc01b926108a6040c011804c8067010c22a890b008611542298183124235443fe928b006e2274006865f00b20012011c059001b00340238032801b00340258b130045012e2978022801b00342948022801b013c005805106de178c4de800d02ba008c034898524ea1ff493292e708ad00361b7804b000e00341c5405180461abc06c404f809e008e025804311e618a402d80510d32008c00e806500c21482032c04b000e352c34394af00d6022c05582d101120f34144809080c3008c064801d147e014402d851313d64e7c3fe85df0c4249a451a83fb04b227ea011c051147e01842768069131e016c28989eb273e200c3a188050f0e177c244865710921a245168d4b05f627ec0ae8143251225dc26d820105d6027c1ce82c9058e008a030ca3f00a2016c28989eb273e200c3dd89c917fe) (ReplayFast.packedGroup 0 0x68015000a00042de80070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31866 : (runProg 6 (evenMask 217) (s31866,get4 s31866 0) p31866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h48 h52 h64 h77 h78 h87 h91 h94 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z6823,(R u1 Z4 1)⟩,⟨Z882,(R (R Z4862 u78 78) u114 114),Z7635,Z882⟩,⟨(R u53 Z1885 53),(R Z5319 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z5834,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4178 u124 124),Z7001,(R u68 Z171 68)⟩,⟨Z1105,(R Z4957 u91 91),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5452 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),Z6126,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4542 u103 103) u124 124),(R Z7175 u77 77),(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),(R (R Z5070 u87 87) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z5562,Z2295,Z2295⟩,⟨Z3420,(R Z6334 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z607,(R (R Z4757 u78 78) u103 103),Z7400,Z607⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5199 u87 87),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u52 Z2672 52),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3649,Z6602,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3984 u78 78) u87 87),(R Z6859 u46 46),(R u65 Z23 65)⟩,⟨Z938,(R Z4881 u78 78),(R Z7678 u46 46),Z938⟩,⟨Z1952,Z5362,Z1952,Z1952⟩,⟨(R u57 Z2916 57),(R Z5867 u124 124),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z243,(R Z4246 u87 87),(R Z7056 u77 77),Z243⟩,⟨Z1143,Z4978,Z1143,Z1143⟩,⟨Z2173,(R (R Z5470 u91 91) u124 124),Z2173,Z2173⟩,⟨(R Z3180 u64 64),Z6186,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z462,(R Z4638 u124 124),Z7221,Z462⟩,⟨(R Z1420 u32 32),(R Z5092 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2399 u78 78),(R Z5585 u124 124),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3498,(R Z6409 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z707,(R (R Z4782 u78 78) u87 87),(R Z7440 u46 46),Z707⟩,⟨Z1724,(R Z5225 u87 87),Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z5758 u124 124),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,Z6716,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4036 u78 78),(R Z6907 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4903 u78 78),(R Z7748 u94 94),(R u4 Z987 4)⟩,⟨(R u47 Z1982 47),Z5386,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2936 121),(R Z5990 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z291,(R (R Z4346 u91 91) u114 114),(R Z7085 u94 94),Z291⟩,⟨Z1235,Z5012,Z1235,Z1235⟩,⟨(R u47 Z2194 47),(R (R Z5500 u91 91) u124 124),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z6242 u77 77),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z520,(R Z4698 u124 124),(R Z7296 u77 77),Z520⟩,⟨Z1505,(R Z5135 u124 124),Z1505,Z1505⟩,⟨(R u47 Z2417 47),Z5686,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3564,Z6470,Z3564,Z3564⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4808 u78 78) u91 91),Z7501,(R u47 Z723 47)⟩,⟨Z1787,(R (R Z5267 u87 87) u103 103),Z1787,Z1787⟩,⟨(R u117 Z2745 117),Z5784,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3793,(R Z6744 u46 46),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4108,(R Z6942 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z4931 u87 87) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5414,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2952 57),(R Z6061 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4414,Z7122,(R u4 Z341 4)⟩,⟨Z1305,Z5035,Z1305,Z1305⟩,⟨Z2242,(R Z5534 u103 103),Z2242,Z2242⟩,⟨Z3357,Z6298,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4734 u78 78) u87 87),(R (R Z7343 u77 77) u94 94),(R u4 Z561 4)⟩,⟨Z1567,Z5170,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5716 u103 103),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R Z6534 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z4843 u78 78) u114 114),(R Z7553 u46 46),(R u48 Z773 48)⟩,⟨(R u4 Z1831 4),(R (R Z5299 u87 87) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z5809,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3835,(R Z6783 u94 94),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,Z6830,(R u1 Z9 1)⟩,⟨Z890,(R Z4867 u78 78),(R Z7644 u94 94),Z890⟩,⟨(R u117 Z1907 117),(R (R Z5324 u91 91) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z5854 u114 114) u124 124),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z175,(R Z4190 u87 87),(R Z7005 u46 46),Z175⟩,⟨Z1121,(R Z4962 u91 91),Z1121,Z1121⟩,⟨Z2136,(R (R Z5456 u91 91) u103 103),Z2136,Z2136⟩,⟨(R u52 Z3072 52),Z6142,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4552 u103 103),(R Z7182 u77 77),(R u1 Z398 1)⟩,⟨Z1349,Z5076,Z1349,Z1349⟩,⟨(R Z2342 u111 111),(R Z5572 u114 114),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3427,Z6358,Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z4764 u78 78),(R Z7413 u94 94),Z653⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5208 u87 87) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u52 Z2677 52),(R (R Z5744 u103 103) u124 124),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3677,(R Z6614 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3992 u78 78) u91 91),Z6888,(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R (R (R Z4891 u78 78) u114 114) u124 124),(R (R Z7693 u46 46) u94 94),(R Z966 u87 87)⟩,⟨Z1961,(R Z5368 u103 103),Z1961,Z1961⟩,⟨(R u57 Z2921 57),Z5871,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z251,(R Z4270 u103 103),(R Z7060 u77 77),Z251⟩,⟨Z1182,(R Z4999 u124 124),Z1182,Z1182⟩,⟨Z2177,(R (R Z5478 u91 91) u124 124),Z2177,Z2177⟩,⟨(R u128 Z3196 128),Z6198,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z482,(R Z4674 u114 114),(R Z7238 u94 94),Z482⟩,⟨Z1447,(R Z5097 u91 91),Z1447,Z1447⟩,⟨(R u48 (R u47 Z2404 47) 48),(R (R Z5657 u103 103) u114 114),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3505,Z6422,Z3505,Z3505⟩⟩,⟨⟨Z711,(R (R Z4793 u78 78) u114 114),(R Z7447 u94 94),Z711⟩,⟨Z1736,(R (R Z5232 u87 87) u124 124),Z1736,Z1736⟩,⟨(R u53 Z2731 53),(R Z5765 u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3739,(R Z6721 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4047 u78 78),(R Z6917 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4910 u103 103),(R (R Z7759 u46 46) u94 94),(R u68 Z1002 68)⟩,⟨(R u47 Z1995 47),Z5393,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2940 121),Z6002,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z304,(R Z4364 u91 91),(R Z7091 u46 46),Z304⟩,⟨(R u57 Z1245 57),(R Z5018 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,(R Z5505 u91 91),Z2213,Z2213⟩,⟨Z3323,(R (R Z6254 u77 77) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z540 u91 91),(R Z4710 u124 124),(R Z7302 u77 77),(R Z540 u91 91)⟩,⟨Z1509,(R Z5144 u103 103),Z1509,Z1509⟩,⟨(R u47 Z2427 47),(R Z5697 u114 114),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3577,(R Z6480 u46 46),Z3577,Z3577⟩⟩,⟨⟨Z737,(R (R Z4812 u78 78) u91 91),(R Z7508 u46 46),Z737⟩,⟨Z1793,(R (R Z5274 u87 87) u124 124),Z1793,Z1793⟩,⟨(R u117 Z2750 117),Z5788,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3801,(R Z6754 u94 94),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4118,Z6964,(R u4 Z158 4)⟩,⟨(R Z1070 u87 87),(R Z4936 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5421 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2956 57),Z6074,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4498,(R Z7131 u94 94),(R u4 Z351 4)⟩,⟨Z1313,(R Z5045 u114 114),Z1313,Z1313⟩,⟨(R u48 Z2254 48),(R (R Z5539 u103 103) u124 124),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3376,(R Z6309 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4740 u78 78) u103 103),(R (R Z7356 u77 77) u94 94),(R u68 Z574 68)⟩,⟨Z1571,(R (R Z5180 u114 114) u124 124),Z1571,Z1571⟩,⟨(R u52 Z2623 52),(R Z5721 u103 103),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3613,(R Z6542 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4847 u78 78),(R Z7574 u46 46),(R (R Z806 u78 78) u112 112)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5303 u87 87),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2787 117),(R Z5814 u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3841,Z6795,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R Z6839 u94 94),(R u1 Z13 1)⟩,⟨Z901,(R Z4872 u78 78),(R (R Z7648 u46 46) u94 94),Z901⟩,⟨Z1928,Z5331,Z1928,Z1928⟩,⟨(R Z2883 u64 64),(R Z5858 u114 114),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4210 u87 87) u103 103),(R Z7023 u46 46),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),Z4967,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2158 u46 46),(R (R (R Z5461 u91 91) u103 103) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6150,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4592,Z7190,(R u65 Z427 65)⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z5576 u114 114),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3469,Z6370,Z3469,Z3469⟩⟩,⟨⟨Z658,(R (R (R Z4769 u78 78) u87 87) u91 91),Z7423,Z658⟩,⟨(R u65 Z1692 65),(R (R Z5214 u87 87) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2681 52),(R Z5748 u103 103),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3696,(R Z6638 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4011 u78 78),Z6892,(R u65 Z31 65)⟩,⟨Z970,(R (R Z4895 u78 78) u124 124),Z7718,Z970⟩,⟨Z1968,(R Z5372 u103 103),Z1968,Z1968⟩,⟨(R u57 Z2928 57),Z5958,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z270,Z4294,Z7070,Z270⟩,⟨(R Z1207 u32 32),(R Z5003 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2181,(R Z5486 u91 91),Z2181,Z2181⟩,⟨(R Z3233 u64 64),Z6212,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4686 u114 114),(R Z7250 u94 94),(R Z491 u78 78)⟩,⟨Z1471,Z5103,Z1471,Z1471⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z5662 u103 103),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3534,Z6450,Z3534,Z3534⟩⟩,⟨⟨(R u47 Z715 47),(R Z4797 u78 78),Z7456,(R u47 Z715 47)⟩,⟨Z1743,(R Z5254 u87 87),Z1743,Z1743⟩,⟨(R u117 Z2737 117),(R Z5775 u114 114),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3759,(R Z6727 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4060,(R (R Z6922 u77 77) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4920,(R Z7783 u46 46),(R u68 Z1013 68)⟩,⟨Z2033,(R Z5404 u114 114),Z2033,Z2033⟩,⟨(R u121 Z2944 121),Z6030,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4382,(R Z7103 u46 46),(R Z329 u103 103)⟩,⟨(R u121 Z1271 121),Z5024,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5521 u103 103),Z2230,Z2230⟩,⟨Z3333,(R Z6262 u77 77),Z3333,Z3333⟩⟩,⟨⟨(R Z545 u91 91),Z4720,(R (R Z7322 u77 77) u94 94),(R Z545 u91 91)⟩,⟨Z1519,Z5149,Z1519,Z1519⟩,⟨(R u48 Z2472 48),Z5704,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3582,Z6501,Z3582,Z3582⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4820 u78 78) u114 114),Z7516,(R (R Z753 u77 77) u111 111)⟩,⟨(R Z1814 u103 103),(R Z5284 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2754 53),Z5795,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3809,(R Z6764 u77 77),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4130 u91 91),(R Z6972 u94 94),(R u68 Z163 68)⟩,⟨Z1090,Z4948,Z1090,Z1090⟩,⟨(R u57 Z2089 57),(R (R Z5428 u91 91) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,(R Z6086 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z365 68),(R Z4520 u103 103),Z7139,(R u68 Z365 68)⟩,⟨Z1322,(R Z5051 u124 124),Z1322,Z1322⟩,⟨Z2270,Z5543,Z2270,Z2270⟩,⟨Z3386,Z6318,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z583 68),(R Z4746 u78 78),(R Z7365 u77 77),(R u68 Z583 68)⟩,⟨(R u96 Z1583 96),Z5186,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2662 u116 116),(R (R Z5726 u103 103) u114 114),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3635,(R Z6550 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4853 u78 78) u103 103) u114 114),(R Z7588 u94 94),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5309 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z5824 u114 114),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3860,Z6801,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3907 u87 87),Z6850,(R u1 Z18 1)⟩,⟨(R Z915 u114 114),(R (R Z4877 u78 78) u114 114),Z7661,(R Z915 u114 114)⟩,⟨(R Z1946 u46 46),Z5338,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u128 Z2900 128),(R Z5862 u114 114),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4232 u87 87) u114 114),(R Z7043 u94 94),(R u65 Z214 65)⟩,⟨Z1132,(R Z4973 u114 114),Z1132,Z1132⟩,⟨Z2163,(R Z5465 u91 91),Z2163,Z2163⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6170 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z447,Z4608,Z7196,Z447⟩,⟨Z1404,Z5087,Z1404,Z1404⟩,⟨Z2391,(R Z5581 u124 124),Z2391,Z2391⟩,⟨Z3488,Z6382,Z3488,Z3488⟩⟩,⟨⟨Z666,(R (R Z4776 u78 78) u87 87),Z7429,Z666⟩,⟨Z1706,(R (R (R Z5219 u87 87) u91 91) u124 124),Z1706,Z1706⟩,⟨(R u52 Z2690 52),(R Z5752 u103 103),(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3713,(R Z6658 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4027 u78 78) u114 114),(R Z6901 u77 77),Z35⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4899 u78 78),(R Z7735 u94 94),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1973,Z5378,Z1973,Z1973⟩,⟨(R u121 Z2932 121),Z5974,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4310,Z7076,(R Z279 u78 78)⟩,⟨(R u96 Z1223 96),(R Z5008 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2186,(R (R (R Z5496 u91 91) u114 114) u124 124),Z2186,Z2186⟩,⟨(R Z3263 u111 111),(R Z6220 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z515,(R Z4692 u114 114),Z7259,Z515⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5112 u124 124),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u47 Z2412 47),Z5675,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3546,Z6458,Z3546,Z3546⟩⟩,⟨⟨Z719,(R (R (R Z4802 u78 78) u91 91) u103 103),Z7468,Z719⟩,⟨(R Z1762 u114 114),(R (R Z5263 u87 87) u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2741 117),Z5779,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,(R Z6738 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4080 u103 103),Z6935,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4926 u87 87) u103 103),(R Z7819 u46 46),(R u53 Z1032 53)⟩,⟨(R u48 Z2050 48),(R Z5409 u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2948 57),Z6046,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4398 u114 114),Z7112,Z334⟩,⟨Z1288,Z5031,Z1288,Z1288⟩,⟨(R Z2238 u111 111),(R Z5529 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,(R Z6274 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z554 4),(R Z4726 u124 124),(R (R Z7333 u77 77) u94 94),(R u4 Z554 4)⟩,⟨Z1553,Z5161,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5709 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3587,Z6514,Z3587,Z3587⟩⟩,⟨⟨Z758,(R Z4825 u78 78),(R Z7526 u94 94),Z758⟩,⟨(R u4 Z1822 4),(R (R Z5289 u87 87) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z5805 u114 114),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3829,(R Z6774 u77 77),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4150,(R Z6982 u94 94),(R u68 Z167 68)⟩,⟨Z1099,(R Z4952 u91 91),Z1099,Z1099⟩,⟨(R u121 Z2115 121),(R Z5445 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3003 57),Z6112,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4537 u103 103),Z7152,(R u68 Z372 68)⟩,⟨(R Z1335 u94 94),(R Z5055 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2291 u112 112) u124 124),Z5551,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3413,Z6326,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z590 68),(R Z4750 u78 78),(R Z7383 u77 77),(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),Z5192,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u52 Z2668 52),(R Z5730 u103 103),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3642,Z6570,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4857 u78 78) u103 103),Z7599,(R u65 Z851 65)⟩,⟨(R Z1865 u116 116),(R Z5313 u91 91),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2818 53),Z5830,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3866,Z6812,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z6824,(R u1 Z5 1)⟩,⟨Z885,(R Z4864 u78 78),Z7637,Z885⟩,⟨(R u53 Z1887 53),(R (R Z5321 u91 91) u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2833 117),(R Z5835 u124 124),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4182,Z7002,(R u68 Z172 68)⟩,⟨Z1108,(R Z4958 u91 91),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5453 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3036 121),(R Z6129 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,(R (R Z4544 u103 103) u124 124),(R Z7176 u77 77),Z387⟩,⟨(R Z1340 u94 94),(R Z5072 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 Z2310 47),(R Z5563 u124 124),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3422,(R Z6336 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z4759 u78 78),(R Z7401 u94 94),Z609⟩,⟨(R u96 Z1649 96),(R Z5200 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u52 Z2673 52),(R (R Z5741 u103 103) u114 114),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3651,Z6606,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3986 u78 78),(R Z6870 u46 46),(R u65 Z24 65)⟩,⟨Z940,(R Z4882 u78 78),(R Z7688 u94 94),Z940⟩,⟨Z1954,(R Z5364 u103 103),Z1954,Z1954⟩,⟨(R u57 Z2917 57),Z5868,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z248,(R Z4250 u87 87),(R Z7057 u77 77),Z248⟩,⟨Z1146,(R Z4991 u103 103),Z1146,Z1146⟩,⟨Z2174,(R Z5472 u91 91),Z2174,Z2174⟩,⟨(R (R Z3181 u46 46) u64 64),Z6190,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z464,Z4645,(R Z7223 u46 46),Z464⟩,⟨(R u96 Z1431 96),(R Z5093 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2400 u78 78) u112 112),Z5586,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3500,(R Z6410 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z708,(R (R Z4783 u78 78) u87 87),(R Z7444 u94 94),Z708⟩,⟨Z1729,(R (R Z5229 u87 87) u114 114),Z1729,Z1729⟩,⟨(R u53 Z2726 53),Z5760,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,Z6717,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4038 u78 78) u124 124),Z6908,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4905,(R Z7749 u94 94),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1984,(R Z5387 u124 124),Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R Z5992 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z301,(R Z4354 u91 91),Z7086,Z301⟩,⟨(R u57 Z1239 57),Z5013,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2196 47),(R Z5501 u91 91),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3317,(R Z6246 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z523,Z4702,(R (R Z7297 u77 77) u94 94),Z523⟩,⟨Z1506,Z5136,Z1506,Z1506⟩,⟨(R u47 Z2418 47),(R Z5693 u114 114),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3566,Z6471,Z3566,Z3566⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4809 u78 78) u91 91),(R Z7502 u94 94),(R u47 Z724 47)⟩,⟨Z1788,(R Z5269 u87 87),Z1788,Z1788⟩,⟨(R u117 Z2747 117),Z5785,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3795,(R Z6748 u77 77),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4112 u124 124),(R Z6949 u94 94),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z4932 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5416 u124 124),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),(R Z6062 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4416,(R Z7124 u46 46),(R u4 Z345 4)⟩,⟨Z1308,(R Z5042 u114 114),Z1308,Z1308⟩,⟨(R u48 Z2243 48),(R (R Z5536 u103 103) u114 114),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,Z6302,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z563 4),(R Z4735 u78 78),(R Z7344 u77 77),(R u4 Z563 4)⟩,⟨Z1568,Z5171,Z1568,Z1568⟩,⟨(R u52 Z2576 52),(R Z5717 u103 103),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3595,(R Z6537 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z779 u32 32),(R Z4844 u78 78),Z7567,(R Z779 u32 32)⟩,⟨(R u4 Z1833 4),(R (R (R Z5300 u87 87) u114 114) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),(R Z5811 u124 124),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3837,Z6787,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,Z6831,(R u1 Z10 1)⟩,⟨Z891,(R Z4868 u78 78),(R Z7645 u94 94),Z891⟩,⟨(R u117 Z1914 117),(R Z5325 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,(R Z5855 u114 114),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4194 u87 87) u91 91),Z7009,(R u1 Z176 1)⟩,⟨(R Z1123 u94 94),(R (R Z4963 u91 91) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,(R (R (R Z5458 u91 91) u103 103) u114 114),Z2140,Z2140⟩,⟨(R Z3075 u64 64),Z6145,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u114 114),(R (R Z7184 u46 46) u77 77),(R u65 Z415 65)⟩,⟨Z1358,(R Z5077 u103 103),Z1358,Z1358⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z5573 u114 114),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3428,(R Z6361 u94 94),Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R Z4765 u78 78) u124 124),Z7414,Z654⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5210 u87 87) u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u52 Z2678 52),(R Z5745 u103 103),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3684,Z6630,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3994 u78 78),Z6889,(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R Z4892 u78 78) u114 114),Z7699,(R Z967 u91 91)⟩,⟨Z1963,(R Z5369 u103 103),Z1963,Z1963⟩,⟨(R u57 Z2922 57),(R Z5872 u124 124),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z254,Z4274,(R Z7062 u77 77),Z254⟩,⟨Z1186,Z5000,Z1186,Z1186⟩,⟨Z2178,(R Z5480 u91 91),Z2178,Z2178⟩,⟨(R u128 Z3198 128),Z6202,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4676 u114 114),Z7242,(R Z487 u78 78)⟩,⟨Z1450,(R Z5098 u91 91),Z1450,Z1450⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z5659 u103 103),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3527,Z6425,Z3527,Z3527⟩⟩,⟨⟨(R u47 Z712 47),(R Z4794 u78 78),(R Z7448 u94 94),(R u47 Z712 47)⟩,⟨Z1738,(R Z5233 u87 87),Z1738,Z1738⟩,⟨(R u53 Z2732 53),Z5766,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3741,Z6722,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4048 u78 78),(R Z6919 u77 77),Z88⟩,⟨(R u68 Z1004 68),(R Z4915 u114 114),Z7770,(R u68 Z1004 68)⟩,⟨Z2000,(R Z5394 u124 124),Z2000,Z2000⟩,⟨(R u121 Z2941 121),Z6006,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z306,(R Z4366 u91 91),Z7095,Z306⟩,⟨(R u57 Z1248 57),Z5019,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R (R Z5506 u91 91) u124 124),Z2219,Z2219⟩,⟨Z3325,(R (R Z6256 u77 77) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z541,(R Z4712 u124 124),(R (R Z7303 u46 46) u77 77),Z541⟩,⟨Z1510,(R (R Z5145 u103 103) u124 124),Z1510,Z1510⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z5699 u124 124),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3578,(R Z6493 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z739,(R Z4814 u78 78),(R Z7512 u94 94),Z739⟩,⟨Z1799,(R Z5276 u87 87),Z1799,Z1799⟩,⟨(R u117 Z2751 117),Z5791,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3803,Z6755,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4120,Z6965,(R u68 Z160 68)⟩,⟨Z1076,(R Z4937 u91 91),Z1076,Z1076⟩,⟨(R Z2082 u112 112),(R Z5423 u91 91),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2978 121),Z6077,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4502 u124 124),(R Z7132 u94 94),(R u4 Z352 4)⟩,⟨Z1314,(R Z5046 u114 114),Z1314,Z1314⟩,⟨(R u48 Z2255 48),(R Z5540 u103 103),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3382,(R Z6310 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z577 68),(R Z4742 u78 78),(R (R Z7357 u77 77) u94 94),(R u68 Z577 68)⟩,⟨Z1572,(R Z5182 u114 114),Z1572,Z1572⟩,⟨Z2639,(R (R Z5722 u103 103) u124 124),Z2639,Z2639⟩,⟨Z3620,(R Z6545 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z4848 u78 78),(R Z7578 u94 94),(R u1 Z814 1)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5304 u87 87) u124 124),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2788 117),(R Z5815 u124 124),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3854,(R Z6796 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z6842 u94 94),(R u1 Z14 1)⟩,⟨Z911,(R (R Z4873 u78 78) u124 124),Z7654,Z911⟩,⟨Z1931,Z5332,Z1931,Z1931⟩,⟨(R u128 Z2893 128),(R Z5859 u114 114),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4214 u87 87),(R Z7027 u46 46),(R u65 Z207 65)⟩,⟨(R Z1127 u94 94),(R Z4968 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),(R (R Z5462 u91 91) u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6153 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4599 u114 114),Z7191,(R u65 Z428 65)⟩,⟨Z1397,Z5084,Z1397,Z1397⟩,⟨Z2379,Z5577,Z2379,Z2379⟩,⟨Z3470,Z6377,Z3470,Z3470⟩⟩,⟨⟨Z660,(R (R Z4770 u78 78) u87 87),(R Z7424 u94 94),Z660⟩,⟨(R u65 Z1694 65),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2683 52),(R Z5749 u103 103),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3707,Z6653,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u78 78),Z6893,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4896 u78 78),(R Z7719 u46 46),(R u4 Z973 4)⟩,⟨Z1970,Z5373,Z1970,Z1970⟩,⟨(R u57 Z2929 57),Z5962,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4298,Z7071,(R Z275 u78 78)⟩,⟨(R Z1208 u32 32),(R Z5004 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2183,(R Z5487 u91 91),Z2183,Z2183⟩,⟨(R u128 Z3242 128),Z6214,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4689 u114 114),(R Z7251 u94 94),(R Z492 u78 78)⟩,⟨Z1472,(R Z5104 u103 103),Z1472,Z1472⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z5666 u114 114),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3540,(R Z6453 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z716,(R Z4798 u78 78),(R Z7457 u46 46),Z716⟩,⟨Z1749,(R Z5257 u87 87),Z1749,Z1749⟩,⟨(R u117 Z2738 117),(R (R Z5776 u114 114) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3760,(R Z6732 u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4062 u91 91),(R Z6923 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1018 u116 116),(R Z4921 u87 87),(R Z7787 u46 46),(R Z1018 u116 116)⟩,⟨(R u48 Z2038 48),(R (R Z5405 u114 114) u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2945 121),Z6034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4388,Z7107,(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1279 121),Z5025,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5523,Z2235,Z2235⟩,⟨Z3337,(R Z6266 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z546,(R Z4722 u124 124),(R Z7323 u77 77),Z546⟩,⟨Z1520,(R Z5151 u114 114),Z1520,Z1520⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5706 u124 124),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3583,Z6502,Z3583,Z3583⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z4822 u78 78),(R Z7518 u46 46),(R (R Z754 u77 77) u111 111)⟩,⟨Z1815,(R (R Z5286 u87 87) u114 114),Z1815,Z1815⟩,⟨(R u53 Z2755 53),(R Z5802 u114 114),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3823,(R Z6768 u77 77),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4134,Z6975,(R u68 Z164 68)⟩,⟨Z1093,(R Z4949 u124 124),Z1093,Z1093⟩,⟨(R u57 Z2091 57),(R Z5429 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3000 57),Z6102,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4530 u103 103) u114 114),Z7140,(R u68 Z366 68)⟩,⟨Z1328,Z5052,Z1328,Z1328⟩,⟨Z2272,(R Z5545 u114 114),Z2272,Z2272⟩,⟨Z3388,Z6320,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z586 68),(R Z4747 u78 78),(R (R Z7366 u46 46) u77 77),(R u68 Z586 68)⟩,⟨(R u96 Z1589 96),Z5189,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2663 u116 116),(R Z5727 u103 103),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3637,(R (R Z6553 u46 46) u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4854 u78 78) u103 103),(R Z7591 u94 94),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R (R Z5310 u87 87) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),(R (R Z5825 u114 114) u124 124),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3861,(R Z6802 u46 46),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u78 78),Z6851,(R u65 Z20 65)⟩,⟨(R Z916 u114 114),(R Z4878 u78 78),Z7667,(R Z916 u114 114)⟩,⟨(R Z1948 u46 46),Z5339,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 Z2905 128),Z5864,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4234 u87 87),Z7044,(R Z225 u77 77)⟩,⟨Z1134,Z4975,Z1134,Z1134⟩,⟨Z2164,(R (R Z5467 u91 91) u114 114),Z2164,Z2164⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6174,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z452,(R Z4609 u124 124),(R Z7198 u46 46),Z452⟩,⟨(R Z1415 u32 32),(R Z5088 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2396 u78 78) u112 112),Z5582,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3489,(R Z6386 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z669,(R (R Z4779 u78 78) u87 87),(R Z7434 u94 94),Z669⟩,⟨Z1712,(R (R Z5220 u87 87) u91 91),Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z5755 u114 114),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,(R Z6660 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4028 u78 78) u114 114),Z6902,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4900 u78 78),(R Z7736 u94 94),(R u4 Z982 4)⟩,⟨Z1974,Z5381,Z1974,Z1974⟩,⟨(R u121 Z2933 121),Z5978,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4312,Z7077,(R Z280 u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z5009 u103 103) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2187,(R (R Z5497 u91 91) u114 114),Z2187,Z2187⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6234 u77 77),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z517,Z4693,(R Z7261 u46 46),Z517⟩,⟨(R (R Z1497 u77 77) u94 94),Z5113,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u47 Z2414 47),Z5676,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3547,Z6462,Z3547,Z3547⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4804 u78 78) u91 91),Z7474,(R u47 Z720 47)⟩,⟨(R Z1763 u114 114),(R (R Z5264 u87 87) u103 103),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2742 117),(R Z5780 u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3778,Z6740,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4088,(R Z6936 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4927 u87 87),(R Z7833 u46 46),(R u53 Z1038 53)⟩,⟨Z2053,Z5411,Z2053,Z2053⟩,⟨(R u57 Z2949 57),Z6050,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4399 u114 114),(R Z7114 u46 46),(R u4 Z335 4)⟩,⟨Z1299,Z5032,Z1299,Z1299⟩,⟨Z2239,Z5531,Z2239,Z2239⟩,⟨Z3352,(R (R Z6278 u46 46) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z555 4),(R Z4727 u124 124),(R Z7334 u77 77),(R u4 Z555 4)⟩,⟨Z1564,(R Z5162 u124 124),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5711 u103 103) u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,(R Z6518 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4838 u78 78) u103 103),(R (R Z7527 u46 46) u94 94),(R u48 Z762 48)⟩,⟨(R u4 Z1825 4),(R Z5290 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z5806 u114 114),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3830,(R (R Z6775 u46 46) u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4158,(R Z6992 u94 94),(R u68 Z168 68)⟩,⟨Z1100,(R Z4954 u91 91),Z1100,Z1100⟩,⟨(R u121 Z2117 121),(R (R Z5448 u91 91) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),Z6114,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4538 u103 103),(R Z7159 u46 46),(R u68 Z373 68)⟩,⟨(R Z1336 u94 94),Z5056,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2292 u124 124),Z5555,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3415,Z6328,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z592 68),(R Z4752 u78 78),(R (R Z7384 u46 46) u77 77),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R (R Z5193 u87 87) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u52 Z2669 52),(R Z5731 u103 103),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3644,Z6582,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4858 u78 78) u103 103),(R Z7601 u46 46),(R u65 Z854 65)⟩,⟨Z1871,(R Z5315 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z5831,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3868,Z6818,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R Z6825 u46 46),(R u1 Z7 1)⟩,⟨Z888,(R (R Z4865 u78 78) u124 124),(R Z7639 u46 46),Z888⟩,⟨(R u117 Z1903 117),(R Z5322 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2834 117),(R Z5836 u124 124),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4186,Z7003,(R u68 Z173 68)⟩,⟨Z1114,(R (R Z4960 u91 91) u114 114),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R (R Z5454 u91 91) u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3037 121),(R Z6130 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4546 u103 103),(R (R Z7178 u77 77) u94 94),(R u1 Z389 1)⟩,⟨Z1346,(R Z5073 u91 91),Z1346,Z1346⟩,⟨(R Z2320 u46 46),Z5564,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,Z6350,Z3424,Z3424⟩⟩,⟨⟨Z615,(R Z4760 u78 78),(R Z7407 u46 46),Z615⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5206 u87 87),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u52 Z2674 52),(R (R Z5742 u103 103) u114 114),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3674,Z6608,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3987 u78 78),(R Z6874 u46 46),(R u65 Z25 65)⟩,⟨Z941,(R (R Z4889 u78 78) u114 114),(R Z7691 u94 94),Z941⟩,⟨Z1955,(R Z5365 u103 103),Z1955,Z1955⟩,⟨(R u57 Z2918 57),(R Z5869 u124 124),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z249,(R Z4254 u91 91),(R (R Z7058 u77 77) u94 94),Z249⟩,⟨Z1151,Z4992,Z1151,Z1151⟩,⟨Z2175,(R Z5476 u91 91),Z2175,Z2175⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6193 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z466,Z4647,(R Z7228 u94 94),Z466⟩,⟨(R u96 Z1432 96),(R Z5094 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z5653 u103 103),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3501,Z6414,Z3501,Z3501⟩⟩,⟨⟨(R u47 Z709 47),(R Z4785 u78 78),(R Z7445 u94 94),(R u47 Z709 47)⟩,⟨Z1734,(R Z5230 u87 87),Z1734,Z1734⟩,⟨(R u53 Z2728 53),(R Z5762 u114 114),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3737,Z6718,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4040 u78 78) u124 124),Z6911,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4906 u91 91),(R Z7754 u94 94),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u47 Z1986 47),Z5389,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2938 121),Z5994,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z302,(R (R Z4358 u91 91) u124 124),Z7087,Z302⟩,⟨(R u57 Z1242 57),(R Z5015 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5502 u91 91),Z2198,Z2198⟩,⟨Z3319,(R Z6250 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z526,Z4705,(R Z7298 u77 77),Z526⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨(R u47 Z2419 47),(R Z5694 u114 114),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3570,Z6474,Z3570,Z3570⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4810 u78 78) u91 91) u124 124),Z7506,(R u47 Z725 47)⟩,⟨Z1789,(R (R Z5271 u87 87) u114 114),Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z5786 u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3799,Z6749,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4114,Z6953,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4934 u87 87) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2079 u103 103),Z5417,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2954 57),Z6066,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4418,(R Z7128 u94 94),(R u4 Z346 4)⟩,⟨Z1310,(R Z5043 u114 114),Z1310,Z1310⟩,⟨Z2245,(R Z5537 u103 103),Z2245,Z2245⟩,⟨Z3373,Z6304,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4736 u78 78) u91 91),(R (R Z7349 u46 46) u77 77),(R u4 Z564 4)⟩,⟨Z1569,(R Z5178 u114 114),Z1569,Z1569⟩,⟨Z2585,(R (R Z5719 u103 103) u114 114),Z2585,Z2585⟩,⟨Z3596,(R Z6538 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u96 Z790 96),(R Z4845 u78 78),(R Z7568 u94 94),(R u96 Z790 96)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5301 u87 87) u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2782 117),Z5812,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3839,Z6788,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,Z6833,(R u1 Z11 1)⟩,⟨Z892,(R (R Z4870 u78 78) u114 114),(R Z7646 u94 94),Z892⟩,⟨(R u117 Z1917 117),(R Z5326 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2875,(R Z5856 u114 114),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z180 1),(R Z4198 u87 87),Z7010,(R u1 Z180 1)⟩,⟨(R Z1124 u94 94),(R Z4964 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R (R Z5459 u91 91) u103 103),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6146,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4568 u114 114),Z7188,(R u65 Z421 65)⟩,⟨Z1363,Z5079,Z1363,Z1363⟩,⟨(R (R Z2345 u77 77) u111 111),(R (R Z5574 u114 114) u124 124),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3430,(R Z6362 u94 94),Z3430,Z3430⟩⟩,⟨⟨Z655,(R Z4766 u78 78),Z7417,Z655⟩,⟨(R u1 Z1663 1),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2679 52),(R Z5746 u103 103),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3691,Z6632,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u78 78),Z6890,(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4893 u78 78) u114 114),Z7700,(R (R Z968 u87 87) u91 91)⟩,⟨Z1965,(R (R Z5370 u103 103) u124 124),Z1965,Z1965⟩,⟨(R u57 Z2926 57),(R Z5914 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z257,Z4282,(R (R Z7064 u46 46) u77 77),Z257⟩,⟨Z1192,Z5001,Z1192,Z1192⟩,⟨Z2179,(R Z5484 u91 91),Z2179,Z2179⟩,⟨(R Z3209 u94 94),Z6206,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4678 u114 114),(R Z7244 u46 46),(R Z488 u78 78)⟩,⟨Z1469,(R Z5100 u91 91),Z1469,Z1469⟩,⟨(R u48 (R u47 Z2406 47) 48),(R (R Z5660 u103 103) u124 124),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3530,Z6430,Z3530,Z3530⟩⟩,⟨⟨Z713,(R Z4795 u78 78),(R (R Z7449 u46 46) u94 94),Z713⟩,⟨Z1739,(R Z5234 u87 87),Z1739,Z1739⟩,⟨(R u53 Z2735 53),Z5767,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3753,Z6724,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4052,(R Z6920 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4918 u124 124),Z7776,(R u68 Z1008 68)⟩,⟨Z2030,Z5396,Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z6010,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z307,Z4374,Z7098,Z307⟩,⟨(R u121 Z1268 121),Z5020,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R (R Z5507 u91 91) u124 124),Z2224,Z2224⟩,⟨Z3327,(R Z6258 u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z543 u91 91),Z4714,(R (R Z7310 u77 77) u94 94),(R Z543 u91 91)⟩,⟨Z1517,(R Z5146 u103 103),Z1517,Z1517⟩,⟨(R u48 (R u47 Z2461 47) 48),Z5701,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3579,(R Z6494 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z748,(R (R Z4815 u78 78) u103 103),Z7513,Z748⟩,⟨Z1805,(R Z5281 u87 87),Z1805,Z1805⟩,⟨(R u117 Z2752 117),Z5792,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3806,Z6758,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4122 u87 87),Z6966,(R u68 Z161 68)⟩,⟨Z1087,Z4938,Z1087,Z1087⟩,⟨Z2083,(R (R Z5425 u91 91) u114 114),Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z6078,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4510,(R (R Z7133 u46 46) u94 94),(R u4 Z353 4)⟩,⟨Z1316,(R Z5048 u124 124),Z1316,Z1316⟩,⟨(R u48 Z2261 48),(R Z5541 u103 103),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,(R Z6312 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z580 68),(R Z4743 u78 78),(R (R (R Z7358 u46 46) u77 77) u94 94),(R u68 Z580 68)⟩,⟨Z1573,Z5183,Z1573,Z1573⟩,⟨(R Z2660 u116 116),(R Z5723 u103 103),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3632,(R Z6546 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4850 u78 78) u103 103),Z7582,(R u1 Z817 1)⟩,⟨(R u68 Z1848 68),(R Z5306 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z5816,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3858,Z6798,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R Z6843 u94 94),(R u1 Z15 1)⟩,⟨(R Z913 u114 114),(R Z4874 u78 78),Z7655,(R Z913 u114 114)⟩,⟨Z1937,Z5336,Z1937,Z1937⟩,⟨(R u128 Z2894 128),(R (R Z5860 u114 114) u124 124),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4222 u87 87),Z7038,(R u65 Z208 65)⟩,⟨(R Z1128 u94 94),Z4970,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z5463 u91 91) u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4603,(R Z7192 u94 94),(R Z436 u77 77)⟩,⟨Z1398,(R Z5085 u124 124),Z1398,Z1398⟩,⟨Z2380,(R Z5578 u124 124),Z2380,Z2380⟩,⟨Z3472,Z6379,Z3472,Z3472⟩⟩,⟨⟨Z663,(R (R (R Z4773 u78 78) u87 87) u103 103),Z7426,Z663⟩,⟨(R u65 Z1698 65),(R (R Z5217 u87 87) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2684 52),(R (R Z5750 u103 103) u124 124),(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3708,Z6654,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u78 78),Z6895,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4897 u78 78),(R Z7733 u94 94),(R u4 Z976 4)⟩,⟨Z1971,Z5374,Z1971,Z1971⟩,⟨(R u121 Z2930 121),(R Z5966 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4302 u124 124),(R Z7072 u94 94),(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z5006 u103 103) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2184,(R (R Z5494 u91 91) u114 114),Z2184,Z2184⟩,⟨(R u128 Z3244 128),(R Z6217 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z493,(R Z4690 u114 114),(R Z7252 u94 94),Z493⟩,⟨Z1473,Z5107,Z1473,Z1473⟩,⟨(R u48 (R u47 Z2410 47) 48),Z5668,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3543,(R Z6454 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z717,(R (R Z4799 u78 78) u91 91),Z7462,Z717⟩,⟨Z1760,(R (R Z5260 u87 87) u103 103),Z1760,Z1760⟩,⟨(R u117 Z2739 117),(R Z5777 u114 114),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3761,Z6733,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4064 u91 91),(R (R Z6928 u46 46) u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z4922 u87 87) u91 91),Z7797,Z1023⟩,⟨(R u48 Z2044 48),(R Z5407 u114 114),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z6038 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4390,(R Z7108 u94 94),(R (R Z332 u87 87) u103 103)⟩,⟨(R u121 Z1280 121),(R Z5026 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),(R Z5526 u114 114),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3339,(R Z6270 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z548 4),(R Z4724 u124 124),(R (R Z7328 u46 46) u77 77),(R u4 Z548 4)⟩,⟨(R Z1521 u32 32),Z5156,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5707,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3585,Z6506,Z3585,Z3585⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4823 u78 78) u124 124),(R Z7522 u94 94),(R (R Z755 u77 77) u111 111)⟩,⟨(R Z1816 u103 103),(R Z5287 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2756 53),(R Z5803 u114 114),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3826,(R (R Z6769 u77 77) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4142,Z6976,(R u68 Z165 68)⟩,⟨Z1097,Z4950,Z1097,Z1097⟩,⟨(R u57 Z2093 57),(R Z5430 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3001 57),(R Z6106 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4533 u103 103),(R Z7141 u46 46),(R u68 Z367 68)⟩,⟨Z1329,Z5053,Z1329,Z1329⟩,⟨(R (R Z2289 u112 112) u124 124),Z5547,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3390,Z6322,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4748 u78 78) u124 124),(R (R Z7373 u46 46) u77 77),(R u68 Z587 68)⟩,⟨Z1595,(R Z5190 u124 124),Z1595,Z1595⟩,⟨Z2665,(R Z5728 u103 103),Z2665,Z2665⟩,⟨Z3639,(R (R Z6554 u46 46) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4855 u78 78) u103 103),(R Z7592 u94 94),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R (R Z5311 u87 87) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),(R Z5827 u114 114),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3862,(R Z6808 u94 94),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u78 78),(R Z6852 u46 46),(R u65 Z21 65)⟩,⟨Z917,(R Z4879 u78 78),Z7673,Z917⟩,⟨(R Z1949 u46 46),(R Z5352 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2908 u116 116),Z5865,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z228,(R Z4238 u87 87),Z7047,Z228⟩,⟨Z1135,(R Z4976 u124 124),Z1135,Z1135⟩,⟨Z2166,(R Z5468 u91 91),Z2166,Z2166⟩,⟨Z3158,Z6176,Z3158,Z3158⟩⟩,⟨⟨Z459,(R Z4612 u124 124),(R Z7217 u94 94),Z459⟩,⟨Z1418,(R Z5090 u91 91),Z1418,Z1418⟩,⟨(R (R Z2397 u78 78) u112 112),Z5583,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3493,Z6402,Z3493,Z3493⟩⟩,⟨⟨Z705,(R (R Z4780 u78 78) u87 87),Z7438,Z705⟩,⟨Z1718,(R (R Z5221 u87 87) u91 91),Z1718,Z1718⟩,⟨(R u53 Z2722 53),Z5756,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3726,(R Z6673 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4032 u78 78),Z6904,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4901 u78 78) u124 124),(R (R Z7737 u46 46) u94 94),(R u4 Z984 4)⟩,⟨Z1975,Z5382,Z1975,Z1975⟩,⟨(R u121 Z2934 121),Z5982,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,(R Z4314 u91 91),(R Z7078 u46 46),Z281⟩,⟨(R u96 Z1228 96),(R Z5010 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2188,(R (R Z5498 u91 91) u114 114),Z2188,Z2188⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6236 u77 77),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z518,Z4694,(R Z7279 u46 46),Z518⟩,⟨(R (R Z1498 u77 77) u94 94),Z5114,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u47 Z2415 47),(R Z5677 u124 124),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3550,Z6466,Z3550,Z3550⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4805 u78 78) u91 91),(R Z7475 u46 46),(R u47 Z721 47)⟩,⟨(R Z1764 u114 114),(R (R (R Z5265 u87 87) u103 103) u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2743 117),Z5782,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3780,Z6742,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4104,Z6937,(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R Z4928 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2068,(R Z5412 u124 124),Z2068,Z2068⟩,⟨(R u57 Z2950 57),Z6054,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4406,(R Z7118 u94 94),(R u4 Z339 4)⟩,⟨Z1300,(R Z5033 u124 124),Z1300,Z1300⟩,⟨(R Z2240 u111 111),(R Z5532 u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,(R (R Z6280 u46 46) u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z557 4),Z4730,(R Z7337 u77 77),(R u4 Z557 4)⟩,⟨Z1565,Z5164,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5713 u103 103),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z6520 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u48 Z767 48),(R Z4840 u78 78),Z7533,(R u48 Z767 48)⟩,⟨(R u4 Z1827 4),(R Z5291 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z5807,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3832,Z6781,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4166 u114 114),(R Z6995 u94 94),(R u68 Z169 68)⟩,⟨Z1101,(R (R Z4955 u91 91) u103 103),Z1101,Z1101⟩,⟨(R u121 Z2119 121),(R Z5450 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3012 57),Z6118,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4539 u103 103),(R Z7163 u46 46),(R u68 Z377 68)⟩,⟨(R Z1337 u94 94),(R (R Z5058 u87 87) u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5556 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3417,Z6330,Z3417,Z3417⟩⟩,⟨⟨Z602,(R (R Z4753 u78 78) u91 91),(R (R Z7388 u46 46) u77 77),Z602⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5194 u87 87),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u52 Z2670 52),(R (R Z5738 u103 103) u114 114),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3645,(R Z6586 u46 46),Z3645,Z3645⟩⟩,⟨⟨Z859,(R Z4859 u78 78),(R Z7619 u46 46),Z859⟩,⟨(R u53 Z1874 53),(R (R Z5316 u91 91) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),(R Z5832 u124 124),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3873,(R Z6819 u94 94),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R Z6829 u94 94),(R u1 Z8 1)⟩,⟨Z889,(R Z4866 u78 78),(R Z7643 u94 94),Z889⟩,⟨(R u117 Z1905 117),(R Z5323 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),Z5837,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4188,Z7004,(R u68 Z174 68)⟩,⟨Z1118,(R Z4961 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R (R Z5455 u91 91) u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3039 121),Z6138,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4548 u103 103),(R Z7179 u77 77),(R u1 Z392 1)⟩,⟨Z1347,Z5074,Z1347,Z1347⟩,⟨Z2326,Z5565,Z2326,Z2326⟩,⟨Z3425,Z6354,Z3425,Z3425⟩⟩,⟨⟨Z621,(R Z4763 u78 78),Z7412,Z621⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5207 u87 87),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u52 Z2675 52),(R Z5743 u103 103),(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3675,Z6610,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3988 u78 78),Z6887,(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4890 u78 78) u114 114),(R Z7692 u94 94),(R (R Z964 u87 87) u91 91)⟩,⟨Z1959,(R (R Z5367 u103 103) u114 114),Z1959,Z1959⟩,⟨(R u57 Z2920 57),(R Z5870 u124 124),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z250,Z4266,(R Z7059 u77 77),Z250⟩,⟨Z1155,Z4993,Z1155,Z1155⟩,⟨Z2176,(R Z5477 u91 91),Z2176,Z2176⟩,⟨(R Z3183 u46 46),(R Z6194 u94 94),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z476,(R Z4673 u114 114),Z7232,Z476⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5096 u91 91) u114 114),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z5654 u103 103),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3503,Z6418,Z3503,Z3503⟩⟩,⟨⟨Z710,(R (R Z4788 u78 78) u103 103),(R Z7446 u94 94),Z710⟩,⟨Z1735,(R Z5231 u87 87),Z1735,Z1735⟩,⟨(R u53 Z2729 53),Z5764,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3738,Z6719,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4042 u78 78),(R Z6913 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4907,(R (R Z7755 u46 46) u94 94),(R u68 Z999 68)⟩,⟨Z1990,Z5392,Z1990,Z1990⟩,⟨(R u121 Z2939 121),Z5998,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z303,(R Z4362 u91 91),Z7089,Z303⟩,⟨(R u57 Z1244 57),Z5017,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2207 47),(R (R Z5503 u91 91) u124 124),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3321,(R (R Z6253 u77 77) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z532,Z4707,(R Z7301 u77 77),Z532⟩,⟨Z1508,(R (R Z5142 u103 103) u114 114),Z1508,Z1508⟩,⟨(R u47 Z2421 47),(R (R Z5695 u114 114) u124 124),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3575,(R Z6478 u46 46),Z3575,Z3575⟩⟩,⟨⟨Z736,(R (R Z4811 u78 78) u91 91),Z7507,Z736⟩,⟨Z1790,(R Z5273 u87 87),Z1790,Z1790⟩,⟨(R u117 Z2749 117),(R Z5787 u124 124),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3800,Z6751,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4116,(R Z6961 u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4935 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z5420 u91 91) u103 103),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2955 57),Z6070,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4490 u114 114),(R Z7129 u94 94),(R u4 Z347 4)⟩,⟨Z1311,(R (R Z5044 u114 114) u124 124),Z1311,Z1311⟩,⟨(R u48 Z2248 48),(R Z5538 u103 103),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3375,Z6306,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z566 4),(R Z4737 u78 78),(R (R Z7353 u77 77) u94 94),(R u4 Z566 4)⟩,⟨Z1570,(R Z5179 u114 114),Z1570,Z1570⟩,⟨Z2613,(R Z5720 u103 103),Z2613,Z2613⟩,⟨Z3599,(R Z6541 u94 94),Z3599,Z3599⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4846 u78 78) u124 124),Z7572,(R u96 Z792 96)⟩,⟨(R u4 Z1836 4),(R (R Z5302 u87 87) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2783 117),Z5813,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3840,(R Z6789 u46 46),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z6835 u46 46),(R u1 Z12 1)⟩,⟨Z895,(R Z4871 u78 78),(R Z7647 u94 94),Z895⟩,⟨Z1924,(R Z5329 u103 103),Z1924,Z1924⟩,⟨(R u52 Z2878 52),(R (R Z5857 u114 114) u124 124),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4206 u87 87),(R Z7018 u46 46),(R u1 Z186 1)⟩,⟨Z1125,(R Z4965 u91 91),Z1125,Z1125⟩,⟨(R Z2157 u46 46),(R (R Z5460 u91 91) u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6148,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4578 u124 124),Z7189,(R u65 Z422 65)⟩,⟨Z1367,Z5080,Z1367,Z1367⟩,⟨(R Z2346 u77 77),(R Z5575 u114 114),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3445,Z6366,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4767 u78 78),Z7418,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5212 u87 87) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2680 52),(R (R Z5747 u103 103) u124 124),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3692,Z6634,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4008 u78 78) u103 103),(R Z6891 u94 94),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4894 u78 78),(R Z7701 u46 46),(R (R Z969 u87 87) u91 91)⟩,⟨Z1966,(R Z5371 u103 103),Z1966,Z1966⟩,⟨(R u57 Z2927 57),Z5954,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z264,(R Z4290 u114 114),Z7068,Z264⟩,⟨(R Z1203 u32 32),(R Z5002 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2180,(R (R Z5485 u91 91) u124 124),Z2180,Z2180⟩,⟨Z3211,Z6210,Z3211,Z3211⟩⟩,⟨⟨Z490,(R (R Z4682 u114 114) u124 124),(R Z7248 u94 94),Z490⟩,⟨Z1470,(R Z5101 u91 91),Z1470,Z1470⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z5661 u103 103),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3531,(R Z6434 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4796 u78 78) u124 124),Z7455,(R u47 Z714 47)⟩,⟨Z1740,(R (R Z5247 u87 87) u103 103),Z1740,Z1740⟩,⟨(R u53 Z2736 53),(R Z5774 u114 114),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3756,Z6725,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4058,(R Z6921 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4919,Z7782,(R u68 Z1010 68)⟩,⟨(R u48 Z2032 48),(R Z5403 u114 114),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2943 121),(R Z6014 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4378 u103 103),Z7101,(R Z328 u87 87)⟩,⟨(R u121 Z1270 121),Z5021,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z5508 u91 91),Z2225,Z2225⟩,⟨Z3331,(R Z6260 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R Z544 u91 91),Z4718,(R Z7320 u77 77),(R Z544 u91 91)⟩,⟨Z1518,(R Z5147 u103 103),Z1518,Z1518⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z5702 u124 124),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3581,Z6498,Z3581,Z3581⟩⟩,⟨⟨(R Z752 u77 77),(R Z4817 u78 78),Z7514,(R Z752 u77 77)⟩,⟨(R Z1813 u103 103),(R (R Z5282 u87 87) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,(R Z5793 u124 124),Z2753,Z2753⟩,⟨Z3808,(R Z6760 u46 46),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4126,(R Z6967 u46 46),(R u68 Z162 68)⟩,⟨Z1088,(R Z4941 u103 103),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5427 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2982 121),Z6082,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4512,Z7137,(R u68 Z361 68)⟩,⟨Z1317,Z5049,Z1317,Z1317⟩,⟨Z2266,Z5542,Z2266,Z2266⟩,⟨Z3385,Z6316,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4745 u78 78) u114 114),(R Z7364 u77 77),(R u68 Z581 68)⟩,⟨(R u96 Z1582 96),(R Z5184 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2661 u116 116),(R Z5724 u103 103),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3633,(R Z6549 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z833,(R (R Z4851 u78 78) u103 103),(R Z7584 u46 46),Z833⟩,⟨(R u68 Z1851 68),(R (R Z5307 u87 87) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z5823 u114 114),Z2806,Z2806⟩,⟨Z3859,Z6800,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R (R Z6844 u46 46) u94 94),(R u1 Z17 1)⟩,⟨(R Z914 u114 114),(R Z4875 u78 78),(R Z7656 u46 46),(R Z914 u114 114)⟩,⟨(R Z1945 u46 46),(R Z5337 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2899 128),(R (R Z5861 u114 114) u124 124),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4230 u87 87) u114 114),Z7042,(R u65 Z213 65)⟩,⟨Z1130,Z4971,Z1130,Z1130⟩,⟨(R Z2162 u46 46),(R Z5464 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6156 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z440,Z4604,Z7193,Z440⟩,⟨Z1403,Z5086,Z1403,Z1403⟩,⟨Z2382,Z5580,Z2382,Z2382⟩,⟨Z3486,Z6381,Z3486,Z3486⟩⟩,⟨⟨Z664,(R (R Z4775 u78 78) u87 87),Z7428,Z664⟩,⟨(R u65 Z1700 65),(R (R Z5218 u87 87) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2689 52),(R (R Z5751 u103 103) u124 124),(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨Z3710,Z6656,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4025 u78 78) u114 114),(R Z6897 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z4898 u78 78) u124 124),(R Z7734 u94 94),(R u4 Z978 4)⟩,⟨Z1972,(R Z5376 u114 114),Z1972,Z1972⟩,⟨(R u121 Z2931 121),Z5970,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z277,Z4306,Z7073,Z277⟩,⟨(R u96 Z1222 96),(R Z5007 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2185,(R (R Z5495 u91 91) u114 114),Z2185,Z2185⟩,⟨(R u128 Z3246 128),(R Z6218 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z514,(R Z4691 u114 114),(R (R Z7253 u46 46) u94 94),Z514⟩,⟨(R Z1495 u94 94),Z5111,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z5671,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3545,(R Z6456 u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4801 u78 78) u91 91),(R Z7464 u46 46),(R u47 Z718 47)⟩,⟨(R Z1761 u114 114),(R (R (R Z5262 u87 87) u103 103) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2740 117),(R Z5778 u114 114),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3762,Z6734,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4068,Z6934,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4923 u87 87),Z7803,(R u53 Z1027 53)⟩,⟨(R u48 Z2045 48),Z5408,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2947 57),Z6042,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z4397 u114 114),Z7109,(R (R Z333 u87 87) u103 103)⟩,⟨(R Z1282 u91 91),Z5028,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2237 u111 111),Z5528,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3341,(R Z6272 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z551 4),(R Z4725 u124 124),(R Z7332 u77 77),(R u4 Z551 4)⟩,⟨(R Z1522 u32 32),Z5157,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5708 u103 103),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3586,Z6510,Z3586,Z3586⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4824 u78 78),(R Z7525 u94 94),(R (R Z757 u77 77) u111 111)⟩,⟨Z1818,(R Z5288 u87 87),Z1818,Z1818⟩,⟨(R u53 Z2757 53),(R (R Z5804 u114 114) u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3827,(R Z6773 u77 77),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4146 u103 103),(R Z6978 u46 46),(R u68 Z166 68)⟩,⟨Z1098,Z4951,Z1098,Z1098⟩,⟨(R u121 Z2112 121),(R (R Z5443 u91 91) u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3002 57),Z6110,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4536 u103 103),Z7146,(R u68 Z371 68)⟩,⟨Z1330,(R Z5054 u124 124),Z1330,Z1330⟩,⟨(R Z2290 u112 112),(R Z5548 u124 124),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3412,Z6324,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z589 68),(R Z4749 u78 78),(R (R Z7379 u46 46) u77 77),(R u68 Z589 68)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5191 u124 124),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u52 Z2667 52),(R (R Z5729 u103 103) u124 124),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3641,(R (R Z6556 u46 46) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4856 u78 78) u103 103) u124 124),(R (R Z7593 u46 46) u94 94),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),(R Z5312 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z5829 u124 124),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3863,Z6809,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3982 u78 78) u87 87),Z6857,(R u65 Z22 65)⟩,⟨Z935,(R (R Z4880 u78 78) u124 124),(R Z7674 u46 46),Z935⟩,⟨(R Z1950 u46 46),Z5359,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2914 57),(R Z5866 u124 124),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z238,(R (R Z4242 u87 87) u124 124),(R Z7053 u77 77),Z238⟩,⟨Z1137,Z4977,Z1137,Z1137⟩,⟨Z2169,(R Z5469 u91 91),Z2169,Z2169⟩,⟨(R (R Z3179 u46 46) u64 64),Z6182,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z461,Z4620,Z7220,Z461⟩,⟨(R Z1419 u32 32),(R (R Z5091 u91 91) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z5584 u124 124),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3495,Z6406,Z3495,Z3495⟩⟩,⟨⟨Z706,(R (R (R Z4781 u78 78) u87 87) u124 124),Z7439,Z706⟩,⟨Z1723,(R (R Z5224 u87 87) u103 103),Z1723,Z1723⟩,⟨(R u53 Z2724 53),Z5757,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R Z6674 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4034 u78 78),Z6906,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4902 u78 78) u124 124),(R Z7742 u94 94),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1976,Z5385,Z1976,Z1976⟩,⟨(R u121 Z2935 121),(R Z5989 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z290,(R (R Z4326 u91 91) u103 103),Z7083,Z290⟩,⟨(R Z1231 u87 87),(R Z5011 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2189,(R Z5499 u91 91),Z2189,Z2189⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6238 u77 77),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z519,(R Z4697 u124 124),(R Z7295 u77 77),Z519⟩,⟨(R Z1499 u77 77),(R Z5127 u103 103),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u47 Z2416 47),Z5679,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3551,Z6469,Z3551,Z3551⟩⟩,⟨⟨Z722,(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z7479 u46 46),Z722⟩,⟨Z1765,(R (R Z5266 u87 87) u103 103),Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z5783 u124 124),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,Z6743,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4106,Z6940,(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R Z4929 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2072,Z5413,Z2072,Z2072⟩,⟨(R u57 Z2951 57),Z6058,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4410 u124 124),Z7119,(R u4 Z340 4)⟩,⟨Z1302,Z5034,Z1302,Z1302⟩,⟨(R Z2241 u111 111),(R Z5533 u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,Z6294,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z560 4),Z4732,(R (R Z7339 u46 46) u77 77),(R u4 Z560 4)⟩,⟨Z1566,Z5168,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5714 u103 103) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z6533 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u48 Z771 48),(R Z4841 u78 78),Z7534,(R u48 Z771 48)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5298 u87 87) u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2761 53),(R Z5808 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3833,Z6782,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4174,(R (R Z6997 u46 46) u94 94),(R u68 Z170 68)⟩,⟨Z1102,(R Z4956 u91 91),Z1102,Z1102⟩,⟨(R u121 Z2121 121),(R (R Z5451 u91 91) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),Z6122,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4540 u103 103),(R Z7173 u77 77),(R u68 Z378 68)⟩,⟨Z1338,(R Z5059 u87 87),Z1338,Z1338⟩,⟨(R (R Z2294 u112 112) u124 124),Z5558,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3418,Z6332,Z3418,Z3418⟩⟩,⟨⟨Z603,(R Z4754 u78 78),Z7398,Z603⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5197 u87 87) u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u52 Z2671 52),(R (R Z5739 u103 103) u114 114),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3647,(R Z6588 u46 46),Z3647,Z3647⟩⟩,⟨⟨Z864,(R Z4860 u78 78),(R Z7633 u94 94),Z864⟩,⟨(R u53 Z1879 53),(R Z5318 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z5833,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3874,Z6820,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31866 ok31866)
